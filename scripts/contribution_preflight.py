#!/usr/bin/env python3
"""Preview exact local staging paths for one paper, or inspect the Git index.

Run with PAPER, then again with PAPER --staged before committing. This offline
screen never stages files, runs Lean, checks history or authorizes publication.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import stat
import subprocess
import sys
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT))

from scripts import paper_contribution as contribution
from scripts import public_release_projection as projection
from scripts.public_release_artifact_policy import public_release_artifact_issues


# A short list of expected outputs, plus paper-owned Lean modules and the
# canonical or status-referenced JSON allowed by the existing release policy.
_PAPER_FILES = {
    ".gitignore", "README.md", "status.json", "review-dashboard.sh",
    "FINAL_VALIDATION_REPORT.md", "FINAL_CLOSURE_RECEIPT.md",
    "docs/DependencyDAG.tex",
}
_REVIEW_PDFS = {"docs/DependencyDAG.pdf", "docs/HUMAN_REVIEW_PACKET.pdf"}
_PRIVATE_NAME = re.compile(
    r"(?:^|[/._-])(?:private|scratch|notes?|plan|handoff|raw|judge|prompts?|"
    r"responses?|secrets?|credentials?|statement[-_]spec|working[-_]memo)(?:[/._-]|$)",
    re.I,
)
_SECRET = re.compile(
    r"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----|"
    r"\b(?:sk-[\w-]{12,}|gh[pousr]_\w{12,}|github_pat_\w{12,}|"
    r"xox[baprs]-[\w-]{10,}|(?:AKIA|ASIA)[A-Z0-9]{16})\b|"
    r"\bBearer\s+[\w.+/=-]{8,}|(?:proxy-)?authorization\s*:\s*basic\s+\S+|"
    r"https?://[^\s/?#]+@|"
    r"[?&](?:sig|signature|key|token|x-(?:amz|goog)-signature)=",
    re.I | re.M,
)
_KEY_NAME = (
    r"(?:^|[^\w]|_)(?:api[_-]?key|access[_-]?token|auth[_-]?token|password|"
    r"""secret|token|client_secret|secret_access_key)['"]?\s*"""
)
_KEY_VALUE = r"""\s*['"]?[^\s'"\],}]{4,}"""
_ASSIGNMENT = re.compile(_KEY_NAME + r"[:=]" + _KEY_VALUE, re.I | re.M)
_LEAN_ASSIGNMENT = re.compile(
    _KEY_NAME + r"""(?:=|:\s*['"]|:\s*=)""" + _KEY_VALUE, re.I | re.M
)
_LOCAL = re.compile(
    r"file://|(?<![\w./-])(?:/(?:Users|root|mnt|private|var/folders|media)/|"
    r"~/|[A-Z]:[\\/]|\\\\(?:wsl\$|wsl\.localhost|[A-Z0-9.-]+)\\)",
    re.I,
)
_RAW_JUDGE = re.compile(
    r"\b(?:raw_(?:judge_)?(?:prompt|response(?:_utf8)?|request|output|completion)|"
    r"(?:judge|system|user)_prompt|judge_(?:input|request|response|output)|"
    r"""assessment_payload|prompt_text)['"]?\s*[:=]|"""
    r"""['"](?:messages|prompt|completion)['"]\s*[:=]""", re.I
)
_QUOTATION = re.compile(
    r'"(?:statement|(?:corrected_)?source_statement|source_quote|source_excerpt|quoted_text)"'
    r'\s*:\s*"\s*[^"\s]'
)
_SAFE_PATH = re.compile(r"[A-Za-z0-9_./-]+")
_MAX_BYTES = 16 * 1024 * 1024


class Blocked(Exception):
    """Fixed diagnostics only. Never echo input bytes or Git errors."""


def _git(root: Path, *args: str) -> bytes:
    result = subprocess.run(
        ["git", "--no-optional-locks", "--literal-pathspecs", "-c", "core.fsmonitor=false", *args],
        cwd=root, capture_output=True,
        env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_ALLOW_PROTOCOL": ""},
    )
    if result.returncode:
        raise Blocked("Git could not inspect this checkout. Check HEAD and the index.")
    return result.stdout


def _paths(root: Path, *args: str) -> set[str]:
    return {name.decode() for name in _git(root, *args).split(b"\0") if name}


def _read(root: Path, name: str, staged: bool) -> bytes:
    """Read regular files only. In staged mode the working copy is irrelevant."""
    if staged:
        entry = _git(root, "ls-files", "--stage", "-z", "--", name)
        if not entry:
            raise Blocked("file missing from index or staged for deletion")
        if entry.count(b"\0") != 1:
            raise Blocked("resolve the index conflict first")
        mode, oid, stage = entry.split(b"\t", 1)[0].split()
        if stage != b"0" or mode not in (b"100644", b"100755"):
            raise Blocked("symlink, submodule or unresolved index entry")
        obj = oid.decode("ascii")
        if int(_git(root, "cat-file", "-s", obj)) > _MAX_BYTES:
            raise Blocked("over 16 MiB, outside the local text screen")
        return _git(root, "cat-file", "blob", obj)

    path = root
    for part in PurePosixPath(name).parts:
        path /= part
        if path.is_symlink():
            raise Blocked("symlink in contribution path")
    if not stat.S_ISREG(path.lstat().st_mode):
        raise Blocked("expected a regular file")
    with path.open("rb") as handle:
        data = handle.read(_MAX_BYTES + 1)
    if len(data) > _MAX_BYTES:
        raise Blocked("over 16 MiB, outside the local text screen")
    return data


def _references(value: object) -> set[str]:
    if isinstance(value, str):
        return {value}
    if isinstance(value, dict):
        value = list(value.values())
    if isinstance(value, list):
        return set().union(*(_references(child) for child in value))
    return set()


def _candidate(name: str, paper: str, references: set[str]) -> bool:
    if name in {"lakefile.toml", f"papers/{paper}.lean"}:
        return True
    relative = name.removeprefix(f"papers/{paper}/")
    audit = relative.startswith("audit/") and relative.endswith(".json")
    if not (relative in _PAPER_FILES or audit or relative.endswith(".lean")):
        return False
    if contribution._unsafe_public_artifact(name):
        return False
    if _PRIVATE_NAME.search(relative) and relative != "audit/v11_raw_source_spec_screening.json":
        return False
    current = [name] if audit and name in references else []
    try:
        return not public_release_artifact_issues([name], current_audit_artifacts=current)
    except ValueError:
        return False


def _unique_fields(pairs: list[tuple[str, object]]) -> dict[str, object]:
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise Blocked("duplicate JSON fields can hide material from review")
    return fields


def _scan(name: str, data: bytes) -> None:
    if b"\0" in data or data.lstrip().startswith((b"%PDF-", b"PK\x03\x04")):
        raise Blocked("binary or source bundle in a text file")
    text = data.decode("utf-8")
    if name.endswith(".json"):
        # Scan decoded JSON values, including escaped URL and path separators.
        text = json.dumps(json.loads(text, object_pairs_hook=_unique_fields), ensure_ascii=False)
    text = projection._decode_for_policy(text)
    # A bare colon in Lean also introduces a type, as in “token : String”.
    assignment = _LEAN_ASSIGNMENT if name.endswith(".lean") else _ASSIGNMENT
    if _SECRET.search(text) or assignment.search(text):
        raise Blocked("possible credential or signed link. Remove it before staging")
    if _RAW_JUDGE.search(text):
        raise Blocked("possible raw judge material. Keep prompts and responses private")
    if projection._unsafe_public_url_issue(text):
        raise Blocked("private repository or project link")
    prose = projection._mask_public_http_urls(text)
    if projection._LOCAL_ABSOLUTE_PATH_RE.search(prose) or _LOCAL.search(prose):
        raise Blocked("local filesystem path. Use a repository-relative or public locator")
    if (name.endswith(".json") and _QUOTATION.search(text)) or (
        name.endswith(".lean") and re.search(r"(?i)\b(?:paper|source) statement\s*:", text)
    ):
        print(f"REVIEW {name} — possible paper text. Check redistribution rights before sharing.")


def run(root: Path, paper: str, *, staged: bool = False) -> int:
    """Return 2 for a blocker and 0 for a completed screen, including review prompts."""
    try:
        return _run(root.resolve(), paper, staged)
    except Blocked as error:
        print(f"BLOCK {error}")
    except (OSError, ValueError, RecursionError):
        print("BLOCK Check the Git checkout, regular files and status.json.")
    return 2


def _run(root: Path, paper: str, staged: bool) -> int:
    if not contribution.PAPER_ID_RE.fullmatch(paper) or not paper.isascii():
        raise Blocked("Expected a citation-style paper folder such as ABC24ShortTitle.")
    if Path(os.fsdecode(_git(root, "rev-parse", "--show-toplevel").rstrip(b"\n"))) != root:
        raise Blocked("Run from the checkout root.")
    prefix = f"papers/{paper}"
    status_path = f"{prefix}/status.json"
    index = _paths(root, "diff", "--cached", "--no-renames", "--no-ext-diff",
                   "--no-textconv", "--name-only", "-z", "HEAD", "--")
    if staged:
        if not index:
            raise Blocked("Nothing staged. Preview local paths without --staged first.")
        paths = index
    else:
        if index:
            raise Blocked("Index already contains changes. Inspect them with --staged first.")
        paths = _paths(root, "ls-files", "-z", "--others", "--modified",
                       "--exclude-standard", "--", prefix, prefix + ".lean", "lakefile.toml")

    for record in ("scope.json", "external.json"):
        name = f"{prefix}/{record}"
        exists = bool(_paths(root, "ls-files", "-z", "--", name))
        if not staged:
            exists = exists or (root / name).exists() or (root / name).is_symlink()
        if exists or _git(root, "ls-tree", "-z", "HEAD", "--", name):
            raise Blocked(
                "This paper has a compact or external record. Do not add a replacement "
                "status.json. Coordinate a change with its maintainers."
            )
    try:
        status_bytes = _read(root, status_path, staged)
    except (FileNotFoundError, Blocked) as error:
        raise Blocked(
            "A regular paper status.json is required. For an existing compact scope.json "
            "or external.json record, consult the maintainers. Do not create a new status.json."
        ) from error
    status = json.loads(status_bytes, object_pairs_hook=_unique_fields)
    if not isinstance(status, dict) or status.get("id") != paper:
        raise Blocked("status.json must identify the selected paper.")
    visibility = status.get("repository_visibility")
    if not isinstance(visibility, str) or visibility not in contribution.REPOSITORY_VISIBILITIES:
        raise Blocked("Check repository_visibility in status.json.")
    if visibility == "public" and not _git(root, "ls-tree", "-z", "HEAD", "--", status_path):
        print("LOCAL ONLY New registration requires maintainer coordination. A status edit cannot approve it.")
    if visibility == "private_only":
        print("LOCAL ONLY The paper is private_only. Keep all files and Git history private.")
    references = _references([status.get("artifacts"), status.get("review_surface")])
    proposed = []
    failed = False
    for name in sorted(paths):
        label = name if _SAFE_PATH.fullmatch(name) and not _SECRET.search(name) else "<hidden path>"
        try:
            if label != name:
                raise Blocked("unusual or sensitive filename. Inspect names locally")
            if name != "lakefile.toml" and contribution._paper_for_path(name) != paper:
                raise Blocked("outside the selected paper. Separate unrelated changes")
            if name.removeprefix(prefix + "/") in _REVIEW_PDFS:
                if not _read(root, name, staged).startswith(b"%PDF-"):
                    raise Blocked("expected a PDF header")
                print(f"REVIEW {name} — inspect the PDF and rights manually. Content not scanned.")
                continue
            if not _candidate(name, paper, references):
                if staged:
                    raise Blocked("private or outside the scaffold file list. Keep out of this commit")
                print(f"SKIP {name} — local or unrecognized file")
                continue
            data = status_bytes if name == status_path else _read(root, name, staged)
            _scan(name, data)
            if name == "lakefile.toml":
                base = _git(root, "cat-file", "blob", "HEAD:lakefile.toml")
                if not contribution._exact_lake_registration(base, data, paper)[0]:
                    raise Blocked("expected only the additive registration for this paper")
            proposed.append(name)
        except (Blocked, OSError, ValueError, RecursionError) as error:
            detail = error if isinstance(error, Blocked) else "check file type, deletion, encoding or JSON"
            print(f"BLOCK {label} — {detail}")
            failed = True
    if failed:
        return 2
    if staged:
        print(f"Checked {len(paths)} staged paths. Inspect the staged diff locally before committing.")
    elif proposed:
        print("After manual review, for local staging only, run from the checkout root")
        print("git add -- " + " ".join(proposed))
        print(f"Then run python3 scripts/contribution_preflight.py {paper} --staged")
    else:
        print("No recognized changes to stage.")
    print("This screen grants no publication approval. It cannot verify rights, history or proofs.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", help="citation-style paper folder id")
    parser.add_argument("--staged", action="store_true", help="check all staged paths and index blobs")
    args = parser.parse_args()
    return run(ROOT, args.paper, staged=args.staged)


if __name__ == "__main__":
    raise SystemExit(main())

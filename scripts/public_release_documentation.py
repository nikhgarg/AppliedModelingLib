"""Check the regular-file projection used for numbered result lists and reviewed reports."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from typing import Callable

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts import public_release_review as review
from scripts.public_release_result_index import INDEX

REPORT = "FINAL_VALIDATION_REPORT.md"
COMPARISON = "audit/result_classification.json"
REPORT_MODES = ("report", "result_index", "checked_report")
SCOPE_MODES = ("scope_only", *REPORT_MODES)
POLICY = "config/public_documentation.json"
SUPPORT = "config/public_support_dependencies.json"
# Scope projections and support modules carry no decision record. A full
# paper can carry one, but maintainer permission alone never identifies an author.
_AUTHOR_LABEL = re.compile(
    rb"\bauthors?(?:-|\s+(?:(?:has|have)\s+)?(?:explicitly\s+)?)(?:approved|endorsed)\b"
    rb"|\b(?:approved|endorsed)\s+by\s+(?:(?:a|an|the)\s+)?(?:paper\s+|source\s+)?authors?\b",
    re.IGNORECASE,
)
_PROJECT_LABEL = re.compile(
    rb"\b(?:owners?|maintainers?|formalizers?|project|user)[ -](?:approved|endorsed)\b",
    re.IGNORECASE,
)
FIELDS = {
    "schema", "id", "repository_visibility", "public_documentation", "title", "authors",
    "publication", "publication_year", "source_url", "status", "human_review",
    "results", "lean_sha256",
}


def mode(policy: dict, paper: str) -> str:
    value = policy.get(paper, "scope_only")
    if value not in ("full", *SCOPE_MODES):
        raise ValueError(f"{paper}: invalid public_documentation")
    return value


def validate_results(text: object) -> str:
    if not isinstance(text, str) or not re.search(r"\d", text) or not re.fullmatch(
        r"[A-Za-z0-9 .,()–-]+", text
    ):
        raise ValueError("Expected a list of numbered results")
    words = set(re.findall("[A-Za-z]{2,}", text.lower()))
    allowed = set(("theorem theorems lemma lemmas corollary corollaries proposition propositions "
                   "claim claims observation observations remark remarks equation equations "
                   "appendix supplementary fact facts selected results section sections parts of in "
                   "and nber working paper numbering").split())
    if words - allowed:
        raise ValueError("List only result types and numbers")
    return text


def render_readme(row: dict) -> str:
    report = f" · [Report]({REPORT})" if row.get("public_documentation") in REPORT_MODES else ""
    return (
        f"# {row['title']}\n\n{row['authors']} ({row['publication']}).\n\n"
        f"{row['results']}\n\n[Paper]({row['source_url']}) · "
        f"[Lean statements](PaperInterface.lean){report}\n\n"
        f"Build with `lake build {row['id']}`.\n"
    )


def lean_digest(paths: set[str], read: Callable[[str], bytes]) -> str:
    digest = hashlib.sha256()
    for path in sorted(paths):
        if path.endswith(".lean"):
            digest.update(path.encode() + b"\0" + hashlib.sha256(read(path)).digest())
    return digest.hexdigest()


def validate_report(paper: str, pins: dict, read: Callable[[str], bytes]) -> set[str]:
    """Check the private-release-pinned files without a proof build or third-party imports."""
    from scripts.classification_rules import _object_from_bytes
    from scripts.final_validation_report_sections import final_report_section_errors, section_four_result_table
    from scripts.result_classification import BEGIN, END, markdown_table

    if not isinstance(pins, dict) or not {REPORT, COMPARISON} <= pins.keys():
        raise ValueError(f"{paper}: missing reviewed report or comparison")
    prefix = f"papers/{paper}/"
    for name, digest in pins.items():
        if name not in (REPORT, COMPARISON) and not re.fullmatch(r"docs/SOURCE_[A-Z0-9_]+\.md", name):
            raise ValueError(f"{paper}: invalid report artifact {name}")
        if hashlib.sha256(read(prefix + name)).hexdigest() != digest:
            raise ValueError(f"{paper}: changed report artifact {name}")
    record = _object_from_bytes(read(prefix + COMPARISON), Path(prefix + COMPARISON))
    if (not isinstance(record, dict) or record.get("paper") != paper
            or record.get("projection") != "public_result_classification_v2"
            or record.get("state") != "accepted" or not record.get("display_rows")):
        raise ValueError(f"{paper}: expected an accepted public comparison")
    report = read(prefix + REPORT).decode()
    try:
        table = markdown_table(record["display_rows"])
    except (TypeError, KeyError, AttributeError) as exc:
        raise ValueError(f"{paper}: invalid display rows") from exc
    if (report.count(BEGIN) != 1 or report.count(END) != 1
            or f"{BEGIN}\n{table}\n{END}" not in report):
        raise ValueError(f"{paper}: report table differs from the accepted comparison")
    rows, errors = section_four_result_table(report)
    if (final_report_section_errors(report) or errors
            or [(r.result, r.comparison) for r in rows] !=
               [(r["result"], r["comparison"]) for r in record["display_rows"]]):
        raise ValueError(f"{paper}: visible Section 4 differs from the comparison")
    components = record.get("components", {})
    evidence = record.get("evidence_items", {})
    try:
        ids = [cid for row in record["display_rows"] for cid in row["component_ids"]]
        if (not ids or len(ids) != len(set(ids)) or set(ids) != set(components)
                or {c["source_item_id"] for c in components.values()} != set(evidence)):
            raise ValueError(f"{paper}: incomplete or repeated comparison links")
        for item in evidence.values():
            for key in ("source_bundle_sha256", "target_id", "lean_declaration",
                        "proof_relation", "proof_status", "proof_endpoint_sha256"):
                if not isinstance(item.get(key), str) or not item[key].strip():
                    raise ValueError(f"{paper}: missing evidence key {key}")
    except (KeyError, AttributeError, TypeError) as exc:
        raise ValueError(f"{paper}: malformed comparison links") from exc
    review.check_content(record, required=True)
    review.check_files(paper, pins)
    return {prefix + name for name in pins}


def _check_approval_label(name: str, raw: bytes, *, author_only=False) -> None:
    lowered = raw.lower()
    if b"approv" not in lowered and b"endors" not in lowered:
        return
    match = _AUTHOR_LABEL.search(raw)
    if not match and not author_only:
        match = _PROJECT_LABEL.search(raw)
    if match:
        line = raw.count(b"\n", 0, match.start()) + 1
        raise ValueError(f"{name}:{line}: state the formalization choice without an approval label")


def validate_folder(paper: str, paths: set[str], read: Callable[[str], bytes],
                    selected: str = "scope_only", *, trusted=True) -> dict:
    prefix = f"papers/{paper}/"
    root = f"papers/{paper}.lean"
    members = {p for p in paths if p.startswith(prefix) or p == root}
    allowed = {prefix + suffix for suffix in (
        "scope.json", "README.md", "docs/citation.bib", "docs/citation_source.txt",
    )}
    required = {prefix + "scope.json", prefix + "README.md", prefix + "PaperInterface.lean", root}
    if not required <= members:
        raise ValueError(f"{paper}: missing {sorted(required - members)}")
    from scripts.classification_rules import _object_from_bytes
    raw_scope = read(prefix + "scope.json")
    row = _object_from_bytes(raw_scope, Path(prefix + "scope.json"))
    fields = FIELDS | ({"report_files"} if selected in REPORT_MODES else set())
    if (not isinstance(row, dict) or set(row) != fields or row["id"] != paper
            or not re.fullmatch(r"[A-Za-z0-9]+", paper)
            or type(row["schema"]) is not int or row["schema"] != 1
            or row["repository_visibility"] != "public"
            or row["public_documentation"] != selected
            or row["status"] not in ("formalized", "partially formalized")
            or type(row["publication_year"]) is not int):
        raise ValueError(f"{paper}: invalid scope record")
    if selected in REPORT_MODES:
        pins = row["report_files"]
        if not isinstance(pins, dict) or any(prefix + name not in members for name in pins):
            raise ValueError(f"{paper}: missing report files")
        if selected == "result_index":
            from scripts.public_release_result_index import check_files
            allowed.update(check_files(row, read, trusted=trusted))
        elif selected == "checked_report":
            from scripts import public_release_checked_report
            allowed.update(public_release_checked_report.check_files(row, paths, read, trusted=trusted))
        else:
            allowed.update(validate_report(paper, pins, read))
            review.check_scope(paper, raw_scope)
    for name in sorted(members - allowed):
        if not name.endswith(".lean"):
            raise ValueError(f"{paper}: unexpected scope-only file {name}")
    for name in members & allowed:
        data = read(name)  # Reject symlinks even in citation metadata.
        if name.endswith(".md"):
            _check_approval_label(name, data)
    for key in FIELDS - {"schema", "publication_year"}:
        value = row[key]
        if not isinstance(value, str) or not value.strip() or not value.isprintable():
            raise ValueError(f"{paper}: invalid {key}")
    if not re.fullmatch(r"https://[^\s()]+", row["source_url"]):
        raise ValueError(f"{paper}: expected an HTTPS source link")
    if any(re.search(r"[<>\[\]\\]", row[key]) for key in ("title", "authors", "publication")):
        raise ValueError(f"{paper}: invalid citation markup")
    counts = re.fullmatch(r"(\d+)/(\d+)", row["human_review"])
    if not counts or int(counts[1]) > int(counts[2]):
        raise ValueError(f"{paper}: invalid review counts")
    validate_results(row["results"])
    if read(prefix + "README.md") != render_readme(row).encode():
        raise ValueError(f"{paper}: README differs from the result list")

    def read_lean(name):
        data = read(name)
        _check_approval_label(name, data)
        return data

    if row["lean_sha256"] != lean_digest(members, read_lean):
        raise ValueError(f"{paper}: recheck the result list against the changed Lean sources")
    return row


def support_sources(paths: set[str], read: Callable[[str], bytes]) -> dict:
    """Only previously authenticated, byte-pinned Lean support may travel separately."""
    if SUPPORT not in paths:
        return {}
    data = json.loads(read(SUPPORT))
    if not isinstance(data, dict):
        raise ValueError("Invalid support index")
    result = {}
    for parent, sources in data.items():
        if f"papers/{parent}/scope.json" not in paths or not isinstance(sources, dict):
            raise ValueError(f"{parent}: expected a results-only parent")
        result[parent] = set()
        for name, digest in sources.items():
            if name not in paths or not re.fullmatch(r"papers/[A-Za-z0-9]+/[A-Za-z0-9_/]+\.lean", name):
                raise ValueError(f"{parent}: unverified support dependency {name}")
            data = read(name)
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"{parent}: unverified support dependency {name}")
            _check_approval_label(name, data)
            result[parent].add((name, digest))
    return result


def _has_author_record(payload, prefix, paths):
    """Check presence and stated role only. Actual attribution requires source review."""
    scope = payload.get("formalization_scope")
    if not isinstance(scope, dict) or scope.get("kind") != "author_approved_corrected_model":
        return False
    approval = scope.get("approval")
    if not isinstance(approval, dict) or approval.get("kind") != "repository-user-author-approval":
        return False
    memo = approval.get("artifact_path")
    return (isinstance(memo, str) and re.fullmatch(r"docs/[A-Za-z0-9_.-]+\.md", memo)
            and prefix + memo in paths and bool(approval.get("statement")))


def validated_scopes(paths: set[str], read: Callable[[str], bytes], *, public_tree=False,
                     trusted_rows=False) -> dict:
    """Validate the selected folders, including required checked-report maps."""
    from scripts.classification_rules import _object_from_bytes
    policy = _object_from_bytes(read(POLICY), Path(POLICY)) if POLICY in paths else {}
    if not isinstance(policy, dict):
        raise ValueError("Expected a paper-to-documentation-mode mapping")
    support_sources(paths, read)
    scopes = {}
    full_without_author_record = set()
    for name in sorted(paths):
        path = PurePosixPath(name)
        if len(path.parts) != 3 or path.parts[0] != "papers" or path.parts[1] == "TEMPLATE":
            continue
        paper = path.parts[1]
        if path.name not in ("status.json", "scope.json", "external.json"):
            continue
        selected = mode(policy, paper)
        if path.name == "scope.json":
            if selected not in SCOPE_MODES:
                raise ValueError(f"{paper}: inconsistent scope-only documentation policy")
            scopes[paper] = validate_folder(paper, paths, read, selected, trusted=public_tree or trusted_rows)
        else:
            payload = json.loads(read(name))
            if not public_tree and payload.get("repository_visibility") != "public":
                continue
            if payload.get("repository_visibility") != "public":
                raise ValueError(f"{paper}: missing public visibility")
            if path.name == "status.json" and selected != "full":
                raise ValueError(f"{paper}: detailed reports require explicit full documentation")
            if public_tree and path.name == "status.json":
                prefix = f"papers/{paper}/"
                if not _has_author_record(payload, prefix, paths):
                    full_without_author_record.add(prefix)
            if path.name == "external.json" and (selected in REPORT_MODES or
                    selected != payload.get("public_documentation", "scope_only")):
                raise ValueError(f"{paper}: inconsistent external documentation policy")
    for name in paths:
        path = PurePosixPath(name)
        if len(path.parts) < 3 or path.parts[0] != "papers" or path.parts[1] == "TEMPLATE":
            continue
        prefix = "/".join(path.parts[:2]) + "/"
        if prefix in full_without_author_record and path.suffix in {".lean", ".md"}:
            _check_approval_label(name, read(name), author_only=True)
        if public_tree and not any(prefix + key in paths for key in ("scope.json", "status.json", "external.json")):
            if path.suffix != ".lean":
                raise ValueError(f"Unregistered paper document {name}")
    for paper in policy:
        if mode(policy, paper) in SCOPE_MODES and paper not in scopes:
            if policy[paper] in REPORT_MODES or f"papers/{paper}/external.json" not in paths:
                raise ValueError(f"{paper}: missing scope record")
    if public_tree:
        if review.BINDINGS not in paths:
            raise ValueError("The candidate omits the trusted report registry")
        review.check_selection(scopes)
        if read(review.BINDINGS) != Path(review.__file__).with_suffix(".json").read_bytes():
            raise ValueError("The candidate cannot replace the trusted report registry")
    return scopes


def check_projection(paths: set[str], read: Callable[[str], bytes], *, public_tree=False,
                     row_projection=None, trusted_rows=False) -> dict:
    scopes = validated_scopes(paths, read, public_tree=public_tree, trusted_rows=trusted_rows)
    from scripts.public_release_report_rows import check_release
    records, projections = check_release(paths, read, scopes, public_tree=public_tree or trusted_rows)
    if row_projection is not None:
        row_projection.update(records=records, projections=projections)
    return scopes


def check_candidate(paths: set[str], read: Callable[[str], bytes]):
    """Check one candidate using trusted selections and one immutable file reader.

    Memo validation needs the audit dependencies. Keep the separate, lightweight
    documentation check available to ordinary site and documentation jobs.
    """
    from scripts.public_release_memo_coverage import check_all
    projection = {}
    scopes = check_projection(paths, read, public_tree=True, row_projection=projection)
    records = projection["records"]
    pending = check_all(records, paths, read, scopes)
    return scopes, records, pending


def check_checkout(repo: Path, paths: set[str], *, public_tree=False,
                   row_projection=None, trusted_rows=False) -> dict:
    def read(name: str) -> bytes:
        path = repo / name
        if path.is_symlink() or path.resolve() != repo.resolve() / name:
            raise ValueError(f"Invalid public file {name}")
        return path.read_bytes()
    return check_projection(paths, read, public_tree=public_tree,
                            row_projection=row_projection, trusted_rows=trusted_rows)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    root = parser.parse_args().repo.resolve()
    files = set(subprocess.check_output(
        ["git", "ls-files", "-z"], cwd=root, text=True
    ).split("\0")) - {""}
    from scripts.public_release_report_rows import REGISTRY
    if POLICY not in files or review.BINDINGS not in files or REGISTRY not in files:
        raise ValueError("Public documentation policy or review registry is missing")
    scopes = check_checkout(root, files, public_tree=True)
    print(f"Checked {len(scopes)} paper scopes.")

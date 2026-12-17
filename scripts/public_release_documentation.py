"""Check the regular-file projection used for results-only paper releases."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
from typing import Callable

POLICY = "config/public_documentation.json"
SUPPORT = "config/public_support_dependencies.json"
FIELDS = {
    "schema", "id", "repository_visibility", "public_documentation", "title", "authors",
    "publication", "publication_year", "source_url", "status", "human_review",
    "results", "lean_sha256",
}


def mode(policy: dict, paper: str) -> str:
    value = policy.get(paper, "scope_only")
    if value not in ("full", "scope_only"):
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
    return (
        f"# {row['title']}\n\n{row['authors']} ({row['publication']}).\n\n"
        f"{row['results']}\n\n[Paper]({row['source_url']}) · "
        f"[Lean statements](PaperInterface.lean)\n\n"
        f"Build with `lake build {row['id']}`.\n"
    )


def lean_digest(paths: set[str], read: Callable[[str], bytes]) -> str:
    digest = hashlib.sha256()
    for path in sorted(paths):
        if path.endswith(".lean"):
            digest.update(path.encode() + b"\0" + hashlib.sha256(read(path)).digest())
    return digest.hexdigest()


def validate_folder(paper: str, paths: set[str], read: Callable[[str], bytes]) -> dict:
    prefix = f"papers/{paper}/"
    root = f"papers/{paper}.lean"
    members = {p for p in paths if p.startswith(prefix) or p == root}
    allowed = {prefix + suffix for suffix in (
        "scope.json", "README.md", "docs/citation.bib", "docs/citation_source.txt",
    )}
    for name in sorted(members - allowed):
        if not name.endswith(".lean"):
            raise ValueError(f"{paper}: unexpected scope-only file {name}")
    for name in members & allowed:
        read(name)  # Reject symlinks even in citation metadata.
    required = {prefix + "scope.json", prefix + "README.md", prefix + "PaperInterface.lean", root}
    if not required <= members:
        raise ValueError(f"{paper}: missing {sorted(required - members)}")
    row = json.loads(read(prefix + "scope.json"))
    if (not isinstance(row, dict) or set(row) != FIELDS or row["id"] != paper
            or not re.fullmatch(r"[A-Za-z0-9]+", paper)
            or type(row["schema"]) is not int or row["schema"] != 1
            or row["repository_visibility"] != "public"
            or row["public_documentation"] != "scope_only"
            or row["status"] not in ("formalized", "partially formalized")
            or type(row["publication_year"]) is not int):
        raise ValueError(f"{paper}: invalid scope record")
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
    if row["lean_sha256"] != lean_digest(members, read):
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
            if (name not in paths or not re.fullmatch(r"papers/[A-Za-z0-9]+/[A-Za-z0-9_/]+\.lean", name)
                    or hashlib.sha256(read(name)).hexdigest() != digest):
                raise ValueError(f"{parent}: unverified support dependency {name}")
            result[parent].add((name, digest))
    return result


def check_projection(paths: set[str], read: Callable[[str], bytes], *, public_tree=False) -> dict:
    policy = json.loads(read(POLICY)) if POLICY in paths else {}
    if not isinstance(policy, dict):
        raise ValueError("Expected a paper-to-documentation-mode mapping")
    support_sources(paths, read)
    scopes = {}
    for name in sorted(paths):
        path = PurePosixPath(name)
        if len(path.parts) != 3 or path.parts[0] != "papers" or path.parts[1] == "TEMPLATE":
            continue
        paper = path.parts[1]
        if path.name not in ("status.json", "scope.json", "external.json"):
            continue
        selected = mode(policy, paper)
        if path.name == "scope.json":
            if selected != "scope_only":
                raise ValueError(f"{paper}: inconsistent scope-only documentation policy")
            scopes[paper] = validate_folder(paper, paths, read)
        else:
            payload = json.loads(read(name))
            if not public_tree and payload.get("repository_visibility") != "public":
                continue
            if payload.get("repository_visibility") != "public":
                raise ValueError(f"{paper}: missing public visibility")
            if path.name == "status.json" and selected != "full":
                raise ValueError(f"{paper}: detailed reports require explicit full documentation")
            if path.name == "external.json" and selected != payload.get("public_documentation", "scope_only"):
                raise ValueError(f"{paper}: inconsistent external documentation policy")
    for name in paths:
        path = PurePosixPath(name)
        if len(path.parts) < 3 or path.parts[0] != "papers" or path.parts[1] == "TEMPLATE":
            continue
        prefix = "/".join(path.parts[:2]) + "/"
        if public_tree and not any(prefix + key in paths for key in ("scope.json", "status.json", "external.json")):
            if path.suffix != ".lean":
                raise ValueError(f"Unregistered paper document {name}")
    for paper in policy:
        if mode(policy, paper) == "scope_only" and paper not in scopes:
            if f"papers/{paper}/external.json" not in paths:
                raise ValueError(f"{paper}: missing scope record")
    return scopes


def check_checkout(repo: Path, paths: set[str], *, public_tree=False) -> dict:
    def read(name: str) -> bytes:
        path = repo / name
        if path.is_symlink() or path.resolve() != repo.resolve() / name:
            raise ValueError(f"Invalid public file {name}")
        return path.read_bytes()
    return check_projection(paths, read, public_tree=public_tree)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    files = set(subprocess.check_output(
        ["git", "ls-files", "-z"], cwd=root, text=True
    ).split("\0")) - {""}
    if POLICY not in files:
        raise ValueError("Public documentation policy is missing")
    scopes = check_checkout(root, files, public_tree=True)
    print(f"Checked {len(scopes)} results-only formalizations.")

"""List released results or follow one report row to its recorded Lean and memo links."""
from __future__ import annotations

import argparse
from functools import cache
import json
from pathlib import Path
import re
import subprocess
import sys
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT))

from scripts.check_formalization_engine_revision import GitCandidateView
from scripts import public_release_documentation as docs
from scripts import public_release_report_links as links
from scripts import public_release_report_rows as rows
from scripts import public_release_result_index as index
from scripts import report_json_projection as markdown
from scripts.public_release_external_references import validate_reference


def _head_files(root):
    """Read one pinned tree without changing the checkout or following symlinks."""
    commit = subprocess.check_output(
        ["git", "rev-parse", "--verify", "HEAD^{commit}"], cwd=root, text=True
    ).strip()
    view = GitCandidateView(root, tree=commit)
    entries = view._entries(())
    # The public validator checks the compact source digests. Batch just the
    # regular files it is most likely to read, leaving large archives alone.
    compact = {name.removesuffix("scope.json") for name in entries if name.endswith("/scope.json")}
    view._blobs(oid for name, (mode, oid) in entries.items()
                if mode in ("100644", "100755") and
                (name.endswith((".json", ".md")) or
                 (name.endswith(".lean") and name.rpartition("/")[0] + "/" in compact)))

    @cache
    def read(name):
        entry = entries.get(name)
        if entry is None or entry[0] not in ("100644", "100755"):
            raise ValueError(f"Missing or non-regular committed input {name}")
        return view._blob(entry[1])

    return commit, set(entries), read


def _projection(paths, read):
    if not {docs.POLICY, rows.REGISTRY, rows.BINDINGS} <= paths:
        raise ValueError("Expected a complete public checkout with its report registries.")
    projection = {}
    scopes = docs.check_projection(paths, read, public_tree=True, row_projection=projection)
    return paths, read, scopes, projection["records"]


def checkout(root):
    paths = set(subprocess.check_output(["git", "ls-files", "-z"], cwd=root, text=True).split("\0")) - {""}

    @cache
    def read(name):
        if name not in paths:
            raise ValueError(f"Untracked input {name}")
        return links.regular(root, name)

    return _projection(paths, read)


def committed_checkout(root):
    commit, paths, read = _head_files(root)
    # Validators intentionally read independent pins next to the running
    # scripts. Mixing in a different local registry must fail.
    for name in (rows.REGISTRY, rows.BINDINGS):
        if links.regular(ROOT, name) != read(name):
            raise ValueError(f"Local report registry differs from {commit[:12]}. Use a clean copy.")
    return commit, _projection(paths, read)


def memo(prefix, link, read):
    name, _, anchor = link["href"].partition("#")
    path = prefix + (name or links.REPORT)
    raw = read(path)
    if "paragraph_sha256" in link:
        return f"{path}:{1 + links._paragraph_index(raw.decode(), link['paragraph_sha256'])}"
    if not anchor:
        return path
    offsets = [h["start"] for h in markdown._visible_headings(raw)
               if markdown._heading_anchor(h["title"]) == anchor]
    for start, _, line in markdown._visible_markdown_lines(raw.decode(), reject_raw_html=True):
        tag = markdown.INERT_ANCHOR.fullmatch(line.rstrip("\r\n"))
        if tag and tag[1] == anchor:
            offsets.append(start)
    if len(offsets) == 1:
        return f"{path}:{1 + len(raw[:offsets[0]].splitlines())}"
    return f"{path}#{anchor}"


def evidence(prefix, source, read):
    sid = source.get("source_item_id")
    label = source.get("checked_result") or source.get("label")
    yield "  " + " · ".join(dict.fromkeys(filter(None, (
        label, sid, source.get("component_id"), source.get("source_presentation_id")))))
    if not source.get("proof_endpoint_sha256"):
        yield "    No proof endpoint recorded."
        return
    if source["origin"] == "checked_result":
        yield f"    Source  {source['source_url']}"
        for kind in ("statement", "proof"):
            path = prefix + source[kind + "_file"]
            line = source[kind + "_line"]
            # The index validator checked this exact token and line against its name digest.
            name = index._DECL.match(read(path).decode().splitlines()[line - 1])[2]
            yield f"    {kind.title()}  {path}:{line}  {name}"
        return
    if source["origin"] == "comparison":
        spec, proof = source["target_id"], source["lean_declaration"]
    else:
        items = rows._read_dict(rows.SOURCE, read(prefix + rows.SOURCE), source["paper"])["items"]
        contract = items[sid]["semantic_contract"]
        if contract["evidence_mode"] != source["proof_relation"]:
            raise ValueError(f"Inconsistent evidence for {sid}")
        spec, proof = contract["spec_declaration"], contract["evidence_declaration"]
    yield f"    Statement  {spec}"
    yield f"    Evidence   {proof} ({source['proof_relation']})"


def details(prefix, record, tables, result, number, read):
    def normalize(text):
        return " ".join(text.casefold().split())

    if number is not None:
        matches = [r for r in tables["rows"] if r["row_number"] == number]
    else:
        matches = [r for r in tables["rows"] if normalize(r["result"]) == normalize(result)]
    if not matches:
        raise ValueError("No exact match. Omit the result to list labels and row numbers.")
    if len(matches) > 1:
        choices = ", ".join(str(r["row_number"]) for r in matches)
        raise ValueError(f"Ambiguous result. Choose --row N from {choices}.")
    row, = matches
    yield f"{row['row_number']}. {row['result']}"
    for key in ("reader_comparison", "context"):
        if row.get(key):
            yield row[key]
    sources = [s for s in tables["sources"] if all(
        s[k] == row[k] for k in ("paper", "report_sha256", "row_sha256"))]
    yield f"Linked records ({len(sources)})"
    for source in sources:
        yield from evidence(prefix, source, read)
    item, = (r for r in record["rows"] if r["row_sha256"] == row["row_sha256"])
    if not item["links"]:
        yield "No memo links recorded."
    for link in item["links"]:
        yield f"{link['label']}  {memo(prefix, link, read)}"


def _terms(text):
    plain = unicodedata.normalize("NFKD", text.casefold())
    return re.findall(r"[^\W_]+", "".join(c for c in plain if not unicodedata.combining(c)))


def catalogue(data, query=None):
    """Search by title, author and ID without a build or network request."""
    terms = _terms(query or "")
    if query is not None and not terms:
        raise ValueError("Give a title, author or paper ID after --search.")
    paths, read, scopes, records = data
    for path in sorted(paths):
        match = re.fullmatch(r"papers/([A-Za-z0-9]+)/(external|scope|status)\.json", path)
        if not match or match[1] == "TEMPLATE":
            continue
        paper, kind = match.groups()
        entry = json.loads(read(path))
        if entry.get("repository_visibility") != "public" or entry.get("id") != paper:
            raise ValueError(f"Inconsistent paper record for {paper}")
        title = " ".join(entry["title"].split())
        text = " ".join(_terms(f"{paper} {title} {entry.get('authors', '')}"))
        if not all(term in text for term in terms):
            continue
        if kind == "external":
            validate_reference(entry, paper)
            route = "external"
        elif paper in records:
            route = "report"
        elif paper in scopes:
            route = "result list"
        else:
            raise ValueError(f"Missing public record for {paper}")
        yield f"{paper} [{route}]  {title}"


def lookup(data, paper, result=None, number=None, *, show_build=True):
    paths, read, scopes, records = data
    prefix = f"papers/{paper}/"
    listing = result is None and number is None
    if paper in records:
        record = records[paper]
        tables = rows.export_tables({paper: record}, read, paths)
        lines = [prefix + links.REPORT]
        if listing:
            lines.extend(f"{r['row_number']}. {r['result']}" for r in tables["rows"])
        else:
            lines.extend(details(prefix, record, tables, result, number, read))
    elif paper in scopes or prefix + "external.json" in paths:
        if not listing:
            raise ValueError(f"No local report rows. See {prefix}README.md")
        lines = [prefix + "README.md", "No local report rows."]
        if paper in scopes:
            lines.append(scopes[paper]["results"])
        else:
            ref = validate_reference(json.loads(read(prefix + "external.json")), paper)
            lines += ["Build in the external repository.", ref["links"]["repository"]]
            for key in ("report", "lean_statements"):
                if key in ref["links"]:
                    lines.append(ref["links"][key])
    else:
        raise ValueError(f"Unknown public paper {paper}. Use --search to find its ID.")
    modules = [m for m in ("PaperInterface", "ProofInterface") if prefix + m + ".lean" in paths]
    if modules:
        lines.extend(prefix + m + ".lean" for m in modules)
        if show_build:
            lines.append("To compile the interfaces locally, run")
            lines.append("lake build " + " ".join(f"+{paper}.{m}" for m in modules))
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", help="Paper ID. Omit to list public IDs and titles.")
    parser.add_argument("--search", metavar="TEXT", help="Search by paper ID, title or author.")
    parser.add_argument("--head", action="store_true", help="Read committed files at HEAD while editing.")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("result", nargs="?", help="Exact report label. Omit to list rows.")
    selection.add_argument("--row", type=int, help="Row number from the displayed list")
    args = parser.parse_args(argv)
    if args.search is not None and args.paper is not None:
        parser.error("Use --search without a paper ID.")
    if args.row is not None and args.row < 1:
        parser.error("Row numbers start at 1.")
    if args.row is not None and not args.paper:
        parser.error("--row requires a paper ID.")
    if args.paper is not None and not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", args.paper):
        parser.error("Invalid paper folder name.")
    try:
        if args.head:
            commit, data = committed_checkout(ROOT)
            print(f"Reading commit {commit}. Line numbers refer to that commit.")
        else:
            try:
                data = checkout(ROOT)
            except (OSError, ValueError, KeyError) as exc:
                raise ValueError(
                    f"{exc}. If you are editing, add --head to read the committed records."
                ) from exc
        if args.paper is None:
            entries = list(catalogue(data, args.search))
            if not entries:
                raise ValueError("No matching papers. Omit --search to see all titles.")
            print("\n".join(entries))
        else:
            print(lookup(data, args.paper, args.result, args.row, show_build=not args.head))
    except (OSError, subprocess.CalledProcessError, ValueError, KeyError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()

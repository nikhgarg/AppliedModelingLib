"""Match public report rows to source items and checked comparison data.

Use this module on a reviewed public export or its private release preview.
Never fall back to reading a sibling paper, a pending intake or old report prose.
"""
from __future__ import annotations

import hashlib
import json
from collections import defaultdict
from pathlib import Path, PurePosixPath
import re
import subprocess

from scripts.classification_rules import SHA, _object_from_bytes
from scripts import public_release_report_links as links
from scripts.public_release_review import BINDINGS
from scripts import public_release_result_index as index_owner

REGISTRY = "scripts/public_release_report_rows.json"
SOURCE = "audit/paper_statement_map.json"
COMPARISON = "audit/result_classification.json"
COVERAGE = "docs/REPORT_MEMO_COVERAGE.json"


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _read_dict(name, raw, paper):
    data = _object_from_bytes(raw, Path(name))
    if data.get("paper") != paper:
        raise ValueError(f"{paper}: {name} belongs to another paper")
    return data


def _selected_artifacts(paths, reports, scopes):
    """Only select a full report and its docs, or an expressly released subset."""
    selected = set()
    for name in paths:
        if not name.startswith("papers/"):
            continue
        path = PurePosixPath(name)
        if len(path.parts) < 3 or name != path.as_posix():
            continue
        paper = path.parts[1]
        if paper not in reports:
            continue
        local = "/".join(path.parts[2:])
        if local != links.REPORT and not links.MEMO.fullmatch(local):
            continue
        if paper in scopes and local not in scopes[paper].get("report_files", {}):
            continue
        selected.add(name)
    required = {f"papers/{key}/{links.REPORT}" for key in reports}
    if not required <= selected:
        raise ValueError(f"Missing public reports: {sorted(required - selected)}")
    return selected


def published_reports(paths, scopes, read):
    """The documentation policy and the paper's visibility must agree."""
    from scripts import public_release_documentation as docs

    policy = _object_from_bytes(read(docs.POLICY), Path(docs.POLICY)) if docs.POLICY in paths else {}
    reports = {key for key, value in scopes.items() if value["public_documentation"] in docs.REPORT_MODES}
    for key in policy:
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", key):
            raise ValueError("Invalid documentation policy key")
        status = f"papers/{key}/status.json"
        if docs.mode(policy, key) == "full" and status in paths:
            if _object_from_bytes(read(status), Path(status)).get("repository_visibility") == "public":
                reports.add(key)
    return reports


SELECTOR = "audit/obligation_evidence/current_accepted_graph.json"


def _graph_sources(paper, prefix, tracked, read, basis):
    """Attach exact proof edges from the selected graph, without minting review credit."""
    if prefix + SELECTOR not in tracked:
        return None
    from scripts.obligation_evidence_store import validate_packed_accepted_graph_material

    raw = read(prefix + SELECTOR)
    selector = _object_from_bytes(raw, Path(SELECTOR))
    pin = selector.get("graph_sha256")
    if (set(selector) != {"schema", "graph_sha256"} or type(selector["schema"]) is not int
            or selector["schema"] != 2
            or not isinstance(pin, str) or not SHA.fullmatch(pin)):
        raise ValueError(f"{paper}: invalid current graph selector")
    path = f"audit/obligation_evidence/accepted_graphs/sha256/{pin[:2]}/{pin}.json"
    if prefix + path not in tracked:
        raise ValueError(f"{paper}: missing selected proof graph")
    packed = read(prefix + path)
    graph, data = validate_packed_accepted_graph_material(packed, paper, pin)
    basis.update({SELECTOR: digest(raw), path: digest(packed)})
    edges = {}
    for sid, route in data["route_leaf_sha256s_by_source_item"].items():
        endpoints = route.get("proof_endpoint", [])
        proofs = route.get("proof_realization", [])
        fields = dict(graph_sha256=pin, proof_status=None, proof_endpoint_sha256=None,
                      proof_realization_sha256=None, proof_relation=None)
        if endpoints or proofs:
            if len(proofs) != 1 or len(endpoints) != 1:
                raise ValueError(f"{paper}: ambiguous proof edges for {sid}")
            endpoint, realization = endpoints[0], proofs[0]
            leaf = graph.leaves[realization].semantic_payload
            target = graph.leaves[endpoint].semantic_payload
            if (leaf["proof_endpoint_sha256"] != endpoint
                    or leaf["spec_declaration_sha256"] != target["spec_declaration_sha256"]
                    or leaf["spec_declaration_sha256"] not in route.get("spec", [])
                    or target["relation"] != leaf["relation"]):
                raise ValueError(f"{paper}: inconsistent proof edges for {sid}")
            fields.update(proof_endpoint_sha256=endpoint, proof_realization_sha256=realization,
                          proof_relation=leaf["relation"],
                          proof_status="proved" if leaf["relation"] in {"proves", "definitionally_realizes"} else None)
        edges[sid] = fields
    return edges
def _source_index(paper, report, tracked, read, *, config=None):
    """Look up row hashes, never match result numbers heuristically."""
    prefix = f"papers/{paper}/"
    basis = {}
    def get(name):
        path = prefix + name
        if path not in tracked:
            raise ValueError(f"{paper}: missing {name}")
        raw = read(path)
        basis[name] = digest(raw)
        return _read_dict(name, raw, paper)

    graph_sources = None
    rows = links.table_rows(report)
    known = {r.sha256 for r in rows}
    by_key = defaultdict(list)
    items = {}
    candidates = {}
    exclusions = {}
    listed = prefix + index_owner.INDEX in tracked
    short = report.splitlines()[4:5] == [index_owner.HEADER]
    full = config is not None and config.get("schema") == 3
    if (short or full) != listed or (short and full):
        raise ValueError(f"{paper}: result index and source must be present together")
    if listed:
        scope_path = prefix + "scope.json"
        if (scope_path not in tracked or prefix + COMPARISON in tracked or prefix + SOURCE in tracked):
            raise ValueError(f"{paper}: ambiguous result index source")
        scope = _object_from_bytes(read(scope_path), Path(scope_path))
        mode = "checked_report" if full else "result_index"
        if scope.get("public_documentation") != mode or scope.get("id") != paper:
            raise ValueError(f"{paper}: missing index scope")
        if full:
            from scripts import public_release_checked_report as checked
            record, mapping, joined = checked.resolve(scope, tracked, read, trusted=False)
            if config != mapping or report.encode() != read(prefix + links.REPORT):
                raise ValueError(f"{paper}: changed checked report or membership list")
            basis[index_owner.INDEX] = digest(read(prefix + index_owner.INDEX))
        else:
            record = get(index_owner.INDEX)
            index_owner.validate(scope, record, read)
            if report != index_owner.render(scope, record):
                raise ValueError(f"{paper}: result index disagrees with source")
            joined = {row.sha256: [item] for row, item in zip(rows, record["results"], strict=True)}
        for key, group in joined.items():
            for item in group:
                source = dict(origin="checked_result",
                    **{k: item[k] for k in (*index_owner.PROOF_FIELDS, *index_owner.FILE_FIELDS)},
                    source_url=item.get("journal_url", record["source_url"]))
                if full:
                    source["checked_result"] = item["result"]
                by_key[key].append(source)
    elif prefix + COMPARISON in tracked:
        graph_sources = _graph_sources(paper, prefix, tracked, read, basis)
        record = get(COMPARISON)
        if record.get("state") != "accepted" or record.get("projection") != "public_result_classification_v2":
            raise ValueError(f"{paper}: expected a reviewed public comparison")
        parts, evidence = record.get("components"), record.get("evidence_items")
        display = record.get("display_rows")
        if (not isinstance(parts, dict) or not isinstance(evidence, dict)
                or not isinstance(display, list) or len(display) != len(rows)):
            raise ValueError(f"{paper}: inconsistent comparison inventory")
        seen = set()
        for row, item in zip(rows, display):
            if (not isinstance(item, dict) or (item.get("result"), item.get("comparison")) != (row.result, row.comparison)
                    or not isinstance(item.get("component_ids"), list) or not item["component_ids"]):
                raise ValueError(f"{paper}: comparison row disagrees with Section 4")
            for cid in item["component_ids"]:
                if not isinstance(cid, str) or not cid or cid in seen or not isinstance(parts.get(cid), dict):
                    raise ValueError(f"{paper}: unknown or repeated component")
                seen.add(cid)
                c = parts[cid]
                sid = c.get("source_item_id")
                if not isinstance(sid, str) or not sid or not isinstance(evidence.get(sid), dict):
                    raise ValueError(f"{paper}: component without source")
                ev = evidence[sid]
                keys = ("source_bundle_sha256", "target_id", "lean_declaration", "proof_relation",
                        "proof_status", "proof_endpoint_sha256", "proof_realization_sha256")
                if any(not isinstance(ev.get(key), str) or not ev[key] for key in keys):
                    raise ValueError(f"{paper}: incomplete target or proof evidence")
                if (not SHA.fullmatch(ev["source_bundle_sha256"])
                        or not SHA.fullmatch(ev["proof_endpoint_sha256"])
                        or not SHA.fullmatch(ev["proof_realization_sha256"])
                        or not isinstance(c.get("label"), str) or not c["label"]):
                    raise ValueError(f"{paper}: invalid comparison label or evidence digest")
                by_key[row.sha256].append(dict(origin="comparison", source_item_id=sid,
                    component_id=cid, label=c.get("label"), **{key: ev[key] for key in keys}))
        if seen != parts.keys() or {c["source_item_id"] for c in parts.values()} != evidence.keys():
            raise ValueError(f"{paper}: unmatched evidence or components")
    else:
        source = get(SOURCE)
        graph_sources = _graph_sources(paper, prefix, tracked, read, basis)
        items = source.get("items")
        if not isinstance(items, dict) or not items:
            raise ValueError(f"{paper}: missing statement inventory")
        review = source.get("source_named_result_inventory_review", {})
        if isinstance(review, dict):
            for obj in review.get("candidate_presentations", []):
                if isinstance(obj, dict) and isinstance(obj.get("id"), str):
                    if obj["id"] in candidates:
                        raise ValueError(f"{paper}: duplicate presentation id")
                    candidates[obj["id"]] = obj
        if prefix + COVERAGE in tracked:
            coverage = get(COVERAGE)
            table = coverage.get("result_table", {})
            results = table.get("results") if isinstance(table, dict) else None
            if results is not None and not isinstance(results, dict):
                raise ValueError(f"{paper}: malformed memo coverage")
            for sid, result in (results or {}).items():
                if not isinstance(result, dict) or not isinstance(result.get("row_mappings"), list):
                    raise ValueError(f"{paper}: malformed report row mappings")
                if "reader_exclusion" in result:
                    from scripts.report_memo_coverage import reader_exclusion_reason

                    reason = reader_exclusion_reason(coverage, items, sid, report)
                    proof = (graph_sources or {}).get(sid, {})
                    if (not proof.get("proof_endpoint_sha256") or not proof.get("proof_realization_sha256")
                            or proof.get("proof_status") != "proved"):
                        raise ValueError(f"{paper}: reader exclusion requires a checked proof for {sid}")
                    exclusions[sid] = dict(printed_label=result["printed_label"], reason=reason, **proof)
                    continue
                for ref in result["row_mappings"]:
                    if not isinstance(ref, dict) or not isinstance(ref.get("row_sha256"), str):
                        raise ValueError(f"{paper}: missing coverage row key")
                    key = ref["row_sha256"]
                    if key not in known:
                        # Legacy coverage can describe an earlier report. No credit
                        # for an unmatched row. An explicit reference is needed below.
                        continue
                    if not isinstance(items.get(sid), dict) or any(x["source_item_id"] == sid for x in by_key[key]):
                        raise ValueError(f"{paper}: duplicate or unknown source in coverage")
                    by_key[key].append(dict(origin="coverage", source_item_id=sid))
    return basis, by_key, items, candidates, graph_sources, exclusions


def _resolve_sources(paper, rows, index):
    _, by_key, items, candidates, graph_sources, _ = index
    resolved = {}
    for data in rows:
        key = data["row_sha256"]
        supplied = set(data) & {"source_item_ids", "source_presentation_id"}
        if key in by_key:
            if ("component_ids" in data and supplied == {"source_item_ids"}
                    and all(item["origin"] == "checked_result" for item in by_key[key])
                    and data["component_ids"] == [item["component_id"] for item in by_key[key]]
                    and data["source_item_ids"] == [item["source_item_id"] for item in by_key[key]]):
                # Schema 3 records the complete join already authenticated above.
                supplied.clear()
            if supplied:
                raise ValueError(f"{paper}: existing row mapping cannot be overridden")
            resolved[key] = [dict(item) for item in by_key[key]]
        elif supplied == {"source_item_ids"}:
            ids = data["source_item_ids"]
            if (not isinstance(ids, list) or not ids or
                    not all(isinstance(sid, str) and sid and isinstance(items.get(sid), dict) for sid in ids)
                    or len(ids) != len(set(ids))):
                raise ValueError(f"{paper}: expected distinct source ids from the current statement map")
            resolved[key] = [dict(origin="statement_map", source_item_id=sid) for sid in ids]
        elif supplied == {"source_presentation_id"}:
            pid = data["source_presentation_id"]
            if (not isinstance(pid, str) or not pid or pid not in candidates
                    or candidates[pid].get("scope_disposition") != "deep_audit_material"):
                raise ValueError(f"{paper}: unknown supplemental presentation")
            resolved[key] = [dict(origin="presentation", source_presentation_id=pid)]
        else:
            raise ValueError(f"{paper}: unresolved source for {data['result']}")
        coverage_ids = [s["source_item_id"] for s in resolved[key] if s["origin"] == "coverage"]
        if "proof_item_ids" in data:
            # A printed theorem may have separate statement-map items for its
            # clauses. Keep the inventory mapping distinct from proof targets.
            chosen = data["proof_item_ids"]
            if (graph_sources is None or not isinstance(chosen, list) or not chosen
                    or not all(isinstance(sid, str) and isinstance(items.get(sid), dict)
                               and graph_sources.get(sid, {}).get("proof_endpoint_sha256")
                               for sid in chosen)
                    or len(set(chosen)) != len(chosen)
                    or any(item["origin"] != "coverage" for item in resolved[key])):
                raise ValueError(f"{paper}: expected distinct proof items on a covered row")
            printed = [s["source_item_id"] for s in resolved[key]]
            resolved[key] = [dict(origin="proof_item", source_item_id=sid,
                                  coverage_result_ids=printed) for sid in chosen]
        if "supporting_item_ids" in data:
            # Model definitions and other supporting statements can share a row
            # with a theorem. They must keep null proof fields in the export.
            extra = data["supporting_item_ids"]
            present = {s.get("source_item_id") for s in resolved[key]}
            if (graph_sources is None or not coverage_ids
                    or not isinstance(extra, list) or not extra
                    or not all(isinstance(sid, str) and isinstance(items.get(sid), dict)
                               and sid in graph_sources and sid not in present
                               and graph_sources[sid].get("proof_endpoint_sha256") is None
                               for sid in extra)
                    or len(set(extra)) != len(extra)):
                raise ValueError(f"{paper}: expected distinct supporting items without proof endpoints")
            resolved[key].extend(dict(origin="statement_map", source_item_id=sid,
                                      coverage_result_ids=coverage_ids) for sid in extra)
    if graph_sources is not None:
        for sources in resolved.values():
            for item in sources:
                if item["origin"] == "presentation":
                    continue
                sid = item["source_item_id"]
                if sid not in graph_sources:
                    raise ValueError(f"{paper}: source item missing from selected graph: {sid}")
                route = graph_sources[sid]
                # A compact comparison already names the endpoint and proof.
                # Never overwrite those values to hide a stale record.
                if item["origin"] == "comparison" and any(
                        item.get(field) != value for field, value in route.items()
                        if field != "graph_sha256"):
                    raise ValueError(f"{paper}: comparison proof disagrees with selected graph for {sid}")
                item.update(route)
    return resolved


def _validate_pin(record, index):
    if record.get("source_files") != index[0]:
        raise ValueError(f"{record['paper']}: stale source or comparison bindings")
    result = _resolve_sources(record["paper"], record["rows"], index)
    graph, exclusions = index[4:]
    if graph is not None:
        selected = {sid for sid, route in graph.items() if route["proof_endpoint_sha256"]}
        joined = {item.get("source_item_id") for group in result.values() for item in group}
        if joined & exclusions.keys():
            raise ValueError(f"{record['paper']}: an excluded example also has a reader row")
        missing = selected - joined - exclusions.keys()
        if missing:
            raise ValueError(f"{record['paper']}: proof items without a report row: {sorted(missing)}")
    return result


def validate_source_files(record, text, tracked, read):
    return _validate_pin(record, _source_index(record["paper"], text, tracked, read, config=record))


def _trusted_files(paths, read, selected):
    """The approved registry is read from the validator, not the candidate."""
    file = Path(__file__).with_name(Path(REGISTRY).name)
    obj = links.load(file)
    expected = obj.get("reports")
    if (set(obj) != {"schema", "reports"} or type(obj["schema"]) is not int or obj["schema"] != 1
            or not isinstance(expected, dict) or not all(
                re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", paper)
                and isinstance(pin, str) and SHA.fullmatch(pin) for paper, pin in expected.items())):
        raise ValueError("Malformed report link approval file")
    # Read the validator's inventory even if a candidate has deleted every row file.
    if REGISTRY not in paths and (selected or expected or BINDINGS in paths):
        raise ValueError("The candidate omits the report link registry")
    if REGISTRY in paths and read(REGISTRY) != file.read_bytes():
        raise ValueError("The candidate cannot replace the approved report links")
    if selected != expected:
        raise ValueError("Public report links differ from the approved inventory")


def check_release(paths, read, scopes, *, public_tree=False, required=False):
    """Audit the tracked data in the same way in CI, report generation and preview."""
    files = {name for name in paths if name.startswith(links.DIRECTORY.as_posix() + "/")}
    if public_tree:
        selected = {PurePosixPath(name).stem: digest(read(name)) for name in files}
        _trusted_files(paths, read, selected)
    if not files and not required:
        return {}, {}
    reports = published_reports(paths, scopes, read)
    artifacts = _selected_artifacts(paths, reports, scopes)
    return links.project(artifacts, paths, read, required=True)


def make_template(paper, paths, read, scopes):
    """Draft exact row keys and existing inline links without overwriting any record."""
    if paper not in published_reports(paths, scopes, read):
        raise ValueError("Select a public report")
    artifacts = _selected_artifacts(paths, {paper}, scopes)
    prefix = f"papers/{paper}/"
    text = read(prefix + links.REPORT).decode()
    if scopes.get(paper, {}).get("public_documentation") == "checked_report":
        # A reader can group several checked results. Never infer that mapping.
        name = f"{links.DIRECTORY}/{paper}.json"
        record = _object_from_bytes(read(name), Path(name))
        validate_source_files(record, text, paths, read)
        return record
    pin = digest(text.encode())
    index = _source_index(paper, text, paths, read)
    record = dict(schema=2, paper=paper, report_sha256=pin, source_files=index[0], documents={}, rows=[])
    for row in links.table_rows(text):
        data = dict(row_sha256=row.sha256, result=links.plain_label(row.result), links=[])
        if index_owner.INDEX not in index[0]:
            from scripts.report_statement_labels import parse_cell
            cell = parse_cell(links.comparison_cell(row.comparison))
            data["categories"] = {label: cell.grades.get(label) for label in cell.labels}
        if row.sha256 not in index[1]:
            data["source_item_ids"] = []
        found = set()
        for label, href in links.LINK.findall(row.result + " " + row.comparison):
            if href in found:
                continue
            found.add(href)
            name = href.partition("#")[0]
            if name:
                if not links.MEMO.fullmatch(href) or prefix + name not in artifacts:
                    raise ValueError(f"{paper}: unselected memo {name}")
                record["documents"][name] = digest(read(prefix + name))
            data["links"].append({"label": label, "href": href})
        record["rows"].append(data)
    return record


def export_tables(records, read, paths):
    """Normalized tables with many-to-many memberships. No verdict inference."""
    tables = {"rows": [], "links": [], "sources": []}
    for paper, record in sorted(records.items()):
        text = read(f"papers/{paper}/{links.REPORT}").decode()
        index = _source_index(paper, text, paths, read, config=record)
        selected = _validate_pin(record, index)
        # Keep off-table examples discoverable without inventing a reader row or label.
        for sid, detail in sorted(index[5].items()):
            tables.setdefault("excluded_sources", []).append(dict(
                paper=paper, report_sha256=record["report_sha256"], source_item_id=sid,
                source_file=SOURCE, source_file_sha256=record["source_files"][SOURCE],
                coverage_sha256=record["source_files"][COVERAGE], **detail))
        data = {r["row_sha256"]: r for r in record["rows"]}
        by_digest = {row.sha256: row for row in links.table_rows(text)}
        for n, row_key in enumerate(links.display_order(record, by_digest), 1):
            row = by_digest[row_key]
            item = data[row_key]
            key = dict(paper=paper, report_sha256=record["report_sha256"], row_sha256=row.sha256)
            is_index = record["schema"] == 2 and index_owner.INDEX in record["source_files"]
            exported = dict(key, row_number=n, result=item["result"],
                            comparison=None if is_index else row.comparison,
                            context=item.get("context", ""))
            if not is_index:
                exported["reader_comparison"] = links.reader_comparison(row.comparison, item)
                exported["categories"] = dict(item["categories"])
            tables["rows"].append(exported)
            for i, link in enumerate(item["links"], 1):
                name = link["href"].partition("#")[0]
                tables["links"].append(dict(key, position=i, label=link["label"], href=link["href"],
                    destination=links.destination(link),
                    document_sha256=record["documents"][name] if name else record["report_sha256"]))
            for source in selected[row.sha256]:
                kind = source["origin"]
                filename = {"comparison": COMPARISON, "checked_result": index_owner.INDEX}.get(kind, SOURCE)
                tables["sources"].append(dict(key, source_file=filename,
                    source_file_sha256=record["source_files"][filename], **source))
    return tables


def main(argv=None):
    import argparse
    from scripts import public_release_documentation as docs
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="require complete link coverage")
    mode.add_argument("--template", metavar="PAPER", help="write a new draft to stdout")
    mode.add_argument("--export", action="store_true", help="write row, source and link tables to stdout")
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args(argv)
    root = args.repo.resolve()
    paths = set(subprocess.check_output(["git", "ls-files", "-z"], cwd=root, text=True).split("\0")) - {""}
    def read(path):
        if path not in paths:
            raise ValueError(f"Untracked input: {path}")
        return links.regular(root, path)

    # Ordinary templates can be drafted without a link record. A checked
    # report must supply the mapping from result rows to proof identities.
    if args.template:
        scopes = docs.validated_scopes(paths, read)
        result = make_template(args.template, paths, read, scopes)
    else:
        _, records, pending = docs.check_candidate(paths, read)
        if not records:
            raise ValueError("No public report rows selected")
        if args.check:
            nrows = sum(len(r["rows"]) for r in records.values())
            total = sum(len(row["links"]) for rec in records.values() for row in rec["rows"])
            print(f"Checked {len(records)} reports, {nrows} rows and {total} links.")
            if pending:
                print("Coverage review pending: " + ", ".join(pending))
            return
        result = export_tables(records, read, paths)
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()

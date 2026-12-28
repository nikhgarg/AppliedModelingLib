"""Pair a full reader report with a previously checked result index.

The immutable index supplies all source, edition, target and proof identities.
Schema 3 of config/report_links adds only a presentation and its row memberships.
The report and memo files do not confer comparison or proof approval.
"""
from __future__ import annotations

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from scripts import public_release_result_index as index
from scripts import public_release_report_links as links
from scripts import public_release_review as review
from scripts.classification_rules import _object_from_bytes
from scripts.final_validation_report_sections import (
    _table_cells, _visible_lines, final_report_section_errors,
)
from scripts.final_validation_report_status import report_status_alignment_errors
from scripts.report_statement_labels import parse_cell

MODE = "checked_report"
MEMO = re.compile(r"docs/SOURCE_[A-Z0-9_]+\.md")
ROW_FIELDS = {"row_sha256", "result", "categories", "links", "component_ids", "source_item_ids"}


def _hash(raw):
    return sha256(raw).hexdigest()


def _authenticate_index(scope, checked):
    """Reproduce the exact index projection covered by the earlier review.

    Only the documentation mode and its file set differ. Title, edition, review
    counts, status, and every Lean and index byte stay bound to that projection.
    Separate report-link pins cover the reader text, memberships and memo files.
    """
    paper = scope["id"]
    review.check_content(checked, required=True)
    files = {links.REPORT: _hash(index.render(scope, checked).encode()),
             index.INDEX: scope["report_files"][index.INDEX]}
    original = dict(scope, public_documentation="result_index", report_files=files)
    review.check_files(paper, files)
    review.check_scope(paper, (json.dumps(original, ensure_ascii=False, indent=2) + "\n").encode())


def _check_ledger(paper, visible, checked):
    """Keep each technical statement/proof link on its original item and edition."""
    expected = Counter((item["result"], index._links(item)) for item in checked["results"])
    actual = Counter()
    technical = False
    for line in visible:
        if re.match(r"^## (?:1[2-9]|2[01])\. ", line):
            technical = True
        cells = _table_cells(line)
        if not cells or not any("[Statement](" in c or "[Proof](" in c for c in cells):
            continue
        if not technical or len(cells) not in (2, 3):
            raise ValueError(f"{paper}: misplaced Lean ledger row")
        actual[cells[0], " · ".join(cells[1:])] += 1
    if actual != expected:
        raise ValueError(f"{paper}: incomplete, renamed or misdirected statement/proof ledger")


def _check_documents(scope, checked, text, documents):
    paper = scope["id"]
    visible = _visible_lines(text)
    if (not text.startswith(f"# Final Validation Report: {scope['title']}\n")
            or final_report_section_errors(text)
            or report_status_alignment_errors(scope, "\n".join(visible))):
        raise ValueError(f"{paper}: invalid title, section order or completion status")
    _check_ledger(paper, visible, checked)
    editions = {scope["source_url"]} | {v["journal_url"] for v in checked["results"] if "journal_url" in v}
    if not editions <= set(re.findall(r"\]\((https://[^\s()]+)\)", "\n".join(visible))):
        raise ValueError(f"{paper}: missing source edition")
    for done, total in re.findall(r"Human review covers (\d+) of (\d+)", text):
        if f"{done}/{total}" != scope["human_review"]:
            raise ValueError(f"{paper}: changed human review count")
    anchors = {}
    for name, raw in documents.items():
        anchors[name] = Counter(
            re.sub(r"[^\w -]", "", line.lstrip("# ").lower()).replace(" ", "-")
            for line in _visible_lines(raw.decode()) if re.match(r"^#{1,6} ", line))
    for name, source in [(links.REPORT, text), *((n, v.decode()) for n, v in documents.items())]:
        for url in re.findall(r"\]\(([^()\n]*)\)", source):
            if url in editions:
                continue
            path, _, frag = url.partition("#")
            if name == links.REPORT and (url == index.INDEX or re.fullmatch(
                    r"[A-Za-z0-9_]+\.lean(?:#L[1-9]\d*)?", url)):
                continue
            if name != links.REPORT:
                path = "docs/" + path if path else name
            if path not in anchors or anchors[path][frag] != 1:
                raise ValueError(f"{paper}: unknown edition or missing document anchor {url}")
    return anchors


def memberships(scope, checked, text, record):
    """Resolve strict pairs of source/component IDs, including grouped formulas."""
    paper = scope["id"]
    if not isinstance(record, dict) or record.get("schema") != 3:
        raise ValueError(f"{paper}: expected a checked report link record")
    by_id = {item["component_id"]: item for item in checked["results"]}
    seen = set()
    joined = {}
    for cell, row in zip(links.table_rows(text), record["rows"], strict=True):
        if (not isinstance(row, dict) or set(row) != ROW_FIELDS
                or row["row_sha256"] != cell.sha256 or row["result"] != cell.result
                or not isinstance(row["component_ids"], list) or not row["component_ids"]
                or not isinstance(row["source_item_ids"], list)):
            raise ValueError(f"{paper}: malformed or stale checked report row")
        parsed = parse_cell(cell.comparison)
        if row["categories"] != {label: parsed.grades.get(label) for label in parsed.labels}:
            raise ValueError(f"{paper}: comparison labels or grades disagree for {cell.result}")
        if parsed.labels == ("exact",) and parsed.explanation:
            raise ValueError(f"{paper}: keep Exact comparisons unqualified")
        items = []
        for cid, sid in zip(row["component_ids"], row["source_item_ids"], strict=True):
            if (not isinstance(cid, str) or cid not in by_id or cid in seen
                    or sid != by_id[cid]["source_item_id"]):
                raise ValueError(f"{paper}: mismatched or repeated checked result for {cell.result}")
            seen.add(cid)
            items.append(by_id[cid])
        joined[cell.sha256] = items
    if seen != by_id.keys():
        raise ValueError(f"{paper}: not every checked result has a report row")
    return joined


def resolve(scope, paths, read, *, trusted):
    """Authenticate the index, full scope, named result rows and all selected notes."""
    paper = scope["id"]
    prefix = f"papers/{paper}/"
    name = f"{links.DIRECTORY}/{paper}.json"
    pins = scope["report_files"]
    required = {index.INDEX, links.REPORT}
    if (scope.get("public_documentation") != MODE or not isinstance(pins, dict)
            or not required <= pins.keys() or any(not MEMO.fullmatch(v) for v in pins.keys() - required)
            or name not in paths or any(prefix + v not in paths for v in pins)):
        raise ValueError(f"{paper}: missing checked report files or unselected document")
    raw = {v: read(prefix + v) for v in pins}
    if pins != {v: _hash(blob) for v, blob in raw.items()}:
        raise ValueError(f"{paper}: stale report, memo or index")
    checked = _object_from_bytes(raw[index.INDEX], Path(index.INDEX))
    index.validate(scope, checked, read)
    _authenticate_index(scope, checked)
    data = read(name)
    record = _object_from_bytes(data, Path(name))
    if (not isinstance(record, dict) or record.get("schema") != 3
            or record.get("scope_sha256") != _hash(read(prefix + "scope.json"))
            or record.get("source_files") != {index.INDEX: pins[index.INDEX]}
            or record.get("documents") != {k: v for k, v in pins.items() if k not in required}):
        raise ValueError(f"{paper}: checked report does not match its scope, source or memo inventory")
    text = raw[links.REPORT].decode()
    docs = {k: raw[k] for k in record["documents"]}
    anchors = _check_documents(scope, checked, text, docs)
    links.validate(paper, text, record, docs)
    joined = memberships(scope, checked, text, record)
    for row in record["rows"]:
        for entry in row["links"]:
            memo, _, anchor = entry["href"].partition("#")
            if memo not in anchors or anchors[memo][anchor] != 1:
                raise ValueError(f"{paper}: missing or ambiguous memo section {entry['href']}")
    if trusted:
        from scripts.public_release_report_rows import REGISTRY
        pin = links.load(Path(__file__).with_name(Path(REGISTRY).name))["reports"].get(paper)
        if _hash(data) != pin:
            raise ValueError(f"{paper}: checked report differs from trusted reader bindings")
    return checked, record, joined


def check_files(scope, paths, read, *, trusted):
    resolve(scope, paths, read, trusted=trusted)
    return {f"papers/{scope['id']}/{v}" for v in scope["report_files"]}

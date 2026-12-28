"""Publish only checked result names, editions, and links to Lean.

A result index makes no comparison judgment. Its rows have the same stable
source and proof keys as the private audit, without its prose or decisions.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import re

from scripts.classification_rules import SHA, _object_from_bytes, digest
from scripts.final_validation_report_sections import ResultTableRow, _result_row_sha256, _table_cells

INDEX = "audit/checked_results.json"
HEADER = "| Result | Lean |"
PROOF_FIELDS = ("source_item_id", "component_id", "statement_name_sha256", "proof_name_sha256",
                "source_bundle_sha256", "expanded_target_sha256",
                "proof_endpoint_sha256", "proof_realization_sha256",
                "proof_status", "proof_relation")
FILE_FIELDS = ("statement_file", "statement_line", "proof_file", "proof_line")
_IDENTIFIER = re.compile(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*")
_TITLE = re.compile(r"[A-Za-z0-9][A-Za-z0-9 .(),–-]{0,99}")
_EDITION = re.compile(r"https://doi\.org/10\.[0-9]{4,9}/[A-Za-z0-9._/-]+")
_DECL = re.compile(r"^\s*(?:noncomputable\s+)?(def|abbrev|theorem)\s+([A-Za-z0-9_]+)(?=$|[\s:(])")


def _links(item):
    value = (f"[Statement]({item['statement_file']}#L{item['statement_line']}) · "
             f"[Proof]({item['proof_file']}#L{item['proof_line']})")
    if "journal_url" in item:
        value += f" · [Uses journal version]({item['journal_url']})"
    return value


def render(scope, record):
    rows = [f"# [{scope['title']}]({scope['source_url']})", "",
            f"{scope['authors']} ({scope['publication']}).", "", HEADER, "| --- | --- |"]
    rows.extend(f"| {item['result']} | {_links(item)} |" for item in record["results"])
    return "\n".join(rows) + "\n"


def table(text):
    """Return the two cells for row identity. Never classify the link cell."""
    lines = text.splitlines()
    if len(lines) < 7 or lines[4:6] != [HEADER, "| --- | --- |"]:
        raise ValueError("Malformed result index")
    rows = []
    for line in lines[6:]:
        cells = _table_cells(line)
        if not cells or len(cells) != 2:
            raise ValueError("Malformed result index row")
        rows.append(ResultTableRow(*cells, _result_row_sha256(*cells)))
    return rows


def _check_entry(paper, item):
    if (not isinstance(item, dict)
            or set(item) - {"journal_url"} != {"result", *PROOF_FIELDS, *FILE_FIELDS}
            or not isinstance(item["result"], str) or not _TITLE.fullmatch(item["result"])
            or item["proof_relation"] != "proves" or item["proof_status"] != "proved"
            or any(not isinstance(item[k], str) or not _IDENTIFIER.fullmatch(item[k])
                   for k in PROOF_FIELDS[:2])
            or any(not isinstance(item[k], str) or not SHA.fullmatch(item[k]) for k in PROOF_FIELDS[2:8])
            or ("journal_url" in item and (not isinstance(item["journal_url"], str)
                                           or not _EDITION.fullmatch(item["journal_url"])))):
        raise ValueError(f"{paper}: invalid checked result")
    for kind in ("statement", "proof"):
        line = item[kind + "_line"]
        if (item[kind + "_file"] not in ("PaperInterface.lean", "ProofInterface.lean")
                or type(line) is not int or line < 1):
            raise ValueError(f"{paper}: invalid Lean destination")


def validate(scope, record, read):
    """Check the public shape and exact destinations. Review is a separate gate."""
    paper = scope["id"]
    if (not isinstance(record, dict) or set(record) != {
            "schema", "paper", "source_url", "lean_sha256", "results", "public_content_sha256"}
            or type(record["schema"]) is not int or record["schema"] != 1
            or record["paper"] != paper or record["source_url"] != scope["source_url"]
            or record["lean_sha256"] != scope["lean_sha256"]
            or not isinstance(record["results"], list) or not record["results"]
            or digest({k: v for k, v in record.items() if k != "public_content_sha256"})
            != record["public_content_sha256"]):
        raise ValueError(f"{paper}: invalid result index or stale binding")
    seen = set()
    lines = {}
    for item in record["results"]:
        _check_entry(paper, item)
        for field in ("component_id", "result", "statement_name_sha256", "proof_name_sha256"):
            key = (field, item[field])
            if key in seen:
                raise ValueError(f"{paper}: repeated result or endpoint")
            seen.add(key)
        for kind, name in (("statement", "statement_name_sha256"), ("proof", "proof_name_sha256")):
            file = item[kind + "_file"]
            if file not in lines:
                lines[file] = read(f"papers/{paper}/{file}").decode().splitlines()
            n = item[kind + "_line"]
            match = _DECL.match(lines[file][n-1]) if n <= len(lines[file]) else None
            if (not match or hashlib.sha256(match[2].encode()).hexdigest() != item[name]
                    or (match[1] == "theorem") != (kind == "proof")):
                raise ValueError(f"{paper}: wrong {kind} link for {item['result']}")


def check_files(scope, read, *, trusted=True):
    from scripts import public_release_review as review
    from scripts.public_release_documentation import REPORT

    paper = scope["id"]
    prefix = f"papers/{paper}/"
    pins = scope["report_files"]
    if set(pins) != {INDEX, REPORT}:
        raise ValueError(f"{paper}: an index may only publish its table and checked rows")
    raw = {name: read(prefix + name) for name in pins}
    for name, content in raw.items():
        if hashlib.sha256(content).hexdigest() != pins[name]:
            raise ValueError(f"{paper}: changed index file {name}")
    record = _object_from_bytes(raw[INDEX], Path(prefix + INDEX))
    validate(scope, record, read)
    if raw[REPORT] != render(scope, record).encode():
        raise ValueError(f"{paper}: report differs from checked result index")
    if trusted:
        review.check_content(record, required=True)
        review.check_files(paper, pins)
        review.check_scope(paper, read(prefix + "scope.json"))
    return {prefix + name for name in pins}

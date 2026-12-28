"""Validate memo coverage on the same paper files as the public report rows.

The release view can carry pending work. It cannot turn an intake, source
clarification or proof adjustment into an accepted statement comparison.
"""
from __future__ import annotations

from pathlib import Path
import re
from tempfile import TemporaryDirectory

from scripts.classification_rules import SHA, _object_from_bytes
from scripts import report_memo_coverage as owner
from scripts.public_release_report_links import MEMO, REPORT
from scripts.result_classification_intake import INTAKE_PATH

MAP = "audit/paper_statement_map.json"
FIDELITY = "audit/source_proof_fidelity.json"
COVERAGE = owner.COVERAGE_PATH.as_posix()
COMPARISON = "audit/result_classification.json"


def _paper(name):
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", name):
        raise ValueError("Invalid coverage owner")
    return "papers/" + name + "/"


def _store(folder, path, raw):
    target = folder / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)


def _source_files(folder, records):
    for name in (MAP, FIDELITY):
        raw = records[name]
        data = _object_from_bytes(raw, Path(name))
        if data.get("paper") != folder.name:
            raise ValueError(f"{folder.name}: {name} belongs to a different paper")
        _store(folder, name, raw)


def project_coverage(paper, private, public, *, include_source_display_marker):
    """Project the source digest of an already reviewed schema-3 document.

    Both inputs are byte dictionaries keyed by paper-relative paths. The
    caller independently authenticates the private owners on these same
    bytes and checks the final public report. This pure document operation
    neither accepts a source nor changes report rows, judgments or review IDs.
    """
    from scripts.public_release_projection import project_bytes

    prefix = _paper(paper)
    raw = private[COVERAGE]
    obj = _object_from_bytes(raw, Path(COVERAGE))
    if (obj.get("paper") != paper or type(obj.get("schema")) is not int
            or obj["schema"] != 3 or obj.get("report_inventory_complete") is not True
            or not isinstance(obj.get("result_classification"), dict)
            or not SHA.fullmatch(str(obj.get("all_selected_semantic_review_sha256", "")))):
        raise ValueError(f"{paper}: expected complete schema-3 coverage")
    with TemporaryDirectory() as temp:
        src = Path(temp) / "private" / paper
        dst = Path(temp) / "projected" / paper
        _source_files(src, private)
        original = owner.coverage_source_sha256(src)
        if obj.get("source_items_sha256") != original:
            raise ValueError(f"{paper}: private memo coverage is stale")
        for name in (MAP, FIDELITY):
            expected = project_bytes(prefix + name, private[name],
                                     include_source_display_marker=include_source_display_marker)
            if public[name] != expected:
                raise ValueError(f"{paper}: {name} differs from the source projection")
        _source_files(dst, public)
        if owner.memo_coverage_requirements(src).keys() != owner.memo_coverage_requirements(dst).keys():
            raise ValueError(f"{paper}: projection changed the set of coverage items")
        updated = owner.coverage_source_sha256(dst)
    # Restrict the edit to the one digest field, even if the checksum occurs
    # in another part of the document or the input uses custom whitespace.
    target = re.compile(rb'("source_items_sha256"\s*:\s*")' + original.encode() + b'"')
    result, count = target.subn(lambda m: m[1] + updated.encode() + b'"', raw)
    if count != 1 or _object_from_bytes(result, Path(COVERAGE)) != dict(obj, source_items_sha256=updated):
        raise ValueError(f"{paper}: ambiguous coverage source digest")
    return result


def _pending_diagnostics(coverage, intake):
    """Allow only explicit absent review states in pending schema-2 data."""
    if (coverage.get("schema") != 2 or intake is None
            or intake.get("paper") != coverage["paper"]
            or intake.get("state") != "pending" or intake.get("acceptance_credential") is not False):
        return set()
    expected = set()
    if coverage.get("all_selected_semantic_review_sha256") == "":
        expected.add("report clarification inventory has no all-selected semantic-review basis")
    if coverage.get("report_inventory_complete") is False:
        expected.add("report clarification inventory has not been reviewed to completion")
    table = coverage.get("result_table")
    if isinstance(table, dict) and table.get("complete") is False:
        expected.add("result-table inventory has not been reviewed to completion")
    return expected


def check_memos(paper, config, paths, read):
    """Validate a full report without exposing unselected files to its reader."""
    prefix = _paper(paper)

    def raw(filename):
        if prefix + filename not in paths:
            raise ValueError(f"{paper}: missing {filename}")
        return read(prefix + filename)

    coverage = raw(COVERAGE)
    obj = _object_from_bytes(coverage, Path(COVERAGE))
    if obj.get("paper") != paper:
        raise ValueError(f"{paper}: wrong coverage owner")
    comparison = prefix + COMPARISON in paths
    if obj.get("schema") != (3 if comparison else 2):
        raise ValueError(f"{paper}: coverage and comparison schemas disagree")
    pending = None
    if prefix + INTAKE_PATH in paths:
        if comparison:
            raise ValueError(f"{paper}: an accepted comparison cannot also be pending")
        pending = _object_from_bytes(raw(INTAKE_PATH), Path(INTAKE_PATH))
    with TemporaryDirectory() as temp:
        folder = Path(temp) / paper
        sources = {name: raw(name) for name in (MAP, FIDELITY)}
        if _object_from_bytes(sources[MAP], Path(MAP)).get("source_artifact_path"):
            raise ValueError(f"{paper}: public coverage requires the projected source map")
        _source_files(folder, sources)
        _store(folder, REPORT, raw(REPORT))
        _store(folder, COVERAGE, coverage)
        for name in config["documents"]:
            if not MEMO.fullmatch(name) or "#" in name:
                raise ValueError(f"{paper}: invalid public memo path")
            _store(folder, name, raw(name))
        if comparison:
            _store(folder, COMPARISON, raw(COMPARISON))
            errors = owner.public_report_memo_coverage_errors(folder)
        else:
            errors = owner.report_memo_coverage_errors(folder)
    # Intake consistency, evidence pins and the JSON schemas are checked by
    # result_classification_intake. A pending report must still pass every
    # document, source, memo, row mapping and locator check.
    expected = _pending_diagnostics(obj, pending)
    if set(errors) != expected:
        detail = sorted(set(errors) ^ expected)
        raise ValueError(f"{paper}: memo coverage mismatch: {detail}")
    return bool(expected)


def check_all(records, paths, read, scopes):
    """Compact reports and checked-result indexes use their own file policies."""
    return sorted(paper for paper, config in records.items()
                  if paper not in scopes and check_memos(paper, config, paths, read))

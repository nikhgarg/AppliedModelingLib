"""Generate the complete report from reviewed section records and assessments.

Intake preserves all current author text and template headings. It creates a
pending record; neither extraction nor generation issues mathematical review.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

from scripts import result_classification as rc
from scripts.result_classification import public_memo_errors

SECTION = re.compile(r"(?m)^## (\d+)\. ([^\n]+)\n")
INERT_ANCHOR = re.compile(r'^ {0,3}<a id="([A-Za-z0-9][A-Za-z0-9_-]*)"></a>[ \t]*$')
SECTION_RECORD_PATH = Path("audit/report_sections.json")
PENDING_SECTION_RECORD_PATH = Path("audit/report_sections_intake.json")


def _unselected_gap_reference(link, classification):
    reported = link.get("reported_result_classification", {})
    return ("formalization_gap" in reported.get("labels", [])
            and reported.get("source_scope") == "whole_items"
            and reported.get("evidence", {}).get("selector", {}).get("presentation") is None
            and bool(link.get("source_item_ids"))
            and not set(link["source_item_ids"]) & set(classification.get("evidence_items", {})))


def _unassessed_source_items(link, classification):
    reported = link.get("reported_result_classification", {})
    if not reported or reported.get("evidence", {}).get("selector", {}).get("presentation") is not None:
        return []
    compared = {component["source_item_id"] for component in classification["components"].values()}
    return sorted((set(link.get("source_item_ids", [])) & set(classification.get("evidence_items", {})))
                  - compared)


def _source_display_labels(source, source_ids):
    labels = {}
    for sid in source_ids:
        aliases = source.get("items", {}).get(sid, {}).get("aliases", [])
        aliases = aliases if isinstance(aliases, list) else []
        labels[sid] = next((alias for alias in aliases if isinstance(alias, str)
                            and alias.strip() and "\n" not in alias and "\r" not in alias), sid)
    return labels


def _unassessed_display_labels(source_labels, link, row, source_ids):
    from scripts.final_validation_report_sections import _table_cells

    labels = {sid: source_labels.get(sid, sid) for sid in source_ids}
    if len(source_ids) == 1 and link["source_item_ids"] == source_ids:
        sid = source_ids[0]
        cells = _table_cells(row)
        if labels[sid] == sid and cells is not None and len(cells) == 2:
            labels[sid] = cells[0]
    return labels


def _documentary_memo_navigation(comparison, section, source_ids):
    """Show same-section memo references for exactly the uncovered sources."""
    visible_urls = set()
    visible_pairs = set(visible_markdown_link_pairs(comparison))
    for label, destination in re.findall(r"\[([^\]\n]+)\]\(([^)\n]+)\)", comparison):
        target = re.fullmatch(r'\s*(?:<([^>]+)>|([^\s]+))(?:\s+"[^"]*")?\s*', destination)
        if target and (label, destination) in visible_pairs:
            visible_urls.add(target[1] or target[2])
    links = []
    for reference in section.get("references", []):
        if (reference.get("form") != "visible_memo_link"
                or not set(source_ids) & set(reference.get("source_item_ids", []))):
            continue
        destination = reference["memo_ref"]
        if destination not in visible_urls:
            links.append(f"[{reference['label']}]({destination})")
            visible_urls.add(destination)
    return comparison + (" Related notes: " + "; ".join(links) + "." if links else "")


def result_table_rows(record, classification):
    """Display native comparisons and explicitly documentary source rows.

    Reported rows remain documentary references, with no component, Lean
    endpoint, or mathematical acceptance. Their exact text is bound to the
    existing reported-result evidence; document validation authenticates it.
    """
    from scripts.final_validation_report_sections import _table_cells

    rows = rc.display_rows(classification, {})
    if classification.get("schema") in (2, 3) and classification.get("projection") != "public_result_classification_v2":
        for row, source_row in zip(rows, classification["report_rows"]):
            def state(ids):
                states = {classification["components"][cid]["review"]["state"] for cid in ids}
                if not states <= {"accepted", "pending", "disputed"} or len(states) != 1:
                    raise rc.ClassificationError("grouped comparisons need one valid review state")
                return states.pop()

            version = row.get("version_replacement")
            if version:
                old = state(version["predecessor_component_ids"])
                new = state(version["successor_component_ids"])
                if old != "accepted" or new != "accepted":
                    assessments = []
                    for role, status in (("predecessor", old), ("successor", new)):
                        ids = version[role + "_component_ids"]
                        part = {"result": source_row["presentation"][role + "_result"], "component_ids": ids}
                        explanations = {cid: text for cid, text in source_row.get("explanations", {}).items()
                                        if cid in ids}
                        if explanations:
                            part["explanations"] = explanations
                        text = rc.display_rows({**classification, "report_rows": [part]}, {})[0]["comparison"]
                        if status != "accepted":
                            text = f"**Comparison review {status}.** Proposed: " + text
                        assessments.append(text)
                    row["comparison"] = ("**Version replaced.** Original assessment: " + assessments[0]
                                         + " Successor assessment: " + assessments[1])
            else:
                status = state(row["component_ids"])
                if status != "accepted":
                    row["comparison"] = f"**Comparison review {status}.** Proposed: " + row["comparison"]
    parts = [(section, part) for section in record["sections"] for part in section["parts"]
             if part.get("ref") == "result_table"]
    seen_sources, seen_refs = set(), set()
    selected = set(classification.get("evidence_items", {}))
    for section, part in parts:
        fields = {"ref", "reported_rows"} if record.get("schema") == 4 else {"ref"}
        if set(part) != fields or section["number"] != 4:
            raise rc.ClassificationError("invalid or misplaced result table part")
        reported_rows = part.get("reported_rows", [])
        if not isinstance(reported_rows, list):
            raise rc.ClassificationError("reported table rows must be an array")
        if record.get("schema") == 4:
            for link in section.get("references", []):
                reported = link.get("reported_result_classification", {})
                sources = set(link.get("source_item_ids", []))
                if ("formalization_gap" in reported.get("labels", [])
                        and reported.get("source_scope") == "whole_items"
                        and reported.get("evidence", {}).get("selector", {}).get("presentation") is None
                        and sources & selected and sources - selected):
                    raise rc.ClassificationError(
                        "reported gap covers mixed selected and unselected source items; split its reported row and reference or classify the remaining sources before preparing the result table"
                    )
        expected = {link["id"] for link in section.get("references", [])
                    if _unselected_gap_reference(link, classification)
                    or _unassessed_source_items(link, classification)} if record.get("schema") == 4 else set()
        for item in reported_rows:
            unassessed = "unassessed_source_item_ids" in item if isinstance(item, dict) else False
            if (record.get("schema") != 4 or classification.get("schema") not in (2, 3)
                or not isinstance(item, dict) or set(item) != ({"reference_id", "row"}
                    | ({"unassessed_source_item_ids", "unassessed_source_labels"} if unassessed else set()))
                or not isinstance(item["reference_id"], str) or not item["reference_id"]
                or not isinstance(item["row"], str) or "\n" in item["row"] or "\r" in item["row"]):
                raise rc.ClassificationError("invalid reported result table row")
            matches = [link for link in section.get("references", []) if link["id"] == item["reference_id"]]
            if len(matches) != 1:
                raise rc.ClassificationError("reported table row needs one matching section reference")
            link = matches[0]
            reported = link.get("reported_result_classification", {})
            sources = set(link["source_item_ids"])
            span = reported.get("evidence", {}).get("selector", {})
            if (reported.get("target_scope") != "not_selected_by_report_capture"
                or reported.get("basis") != "report_text_only"
                or reported.get("mathematical_review") != "not_issued"
                or span.get("presentation") is not None
                or not sources
                or item["reference_id"] in seen_refs):
                raise rc.ClassificationError("reported table rows require distinct documentary source references")
            if unassessed:
                expected_sources = _unassessed_source_items(link, classification)
                if not expected_sources or item["unassessed_source_item_ids"] != expected_sources:
                    raise rc.ClassificationError("unassessed row must name every referenced native source without a comparison")
                labels = item["unassessed_source_labels"]
                if (not isinstance(labels, dict) or set(labels) != set(expected_sources)
                    or any(not isinstance(label, str) or not label.strip() or "\n" in label or "\r" in label
                           for label in labels.values())):
                    raise rc.ClassificationError("unassessed row needs one source display label per uncovered source")
                sources = set(expected_sources)
            elif ("formalization_gap" not in reported.get("labels", [])
                  or reported.get("source_scope") != "whole_items" or sources & selected):
                raise rc.ClassificationError("reported gap rows require unselected whole-source gaps")
            if sources & seen_sources:
                raise rc.ClassificationError("documentary source rows must not repeat their uncovered sources")
            cells = _table_cells(item["row"])
            if (cells is None or len(cells) != 2 or not all(cells)
                or (not unassessed and not re.match(r"^\*\*(?:[^*;\r\n]+;\s*)*formalization gap(?=\s*(?:[.;:]|\*\*|\())[^*\r\n]*\*\*[.:]?(?:\s|$)", cells[1], re.IGNORECASE))
                or hashlib.sha256(item["row"].encode("utf-8")).hexdigest() != span.get("span_sha256")
                or any(row["result"] == cells[0] for row in rows)):
                raise rc.ClassificationError("reported table row differs from its pinned result evidence")
            seen_sources.update(sources); seen_refs.add(item["reference_id"])
            result, comparison = cells
            if unassessed:
                result = ", ".join(item["unassessed_source_labels"][sid]
                                   for sid in item["unassessed_source_item_ids"])
                comparison = "**Not classified.** No current result classification has been adopted."
                comparison = _documentary_memo_navigation(comparison, section, sources)
            rows.append({"result": result, "comparison": comparison,
                         "label": "not_assessed" if unassessed else "formalization_gap",
                         "component_ids": [], "report_reference_id": item["reference_id"]})
        if seen_refs != expected:
            raise rc.ClassificationError("result table must retain every unselected gap and unassessed native source reference")
    return rows


def reported_extension_content(*, kind, proof_state):
    """Capture what report prose asserts, without authenticating a proof."""
    import jsonschema

    value = {"kind": kind, "proof_state": proof_state,
             "basis": "report_text_only", "mathematical_review": "not_issued"}
    schema = rc.read_object(rc.ROOT / "config/report_sections.schema.json")
    problems = list(jsonschema.Draft7Validator(
        schema["definitions"]["reported_extension_content"]).iter_errors(value))
    if problems:
        raise rc.ClassificationError("invalid reported extension content: " + problems[0].message)
    return value


def reported_proof_change(*, change_id, subject, kind, statement_effect, proof_state, edits=None):
    """Capture a reported mathematical proof change without granting assurance."""
    import jsonschema

    value = {"id": change_id, "subject": subject, "kind": kind,
             "statement_effect": statement_effect, "proof_state": proof_state,
             "basis": "report_text_only", "mathematical_review": "not_issued"}
    if edits is not None:
        value["reported_edits"] = edits
    schema = rc.read_object(rc.ROOT / "config/report_sections.schema.json")
    problems = list(jsonschema.Draft7Validator({
        **schema["definitions"]["reported_proof_change"],
        "definitions": schema["definitions"]}).iter_errors(value))
    if problems:
        raise rc.ClassificationError("invalid reported proof change: " + problems[0].message)
    return copy.deepcopy(value)


def reported_proof_edit(*, edit_id, kind, original=None, replacement=None):
    """Capture a reported proof-step edit with explicitly unknown expressions."""
    import jsonschema

    value = {"id": edit_id, "kind": kind, "original": original, "replacement": replacement}
    schema = rc.read_object(rc.ROOT / "config/report_sections.schema.json")
    problems = list(jsonschema.Draft7Validator(
        schema["definitions"]["reported_proof_edit"]).iter_errors(value))
    if problems:
        raise rc.ClassificationError("invalid reported proof edit: " + problems[0].message)
    return value


def reported_result_classification(folder, *, labels, report_row=None, source_scope="unspecified",
                                   report_paragraph=None, section_number=None):
    """Copy a retained report judgment with exact evidence; issue no new review.

    The label applies to each explicitly listed reference source item. Declared
    Lean coordinates remain navigation, without selecting a reviewed target.
    """
    import jsonschema

    if (report_row is None) == (report_paragraph is None):
        raise rc.ClassificationError("reported classification needs exactly one row or paragraph")
    prose = report_paragraph is not None
    number = (5 if prose else 4) if section_number is None else section_number
    if type(number) is not int or not 1 <= number <= 21 or (not prose and number != 4):
        raise rc.ClassificationError("reported classification section must match its evidence presentation")
    raw = _local_snapshot(folder, "FINAL_VALIDATION_REPORT.md")
    selected = (report_paragraph if prose else report_row).encode("utf-8")
    section = _numbered_section(raw, number)
    if not selected or raw.count(selected) != 1:
        raise rc.ClassificationError("reported classification needs one exact retained report row or paragraph")
    start = raw.index(selected)
    end = start + len(selected)
    if start < section["start_byte"] or end > section["end_byte_exclusive"]:
        raise rc.ClassificationError("reported classification evidence must belong to its selected report section")
    if prose and not _reported_proof_paragraph_visible(raw, start, end):
        raise rc.ClassificationError("reported classification evidence must be one complete visible paragraph")
    if not prose and not _reported_result_row_visible(raw, start, end):
        raise rc.ClassificationError("reported classification evidence must be one visible table row")
    selector = {"kind": "byte_span", "start_byte": start,
                "end_byte_exclusive": end, "span_sha256": hashlib.sha256(selected).hexdigest()}
    if prose:
        selector.update(presentation="prose_paragraph", section_number=number)
    value = {"labels": list(labels), "source_scope": source_scope,
             "target_scope": "not_selected_by_report_capture",
             "evidence": {"document_ref": {"path": "FINAL_VALIDATION_REPORT.md",
                 "sha256": hashlib.sha256(raw).hexdigest()},
                 "selector": selector},
             "basis": "report_text_only", "mathematical_review": "not_issued"}
    schema = rc.read_object(rc.ROOT / "config/report_sections.schema.json")
    problems = list(jsonschema.Draft7Validator({
        **schema["definitions"]["reported_result_classification"],
        "definitions": schema["definitions"]}).iter_errors(value))
    if problems:
        raise rc.ClassificationError("invalid reported result classification: " + problems[0].message)
    _recheck(folder, {"FINAL_VALIDATION_REPORT.md": raw})
    return value


def _reported_result_row_visible(raw, start, end):
    return any(line_start == start and visible.rstrip("\r\n").encode("utf-8") == raw[start:end]
               and visible.startswith("|") and visible.rstrip("\r\n").endswith("|")
               for line_start, _, visible in _visible_markdown_lines(raw.decode("utf-8"), reject_raw_html=True))


def reported_proof_relationship(folder, *, relationship, proof_scope, source_scope,
                                report_paragraph, classification_state="classified", section_number=7):
    """Capture an explicit report assertion, without selecting a Lean proof.

    Similarity is an assertion in the cited paragraph, never the residual of
    an empty change list. Complete proof rosters belong to the review owner.
    """
    import jsonschema

    raw = _local_snapshot(folder, "FINAL_VALIDATION_REPORT.md")
    selected = report_paragraph.encode("utf-8")
    if not selected or raw.count(selected) != 1:
        raise rc.ClassificationError("reported proof relationship needs one exact retained report paragraph")
    start, end = raw.index(selected), raw.index(selected) + len(selected)
    if type(section_number) is not int or not 1 <= section_number <= 21:
        raise rc.ClassificationError("reported proof relationship section must be 1..21")
    section = _numbered_section(raw, section_number)
    if (not section["start_byte"] <= start < end <= section["end_byte_exclusive"]
            or not _reported_proof_paragraph_visible(raw, start, end)):
        raise rc.ClassificationError("reported proof relationship evidence must be one complete visible paragraph")
    value = {"classification_state": classification_state, "relationship": relationship,
        "proof_scope": proof_scope, "source_scope": copy.deepcopy(source_scope),
        "relationship_basis": "explicit_report_assertion", "target_selection_state": "unavailable",
        "selected_target_refs": None, "proof_coverage_state": "not_established", "complete_roster_ref": None,
        "evidence": {"document_ref": {"path": "FINAL_VALIDATION_REPORT.md",
            "sha256": hashlib.sha256(raw).hexdigest()},
            "selector": {"kind": "byte_span", "start_byte": start, "end_byte_exclusive": end,
                "span_sha256": hashlib.sha256(selected).hexdigest()}},
        "basis": "report_text_only", "mathematical_review": "not_issued"}
    schema = rc.read_object(rc.ROOT / "config/report_sections.schema.json")
    problems = list(jsonschema.Draft7Validator({
        **schema["definitions"]["reported_proof_relationship"],
        "definitions": schema["definitions"]}).iter_errors(value))
    if problems:
        raise rc.ClassificationError("invalid reported proof relationship: " + problems[0].message)
    _recheck(folder, {"FINAL_VALIDATION_REPORT.md": raw})
    return value


def _reported_proof_paragraph_visible(raw, start, end):
    """Select full visible prose lines; reject code, comments and snippets."""
    if not 0 <= start < end <= len(raw):
        return False
    lines = [(a, b, text) for a, b, text in _visible_markdown_lines(
        raw.decode("utf-8"), reject_raw_html=True) if a < end and b > start]
    if not lines or lines[0][0] != start:
        return False
    cursor = start
    for a, b, text in lines:
        stripped = text.rstrip("\r\n")
        if (a != cursor or not _mask_same_line_code_spans(stripped).strip()
                or INERT_ANCHOR.fullmatch(stripped) or re.match(r"^ {0,3}[#|>]", stripped)
                or raw[a:min(b, end)] != text.encode("utf-8")[:min(b, end) - a]):
            return False
        cursor = b
    if end != lines[-1][0] + len(lines[-1][2].rstrip("\r\n").encode("utf-8")):
        return False
    before, after = raw[:start], raw[end:]
    return ((not before or before.endswith((b"\n\n", b"\r\n\r\n")))
            and (not after or after.startswith((b"\n\n", b"\r\n\r\n"))))


def reported_statement_change(*, change_id, subject, kind, original=None, replacement=None):
    """Capture a reported statement edit, without adjudicating a source error."""
    import jsonschema

    value = {"id": change_id, "subject": subject, "kind": kind,
             "original": original, "replacement": replacement,
             "basis": "report_text_only", "mathematical_review": "not_issued"}
    schema = rc.read_object(rc.ROOT / "config/report_sections.schema.json")
    problems = list(jsonschema.Draft7Validator(
        schema["definitions"]["reported_statement_change"]).iter_errors(value))
    if problems:
        raise rc.ClassificationError("invalid reported statement change: " + problems[0].message)
    return value


def reported_condition(*, condition_id, condition, condition_types, reported_role):
    """Record a condition asserted in retained prose, with no mathematical verdict."""
    import jsonschema

    value = {"id": condition_id, "condition": condition,
             "condition_types": condition_types, "condition_type_coverage": "partial",
             "reported_role": reported_role,
             "basis": "report_text_only", "mathematical_review": "not_issued"}
    schema = rc.read_object(rc.ROOT / "config/report_sections.schema.json")
    problems = list(jsonschema.Draft7Validator({
        **schema["definitions"]["reported_condition"],
        "definitions": schema["definitions"]}).iter_errors(value))
    if problems:
        raise rc.ClassificationError("invalid reported condition: " + problems[0].message)
    return copy.deepcopy(value)


def reported_finding_link(*, relation, finding_sha256, finding_pointer, finding_id, source_item_ids=(),
                          finding_path="audit/source_proof_fidelity.json", source_scopes=None):
    """Attribute reported facts to an exact retained finding without adjudication.

    Source membership is available only from a native map's declared defect or
    model-convention IDs. A checked proof step has no such declaration owner.
    """
    import jsonschema

    binding = "unavailable"
    if source_item_ids and isinstance(finding_pointer, str):
        if finding_pointer.startswith("/defects/"):
            binding = "source_map_declared_defect_ids"
        elif finding_pointer.startswith("/model_conventions/"):
            binding = "source_map_declared_model_convention_ids"
    value = {"relation": relation,
             "finding_ref": {"path": finding_path, "sha256": finding_sha256,
                             "origin_pointer": finding_pointer, "native_id": finding_id},
             "source_item_ids": list(source_item_ids),
             "source_binding": binding,
             "basis": "retained_documentary_attribution", "mathematical_review": "not_issued"}
    if finding_path == "audit/result_classification_intake.json":
        value["source_binding"] = "pending_intake_declared_scopes"
        value["source_scopes"] = copy.deepcopy(source_scopes)
    elif source_scopes is not None:
        raise rc.ClassificationError("explicit finding scopes belong only to the pending-intake owner")
    schema = rc.read_object(rc.ROOT / "config/report_sections.schema.json")
    problems = list(jsonschema.Draft7Validator({
        **schema["definitions"]["reported_finding_link"],
        "definitions": schema["definitions"]}).iter_errors(value))
    if problems:
        raise rc.ClassificationError("invalid reported finding link: " + problems[0].message)
    return value


def record_identity(record):
    keys = ("schema", "paper", "preamble", "sections")
    if record["schema"] == 3:
        keys += ("navigation",)
    if "source_map_ref" in record:
        keys += ("source_map_ref",)
    return rc.digest({k: record[k] for k in keys})


def _local_snapshot(folder, relative):
    """Read a bounded, literal paper-relative path, without URL aliasing."""
    if (not isinstance(relative, str) or not relative
        or any(c in relative for c in "%?#\\")
        or any(p in {"", ".", ".."} for p in relative.split("/"))
        or public_memo_errors(relative)):
        raise rc.ClassificationError("report document needs a bounded literal local path")
    target = urlsplit(relative)
    if relative.startswith("audit/report_preimages/") and any(
            folder.joinpath(*Path(relative).parts[:i]).is_symlink()
            for i in range(1, len(Path(relative).parts) + 1)):
        raise rc.ClassificationError("retained report preimages must be literal files, not symlinks")
    path = (folder / relative).resolve()
    if target.scheme or target.netloc or not path.is_relative_to(folder.resolve()) or not path.is_file():
        raise rc.ClassificationError("report document is missing or escapes the paper folder")
    return path.read_bytes()


def _pin(relative, raw):
    return {"path": relative, "sha256": hashlib.sha256(raw).hexdigest()}


def _recheck(folder, snapshots):
    # A before/after guard, not an atomic snapshot of the entire paper.
    for relative, raw in snapshots.items():
        if _local_snapshot(folder, relative) != raw:
            raise rc.ClassificationError("report input changed during validation: " + relative)


def _isolated_inert_anchor(lines, index):
    """A standalone empty anchor cannot extend an HTML block into prose."""
    anchor = INERT_ANCHOR.fullmatch(lines[index].rstrip("\r\n"))
    if not anchor:
        return None
    if index and lines[index - 1].strip(" \t\r\n"):
        return None
    if index + 1 < len(lines) and lines[index + 1].strip(" \t\r\n"):
        return None
    return anchor


def _map_coordinates(source):
    """Read declared coordinates, without assigning semantic or proof credit."""
    items = source.get("items", {})
    if not isinstance(items, dict):
        raise rc.ClassificationError("report navigation requires source-map items")
    coordinates = {}
    for sid, item in sorted(items.items()):
        if not isinstance(sid, str) or not sid or not isinstance(item, dict):
            raise rc.ClassificationError("invalid source-map navigation item")
        atoms = item.get("source_claim_atoms", [])
        if not isinstance(atoms, list) or any(not isinstance(a, dict) or not isinstance(a.get("id"), str) or not a["id"] for a in atoms):
            raise rc.ClassificationError("invalid map-declared clause navigation")
        clauses = [a["id"] for a in atoms]
        names = {}
        for field in ("lean_declarations", "support_lean_declarations"):
            names[field] = item.get(field, [])
            if (not isinstance(names[field], list)
                or any(not isinstance(n, str) or not n for n in names[field])
                or len(set(names[field])) != len(names[field])):
                raise rc.ClassificationError("invalid map-declared Lean navigation")
        if len(set(clauses)) != len(clauses):
            raise rc.ClassificationError("duplicate map-declared clause navigation")
        coordinates[sid] = {"clause_ids": sorted(clauses), **names}
    return coordinates


def _canonical_map_context(folder, record):
    relative = "audit/paper_statement_map.json"
    raw = _local_snapshot(folder, relative)
    if record["source_map_ref"] != _pin(relative, raw):
        raise rc.ClassificationError("canonical report source map is stale")
    source = rc._object_from_bytes(raw, folder / relative)
    if source.get("paper") != record["paper"] or folder.name != record["paper"]:
        raise rc.ClassificationError("canonical report source map belongs to another paper")
    coordinates = _map_coordinates(source)
    _recheck(folder, {relative: raw})
    return {"source_item_ids": sorted(coordinates), "coordinates_by_item": coordinates,
            "source_labels_by_item": _source_display_labels(source, coordinates),
            "source_map_ref": copy.deepcopy(record["source_map_ref"])}


def pending_navigation(folder, *, schemas=None, allow_missing_source_map=False):
    """Authenticate map coordinates only, reusing an actual intake when present.

    The roster is navigation, never a selected claim/proof denominator. Names
    and clauses are map declarations, not compiled propositions or judgments.
    """
    from scripts import result_classification_intake as intake

    map_path = folder / "audit/paper_statement_map.json"
    missing_map = not map_path.exists() and not map_path.is_symlink()
    paths = ["FINAL_VALIDATION_REPORT.md"]
    if not missing_map or not allow_missing_source_map:
        paths.insert(0, "audit/paper_statement_map.json")
    snapshots = {p: _local_snapshot(folder, p) for p in paths}
    source = ({} if missing_map else rc._object_from_bytes(
        snapshots["audit/paper_statement_map.json"], map_path))
    items = source.get("items", {})
    if not isinstance(items, dict) or (not items and not (missing_map and allow_missing_source_map)):
        raise rc.ClassificationError("pending report navigation requires source-map items")
    coordinates = _map_coordinates(source)
    intake_ref = None
    if (folder / intake.INTAKE_PATH).exists():
        snapshots[intake.INTAKE_PATH] = _local_snapshot(folder, intake.INTAKE_PATH)
        payload = rc._object_from_bytes(snapshots[intake.INTAKE_PATH], folder / intake.INTAKE_PATH)
        # Capture every current intake input before invoking its existing owner.
        for p in payload.get("input_files", {}):
            snapshots.setdefault(p, _local_snapshot(folder, p))
        problems = intake.errors(folder, payload, schemas=schemas)
        if problems:
            raise rc.ClassificationError("pending report intake: " + "; ".join(problems))
        intake_ref = _pin(intake.INTAKE_PATH, snapshots[intake.INTAKE_PATH])
    if missing_map and (intake_ref is None or payload["schema"] != 2):
        raise rc.ClassificationError("missing source-map navigation requires its typed unavailable intake")
    context = {
        "kind": "pending_navigation", "paper": folder.name, "state": "pending",
        "acceptance_credential": False, "assessment": None,
        "denominator_kind": "unavailable" if missing_map else "navigation_only", "source_item_ids": sorted(items),
        "coordinates_by_item": coordinates, "coordinate_provenance": (
            "source_inventory_unavailable" if missing_map else "source_map_declared_coordinate"),
        "expanded_target_sha256": None, "supplement_inventory": None, "annotation_inventory": None,
        "source_map_ref": (None if missing_map else _pin(
            "audit/paper_statement_map.json", snapshots["audit/paper_statement_map.json"])),
        "source_report_ref": _pin("FINAL_VALIDATION_REPORT.md", snapshots["FINAL_VALIDATION_REPORT.md"]),
        "intake_ref": intake_ref,
    }
    _recheck(folder, snapshots)
    if missing_map and (map_path.exists() or map_path.is_symlink()):
        raise rc.ClassificationError("source-map availability changed during navigation capture")
    return context


def _mask_same_line_code_spans(line):
    """Mask matched inline code for the HTML guard, retaining original offsets.

    This is the bounded same-line subset of CommonMark code spans, not a
    general Markdown parser: https://spec.commonmark.org/0.31.2/#code-spans
    Unmatched/escaped openers do not hide HTML; backslashes inside code do
    not escape the matching closing backtick run.
    """
    out, index = [], 0
    while index < len(line):
        if line[index] != "`":
            out.append(line[index])
            index += 1
            continue
        run = re.match(r"`+", line[index:])[0]
        before = line[:index]
        escapes = len(before) - len(before.rstrip("\\"))
        closing = None if escapes % 2 else re.search(
            r"(?<!`)" + re.escape(run) + r"(?!`)", line[index + len(run):])
        if closing is None:
            out.append(run)
            index += len(run)
        else:
            end = index + len(run) + closing.end()
            out.append(" " * (end - index))
            index = end
    return "".join(out)


def _visible_markdown_lines(text, *, reject_raw_html=False):
    """Yield original byte offsets and prose outside comments/block code."""
    offset, fence, comment = 0, None, False
    # Markdown line endings are CR/LF; Unicode text separators remain inline.
    lines = re.findall(r"[^\r\n]*(?:\r\n|\n|\r|$)", text)
    for index, line in enumerate(lines):
        if not line:
            continue
        start, offset = offset, offset + len(line.encode("utf-8"))
        if fence:
            marker = re.match(r"^ {0,3}(`{3,}|~{3,})[ \t]*$", line.rstrip("\r\n"))
            if marker and marker[1][0] == fence[0] and len(marker[1]) >= fence[1]:
                fence = None
            continue
        # Comments inside a newly opened code fence are code, too.
        opening = re.match(r"^ {0,3}(`{3,}|~{3,})(.*)$", line.rstrip("\r\n"))
        if not comment and opening:
            fence = (opening[1][0], len(opening[1]))
            continue
        if not comment and "<!--" in line:
            for span in re.finditer(r"(?<!`)(`+)(?!`)(.*?)(?<!`)\1(?!`)", line):
                if "<!--" in span[2]:
                    raise rc.ClassificationError("inline-code/comment mixture is outside supported target selection")
        visible, rest = "", line
        while rest:
            if comment:
                before, close, rest = rest.partition("-->")
                if not close:
                    break
                comment = False
                visible += " " * (len(before) + 3)
            else:
                before, opening, rest = rest.partition("<!--")
                visible += before
                if opening:
                    comment = True
                    visible += " " * 4
                else:
                    break
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})(.*)$", visible.rstrip("\r\n"))
        if marker:
            fence = (marker[1][0], len(marker[1]))
            continue
        if visible.expandtabs(4).startswith("    "):
            continue
        html_probe = _mask_same_line_code_spans(visible)
        if re.match(r"^ {0,3}\|", html_probe):
            # A pipe precedes these inline void tags. A leading tag can start
            # an HTML block and remains unsupported, as do tag attributes.
            html_probe = re.sub(r"<br[ \t]*/?>", lambda m: " " * len(m[0]),
                                html_probe, flags=re.IGNORECASE)
        if (reject_raw_html and not (_isolated_inert_anchor(lines, index) and visible == line)
            and re.search(r"<(?:/?[a-z][a-z0-9-]*(?:\s|/?>|$)|\?|!)",
                          html_probe, re.IGNORECASE)):
            raise rc.ClassificationError("raw HTML is outside supported report target visibility")
        yield start, offset, visible


def with_summary_heading(text: str) -> str:
    """Update only the opening title on a reader copy of an older report.

    Keep the authenticated input intact, including examples, audit text and
    the actual human review record. New reports already use the template.
    """
    if "Human Verdict" not in text:
        return text
    for start, end, visible in _visible_markdown_lines(text):
        if not re.match(r"^ {0,3}##[ \t]+", visible):
            continue
        if re.fullmatch(r" {0,3}##[ \t]+1\.[ \t]+Human Verdict[ \t]*", visible.rstrip("\r\n")):
            raw = text.encode("utf-8")
            line = raw[start:end].replace(b"Human Verdict", b"Summary", 1)
            return (raw[:start] + line + raw[end:]).decode("utf-8")
        break
    return text


def _visible_headings(raw):
    """Bounded ATX selector, not a general Markdown/HTML renderer."""
    headings = []
    for start, offset, visible in _visible_markdown_lines(raw.decode("utf-8"), reject_raw_html=True):
        match = re.match(r"^ {0,3}(#{1,6})[ \t]+(.+?)\s*$", visible.rstrip("\r\n"))
        if match:
            title = re.sub(r"[ \t]+#+[ \t]*$", "", match[2]).rstrip()
            headings.append({"level": len(match[1]), "title": title, "start": start, "body_start": offset})
    return headings


def _heading_anchor(heading: str) -> str:
    """Return the ordinary GitHub-style fragment for a Markdown heading."""

    plain = re.sub(
        r"\[([^\]]+)\]\(\s*(?:<[^>]+>|[^)\s]+)(?:\s+\"[^\"]*\")?\s*\)",
        r"\1",
        heading,
    )
    # GFM removes a doubled ASCII dash between adjacent visible tokens.
    plain = plain.replace("--", "")
    plain = re.sub(r"<[^>]*>", "", plain)
    plain = re.sub(r"[`*_~]", "", plain).strip().lower()
    plain = re.sub(r"[^\w\s-]", "", plain)
    return re.sub(r"[\s-]+", "-", plain).strip("-")


def _visible_fragment_count(raw, fragment):
    """Count heading slugs and strict inert anchors outside hidden/code blocks."""
    count = sum(_heading_anchor(h["title"]) == fragment for h in _visible_headings(raw))
    for _, _, visible in _visible_markdown_lines(raw.decode("utf-8"), reject_raw_html=True):
        anchor = INERT_ANCHOR.fullmatch(visible.rstrip("\r\n"))
        if anchor and anchor[1] == fragment:
            count += 1
    return count


def visible_markdown_link_pairs(text):
    """Return ordinary visible Markdown links, excluding code, comments, and images."""
    # Block fences are recognized from original lines before inline processing.
    # Within prose, code and comments are consumed in source order. Masking a
    # code span must never erase a fence opener or a comment's actual context.
    out, fence, code, comment, block_comment, offset = [], None, 0, False, False, 0
    for line in re.findall(r"[^\r\n]*(?:\r\n|\n|\r|$)", text):
        if not line:
            continue
        start, offset = offset, offset + len(line)
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})(.*)$", line.rstrip("\r\n"))
        if fence:
            if marker and marker[1][0] == fence[0] and len(marker[1]) >= fence[1] and not marker[2].strip(" \t"):
                fence = None
            out.append("\n")
            continue
        if not comment and marker:
            fence, code = (marker[1][0], len(marker[1])), 0
            out.append("\n")
            continue
        if not comment and (not line.strip(" \t\r\n") or re.match(r"^ {0,3}#{1,6}[ \t]", line)):
            code = 0  # A new block interrupts the preceding paragraph.
        if not comment and not code and line.expandtabs(4).startswith("    "):
            out.append("\n")
            continue
        index = 0
        while index < len(line):
            if code:
                run = re.match(r"`+", line[index:])
                if run:
                    if len(run[0]) == code:
                        code = 0
                    out.append("x" * len(run[0]))
                    index += len(run[0])
                else:
                    out.append(line[index] if line[index] in "\r\n" else "x")
                    index += 1
            elif comment:
                if line.startswith("-->", index):
                    comment = False
                    out.append("xxx")
                    index += 3
                    if block_comment:
                        out.append("\n")
                        break  # A block-comment end line is not Markdown prose.
                else:
                    out.append(line[index] if line[index] in "\r\n" else "x")
                    index += 1
            elif line.startswith("<!--", index):
                comment = True
                block_comment = not line[:index].strip(" ") and index <= 3
                out.append("xxxx")
                index += 4
            elif line[index] == "`":
                run = re.match(r"`+", line[index:])[0]
                before = line[:index]
                escapes = len(before) - len(before.rstrip("\\"))
                closing = None if escapes % 2 else re.search(r"(?<!`)" + re.escape(run) + r"(?!`)", text[start + index + len(run):])
                if closing:
                    code = len(run)
                    out.append("x" * len(run))
                else:
                    out.append(run)
                index += len(run)
            else:
                out.append(line[index])
                index += 1
    visible = "".join(out)
    lines = re.findall(r"[^\r\n]*(?:\r\n|\n|\r|$)", visible)
    visible = "".join("" if _isolated_inert_anchor(lines, i) else line
                      for i, line in enumerate(lines))
    if re.search(r"<(?:/?[a-z][a-z0-9-]*(?:\s|/?>|$)|\?|!)", visible, re.IGNORECASE):
        return ()
    pairs = []
    for match in re.finditer(r"\[([^\]\r\n]+)\]\(([^)\r\n]+)\)", visible):
        before = visible[:match.start()]
        escapes = len(before) - len(before.rstrip("\\"))
        if escapes % 2 or before.endswith("!"):
            continue
        pairs.append((match[1], match[2]))
    return tuple(pairs)


def visible_local_markdown_document_paths(text):
    """Return bounded local documents offered by visible Markdown links."""
    paths = set()
    for _, destination in visible_markdown_link_pairs(text):
        target = re.fullmatch(r'\s*(?:<([^>]+)>|([^\s]+))(?:\s+"[^"]*")?\s*', destination)
        if target is None:
            continue
        reference = target[1] or target[2]
        link = urlsplit(reference)
        if link.scheme or link.netloc:
            continue
        path = Path(unquote(link.path)) if link.path else Path("FINAL_VALIDATION_REPORT.md")
        if path.is_absolute() or ".." in path.parts:
            raise rc.ClassificationError("visible report link escapes the paper folder")
        paths.add(path.as_posix())
    return paths


def visible_section_local_markdown_document_paths(raw, number):
    """Return the visible bounded local documents linked from one report section."""
    section = _numbered_section(raw, number)
    return visible_local_markdown_document_paths(
        raw[section["start_byte"]:section["end_byte_exclusive"]].decode("utf-8"))


def _has_visible_link(text, label, destination):
    return (label, destination) in visible_markdown_link_pairs(text)


def _numbered_section(raw, number):
    headings = _visible_headings(raw)
    matches = [(i, h) for i, h in enumerate(headings)
               if h["level"] == 2 and re.match(rf"^{number}\. .+", h["title"])]
    if len(matches) != 1:
        raise rc.ClassificationError("report section heading is missing or ambiguous")
    i, heading = matches[0]
    if _visible_fragment_count(raw, _heading_anchor(heading["title"])) != 1:
        raise rc.ClassificationError("report section heading anchor is ambiguous")
    end = next((h["start"] for h in headings[i+1:] if h["level"] <= 2), len(raw))
    return {"kind": "numbered_section", "number": number,
            "heading": heading["title"].split(". ", 1)[1],
            "start_byte": heading["start"], "end_byte_exclusive": end,
            "section_sha256": hashlib.sha256(raw[heading["start"]:end]).hexdigest()}


def section_target(folder, number, *, document_path="FINAL_VALIDATION_REPORT.md"):
    """Identify existing prose without inserting a link or issuing a review."""
    if type(number) is not int or not 1 <= number <= 21:
        raise rc.ClassificationError("report section number must be 1..21")
    raw = _local_snapshot(folder, document_path)
    result = {"document_ref": _pin(document_path, raw), "selector": _numbered_section(raw, number)}
    _recheck(folder, {document_path: raw})
    return result


def reader_identity(record, classification):
    return rc.digest({"section_record_sha256": record_identity(record),
                      "rendered_report_sha256": rc.digest(render_text(record, classification))})


def extract(paper, text, classification):
    headings = list(SECTION.finditer(text))
    if [int(m[1]) for m in headings] != list(range(1, 22)):
        raise rc.ClassificationError("report intake requires the complete 21-section template")
    sections = []
    for i, heading in enumerate(headings):
        number = int(heading[1])
        body = text[heading.end():headings[i + 1].start() if i + 1 < len(headings) else len(text)]
        if number == 4:
            table = rc.markdown_table(rc.display_rows(classification, {}))
            replacement = rc.replace_owned_table("## 4. Results\n" + body + "## 5. Next\n", table)
            if replacement != "## 4. Results\n" + body + "## 5. Next\n":
                raise rc.ClassificationError("intake table is not the current assessment projection")
            before, tail = body.split(rc.BEGIN)
            _, after = tail.split(rc.END)
            parts = [{"text": before}, {"ref": "result_table"}, {"text": after}]
        else:
            parts = [{"text": body}]
            # Extract actual known summaries into references, without rewriting
            # surrounding explanations or silently claiming complete ownership.
            for kind in ("annotations", "supplements"):
                for identifier, item in classification.get(kind, {}).items():
                    if item["report_home"] != number:
                        continue
                    updated = []
                    for part in parts:
                        if "text" in part and item["summary"] in part["text"]:
                            before, after = part["text"].split(item["summary"], 1)
                            updated.extend([{"text": before}, {"ref": kind, "id": identifier}, {"text": after}])
                        else: updated.append(part)
                    parts = updated
        sections.append({"number": number, "heading": heading[2], "parts": parts})
    record = {"schema": 1, "paper": paper, "preamble": text[:headings[0].start()],
        "sections": sections, "source_report_sha256": rc.digest(text),
        "review": {"state": "pending", "reviewer": "", "input_sha256": "", "evidence_refs": []}}
    record["review"]["origin"] = "not_issued"
    record["review"]["input_sha256"] = reader_identity(record, classification)
    return record


def extract_pending(paper, text, classification=None, *, navigation=None, references=None, folder=None):
    """Preserve old prose/table bytes while capturing typed report information.

    Intake cannot issue classifications or certify a historical result table.
    A canonical adoption still needs its generated table and reader review.
    """
    if (classification is None) == (navigation is None):
        raise rc.ClassificationError("pending report needs exactly one classification or navigation context")
    if navigation is not None:
        if folder is None:
            raise rc.ClassificationError("pending report navigation requires its paper folder")
        missing_map = navigation.get("source_map_ref") is None
        if navigation != pending_navigation(folder, allow_missing_source_map=missing_map) or paper != folder.name:
            raise rc.ClassificationError("pending report navigation is stale or belongs to another paper")
        if text.encode("utf-8") != _local_snapshot(folder, "FINAL_VALIDATION_REPORT.md"):
            raise rc.ClassificationError("pending report text differs from its authenticated raw input")
        # An unmapped scaffold with no references only preserves raw bytes. It
        # authenticates no heading/link visibility or mathematical statement.
        visible = (_visible_headings(text.encode("utf-8")) if not missing_map or any(
            references and references.get(i) for i in range(1, 22)) else None)
        numbers = [int(m[1]) for h in (visible or []) if h["level"] == 2
                   and (m := re.fullmatch(r"(\d+)\. .+", h["title"]))]
        if visible is not None and numbers != list(range(1, 22)):
            raise rc.ClassificationError("pending report requires 21 visible numbered sections")
    headings = list(SECTION.finditer(text))
    if [int(m[1]) for m in headings] != list(range(1, 22)):
        raise rc.ClassificationError("report intake requires the complete 21-section template")
    references = references or {}
    record = {
        "schema": 3 if navigation is not None else 2, "paper": paper, "preamble": text[:headings[0].start()],
        "source_report_sha256": rc.digest(text),
        "sections": [{
            "number": int(h[1]), "heading": h[2],
            "parts": [{"text": text[h.end():headings[i+1].start() if i+1 < len(headings) else len(text)]}],
            "references": references.get(int(h[1]), []),
        } for i, h in enumerate(headings)],
        "review": {"state": "pending", "reviewer": "", "input_sha256": "",
                   "evidence_refs": [], "origin": "not_issued"},
    }
    if navigation is not None:
        record["navigation"] = copy.deepcopy(navigation)
    record["sections"] = copy.deepcopy(record["sections"])
    record["review"]["input_sha256"] = reader_identity(record, classification)
    problems = errors(record, classification, require_review=False, folder=folder)
    if problems:
        raise rc.ClassificationError("; ".join(problems))
    return record


def prepare_canonical_from_intake(folder, classification):
    """Prepare a private pending report; adoption and issuance keep their gates.

    The caller retains the old report once at its content-addressed preimage
    path. Display labels and intentional memo homes belong to input records.
    """
    folder = Path(folder)
    snapshots = {str(p): _local_snapshot(folder, str(p)) for p in (
        PENDING_SECTION_RECORD_PATH, "audit/result_classification.json",
        "audit/paper_statement_map.json", "FINAL_VALIDATION_REPORT.md")}
    current = rc._object_from_bytes(snapshots["audit/result_classification.json"],
                                    folder / "audit/result_classification.json")
    if current != classification or classification["paper"] != folder.name or rc.shape_errors(classification):
        raise rc.ClassificationError("report preparation needs the exact current classification record")
    intake = rc._object_from_bytes(snapshots[str(PENDING_SECTION_RECORD_PATH)],
                                  folder / PENDING_SECTION_RECORD_PATH)
    if intake.get("schema") != 3:
        raise rc.ClassificationError("canonical preparation requires a schema-3 report intake")
    problems = errors(intake, require_review=False, folder=folder)
    if problems:
        raise rc.ClassificationError("report preparation intake: " + "; ".join(problems))
    old = snapshots["FINAL_VALIDATION_REPORT.md"]
    historical = f"audit/report_preimages/{hashlib.sha256(old).hexdigest()}.md"
    snapshots[historical] = _local_snapshot(folder, historical)
    if snapshots[historical] != old:
        raise rc.ClassificationError("report preparation needs its exact retained preimage")
    navigation = intake["navigation"]
    if navigation.get("intake_ref") is not None:
        relative = navigation["intake_ref"]["path"]
        snapshots[relative] = _local_snapshot(folder, relative)
        native = rc._object_from_bytes(snapshots[relative], folder / relative)
        for relative, expected in native.get("input_files", {}).items():
            if relative not in snapshots:
                snapshots[relative] = _local_snapshot(folder, relative)
            if hashlib.sha256(snapshots[relative]).hexdigest() != expected:
                raise rc.ClassificationError("report preparation input changed: " + relative)
    for link in reference_projection(intake):
        for key in ("reported_result_classification", "reported_proof_relationship"):
            if key in link:
                relative = _report_evidence_path(link[key]["evidence"]["document_ref"])
                if relative not in snapshots:
                    snapshots[relative] = _local_snapshot(folder, relative)
        if link.get("form") == "existing_section_heading":
            relative = link["target"]["document_ref"]["path"]
            if relative not in snapshots:
                snapshots[relative] = _local_snapshot(folder, relative)
        target = urlsplit(link.get("memo_ref", ""))
        if target.path and not target.scheme and not target.netloc:
            relative = unquote(target.path)
            if relative not in snapshots:
                snapshots[relative] = _local_snapshot(folder, relative)
        for finding in link.get("reported_finding_links", []):
            relative = finding["finding_ref"]["path"]
            if relative not in snapshots:
                snapshots[relative] = _local_snapshot(folder, relative)
    text = rc.replace_owned_table(with_summary_heading(old.decode("utf-8")),
        rc.markdown_table(rc.display_rows(classification, {})), initialize=True)
    record = extract(folder.name, text, classification)
    record["schema"] = 4
    record["source_map_ref"] = copy.deepcopy(navigation["source_map_ref"])
    source = rc._object_from_bytes(snapshots["audit/paper_statement_map.json"],
                                  folder / "audit/paper_statement_map.json")
    for section, original in zip(record["sections"], intake["sections"]):
        section["references"] = copy.deepcopy(original["references"])
        reported_rows = []
        for link in section["references"]:
            reported = [link[key] for key in ("reported_result_classification", "reported_proof_relationship") if key in link]
            for value in reported:
                if value["evidence"]["document_ref"]["path"] == "FINAL_VALIDATION_REPORT.md":
                    value["evidence"]["document_ref"] = _pin(historical, old)
            if link.get("form") == "existing_section_heading":
                target = link["target"]
                if target["document_ref"]["path"] == "FINAL_VALIDATION_REPORT.md":
                    raw, path = (old, historical) if reported else (text.encode("utf-8"), "FINAL_VALIDATION_REPORT.md")
                    link["target"] = {"document_ref": _pin(path, raw),
                                      "selector": _numbered_section(raw, target["selector"]["number"])}
            result = link.get("reported_result_classification", {})
            unassessed = _unassessed_source_items(link, classification)
            if (section["number"] == 4 and (_unselected_gap_reference(link, classification) or unassessed)):
                span = result["evidence"]["selector"]
                report_raw = snapshots[result["evidence"]["document_ref"]["path"]]
                row = {"reference_id": link["id"],
                       "row": report_raw[span["start_byte"]:span["end_byte_exclusive"]].decode("utf-8")}
                if unassessed:
                    row["unassessed_source_item_ids"] = unassessed
                    row["unassessed_source_labels"] = _unassessed_display_labels(
                        _source_display_labels(source, unassessed), link, row["row"], unassessed)
                reported_rows.append(row)
        if section["number"] == 4:
            table = next(part for part in section["parts"] if part.get("ref") == "result_table")
            table["reported_rows"] = reported_rows
    text = render_text(record, classification)
    record["source_report_sha256"] = rc.digest(text)
    for section in record["sections"]:
        for link in section["references"]:
            if link.get("form") == "existing_section_heading" and link["target"]["document_ref"]["path"] == "FINAL_VALIDATION_REPORT.md":
                link["target"] = {"document_ref": _pin("FINAL_VALIDATION_REPORT.md", text.encode("utf-8")),
                                  "selector": _numbered_section(text.encode("utf-8"), link["target"]["selector"]["number"])}
    record["review"]["input_sha256"] = reader_identity(record, classification)
    problems = reader_material_errors(folder, record, classification, report_bytes=text.encode("utf-8"))
    if problems:
        raise rc.ClassificationError("prepared report: " + "; ".join(problems))
    _recheck(folder, snapshots)
    return record, text


def _report_evidence_path(reference):
    """A historical report is an exact retained preimage, never another memo."""
    path = reference["path"]
    if path != "FINAL_VALIDATION_REPORT.md" and path != f"audit/report_preimages/{reference['sha256']}.md":
        raise rc.ClassificationError("report evidence requires the current report or its content-addressed preimage")
    return path


def reference_errors(record, classification=None, *, schema=None, folder=None):
    import jsonschema

    if schema is None:
        schema = rc.read_object(rc.ROOT / "config/report_sections.schema.json")
    validator = jsonschema.Draft7Validator({**schema["definitions"]["reference"],
                                           "definitions": schema["definitions"]})
    navigation = record.get("navigation")
    if "source_map_ref" in record:
        if record["schema"] not in (2, 4) or classification is None or folder is None:
            return ("canonical source coordinates need their classification and paper folder",)
        navigation = _canonical_map_context(folder, record)
    source_ids = (set(navigation["source_item_ids"]) if navigation is not None
                  else {c["source_item_id"] for c in classification["components"].values()})
    classification = classification or {}
    problems, seen = [], set()

    def whole_item_exceeds_coordinate(coordinate):
        selected = set(coordinate["clause_ids"])
        if not selected:
            return False  # An item-level coordinate does not restrict clauses.
        declared = (navigation or {}).get("coordinates_by_item", {}).get(
            coordinate["source_item_id"], {}).get("clause_ids", [])
        return selected != set(declared)

    for section in record["sections"]:
        for link in section.get("references", []):
            shape = list(validator.iter_errors(link))
            if shape:
                problems.append("invalid typed report reference: " + shape[0].message)
                continue
            if link["id"] in seen:
                problems.append("duplicate report reference identity")
            seen.add(link["id"])
            conditions = link.get("reported_conditions", [])
            if len({c["id"] for c in conditions}) != len(conditions):
                problems.append("duplicate condition identity within report reference")
            edits = link.get("reported_proof_change", {}).get("reported_edits", [])
            if len({edit["id"] for edit in edits}) != len(edits):
                problems.append("duplicate proof edit identity within report reference")
            reported = link.get("reported_result_classification")
            if reported:
                span = reported["evidence"]["selector"]
                expected_section = span.get("section_number", 4)
                if section["number"] != expected_section:
                    problems.append("reported result classification belongs only to result-summary section 4"
                                    if "presentation" not in span else
                                    "reported result classification belongs to its recorded evidence section")
                if reported["source_scope"] == "selected_clauses" and any(
                        not coordinate["clause_ids"] for coordinate in link.get("affected_coordinates", [])):
                    problems.append("reported selected-clause classification needs explicit clauses for every item")
                if reported["source_scope"] == "whole_items" and any(
                        whole_item_exceeds_coordinate(coordinate) for coordinate in link.get("affected_coordinates", [])):
                    problems.append("whole-item reported result classification exceeds its report coordinate")
            relationship = link.get("reported_proof_relationship")
            if relationship:
                scopes = relationship["source_scope"]
                coordinates = {c["source_item_id"]: c for c in link.get("affected_coordinates", [])}
                if len({s["source_item_id"] for s in scopes}) != len(scopes):
                    problems.append("reported proof relationship repeats a source-item scope")
                for scope in scopes:
                    coordinate = coordinates.get(scope["source_item_id"])
                    if scope["source_item_id"] not in link["source_item_ids"] or coordinate is None:
                        problems.append("reported proof relationship scope exceeds its explicit reference coordinates")
                    elif scope["clause_scope"] == "whole_item":
                        declared = (navigation or {}).get("coordinates_by_item", {}).get(
                            scope["source_item_id"], {}).get("clause_ids", [])
                        if set(scope["clause_ids"]) != set(declared):
                            problems.append("whole-item reported proof relationship needs all declared source clauses")
                        if whole_item_exceeds_coordinate(coordinate):
                            problems.append("whole-item reported proof relationship exceeds its report coordinate")
                    elif scope["clause_scope"] == "unspecified" and whole_item_exceeds_coordinate(coordinate):
                        problems.append("unspecified reported proof scope cannot fit a selected-clause reference")
                    elif not set(scope["clause_ids"]) <= set(coordinate["clause_ids"]):
                        problems.append("reported proof relationship scope exceeds its explicit reference coordinates")
            for finding in link.get("reported_finding_links", []):
                if not set(finding["source_item_ids"]) <= set(link["source_item_ids"]):
                    problems.append("finding link names a source outside its report reference")
                coordinates = {c["source_item_id"]: c for c in link.get("affected_coordinates", [])}
                for scope in finding.get("source_scopes", []):
                    coordinate = coordinates.get(scope["source_item_id"])
                    if coordinate is None or not set(scope["clause_ids"]) <= set(coordinate["clause_ids"]):
                        problems.append("finding link clause scope exceeds its report reference")
                    elif not scope["clause_ids"] and coordinate["clause_ids"]:
                        problems.append("whole-item finding link needs an item-level report coordinate")
                if finding.get("source_scopes") is not None and (
                    len({s["source_item_id"] for s in finding["source_scopes"]}) != len(finding["source_scopes"])
                    or {s["source_item_id"] for s in finding["source_scopes"]} != set(finding["source_item_ids"])
                ):
                    problems.append("finding link scope must identify every affected item exactly once")
            if (not set(link["source_item_ids"]) <= source_ids
                or not set(link["supplement_ids"]) <= set(classification.get("supplements", {}))
                or not set(link["annotation_ids"]) <= set(classification.get("annotations", {}))):
                problems.append("report reference has an unknown affected owner")
            if not any((link["source_item_ids"], link["supplement_ids"], link["annotation_ids"])):
                if (navigation is None or navigation.get("source_map_ref") is not None
                    or link.get("form") != "existing_section_heading" or link["visibility"] != "private"):
                    problems.append("report reference needs explicit affected owners or private unmapped report context")
            if link.get("form"):
                if navigation is None:
                    problems.append("coordinate report references require a versioned source-map context")
                    continue
                coordinates = link["affected_coordinates"]
                if link["form"] == "existing_section_heading":
                    selector = link["target"]["selector"]
                    if any(type(selector[k]) is not int for k in ("number", "start_byte", "end_byte_exclusive")):
                        problems.append("report section selector requires actual integer coordinates")
                if (len({c["source_item_id"] for c in coordinates}) != len(coordinates)
                    or {c["source_item_id"] for c in coordinates} != set(link["source_item_ids"])):
                    problems.append("report coordinates must identify each affected source item exactly once")
                for coordinate in coordinates:
                    declared = navigation["coordinates_by_item"].get(coordinate["source_item_id"], {})
                    if not set(coordinate["clause_ids"]) <= set(declared.get("clause_ids", [])):
                        problems.append("report clause does not belong to its source item")
                    if not set(coordinate["lean_declarations"]) <= set(declared.get("lean_declarations", []) + declared.get("support_lean_declarations", [])):
                        problems.append("report Lean name does not belong to its source item")
                    if (bool(coordinate["clause_ids"]) != (coordinate["clause_scope"] == "declared")
                        or bool(coordinate["lean_declarations"]) != (coordinate["lean_scope"] == "declared")):
                        problems.append("report coordinate presence differs from its explicit scope state")
                scope = link["reported_scope"]
                if scope is not None and (link["kind"] != "scope_boundary"
                        or not set(scope["included_source_item_ids"]) <= set(link["source_item_ids"])):
                    problems.append("reported scope must belong to its affected scope-boundary owners")
            if link.get("form") != "existing_section_heading":
                if public_memo_errors(link["memo_ref"]):
                    problems.append("report reference must use a bounded document link")
                body = render_text({**record, "preamble": "", "sections": [section]}, classification)
                reported = link.get("reported_result_classification") or link.get("reported_proof_relationship")
                if reported and reported["evidence"]["document_ref"]["path"] != "FINAL_VALIDATION_REPORT.md":
                    if folder is None:
                        problems.append("historical report links need their retained paper folder")
                        continue
                    evidence = reported["evidence"]
                    raw = _local_snapshot(folder, _report_evidence_path(evidence["document_ref"]))
                    span = evidence["selector"]
                    if hashlib.sha256(raw).hexdigest() != evidence["document_ref"]["sha256"]:
                        problems.append("historical report preimage changed")
                    body = raw[span["start_byte"]:span["end_byte_exclusive"]].decode("utf-8")
                if not _has_visible_link(body, link["label"], link["memo_ref"]):
                    problems.append("typed report reference has no matching visible link in its section")
    if record.get("schema") == 4 and navigation is not None:
        for section in record["sections"]:
            for part in section["parts"]:
                for row in part.get("reported_rows", []):
                    if "unassessed_source_item_ids" in row:
                        link = next(link for link in section["references"] if link["id"] == row["reference_id"])
                        expected = _unassessed_display_labels(navigation["source_labels_by_item"],
                            link, row["row"], row["unassessed_source_item_ids"])
                        if row.get("unassessed_source_labels") != expected:
                            problems.append("unassessed source display labels differ from the pinned source map")
    return tuple(problems)


def reference_projection(record, *, public=False):
    """Query link metadata. Filtering this list does not redact report prose."""
    return [{"section": s["number"], **link} for s in record["sections"]
            for link in s.get("references", [])
            if not public or link["visibility"] == "public"]


def _finding_document_errors(folder, record, link, snapshots, *, schemas=None):
    """Check literal Git-document identities and optional native map membership."""
    problems = []

    def snapshot(relative):
        if not isinstance(relative, str):
            raise rc.ClassificationError("finding link needs a literal document path")
        parts = relative.split("/")
        if any(folder.joinpath(*parts[:i]).is_symlink() for i in range(1, len(parts) + 1)):
            raise rc.ClassificationError("finding link needs literal retained files, not symlinks")
        if relative not in snapshots:
            snapshots[relative] = _local_snapshot(folder, relative)
        return snapshots[relative]

    for finding in link.get("reported_finding_links", []):
        pin = finding["finding_ref"]
        if pin["path"] == "audit/result_classification_intake.json":
            from scripts import result_classification_intake as intake

            if "navigation" in record and pin["sha256"] != record["navigation"]["intake_ref"]["sha256"]:
                problems.append("finding link differs from the report's exact pending intake")
                continue
            raw = snapshot(pin["path"])
            if hashlib.sha256(raw).hexdigest() != pin["sha256"]:
                problems.append("finding link record changed")
                continue
            payload = rc._object_from_bytes(raw, folder / pin["path"])
            owner_errors = intake.errors(folder, payload, schemas=schemas)
            if owner_errors or payload.get("schema") != 2:
                problems.append("finding link needs a valid same-paper schema-2 pending intake")
                continue
            match = re.fullmatch(r"/findings/(0|[1-9][0-9]*)", pin["origin_pointer"])
            index = int(match[1]) if match else -1
            if index < 0 or index >= len(payload["findings"]):
                problems.append("finding link pointer does not identify a native intake finding")
                continue
            native = payload["findings"][index]
            if native["id"] != pin["native_id"]:
                problems.append("finding link native ID differs from its exact pointer")
                continue
            if native["clause_scope"] == "whole_items":
                allowed_items = {sid for scope in native["affected_scopes"]
                                 for sid in scope["source_item_ids"]}
                for scope in finding["source_scopes"]:
                    if scope["source_item_id"] not in allowed_items or scope["clause_ids"]:
                        problems.append("whole-item finding link exceeds its exact native intake finding")
                continue
            if native["clause_scope"] != "selected_clauses":
                problems.append("pending finding link has an unknown clause scope")
                continue
            declared = intake.source_clause_ids(rc._object_from_bytes(
                snapshot("audit/paper_statement_map.json"), folder / "audit/paper_statement_map.json"))
            allowed = {}
            for scope in native["affected_scopes"]:
                for sid in scope["source_item_ids"]:
                    allowed.setdefault(sid, set()).update(set(scope["clause_ids"]) & declared.get(sid, set()))
            for scope in finding["source_scopes"]:
                if (not scope["clause_ids"] or
                    not set(scope["clause_ids"]) <= allowed.get(scope["source_item_id"], set())):
                    problems.append("finding link scope exceeds its exact native intake finding")
            continue
        if pin["path"] != "audit/source_proof_fidelity.json":
            problems.append("finding link must identify the existing source-fidelity owner")
            continue
        raw = snapshot(pin["path"])
        if hashlib.sha256(raw).hexdigest() != pin["sha256"]:
            problems.append("finding link record changed")
            continue
        fidelity = rc._object_from_bytes(raw, folder / pin["path"])
        defects = fidelity.get("defects")
        if (type(fidelity.get("schema")) is not int or fidelity["schema"] not in (1, 2)
            or fidelity.get("paper") != record["paper"] or not isinstance(defects, list)):
            problems.append("finding link requires a same-paper schema-1 or schema-2 fidelity container")
            continue
        match = re.fullmatch(r"/(defects|checked_proof_steps|model_conventions)/(0|[1-9][0-9]*)",
                             pin["origin_pointer"])
        family, index = (match[1], int(match[2])) if match else (None, -1)
        entries = fidelity.get(family)
        if (not isinstance(entries, list) or index < 0 or index >= len(entries)
            or not isinstance(entries[index], dict)):
            problems.append("finding link pointer does not identify a native fidelity finding")
            continue
        native_id = entries[index].get("id")
        if not isinstance(native_id, str) or native_id.strip() != pin["native_id"] or not native_id.strip():
            problems.append("finding link native ID differs from its exact pointer")
            continue
        declared_field = {"source_map_declared_defect_ids": ("defects", "source_defect_ids"),
                          "source_map_declared_model_convention_ids": ("model_conventions", "model_convention_ids")}
        if finding["source_binding"] in declared_field:
            expected_family, map_field = declared_field[finding["source_binding"]]
            if family != expected_family:
                problems.append("finding source binding differs from its native fidelity role")
                continue
            map_ref = record.get("navigation", record).get("source_map_ref")
            if map_ref is None:
                problems.append("finding source binding needs an actual source map")
                continue
            map_raw = snapshot(map_ref["path"])
            if hashlib.sha256(map_raw).hexdigest() != map_ref["sha256"]:
                problems.append("finding source map changed")
                continue
            source = rc._object_from_bytes(map_raw, folder / map_ref["path"])
            items = source.get("items")
            if not isinstance(items, dict):
                problems.append("finding source binding needs native map items")
                continue
            occurrences = sum(isinstance(d, dict) and isinstance(d.get("id"), str)
                              and d["id"].strip() == pin["native_id"] for d in entries)
            if occurrences != 1:
                problems.append("finding source binding cannot resolve an ambiguous native ID")
            for sid in finding["source_item_ids"]:
                item = items.get(sid)
                ids = item.get(map_field) if isinstance(item, dict) else None
                malformed_conventions = (map_field == "model_convention_ids" and isinstance(ids, list)
                    and (any(not isinstance(identifier, str) or not identifier.strip() for identifier in ids)
                         or len(set(identifier for identifier in ids if isinstance(identifier, str))) != len(ids)))
                if not isinstance(ids, list) or malformed_conventions or pin["native_id"] not in ids:
                    problems.append("finding does not belong to its declared native source item")
    return tuple(problems)


def reference_document_errors(folder, record, *, schemas=None, report_bytes=None):
    problems, snapshots = [], {}
    if report_bytes is not None:
        if not isinstance(report_bytes, bytes):
            return ("candidate report must supply exact UTF-8 bytes",)
        snapshots["FINAL_VALIDATION_REPORT.md"] = report_bytes
    try:
        for link in reference_projection(record):
            problems.extend(_finding_document_errors(folder, record, link, snapshots, schemas=schemas))
            if link.get("form") == "existing_section_heading":
                pin = link["target"]["document_ref"]
                relative = pin["path"]
                expected = pin["sha256"]
                fragment = None
            else:
                if public_memo_errors(link["memo_ref"]):
                    problems.append("report reference must use a bounded document link")
                    continue
                target = urlsplit(link["memo_ref"])
                if target.scheme or target.netloc:
                    relative, expected, fragment = None, None, None
                else:
                    relative = unquote(target.path) or "FINAL_VALIDATION_REPORT.md"
                    expected = link["memo_sha256"]
                    fragment = unquote(target.fragment)
            if relative is not None:
                if relative not in snapshots:
                    snapshots[relative] = _local_snapshot(folder, relative)
                raw = snapshots[relative]
                if expected != hashlib.sha256(raw).hexdigest():
                    problems.append("typed report reference document changed")
            reported = link.get("reported_result_classification")
            if reported:
                evidence = reported["evidence"]
                ref, span = evidence["document_ref"], evidence["selector"]
                _report_evidence_path(ref)
                if ref["path"] not in snapshots:
                    snapshots[ref["path"]] = _local_snapshot(folder, ref["path"])
                report_raw = snapshots[ref["path"]]
                section = _numbered_section(report_raw, span.get("section_number", 4))
                start, end = span["start_byte"], span["end_byte_exclusive"]
                visible = (_reported_proof_paragraph_visible if span.get("presentation") == "prose_paragraph"
                           else _reported_result_row_visible)
                if (type(start) is not int or type(end) is not int
                        or not section["start_byte"] <= start < end <= section["end_byte_exclusive"]
                        or ref["sha256"] != hashlib.sha256(report_raw).hexdigest()
                        or span["span_sha256"] != hashlib.sha256(report_raw[start:end]).hexdigest()
                        or not visible(report_raw, start, end)):
                    problems.append("reported result classification evidence differs from its exact report span")
            relationship = link.get("reported_proof_relationship")
            if relationship:
                ref, span = relationship["evidence"]["document_ref"], relationship["evidence"]["selector"]
                _report_evidence_path(ref)
                if ref["path"] not in snapshots:
                    snapshots[ref["path"]] = _local_snapshot(folder, ref["path"])
                report_raw = snapshots[ref["path"]]
                start, end = span["start_byte"], span["end_byte_exclusive"]
                section = _numbered_section(report_raw, link["section"])
                if (type(start) is not int or type(end) is not int
                        or not section["start_byte"] <= start < end <= section["end_byte_exclusive"]
                        or ref["sha256"] != hashlib.sha256(report_raw).hexdigest()
                        or span["span_sha256"] != hashlib.sha256(report_raw[start:end]).hexdigest()
                        or not _reported_proof_paragraph_visible(report_raw, start, end)):
                    problems.append("reported proof relationship evidence differs from its exact report section paragraph")
            if link.get("form") == "existing_section_heading":
                if link["target"]["selector"] != _numbered_section(raw, link["target"]["selector"]["number"]):
                    problems.append("typed report section target changed or has the wrong byte span")
            elif fragment:
                matches = _visible_fragment_count(raw, fragment)
                if matches != 1:
                    problems.append("typed report reference heading is missing or ambiguous")
        _recheck(folder, {p: raw for p, raw in snapshots.items()
                          if report_bytes is None or p != "FINAL_VALIDATION_REPORT.md"})
    except (OSError, ValueError, TypeError, KeyError) as exc:
        problems.append("typed report document: " + str(exc))
    return tuple(problems)


def _canonical_source_digest_errors(record, classification):
    if "source_map_ref" in record and record["source_report_sha256"] != rc.digest(render_text(record, classification)):
        return ("canonical report source digest differs from its rendered bytes",)
    return ()


def errors(record, classification=None, *, require_review=True, folder=None, schemas=None):
    result = []
    try:
        version = record["schema"]
        fields = {"schema", "paper", "preamble", "sections", "source_report_sha256", "review"}
        if version in (2, 4) and "source_map_ref" in record:
            fields.add("source_map_ref")
        if version == 3:
            fields.add("navigation")
        if set(record) != fields or type(version) is not int or version not in {1, 2, 3, 4}:
            return ("invalid structured report record",)
        if schemas is not None and (version != 3 or require_review):
            return ("captured schemas are supported only for pending navigation validation",)
        captured_schema = None
        if version == 3:
            import jsonschema

            schema_path = rc.ROOT / "config/report_sections.schema.json"
            schema = rc.read_object(schema_path) if schemas is None else schemas[schema_path]
            captured_schema = schema if schemas is not None else None
            validator = jsonschema.Draft7Validator({**schema["definitions"]["pending_navigation"],
                                                   "definitions": schema["definitions"]})
            shape = list(validator.iter_errors(record["navigation"]))
            if shape:
                return ("invalid pending report navigation: " + shape[0].message,)
            if classification is not None:
                return ("pending navigation cannot be mixed with a classification context",)
            if require_review:
                return ("pending navigation cannot grant reviewed or canonical report adoption",)
            if folder is None:
                return ("pending report navigation requires its paper folder",)
            if (not isinstance(record["preamble"], str) or not isinstance(record["sections"], list)
                or any(type(s["number"]) is not int or not isinstance(s["heading"], str) for s in record["sections"])):
                return ("invalid pending report section types",)
            if record["navigation"] != pending_navigation(folder, schemas=schemas, allow_missing_source_map=record["navigation"].get("source_map_ref") is None) or record["paper"] != folder.name:
                return ("pending report navigation is stale or belongs to another paper",)
            if (record["review"]["state"] != "pending" or record["review"]["origin"] != "not_issued"
                or record["review"]["reviewer"] or record["review"]["evidence_refs"]):
                result.append("pending navigation cannot claim an issued reader review")
            if (not isinstance(record["review"]["reviewer"], str)
                or not isinstance(record["review"]["evidence_refs"], list)):
                result.append("invalid pending reader field types")
            raw = _local_snapshot(folder, "FINAL_VALIDATION_REPORT.md")
            if (render_text(record, None).encode("utf-8") != raw
                or record["source_report_sha256"] != rc.digest(raw.decode("utf-8"))):
                result.append("pending report differs from its authenticated raw input")
        elif classification is None:
            return ("reviewed report format requires its actual classification context",)
        if version != 3 and record["paper"] != classification["paper"]:
            result.append("report and relationship records belong to different papers")
        if version != 3:
            result.extend(_canonical_source_digest_errors(record, classification))
        if [s["number"] for s in record["sections"]] != list(range(1, 22)):
            result.append("structured report must preserve all 21 sections")
        for s in record["sections"]:
            fields = {"number", "heading", "parts"} | ({"references"} if version >= 2 else set())
            if set(s) != fields or not s["heading"]:
                result.append("invalid section record")
            for part in s["parts"]:
                if set(part) == {"text"} and isinstance(part["text"], str): continue
                if version == 3:
                    result.append("pending navigation preserves raw text; generated references need classification owners")
                    continue
                if part.get("ref") == "result_table" and s["number"] == 4:
                    result_table_rows(record, classification)
                    continue
                if set(part) == {"ref", "id"} and part["ref"] in {"annotations", "supplements"}:
                    item = classification[part["ref"]][part["id"]]
                    if item["report_home"] == s["number"]: continue
                result.append("unresolved or misplaced structured section reference")
        review = record["review"]
        required = {"state", "reviewer", "input_sha256", "evidence_refs", "origin"}
        managed = {"issuance_ref", "visible_input_sha256", "task_ref"}
        if not required <= set(review) or set(review) - required - managed:
            result.append("invalid full-report reader record")
        if review.get("origin") not in {"not_issued", "legacy_import", "human", "llm"}:
            result.append("unknown full-report reader origin")
        if review["input_sha256"] != reader_identity(record, classification): result.append("section-text review is stale")
        if require_review and (review["state"] != "accepted" or not review["reviewer"] or not review["evidence_refs"]):
            result.append("section text requires a scoped reader review")
        if require_review and review.get("origin") == "not_issued":
            result.append("full-report reader review has not been issued")
        if review.get("origin") == "llm":
            try:
                from scripts.presentation_audit import complete_report_review_candidate
                if folder is None or "task_ref" not in review or folder.parent.name != "papers" or folder.name != record["paper"]:
                    raise rc.ClassificationError("managed full-report reader needs its task reference and matching paper folder")
                expected = complete_report_review_candidate(folder.parent.parent, classification, review["task_ref"],
                    review["issuance_ref"], require_production=require_review)
                if review != expected or expected["input_sha256"] != reader_identity(record, classification):
                    result.append("full-report reader differs from its managed output")
            except (OSError, ValueError, TypeError, KeyError) as exc:
                result.append(f"full-report managed reader issuance: {exc}")
        elif managed & set(review):
            result.append("legacy/human reader must not claim fresh LLM issuance")
        tables = sum(p.get("ref") == "result_table" for s in record["sections"] for p in s["parts"])
        if tables != 1 and (require_review or record["schema"] == 1):
            result.append("one generated result table is required")
        if tables > 1:
            result.append("multiple generated result tables are invalid")
        if version >= 2:
            result.extend(reference_errors(record, classification, schema=captured_schema, folder=folder))
        if version == 3:
            result.extend(reference_document_errors(folder, record, schemas=schemas))
            # Recheck the whole explicit navigation after checking all targets.
            if record["navigation"] != pending_navigation(folder, schemas=schemas, allow_missing_source_map=record["navigation"].get("source_map_ref") is None):
                result.append("pending report inputs changed during target validation")
        for kind in ("annotations", "supplements"):
            for identifier in (classification or {}).get(kind, {}):
                count = sum(p == {"ref": kind, "id": identifier} for s in record["sections"] for p in s["parts"])
                if count != 1 and (require_review or record["schema"] == 1):
                    result.append("each owned annotation/extension needs exactly one section reference")
    except (OSError, TypeError, KeyError, ValueError) as exc:
        result.append(str(exc))
    return tuple(result)


def pending_snapshot_errors(folder, record, *, captured=None):
    """Validate pending report bytes using the existing owner and captured inputs."""
    if captured is None:
        return errors(record, require_review=False, folder=folder)
    import json
    import tempfile

    root = folder.resolve().parents[1]
    frozen = {path.resolve(): raw for path, raw in captured.items()}
    schemas = {}
    for path, raw in frozen.items():
        if path.parent == rc.ROOT / "config" and path.name.endswith(".schema.json") and isinstance(raw, bytes):
            schemas[path] = rc._object_from_bytes(raw, path)
    schema_path = rc.ROOT / "config/report_sections.schema.json"
    if schema_path not in schemas:
        return ("captured pending report schema is missing",)
    try:
        extra = set()
        intake_path = folder / "audit/result_classification_intake.json"
        intake_raw = frozen.get(intake_path.resolve())
        if isinstance(intake_raw, bytes):
            intake = json.loads(intake_raw)
            extra = {(root / ref["path"]).resolve() for ref in intake.get("evidence_refs", [])}
        with tempfile.TemporaryDirectory(prefix="econcs-report-snapshot-") as temporary:
            snapshot_root = Path(temporary)
            snapshot_folder = snapshot_root / "papers" / folder.name
            snapshot_folder.mkdir(parents=True)
            for path, raw in frozen.items():
                if isinstance(raw, bytes) and path.is_relative_to(root) and (
                        path.is_relative_to(folder.resolve()) or path in extra):
                    destination = snapshot_root / path.relative_to(root)
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    destination.write_bytes(raw)
            return errors(record, require_review=False, folder=snapshot_folder, schemas=schemas)
    except (OSError, ValueError, KeyError, TypeError) as error:
        return ("captured pending report: " + str(error),)


def render(record, classification=None, *, require_review=True, public=False, folder=None):
    """Render private prose, or fail closed for explicitly public rendering.

    Public release remains owned by the release pipeline. Private sections
    need a separately reviewed public rewrite, never metadata-only filtering.
    """
    if public and any(link["visibility"] == "private" for link in reference_projection(record)):
        raise rc.ClassificationError("public report needs a reviewed rewrite of private references and prose")
    if public and record.get("schema") == 3:
        raise rc.ClassificationError("pending navigation cannot certify a public report")
    problems = errors(record, classification, require_review=require_review, folder=folder)
    if require_review and record.get("schema") != 3:
        problems += rc._record_consistency_errors(classification)
    if problems: raise rc.ClassificationError("; ".join(problems))
    text = render_text(record, classification)
    return with_summary_heading(text) if public else text


def reader_material_errors(folder, record, classification, *, report_bytes=None, schemas=None):
    """Check canonical reader inputs without consuming a previous reader answer."""
    problems = []
    try:
        version = record["schema"]
        if type(version) is not int or version not in {1, 2, 4} or record["paper"] != classification["paper"]:
            return ("reader material needs the matching canonical report format",)
        fields = {"schema", "paper", "preamble", "sections", "source_report_sha256", "review"}
        if version in (2, 4) and "source_map_ref" in record:
            fields.add("source_map_ref")
        if set(record) != fields:
            return ("invalid canonical report material fields",)
        if [s["number"] for s in record["sections"]] != list(range(1, 22)):
            problems.append("reader material must preserve all 21 sections")
        counts = {("result_table", None): 0}
        counts.update({(kind, identifier): 0 for kind in ("supplements", "annotations")
                       for identifier in classification[kind]})
        for section in record["sections"]:
            fields = {"number", "heading", "parts"} | ({"references"} if version in (2, 4) else set())
            if set(section) != fields or not isinstance(section["heading"], str) or not section["heading"]:
                problems.append("invalid reader section structure")
            for part in section["parts"]:
                if set(part) == {"text"} and isinstance(part["text"], str):
                    continue
                key = (part.get("ref"), part.get("id"))
                expected_home = (4 if key == ("result_table", None) else
                                 classification.get(key[0], {}).get(key[1], {}).get("report_home"))
                if key not in counts or expected_home != section["number"] or set(part) != (
                    ({"ref", "reported_rows"} if "reported_rows" in part else {"ref"})
                    if key == ("result_table", None) else {"ref", "id"}):
                    problems.append("unresolved or misplaced reader section part")
                else:
                    counts[key] += 1
        result_table_rows(record, classification)
        if any(count != 1 for count in counts.values()):
            problems.append("reader material needs exactly one generated table and each owned note")
        if version in (2, 4):
            schema = schemas[rc.ROOT / "config/report_sections.schema.json"] if schemas is not None else None
            problems.extend(reference_errors(record, classification, folder=folder, schema=schema))
        problems.extend(reference_document_errors(folder, record, report_bytes=report_bytes, schemas=schemas))
        expected = (_local_snapshot(folder, "FINAL_VALIDATION_REPORT.md")
                    if report_bytes is None else report_bytes)
        if render_text(record, classification).encode("utf-8") != expected:
            problems.append("reader report differs from its canonical section projection")
        problems.extend(_canonical_source_digest_errors(record, classification))
    except (OSError, ValueError, TypeError, KeyError) as exc:
        problems.append("reader report material: " + str(exc))
    return tuple(problems)


def document_errors(folder, classification):
    """Validate canonical v2 prose after its caller authenticates the basis."""
    path = folder / SECTION_RECORD_PATH
    if not path.is_file():
        return ("canonical v2 report needs a reviewed full section record",)
    try:
        record = rc.read_object(path)
        problems = errors(record, classification, folder=folder)
        problems += reference_document_errors(folder, record)
        if problems:
            return problems
        if render_text(record, classification) != (folder / "FINAL_VALIDATION_REPORT.md").read_text():
            return ("canonical report differs from its reviewed JSON projection",)
        return ()
    except (OSError, ValueError, TypeError) as exc:
        return (f"canonical structured report: {exc}",)


def pending_document_errors(folder):
    """Check a private intake record without granting canonical adoption."""
    path = folder / PENDING_SECTION_RECORD_PATH
    if not path.exists():
        return ("pending report-section intake is missing",)
    try:
        raw = _local_snapshot(folder, PENDING_SECTION_RECORD_PATH.as_posix())
        record = rc._object_from_bytes(raw, path)
        if record.get("schema") != 3:
            return ("report-section intake requires explicit pending navigation",)
        problems = errors(record, require_review=False, folder=folder)
        _recheck(folder, {PENDING_SECTION_RECORD_PATH.as_posix(): raw})
        return problems
    except (OSError, ValueError, TypeError) as exc:
        return (f"pending structured report: {exc}",)


def render_text(record, classification=None):
    """Internal projection used both for rendering and exact reader identity."""
    out = [record["preamble"]]
    for s in record["sections"]:
        out.append(f"## {s['number']}. {s['heading']}\n")
        for p in s["parts"]:
            if "text" in p: out.append(p["text"])
            elif p["ref"] == "result_table":
                # Use the full record: fragment rendering also needs its typed references.
                out.append(rc.BEGIN + "\n" + rc.markdown_table(result_table_rows(record, classification)) + "\n" + rc.END)
            else: out.append(classification[p["ref"]][p["id"]]["summary"])
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path, required=True)
    parser.add_argument("--classification", type=Path, required=True)
    parser.add_argument("--paper-folder", type=Path,
                        help="current paper folder for versioned source coordinates and retained references")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    record, classification = rc.read_object(args.record), rc.read_object(args.classification)
    text = with_summary_heading(render(record, classification, folder=args.paper_folder))
    if args.output:
        with args.output.open("x") as handle: handle.write(text)
    else: print(text, end="")
    return 0


if __name__ == "__main__": raise SystemExit(main())

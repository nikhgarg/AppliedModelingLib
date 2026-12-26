#!/usr/bin/env python3
"""Portable report-reader workers through classification and managed issuance.

Tasks and outputs remain non-accepting. The exporter copies frozen owner bytes;
the worker records independent observations without changing paper records.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import mimetypes
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import judge_issuance as issuance
from scripts import result_classification as rc
from scripts import result_classification_v2 as owner
from scripts import scoped_audit as transport

PROMPT = "templates/PRESENTATION_AUDIT_PROMPT.md"
SCHEMA = "config/presentation_audit.schema.json"
SHARED_SCHEMA = "config/audit_learning_observation.schema.json"
FORMAT = "portable-presentation-worker-v1"
UNPINNED_MAP = object()
NO_PROPOSAL = object()


def task_material_identity(material, assets, source_map_ref=UNPINNED_MAP, proposal_ref=NO_PROPOSAL):
    basis = {"owner_material_identity_sha256": material["material_identity_sha256"],
        "prompt_sha256": transport.sha(assets["PROMPT.md"]),
        "response_schema_sha256": transport.sha(assets["schemas/presentation_audit.schema.json"]),
        "observation_schema_sha256": transport.sha(assets["schemas/audit_learning_observation.schema.json"])}
    if source_map_ref is not UNPINNED_MAP:
        basis["source_map_ref"] = source_map_ref
    if proposal_ref is not NO_PROPOSAL:
        basis["proposal_ref"] = proposal_ref
    return issuance.digest(basis)


def load_json(path):
    """Reject ambiguous JSON object keys before interpreting selectors."""
    return issuance._presentation_response(Path(path).read_bytes().decode("utf-8"))


def source_map_ref(root, paper, component_scopes):
    relative = f"papers/{paper}/audit/paper_statement_map.json"
    path = Path(root) / relative
    if path.is_symlink():
        raise issuance.JudgeIssuanceError("canonical source map must be a regular retained file")
    if not path.exists():
        return None
    if not path.is_file():
        raise issuance.JudgeIssuanceError("canonical source map must be a regular retained file")
    path = issuance._bounded_file(Path(root), relative, label="canonical source map")
    from scripts.result_classification_intake import source_clause_ids

    raw = path.read_bytes()
    source_map = issuance._presentation_response(raw.decode("utf-8"))
    declared = source_clause_ids(source_map)
    if source_map.get("paper") != paper or any(
            scope["source_item_id"] not in declared
            or not set(scope["clause_ids"]) <= declared[scope["source_item_id"]]
            for scope in component_scopes):
        raise issuance.JudgeIssuanceError("reader component scope is absent from the canonical source map")
    return {"path": relative, "sha256": transport.sha(raw)}


def validate_assessment_shape(value):
    import jsonschema

    schema = transport.load(ROOT / SCHEMA)
    resolver = jsonschema.RefResolver(base_uri=(ROOT / SCHEMA).as_uri(), referrer=schema)
    errors = list(jsonschema.Draft7Validator(schema, resolver=resolver).iter_errors(value))
    if errors:
        raise issuance.JudgeIssuanceError("presentation assessment: " + errors[0].message)


def _target_scopes(visible, edges):
    components = {s["component_id"]: s for s in visible["component_scopes"]}
    sections = {s["number"]: s for s in visible.get("report_sections", [])}
    scopes = []
    for edge in edges:
        if "component_id" in edge:
            scopes.append(components[edge["component_id"]])
        elif "section_number" in edge:
            scopes.extend(sections[edge["section_number"]]["source_scopes"])
        else:
            scopes.extend(s for section in sections.values() for s in section["source_scopes"])
    return scopes


def validate_assessment(bundle, output):
    """Shared producer/receipt-reader checks; no historical answers are consulted."""
    from scripts.audit_learning_observations import ObservationError, validate_finding, validate_request, validate_scope_clauses

    assessment = output["presentation_assessment"]
    validate_assessment_shape(assessment)
    visible = bundle["judge_visible_input"]
    if (bundle["lane"] != "presentation" or bundle["judgment_kind"] != "presentation"
            or assessment["material_identity_sha256"] != bundle["assessment_binding"]["material_identity_sha256"]):
        raise issuance.JudgeIssuanceError("presentation output binds another material or role")
    criteria = visible["criteria"]
    whole = visible.get("subject_id", "result_table") == "complete_report"
    if assessment["schema"] != (2 if whole else 1):
        raise issuance.JudgeIssuanceError("presentation response belongs to another review subject")
    sections = {s["number"]: s for s in visible.get("report_sections", [])}
    if whole and [s["number"] for s in visible["report_sections"]] != list(range(1,22)):
        raise issuance.JudgeIssuanceError("complete report needs all 21 section scopes")
    section_answers = assessment.get("section_assessments", {})
    if not set(section_answers) <= {str(n) for n in sections}:
        raise issuance.JudgeIssuanceError("section assessments exceed the whole-report roster")
    expected = {name: set() if whole else set(criteria[name + "_component_ids"]) for name in ("exact", "non_exact")}
    actual = {name: set(assessment[name + "_assessments"]) for name in expected}
    if any(not actual[name] <= expected[name] for name in expected):
        raise issuance.JudgeIssuanceError("presentation criteria exceed the assigned component roster")
    refs = {(ref["path"], ref["sha256"]) for ref in visible["material_refs"]}
    inspected = {(ref["path"], ref["sha256"]) for ref in assessment["inspected_artifacts"]}
    if not inspected <= refs:
        raise issuance.JudgeIssuanceError("presentation inspected artifacts exceed its pinned material")
    clauses = {}
    for scope in visible["component_scopes"]:
        clauses.setdefault(scope["source_item_id"], set()).update(scope["clause_ids"])
    for section in sections.values():
        for selected in section["source_scopes"]:
            clauses.setdefault(selected["source_item_id"], set()).update(selected["clause_ids"])
    scope = {"paper": visible["paper"], "source_item_ids": sorted(clauses),
             "clause_ids": sorted({c for values in clauses.values() for c in values})}
    findings = {f["id"]: f for f in assessment["findings"]}
    requests = {r["id"]: r for r in assessment["context_requests"]}
    if len(findings) != len(assessment["findings"]) or len(requests) != len(assessment["context_requests"]):
        raise issuance.JudgeIssuanceError("presentation finding/request IDs must be unique")
    components = {s["component_id"]: s for s in visible["component_scopes"]}
    edges = assessment["finding_targets"]
    if {e["finding_id"] for e in edges} != set(findings):
        raise issuance.JudgeIssuanceError("every presentation finding needs component/criterion targets")
    for edge in edges:
        if whole and "component_id" in edge:
            raise issuance.JudgeIssuanceError("complete-report findings need section or whole-report targets")
        if "whole_report" in edge:
            if not whole or edge["criterion"] not in {*criteria["dimensions"], "report_context"}:
                raise issuance.JudgeIssuanceError("whole-report finding cannot belong to a table review")
            continue
        if "section_number" in edge:
            if not whole or edge["section_number"] not in sections or edge["criterion"] not in {*criteria["dimensions"], "report_context"}:
                raise issuance.JudgeIssuanceError("finding target is outside the whole-report section roster")
            continue
        cid = edge["component_id"]
        if cid not in components:
            raise issuance.JudgeIssuanceError("finding target is outside the assigned component roster")
        allowed = {"report_context"} | ({criteria["exact_dimension"]} if cid in expected["exact"] else set(criteria["dimensions"]))
        affected = findings[edge["finding_id"]]["affected_scopes"]
        if edge["criterion"] not in allowed or not any(s["paper"] == visible["paper"] and
                components[cid]["source_item_id"] in s["source_item_ids"] for s in affected):
            raise issuance.JudgeIssuanceError("finding target differs from its criterion or affected source scope")

    def check_clauses(selected, finding_id):
        targeted = _target_scopes(visible, [e for e in edges if e["finding_id"] == finding_id])
        declared = {}
        for scope in targeted:
            declared.setdefault(scope["source_item_id"], set()).update(scope["clause_ids"])
        validate_scope_clauses(selected, declared)

    def relevant_paths(finding_id):
        targets = [e for e in edges if e["finding_id"] == finding_id]
        cids = {e["component_id"] for e in targets if "component_id" in e}
        section_ids = {e["section_number"] for e in targets if "section_number" in e}
        sids = {s["source_item_id"] for s in _target_scopes(visible, targets)}
        notes = {(n["owner_kind"], n["owner_id"]): n for n in visible["supplementary_presentations"]}
        links = {r["id"]: r for r in visible["report_references"]}
        allowed = {"FINAL_VALIDATION_REPORT.md"}
        if any("whole_report" in e for e in targets):
            return {r["path"] for r in visible["material_refs"]}
        allowed.update(p for n in section_ids for p in sections[n]["artifact_paths"])
        for edge in visible["memo_bindings"]:
            if edge["target_kind"] != "local_file":
                continue
            relevant = edge["owner_kind"] == "component" and edge["owner_id"] in cids
            note = notes.get((edge["owner_kind"], edge["owner_id"]))
            if note is not None:
                relevant |= bool(set(note["parent_components"]) & cids)
                relevant |= note["report_home"] in section_ids
            link = links.get(edge["owner_id"]) if edge["owner_kind"] == "report_reference" else None
            if link is not None:
                relevant |= link["section"] in section_ids
                relevant |= bool(set(link["source_item_ids"]) & sids)
                relevant |= any(set(notes[(kind, identifier)]["parent_components"]) & cids
                    for kind in ("supplements", "annotations") for identifier in link.get(kind[:-1] + "_ids", [])
                    if (kind, identifier) in notes)
            if relevant:
                allowed.add(edge["path"])
        for link in links.values():
            if link["section"] in section_ids or set(link["source_item_ids"]) & sids:
                for key in ("reported_result_classification", "reported_proof_relationship"):
                    if key in link:
                        allowed.add(link[key]["evidence"]["document_ref"]["path"])
        return allowed

    try:
        for finding in findings.values():
            if (finding["kind"] not in {"presentation_issue", "unavailable_evidence", "packet_omission"}
                    or finding["stage"] != "presentation" or finding["lean_targets"]
                    or "native_finding_refs" in finding or finding["capture_mode"] != "contemporaneous"
                    or finding["consequence"] not in {"reporting_only", "review_blocked"}):
                raise issuance.JudgeIssuanceError("presentation finding exceeds its reader role")
            validate_finding(finding, [scope])
            for selected in finding["affected_scopes"]:
                if not selected["source_item_ids"] and not any(e["finding_id"] == finding["id"] and "component_id" not in e for e in edges):
                    raise issuance.JudgeIssuanceError("presentation finding needs an affected source item")
                check_clauses(selected, finding["id"])
                targeted = {s["source_item_id"] for s in _target_scopes(visible, [e for e in edges if e["finding_id"] == finding["id"]])}
                if not set(selected["source_item_ids"]) <= targeted:
                    raise issuance.JudgeIssuanceError("finding source scope lacks its component target")
            for evidence in finding["evidence"]:
                ref = evidence["artifact_ref"]
                if ((ref["path"], ref["sha256"]) not in refs or evidence["kind"] not in {"report", "transport"}
                        or ref["path"] not in relevant_paths(finding["id"])):
                    raise issuance.JudgeIssuanceError("presentation evidence is outside supplied report material")
        for request in requests.values():
            if request["finding_id"] not in findings:
                raise issuance.JudgeIssuanceError("presentation request needs its exact finding")
            validate_request(request, findings[request["finding_id"]])
            check_clauses(request["selector"], request["finding_id"])
            selected_sources = {s["source_item_id"] for s in _target_scopes(visible, [e for e in edges if e["finding_id"] == request["finding_id"]])}
            if not set(request["selector"]["source_item_ids"]) <= selected_sources:
                raise issuance.JudgeIssuanceError("request source scope exceeds its finding targets")
            if (request["requested_kind"] != "report_reference" or request["selector"]["lean_declarations"]
                    or "expected_original_audit" in request["selector"]):
                raise issuance.JudgeIssuanceError("reader context requests must stay in the report-reference role")
    except ObservationError as exc:
        raise issuance.JudgeIssuanceError(str(exc)) from exc
    completed = assessment["status"] == "completed"
    if completed:
        if whole and any(e["target_kind"] == "external" for e in visible["memo_bindings"]):
            raise issuance.JudgeIssuanceError("completed whole-report reader needs bundled owned reference content")
        if actual != expected or inspected != refs or not assessment["context_sufficient"] or requests:
            raise issuance.JudgeIssuanceError("completed reader needs all criteria/material and sufficient context")
        if whole and set(section_answers) != {str(n) for n in sections}:
            raise issuance.JudgeIssuanceError("completed whole-report reader needs every section assessment")
        if whole and assessment["whole_report_assessment"] is None:
            raise issuance.JudgeIssuanceError("completed reader needs preamble and cross-section assessment")
        if any(f["kind"] != "presentation_issue" or f["consequence"] != "reporting_only"
               or f["uncertainty"]["state"] != "resolved" for f in findings.values()):
            raise issuance.JudgeIssuanceError("completed reader cannot contain blocking or unavailable findings")
        if output["decision"] == "passes" and findings:
            raise issuance.JudgeIssuanceError("passing reader cannot retain issue findings")
        booleans = [a["no_unnecessary_description"] for a in assessment["exact_assessments"].values()]
        booleans += [a[d] for a in assessment["non_exact_assessments"].values() for d in criteria["dimensions"]]
        booleans += [a[d] for a in section_answers.values() for d in criteria["dimensions"]]
        booleans += [assessment["whole_report_assessment"][d] for d in criteria["dimensions"]] if whole else []
        if (output["decision"] == "passes" and not all(booleans)) or (
                output["decision"] == "revise" and (all(booleans) or not findings)) or output["decision"] == "uncertain":
            raise issuance.JudgeIssuanceError("reader decision differs from its typed criteria/findings")
        failed = {(cid, d) for name in expected for cid, values in assessment[name + "_assessments"].items()
                  for d in ([criteria["exact_dimension"]] if name == "exact" else criteria["dimensions"]) if not values[d]}
        if not failed <= {(e["component_id"], e["criterion"]) for e in edges if "component_id" in e}:
            raise issuance.JudgeIssuanceError("every failed criterion needs its typed finding target")
        failed_sections = {(int(n), d) for n, values in section_answers.items() for d in criteria["dimensions"] if not values[d]}
        if not failed_sections <= {(e["section_number"], e["criterion"]) for e in edges if "section_number" in e}:
            raise issuance.JudgeIssuanceError("every failed section criterion needs its typed finding target")
        if whole and not {d for d in criteria["dimensions"] if not assessment["whole_report_assessment"][d]} <= {
                e["criterion"] for e in edges if "whole_report" in e}:
            raise issuance.JudgeIssuanceError("every failed whole-report criterion needs its typed finding target")
    elif output["decision"] != "uncertain":
        raise issuance.JudgeIssuanceError("incomplete reader cannot claim a completed decision")
    if assessment["status"] == "missing_context" and (not requests or assessment["context_sufficient"]):
        raise issuance.JudgeIssuanceError("missing reader context needs exact requests and insufficient context")
    return assessment


def comparison_identity(visible, assessment):
    if visible.get("subject_id") == "complete_report":
        return visible["report_reader_identity_sha256"]
    return issuance.digest({
        "display_sha256": issuance.digest(visible["rows"]),
        "exact_cells_have_no_unnecessary_description": all(
            a["no_unnecessary_description"] for a in assessment["exact_assessments"].values()),
        "non_exact_assessments": assessment["non_exact_assessments"],
    })


def _proposal_records(root, paper, reference, *, payload=None):
    """Bind a pending display proposal to its recorded predecessor bytes.

    A proposal may change only presentation rows and their reader lifecycle;
    all source, proof, judgment, inventory and history fields remain exact.
    The predecessor's reader is replaced, not carried or authenticated here.
    Upstream issuance and the separately issued new reader retain their gates.
    """
    pin = issuance._fields(reference, required={"path", "sha256", "predecessor"},
                           label="presentation proposal")
    relative = pin["path"]
    prefix = f"papers/{paper}/audit/"
    if (not isinstance(relative, str) or not relative.startswith(prefix)
            or relative == prefix + "result_classification.json"
            or not issuance.learning.SHA256_RE.fullmatch(str(pin["sha256"]))):
        raise issuance.JudgeIssuanceError("presentation proposal has an invalid paper-owned pin")
    root = Path(root).resolve()
    proposal_path = issuance._bounded_file(root, relative, label="presentation proposal")
    if proposal_path != (root / relative).absolute():
        raise issuance.JudgeIssuanceError("presentation proposal must be a literal file")
    proposal_raw = proposal_path.read_bytes()
    if transport.sha(proposal_raw) != pin["sha256"]:
        raise issuance.JudgeIssuanceError("presentation proposal changed after dispatch")
    proposal = issuance._presentation_response(proposal_raw.decode("utf-8"))
    predecessor_ref = issuance._artifact_ref(pin["predecessor"], label="presentation predecessor")
    predecessor_relative = predecessor_ref["path"]
    if (not predecessor_relative.startswith(prefix)
            or predecessor_relative in {relative, prefix + "result_classification.json"}):
        raise issuance.JudgeIssuanceError("presentation predecessor must be retained under its paper audit")
    predecessor_path = issuance._bounded_file(root, predecessor_relative, label="presentation predecessor")
    if predecessor_path != (root / predecessor_relative).absolute():
        raise issuance.JudgeIssuanceError("presentation predecessor must be a literal file")
    predecessor_raw = predecessor_path.read_bytes()
    if transport.sha(predecessor_raw) != predecessor_ref["sha256"]:
        raise issuance.JudgeIssuanceError("presentation predecessor bytes differ from their pin")
    predecessor = issuance._presentation_response(predecessor_raw.decode("utf-8"))
    current_path = root / "papers" / paper / "audit/result_classification.json"
    current_raw = current_path.read_bytes()
    current = issuance._presentation_response(current_raw.decode("utf-8"))
    lifecycle = {"state", "presentation_review"}
    editable = lifecycle | {"report_rows"}
    def row_scopes(record):
        rows = record.get("report_rows")
        if not isinstance(rows, list) or any(not isinstance(row, dict) for row in rows):
            raise issuance.JudgeIssuanceError("presentation proposal has malformed report rows")
        return [{k: v for k, v in row.items() if k not in {"result", "explanations"}} for row in rows]
    if (proposal.get("paper") != paper or proposal.get("state") != "pending"
            or proposal.get("presentation_review", {}).get("state") != "pending"
            or proposal.get("presentation_review", {}).get("origin") != "not_issued"
            or predecessor.get("paper") != paper or predecessor.get("state") != "accepted"
            or rc.shape_errors(predecessor)
            or row_scopes(proposal) != row_scopes(predecessor)
            or {k: v for k, v in proposal.items() if k not in editable}
               != {k: v for k, v in predecessor.items() if k not in editable}):
        raise issuance.JudgeIssuanceError("presentation proposal differs from its recorded predecessor outside presentation")
    if current_raw != predecessor_raw:
        # After adoption the canonical successor may replace the old bytes,
        # but it must retain the proposed material and have an accepted reader.
        # This check does not authenticate that reader; its ordinary issuer does.
        if (current.get("paper") != paper or current.get("state") != "accepted"
                or current.get("presentation_review", {}).get("state") != "accepted"
                or {k: v for k, v in proposal.items() if k not in lifecycle}
                   != {k: v for k, v in current.items() if k not in lifecycle}):
            raise issuance.JudgeIssuanceError("presentation proposal predecessor changed after dispatch")
    if payload is not None and (
            {k: v for k, v in proposal.items() if k not in lifecycle}
            != {k: v for k, v in payload.items() if k not in lifecycle}):
        raise issuance.JudgeIssuanceError("presentation proposal differs from the consuming record")
    return proposal, proposal_raw, current_raw, predecessor_raw


def export_task(root, paper, out, *, subject_id="result_table", proposal_path=None,
                predecessor_path=None, **dispatch_options):
    """Issue a real pre-prediction managed task; never modify the paper."""
    root, out = Path(root).resolve(), Path(out).resolve()
    if not isinstance(paper, str) or Path(paper).name != paper or paper in {".", ".."}:
        raise issuance.JudgeIssuanceError("reader paper must be one canonical directory name")
    folder = root / "papers" / paper
    canonical = folder / "audit/result_classification.json"
    proposal_ref = None
    if (proposal_path is None) != (predecessor_path is None):
        raise issuance.JudgeIssuanceError("presentation proposal and retained predecessor are both required")
    if proposal_path is None:
        payload = load_json(canonical)
    else:
        requested = Path(proposal_path)
        relative = issuance._repo_relative(root, requested if requested.is_absolute() else root / requested,
                                           label="presentation proposal")
        requested_predecessor = Path(predecessor_path)
        predecessor_relative = issuance._repo_relative(root, requested_predecessor if requested_predecessor.is_absolute()
                                                       else root / requested_predecessor, label="presentation predecessor")
        proposal_raw = (root / relative).read_bytes()
        predecessor_raw = (root / predecessor_relative).read_bytes()
        proposal_ref = {"path": relative, "sha256": transport.sha(proposal_raw),
                        "predecessor": {"path": predecessor_relative, "sha256": transport.sha(predecessor_raw)}}
        payload, proposal_raw, canonical_raw, predecessor_raw = _proposal_records(root, paper, proposal_ref)
        if canonical_raw != predecessor_raw:
            raise issuance.JudgeIssuanceError("presentation dispatch requires its exact current predecessor record")
        problems = owner.issuance_errors(payload, repository_root=root)
        if problems:
            raise issuance.JudgeIssuanceError("presentation proposal upstream issuance: " + "; ".join(problems))
        section_path = folder / "audit/report_sections.json"
        section_raw = section_path.read_bytes()
    # A reader task is non-accepting. Let the table be checked before the
    # independent inventory review, which may itself depend on final prose.
    # _current_material retains the strict inventory gate for adoption.
    material, blobs = owner.presentation_review_task_material(
        folder, payload, subject_id=subject_id, allow_pending_inventory=True)
    assets = {relative: (ROOT / path).read_bytes() for path, relative in [
        (PROMPT, "PROMPT.md"), (SCHEMA, "schemas/presentation_audit.schema.json"),
        (SHARED_SCHEMA, "schemas/audit_learning_observation.schema.json")]}
    map_scopes = (material["visible_input"]["component_scopes"] if subject_id == "result_table" else
                  _target_scopes(material["visible_input"], [{"whole_report": True}]))
    map_ref = source_map_ref(root, paper, map_scopes)
    material_identity = task_material_identity(material, assets, map_ref,
                                               proposal_ref if proposal_ref is not None else NO_PROPOSAL)
    bundle = issuance.prepare_managed_dispatch_bundle(root, lane="presentation", judgment_kind="presentation",
        subject_scope_sha256=material["issuance_subject_scope_sha256"],
        material_identity_sha256=material_identity,
        judge_visible_input=material["visible_input"], structural_tags=[], paper_family=paper,
        **dispatch_options)
    transport.write_json(out / "material.json", material)
    transport.write_json(out / "dispatch.json", bundle)
    artifacts = [transport.artifact(out, "material.json", (out / "material.json").read_bytes(), "owner_material"),
                 transport.artifact(out, "dispatch.json", (out / "dispatch.json").read_bytes(), "managed_dispatch")]
    for relative, raw in blobs.items():
        artifacts.append(transport.artifact(out, "paper/" + relative, raw, "reader_material"))
    for relative, raw in assets.items():
        artifacts.append(transport.artifact(out, relative, raw, "instructions"))
    if proposal_ref is not None:
        if (_proposal_records(root, paper, proposal_ref) != (payload, proposal_raw, canonical_raw, predecessor_raw)
                or section_path.read_bytes() != section_raw
                or any((folder / relative).read_bytes() != raw for relative, raw in blobs.items())
                or any((ROOT / path).read_bytes() != assets[relative] for path, relative in [
                    (PROMPT, "PROMPT.md"), (SCHEMA, "schemas/presentation_audit.schema.json"),
                    (SHARED_SCHEMA, "schemas/audit_learning_observation.schema.json")])
                or source_map_ref(root, paper, map_scopes) != map_ref):
            raise issuance.JudgeIssuanceError("presentation proposal inputs changed during dispatch")
    task = {"schema": 1, "artifact_kind": "portable_presentation_task", "format": FORMAT,
            "acceptance_credential": False, "paper": paper, "material_identity_sha256": material_identity,
            "owner_material_identity_sha256": material["material_identity_sha256"],
            "source_map_ref": map_ref,
            "artifacts": artifacts}
    if proposal_ref is not None:
        task["proposal_ref"] = proposal_ref
    task["task_sha256"] = issuance.digest(task)
    transport.write_json(out / "task.json", task)
    verify_task(out / "task.json")
    return task


def verify_task(path, *, task_bytes=None):
    path = Path(path)
    task_bytes = path.read_bytes() if task_bytes is None else task_bytes
    task = issuance._presentation_response(task_bytes.decode("utf-8"))
    fields = {"schema", "artifact_kind", "format", "acceptance_credential", "paper", "material_identity_sha256", "owner_material_identity_sha256", "artifacts", "task_sha256"}
    if (not fields <= set(task) or set(task) - fields - {"source_map_ref", "proposal_ref"}
            or type(task["schema"]) is not int or task["schema"] != 1
            or task["artifact_kind"] != "portable_presentation_task" or task["format"] != FORMAT
            or task["acceptance_credential"] is not False
            or task["task_sha256"] != issuance.digest({k: v for k, v in task.items() if k != "task_sha256"})):
        raise issuance.JudgeIssuanceError("invalid or changed portable presentation task")
    if "proposal_ref" in task:
        pin = issuance._fields(task["proposal_ref"], required={"path", "sha256", "predecessor"},
                               label="presentation proposal")
        if (not isinstance(pin["path"], str)
                or not pin["path"].startswith(f"papers/{task['paper']}/audit/")
                or not issuance.learning.SHA256_RE.fullmatch(str(pin["sha256"]))):
            raise issuance.JudgeIssuanceError("invalid presentation proposal pin")
        predecessor = issuance._artifact_ref(pin["predecessor"], label="presentation predecessor")
        if not predecessor["path"].startswith(f"papers/{task['paper']}/audit/"):
            raise issuance.JudgeIssuanceError("invalid presentation predecessor pin")
    paths = [a["path"] for a in task["artifacts"]]
    if len(paths) != len(set(paths)):
        raise issuance.JudgeIssuanceError("portable reader artifact paths must be unique")
    frozen = {}
    for ref in task["artifacts"]:
        if (set(ref) != {"path", "sha256", "role", "byte_length", "media_type"}
                or not isinstance(ref["path"], str) or not issuance.learning.SHA256_RE.fullmatch(ref["sha256"])
                or type(ref["byte_length"]) is not int or ref["byte_length"] < 0
                or ref["media_type"] != (mimetypes.guess_type(ref["path"])[0] or "application/octet-stream")
                or ref["role"] != ("reader_material" if ref["path"].startswith("paper/") else
                    {"material.json": "owner_material", "dispatch.json": "managed_dispatch"}.get(ref["path"], "instructions"))):
            raise issuance.JudgeIssuanceError("invalid portable reader artifact metadata")
        relative = Path(ref["path"])
        if any((path.parent / Path(*relative.parts[:i])).is_symlink() for i in range(1, len(relative.parts) + 1)):
            raise issuance.JudgeIssuanceError("portable reader files must not traverse symlinks")
        try:
            raw = transport.relative_file(path.parent, ref["path"]).read_bytes()
        except OSError as exc:
            raise issuance.JudgeIssuanceError("portable reader artifact is unavailable") from exc
        if transport.sha(raw) != ref["sha256"] or len(raw) != ref["byte_length"]:
            raise issuance.JudgeIssuanceError("portable reader artifact bytes differ from their pin")
        frozen[ref["path"]] = raw
    material = issuance._presentation_response(frozen["material.json"].decode("utf-8"))
    bundle = issuance.validate_managed_dispatch_bundle(issuance._presentation_response(frozen["dispatch.json"].decode("utf-8")))
    if (material["artifact_kind"] != "presentation_review_task_material" or material["acceptance_credential"] is not False
            or material["paper"] != task["paper"] or material["role"] != "presentation"
            or material["material_identity_sha256"] != task["owner_material_identity_sha256"]
            or issuance.digest({k: v for k, v in material.items() if k != "material_identity_sha256"}) != task["owner_material_identity_sha256"]
            or bundle["judge_visible_input"] != material["visible_input"]
            or bundle["assessment_binding"] != {"subject_scope_sha256": material["issuance_subject_scope_sha256"],
                "material_identity_sha256": task["material_identity_sha256"]}
            or bundle["lane"] != "presentation" or bundle["judgment_kind"] != "presentation"):
        raise issuance.JudgeIssuanceError("reader dispatch differs from its full owner material")
    subject = material["subject_id"]
    if (subject not in {"result_table", "complete_report"}
            or material["visible_input"].get("subject_id", "result_table") != subject
            or material["issuance_subject_scope_sha256"] != owner.decision_scope_identity(task["paper"], "presentation", subject)):
        raise issuance.JudgeIssuanceError("reader dispatch belongs to another presentation subject")
    assets = {name: frozen[name] for name in [
        "PROMPT.md", "schemas/presentation_audit.schema.json", "schemas/audit_learning_observation.schema.json"]}
    map_ref = task.get("source_map_ref", UNPINNED_MAP)
    if isinstance(map_ref, dict):
        if (set(map_ref) != {"path", "sha256"} or map_ref["path"] != f"papers/{task['paper']}/audit/paper_statement_map.json"
                or not issuance.learning.SHA256_RE.fullmatch(map_ref["sha256"])):
            raise issuance.JudgeIssuanceError("invalid presentation source map provenance pin")
    elif map_ref is not None and map_ref is not UNPINNED_MAP:
        raise issuance.JudgeIssuanceError("invalid presentation source map provenance pin")
    if task_material_identity(material, assets, map_ref, task.get("proposal_ref", NO_PROPOSAL)) != task["material_identity_sha256"]:
        raise issuance.JudgeIssuanceError("reader managed binding omits prompt or response schema bytes")
    required = {"material.json", "dispatch.json", "PROMPT.md", "schemas/presentation_audit.schema.json",
                "schemas/audit_learning_observation.schema.json"}
    refs = {a["path"]: a for a in task["artifacts"]}
    for ref in material["required_artifacts"]:
        relative = "paper/" + ref["path"]
        required.add(relative)
        if relative not in refs or any(refs[relative][k] != ref[k] for k in ("sha256", "byte_length", "media_type")):
            raise issuance.JudgeIssuanceError("reader transport changed its frozen owner file")
    if set(paths) != required:
        raise issuance.JudgeIssuanceError("reader task omits or adds unassigned material")
    return task, material, bundle


def record_output(task_path, raw_response, output_path, *, model_runtime_identity, repository_root=None):
    """Retain exact UTF-8 response bytes and typed observations in one receipt."""
    output_path = _output_destination(output_path, repository_root)
    task_path = Path(task_path).resolve()
    captured = _captured_task(task_path)
    reservation, files = _reserve_output(output_path, task_path, captured, repository_root)
    return _capture_response(task_path, captured, raw_response, b"", 0, output_path,
        reservation, files, model_runtime_identity, repository_root)


def _output_destination(output_path, root, *, for_run=False):
    path = Path(output_path)
    if root is not None:
        from scripts.audit_learning_observations import _path
        root = Path(root).resolve()
        path = _path(root, path.relative_to(root).as_posix() if path.is_absolute() else path.as_posix())
    else:
        path = path.absolute()
    candidates = [path, path.with_suffix(".raw.json"), path.with_suffix(".issuance.json")]
    if for_run:
        candidates.append(path.with_suffix(".stderr.log"))
    for candidate in [*candidates, path.with_suffix(".worker-run")]:
        if candidate.exists() or candidate.is_symlink():
            raise issuance.JudgeIssuanceError("reader output destination already exists")
    return path


def _captured_task(task_path):
    raw = task_path.read_bytes()
    return (*verify_task(task_path, task_bytes=raw), transport.sha(raw))


def _reserve_output(output_path, task_path, captured, root):
    """Reserve one destination before dispatch and protect task inputs."""
    task = captured[0]
    reservation = output_path.with_suffix(".worker-run")
    candidates = [output_path, output_path.with_suffix(".raw.json"),
        output_path.with_suffix(".issuance.json"), output_path.with_suffix(".stderr.log"), reservation]
    protected = [task_path, *[task_path.parent / ref["path"] for ref in task["artifacts"]]]
    if root is not None and task.get("source_map_ref"):
        protected.append(Path(root).resolve() / task["source_map_ref"]["path"])
    if any(a == b or a in b.parents or b in a.parents for a in candidates for b in protected):
        raise issuance.JudgeIssuanceError("reader output namespace aliases an input")
    reservation.parent.mkdir(parents=True, exist_ok=True)
    try:
        reservation.mkdir(mode=0o700)
    except FileExistsError as exc:
        raise issuance.JudgeIssuanceError("reader output namespace already reserved") from exc
    # Recheck after reserving in case another cooperating run just finished.
    if any(path.exists() or path.is_symlink() for path in candidates if path != reservation):
        _release_output(reservation, {})
        raise issuance.JudgeIssuanceError("reader output destination became occupied before registration")
    identity = {"schema": 1, "artifact_kind": "presentation_output_reservation", "acceptance_credential": False,
        "task_sha256": captured[3]}
    raw = json.dumps(identity, sort_keys=True).encode() + b"\n"
    transport.write_new(reservation / "owner.json", raw)
    return reservation, {"owner.json": raw}


def _release_output(reservation, files):
    """Remove only our unchanged temporary copies after durable publication."""
    try:
        if {p.name for p in reservation.iterdir()} != set(files) or any(
                (reservation / name).is_symlink() or (reservation / name).read_bytes() != raw
                for name, raw in files.items()):
            return
        for name in files:
            (reservation / name).unlink()
        reservation.rmdir()
    except OSError:
        # Retained bytes are preferable to cleanup that affects publication.
        return


def _publish_response(task_path, captured, raw, output_path, model, root):
    transport.write_new(output_path.with_suffix(".raw.json"), raw)
    current = task_path.read_bytes()
    if transport.sha(current) != captured[3]:
        raise issuance.JudgeIssuanceError("reader task changed after dispatch")
    verify_task(task_path, task_bytes=current)
    receipt = issuance.create_presentation_output_receipt(captured[2], raw, model_runtime_identity=model)
    transport.write_json(output_path, receipt)
    if root is not None:
        reference = issuance.make_issuance_ref(Path(root), task_path.parent / "dispatch.json", output_path)
        transport.write_json(output_path.with_suffix(".issuance.json"), reference)
    return receipt


def _capture_response(task_path, captured, stdout, stderr, returncode, output_path,
                      reservation, files, model, root):
    # Save actual stdout before any receipt, stderr or canonical-output write.
    buffered_raw = reservation / "stdout.raw.json"
    transport.write_new(buffered_raw, stdout)
    files[buffered_raw.name] = stdout
    buffered_stderr = reservation / "stderr.log"
    stderr_path = output_path.with_suffix(".stderr.log")
    try:
        if stderr or returncode:
            transport.write_new(buffered_stderr, stderr)
            files[buffered_stderr.name] = stderr
            transport.write_new(stderr_path, stderr)
        if returncode:
            transport.write_new(output_path.with_suffix(".raw.json"), stdout)
            receipt = None
        else:
            receipt = _publish_response(task_path, captured, stdout, output_path, model, root)
    except (ValueError, OSError, KeyError) as exc:
        raise issuance.JudgeIssuanceError(str(exc)) from exc
    _release_output(reservation, files)
    if returncode:
        raise issuance.JudgeIssuanceError("reader command exited with status " + str(returncode) + "; raw output retained")
    return receipt


def run_worker(task_path, command, output_path, *, model_runtime_identity, repository_root=None):
    """Run an explicitly selected reviewer command without a shell or retries."""
    output_path = _output_destination(output_path, repository_root, for_run=True)
    task_path = Path(task_path).resolve()
    captured = _captured_task(task_path)
    _, material, bundle, _ = captured
    reservation, files = _reserve_output(output_path, task_path, captured, repository_root)
    request = {"dispatch": bundle, "material": material, "prompt_path": "PROMPT.md",
               "paper_directory": "paper", "response_schema": "schemas/presentation_audit.schema.json"}
    try:
        result = subprocess.run(command, input=json.dumps(request).encode(), stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, cwd=task_path.parent, check=False)
    except OSError as exc:
        _release_output(reservation, files)
        raise issuance.JudgeIssuanceError("reader command could not be launched") from exc
    return _capture_response(task_path, captured, result.stdout, result.stderr, result.returncode,
        output_path, reservation, files, model_runtime_identity, repository_root)


def proposed_review(task_path, receipt):
    """Return an unadopted native reader candidate; incomplete output stays null."""
    _, material, bundle = verify_task(task_path)
    if material["subject_id"] != "result_table":
        raise issuance.JudgeIssuanceError("a complete-report receipt cannot supply a table review")
    receipt = issuance.validate_output_receipt(receipt, bundle)
    a = receipt["output"]["presentation_assessment"]
    if a["status"] != "completed":
        return None
    return {"state": "accepted" if receipt["output"]["decision"] == "passes" else "disputed",
            "reviewer": a["reviewer"]["identity"], "display_sha256": material["display_sha256"],
            "exact_cells_have_no_unnecessary_description": all(v["no_unnecessary_description"] for v in a["exact_assessments"].values()),
            "non_exact_assessments": copy.deepcopy(a["non_exact_assessments"]), "origin": "llm",
            "visible_input_sha256": bundle["visible_input_sha256"]}


def _current_material(root, payload, task_ref, *, subject_id="result_table", context=None):
    """Capture one verified task and its current owner files."""
    from scripts import report_json_projection as report_owner
    path = issuance._bounded_file(Path(root), task_ref["path"], label="reader worker task")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != task_ref["sha256"]:
        raise issuance.JudgeIssuanceError("reader worker task reference is stale")
    task, material, bundle = verify_task(path, task_bytes=raw)
    if material["subject_id"] != subject_id:
        raise issuance.JudgeIssuanceError("reader task belongs to another presentation subject")
    proposal_snapshot = None
    if "proposal_ref" in task:
        proposal_snapshot = _proposal_records(root, payload["paper"], task["proposal_ref"], payload=payload)
    if task.get("source_map_ref", UNPINNED_MAP) != source_map_ref(
            root, payload["paper"], material["visible_input"]["component_scopes"] if subject_id == "result_table"
            else _target_scopes(material["visible_input"], [{"whole_report": True}])):
        raise issuance.JudgeIssuanceError("reader task does not pin the current canonical source map")
    current, blobs = owner.presentation_review_task_material(Path(root) / "papers" / payload["paper"], payload, subject_id=subject_id, context=context)
    # A result-table reader assesses the frozen visible projection and its
    # documents. Unrendered section-record metadata can change its whole-record
    # identity without changing anything that reader was asked to assess.
    # Complete-report readers remain bound to the entire section record.
    # The report itself remains pinned: its prose is reader context even when
    # the rendered table is unchanged.
    identity_fields = {"material_identity_sha256", "report_reader_identity_sha256"}
    same_table_input = subject_id == "result_table" and (
        {key: value for key, value in current.items() if key not in identity_fields}
        == {key: value for key, value in material.items() if key not in identity_fields}
    )
    if current != material and not same_table_input:
        raise issuance.JudgeIssuanceError("reader worker material differs from current owner inputs")
    if isinstance(task.get("source_map_ref"), dict):
        map_path = "audit/paper_statement_map.json"
        map_raw = (Path(root)/"papers"/payload["paper"]/map_path).read_bytes()
        if transport.sha(map_raw) != task["source_map_ref"]["sha256"]:
            raise issuance.JudgeIssuanceError("reader source map changed during current-material validation")
        blobs[map_path] = map_raw
    record_path = str(report_owner.SECTION_RECORD_PATH)
    record_raw = (Path(root)/"papers"/payload["paper"]/record_path).read_bytes()
    record = issuance._presentation_response(record_raw.decode("utf-8"))
    if report_owner.reader_identity(record, payload) != current["report_reader_identity_sha256"]:
        raise issuance.JudgeIssuanceError("reader section record changed during current-material validation")
    blobs[record_path] = record_raw
    if proposal_snapshot is not None:
        if _proposal_records(root, payload["paper"], task["proposal_ref"], payload=payload) != proposal_snapshot:
            raise issuance.JudgeIssuanceError("presentation proposal changed during current-material validation")
        paper_prefix = f"papers/{payload['paper']}/"
        blobs[task["proposal_ref"]["path"][len(paper_prefix):]] = proposal_snapshot[1]
        blobs["audit/result_classification.json"] = proposal_snapshot[2]
        blobs[task["proposal_ref"]["predecessor"]["path"][len(paper_prefix):]] = proposal_snapshot[3]
    if path.read_bytes() != raw:
        raise issuance.JudgeIssuanceError("reader task changed during current-material validation")
    return task, material, bundle, raw, blobs


def current_material_identity(root, payload, task_ref, *, subject_id="result_table", context=None):
    """Native owner checks current bytes, rather than trusting a supplied hash."""
    return _current_material(root, payload, task_ref, subject_id=subject_id, context=context)[0]["material_identity_sha256"]


def reader_review_candidate(root, payload, task_ref, issuance_ref, *, require_production=True, context=None):
    """Validate an unadopted native proposal; canonical writing keeps its gates."""
    task, _material, _bundle, task_raw, blobs = _current_material(root, payload, task_ref, context=context)
    task_path = issuance._bounded_file(Path(root), task_ref["path"], label="reader worker task")
    pins = [issuance_ref["bundle"], issuance_ref["output_receipt"]]
    if "independent_case_review" in issuance_ref:
        pins.extend(issuance_ref["independent_case_review"].values())
    issuance_snapshots = []
    for pin in pins:
        pin = issuance._artifact_ref(pin, label="reader issuance artifact")
        path = issuance._bounded_file(Path(root), pin["path"], label="reader issuance artifact")
        raw = path.read_bytes()
        if transport.sha(raw) != pin["sha256"]:
            raise issuance.JudgeIssuanceError("reader issuance artifact differs from its pin")
        issuance_snapshots.append((path, raw))
    resolved = issuance.resolve_issuance_ref(Path(root), issuance_ref)
    review = proposed_review(task_path, resolved["output_receipt"])
    if review is None or review["state"] != "accepted":
        raise issuance.JudgeIssuanceError("only a completed passing reader can propose acceptance")
    review.update(task_ref=copy.deepcopy(task_ref), issuance_ref=copy.deepcopy(issuance_ref))
    candidate = copy.deepcopy(payload)
    candidate["presentation_review"] = review
    problems = owner.issuance_errors(candidate, repository_root=root, require_production=require_production,
        _native_repository_root=Path(root) if context is not None else None, _native_current_context=context)
    if problems:
        raise issuance.JudgeIssuanceError("; ".join(problems))
    folder = Path(root) / "papers" / payload["paper"]
    if (task_path.read_bytes() != task_raw or any((folder / p).read_bytes() != raw for p, raw in blobs.items())
            or any(path.read_bytes() != raw for path, raw in issuance_snapshots)
            or context is not None and context.changed_input_paths()):
        raise issuance.JudgeIssuanceError("reader material changed during capture")
    return review


def complete_report_review_candidate(root, payload, task_ref, issuance_ref, *, require_production=True):
    """Propose a whole-report review; canonical writing remains separate."""
    context = None
    retained_basis = None
    retained_record = None
    retained_reference = None
    accepted_graph = None
    items = payload.get("evidence_items", {})
    if require_production and items and all(
            item.get("evidence_basis_kind", "native") == "native"
            and item.get("semantic_review_ref", {}).get("basis") != "source_status"
            for item in items.values()):
        from scripts.result_proof_relationship import is_result_only_record
        if payload.get("schema") == 2 or (payload.get("schema") == 3 and is_result_only_record(payload)):
            from scripts.current_closeout.evidence_transaction import build_current_v11_context_with_graph_checkpoint
            from scripts.current_closeout.protocol_selection import current_v11_protocol_selected
            folder = Path(root) / "papers" / payload["paper"]
            status_path = folder / "status.json"
            map_path = folder / "audit/paper_statement_map.json"
            if status_path.is_file() and map_path.is_file():
                status, source_map = rc.read_object(status_path), rc.read_object(map_path)
                if current_v11_protocol_selected(status, source_map):
                    context = build_current_v11_context_with_graph_checkpoint(folder, repository_root=Path(root))
                    if context.v11_lean_review_graph_payload is None and context.retained_v11_review_surface() is None:
                        # A complete-report reader may use an already accepted
                        # result, but cannot create new proof or review credit.
                        from scripts.closeout_content_store import retained_closeout_reference
                        retained_record = (folder / rc.CLASSIFICATION_PATH).read_bytes()
                        accepted = rc._object_from_bytes(retained_record, folder / rc.CLASSIFICATION_PATH)
                        if payload != accepted:
                            raise issuance.JudgeIssuanceError("complete-report payload differs from the accepted classification owner")
                        accepted_graph = (folder / "audit/obligation_evidence/current_accepted_graph.json").read_bytes()
                        retained_reference = retained_closeout_reference(Path(root), payload["paper"], kind="v11_lean_review_graph")
                        retained_basis = rc._accepted_retained_basis(folder, payload, context)
    reader_context = None if retained_basis is not None else context
    task, material, bundle, task_raw, blobs = _current_material(root, payload, task_ref, subject_id="complete_report", context=reader_context)
    material_id = task["material_identity_sha256"]
    task_path = issuance._bounded_file(Path(root), task_ref["path"], label="complete-report reader task")
    identity = material["report_reader_identity_sha256"]
    resolved = issuance.validate_issuance_ref(Path(root), issuance_ref,
        expected_lane="presentation", expected_judgment_kind="presentation",
        expected_subject_scope_sha256=owner.decision_scope_identity(payload["paper"], "presentation", "complete_report"),
        expected_material_identity_sha256=material_id,
        expected_visible_input_sha256=bundle["visible_input_sha256"],
        expected_comparison_identity_sha256=identity, expected_outcome="passes")
    if resolved["bundle"] != bundle:
        raise issuance.JudgeIssuanceError("complete-report receipt belongs to another dispatched task")
    receipt = resolved["output_receipt"]; assessment = receipt["output"]["presentation_assessment"]
    manifest = resolved["bundle"]["run_manifest"]
    if require_production:
        if (resolved.get("independent_case_review") is None
                and (manifest["mode"] != "production" or manifest["judge_version_status"] != "released")):
            raise issuance.JudgeIssuanceError("complete-report reader requires released production issuance or commissioned independent case review")
        validation_options = {"repository_root": root}
        if retained_basis is not None:
            # The caller authenticated the exact accepted owner and will
            # recheck it before returning. Its old table reader is distinct
            # from this newly issued complete-report reader.
            validation_options["_skip_table_presentation"] = True
        if reader_context is not None:
            validation_options.update(_native_repository_root=Path(root), _native_current_context=reader_context)
        problems = owner.issuance_errors(payload, **validation_options)
        if problems:
            raise issuance.JudgeIssuanceError("complete-report upstream issuance: " + "; ".join(problems))
    if assessment["status"] != "completed":
        raise issuance.JudgeIssuanceError("complete-report reader must complete its assessment")
    folder = Path(root)/"papers"/payload["paper"]
    if task_path.read_bytes() != task_raw or any((folder/p).read_bytes() != raw for p,raw in blobs.items()):
        raise issuance.JudgeIssuanceError("complete-report material changed during capture")
    if verify_task(task_path, task_bytes=task_raw) != (task, material, bundle):
        raise issuance.JudgeIssuanceError("complete-report packet changed during capture")
    if retained_basis is not None:
        from scripts.closeout_content_store import retained_closeout_reference
        if (rc._accepted_retained_basis(folder, payload, context) != retained_basis
                or (folder / rc.CLASSIFICATION_PATH).read_bytes() != retained_record
                or (folder / "audit/obligation_evidence/current_accepted_graph.json").read_bytes() != accepted_graph
                or retained_closeout_reference(Path(root), payload["paper"], kind="v11_lean_review_graph") != retained_reference):
            raise issuance.JudgeIssuanceError("complete-report accepted evidence changed during validation")
    if context is not None and context.changed_input_paths():
        raise issuance.JudgeIssuanceError("complete-report transaction inputs changed during validation")
    map_scopes = _target_scopes(material["visible_input"], [{"whole_report": True}])
    if source_map_ref(root, payload["paper"], map_scopes) != task.get("source_map_ref", UNPINNED_MAP):
        raise issuance.JudgeIssuanceError("complete-report source map changed during capture")
    return {"state":"accepted", "reviewer":assessment["reviewer"]["identity"], "origin":"llm",
        "input_sha256":identity, "evidence_refs":["managed complete-report reader:"+receipt["receipt_id"]],
        "task_ref":copy.deepcopy(task_ref), "issuance_ref":copy.deepcopy(issuance_ref),
        "visible_input_sha256":resolved["bundle"]["visible_input_sha256"]}


def observation_tables(task_path, receipt_path):
    """Project existing records for pandas; null map versions stay unmatched."""
    task_path, receipt_path = Path(task_path), Path(receipt_path)
    task_raw, receipt_raw = task_path.read_bytes(), receipt_path.read_bytes()
    task, material, bundle = verify_task(task_path, task_bytes=task_raw)
    receipt = issuance.validate_output_receipt(issuance._presentation_response(receipt_raw.decode("utf-8")), bundle)
    a = receipt["output"]["presentation_assessment"]
    key = {"paper": task["paper"], "task_sha256": transport.sha(task_raw),
           "receipt_sha256": transport.sha(receipt_raw)}
    map_sha = (task.get("source_map_ref") or {}).get("sha256")
    source_version = {"source_map_sha256": map_sha}
    components = {s["component_id"]: s for s in material["visible_input"]["component_scopes"]}
    whole = material["subject_id"] == "complete_report"
    definitions = {
        "reader_observations": [*key, "source_map_sha256", "decision", "status", "context_sufficient", "task_material_identity_sha256", "owner_material_identity_sha256"],
        "reader_criteria": [*key, "source_map_sha256", "source_item_id", "component_id", "criterion", "value", "rationale"],
        "reader_findings": [*key, "finding_pointer", "finding_id", "kind", "consequence", "uncertainty_state", "uncertainty_reason"],
        "reader_finding_targets": [*key, "finding_pointer", "component_id", "criterion"],
        "reader_finding_source_items": [*key, "finding_pointer", "scope_pointer", "clause_scope", "source_map_sha256", "source_item_id", "clause_id"],
        "reader_finding_evidence": [*key, "finding_pointer", "evidence_index", "artifact_path", "artifact_sha256", "selector", "kind"],
        "reader_context_requests": [*key, "request_pointer", "source_map_sha256", "request_id", "finding_pointer", "requested_kind", "supplier_owner", "artifact_path", "expected_sha256", "source_item_ids", "clause_ids", "reason"],
        "reader_request_source_items": [*key, "request_pointer", "clause_scope", "source_map_sha256", "source_item_id", "clause_id"],
    }
    if whole:
        definitions["reader_observations"].append("subject_id")
        definitions["reader_report_criteria"] = [*key, "target_id", "section_number", "criterion", "value", "rationale"]
        definitions["reader_report_finding_targets"] = [*key, "finding_pointer", "target_id", "section_number", "criterion"]
    tables = {name: [] for name in definitions}
    tables["reader_observations"].append({**key, **source_version, "decision": receipt["output"]["decision"],
        "status": a["status"], "context_sufficient": a["context_sufficient"],
        "task_material_identity_sha256": task["material_identity_sha256"],
        "owner_material_identity_sha256": material["material_identity_sha256"]})
    if whole:
        tables["reader_observations"][0]["subject_id"] = "complete_report"
        answers = [("section:"+n, int(n), answer) for n, answer in a["section_assessments"].items()]
        if a["whole_report_assessment"] is not None:
            answers.append(("whole_report", None, a["whole_report_assessment"]))
        for target, number, answer in answers:
            for criterion, value in answer.items():
                if criterion != "rationale":
                    tables["reader_report_criteria"].append({**key, "target_id":target, "section_number":number,
                        "criterion":criterion, "value":value, "rationale":answer["rationale"]})
    for name in ["exact", "non_exact"]:
        for cid, criteria in a[name + "_assessments"].items():
            for criterion, value in criteria.items():
                if criterion != "rationale":
                    tables["reader_criteria"].append({**key, **source_version,
                        "source_item_id": components[cid]["source_item_id"], "component_id": cid,
                        "criterion": criterion, "value": value, "rationale": criteria["rationale"]})
    pointers = {f["id"]: f"/output/presentation_assessment/findings/{i}" for i, f in enumerate(a["findings"])}
    for finding in a["findings"]:
        fkey = {**key, "finding_pointer": pointers[finding["id"]]}
        tables["reader_findings"].append({**fkey, "finding_id": finding["id"], "kind": finding["kind"],
            "consequence": finding["consequence"], "uncertainty_state": finding["uncertainty"]["state"],
            "uncertainty_reason": finding["uncertainty"]["reason"]})
        targeted = _target_scopes(material["visible_input"], [e for e in a["finding_targets"] if e["finding_id"] == finding["id"]])
        for scope_index, scope in enumerate(finding["affected_scopes"]):
            for sid in scope["source_item_ids"]:
                allowed = {c for s in targeted if s["source_item_id"] == sid for c in s["clause_ids"]}
                selected = sorted(set(scope["clause_ids"]) & allowed) or [None]
                for clause in selected:
                    tables["reader_finding_source_items"].append({**fkey, **source_version,
                        "scope_pointer": f"{fkey['finding_pointer']}/affected_scopes/{scope_index}",
                        "clause_scope": finding["clause_scope"], "source_item_id": sid, "clause_id": clause})
        for i, evidence in enumerate(finding["evidence"]):
            tables["reader_finding_evidence"].append({**fkey, "evidence_index": i,
                "artifact_path": evidence["artifact_ref"]["path"], "artifact_sha256": evidence["artifact_ref"]["sha256"],
                "selector": evidence["selector"], "kind": evidence["kind"]})
    for edge in a["finding_targets"]:
        if "component_id" in edge:
            tables["reader_finding_targets"].append({**key, "finding_pointer": pointers[edge["finding_id"]],
                "component_id": edge["component_id"], "criterion": edge["criterion"]})
        else:
            number = edge.get("section_number")
            tables["reader_report_finding_targets"].append({**key, "finding_pointer":pointers[edge["finding_id"]],
                "target_id":"section:"+str(number) if number is not None else "whole_report",
                "section_number":number, "criterion":edge["criterion"]})
    for i, request in enumerate(a["context_requests"]):
        selector = request["selector"]
        rkey = {**key, "request_pointer": f"/output/presentation_assessment/context_requests/{i}"}
        tables["reader_context_requests"].append({**rkey, **source_version,
            "request_id": request["id"], "finding_pointer": pointers[request["finding_id"]],
            "requested_kind": request["requested_kind"], "supplier_owner": request["supplier_owner"],
            "artifact_path": selector["artifact_path"], "expected_sha256": selector["expected_sha256"],
            "source_item_ids": selector["source_item_ids"], "clause_ids": selector["clause_ids"], "reason": request["reason"]})
        targeted = _target_scopes(material["visible_input"], [e for e in a["finding_targets"] if e["finding_id"] == request["finding_id"]])
        for sid in selector["source_item_ids"]:
            allowed = {c for scope in targeted if scope["source_item_id"] == sid for c in scope["clause_ids"]}
            for clause in sorted(set(selector["clause_ids"]) & allowed) or [None]:
                tables["reader_request_source_items"].append({**rkey, **source_version,
                    "clause_scope": "selected_clauses" if selector["clause_ids"] else "whole_items",
                    "source_item_id": sid, "clause_id": clause})
    suffixes = {"reader_observations": [], "reader_criteria": ["component_id", "criterion"],
        "reader_findings": ["finding_pointer"], "reader_finding_targets": ["finding_pointer", "component_id", "criterion"],
        "reader_finding_source_items": ["finding_pointer", "scope_pointer", "source_map_sha256", "source_item_id", "clause_id"],
        "reader_finding_evidence": ["finding_pointer", "evidence_index"], "reader_context_requests": ["request_pointer"],
        "reader_request_source_items": ["request_pointer", "source_map_sha256", "source_item_id", "clause_id"]}
    if whole:
        suffixes.update(reader_report_criteria=["target_id", "criterion"],
                        reader_report_finding_targets=["finding_pointer", "target_id", "criterion"])
    return {"schema": 2 if whole else 1, "artifact_kind": "presentation_observation_tables", "acceptance_credential": False,
        "tables": tables, "table_columns": definitions, "table_primary_keys": {n: [*key, *s] for n, s in suffixes.items()},
        "source_join_key": ["paper", "source_map_sha256", "source_item_id"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    export = sub.add_parser("export")
    export.add_argument("--paper", required=True)
    export.add_argument("--out", type=Path, required=True)
    export.add_argument("--subject", choices=["result_table", "complete_report"], default="result_table")
    export.add_argument("--proposal", type=Path, help="paper-owned pending presentation proposal")
    export.add_argument("--predecessor", type=Path, help="retained exact accepted predecessor")
    export.add_argument("--root", type=Path, default=ROOT)
    export.add_argument("--version")
    export.add_argument("--mode", choices=["development", "production"], default="production")
    export.add_argument("--model-runtime-identity", required=True)
    export.add_argument("--registry", type=Path, default=issuance.learning.DEFAULT_REGISTRY)
    export.add_argument("--lesson-catalog", type=Path, default=issuance.learning.DEFAULT_LESSON_CATALOG)
    export.add_argument("--feedback-log", type=Path, default=issuance.learning.DEFAULT_FEEDBACK_LOG)
    verify = sub.add_parser("verify")
    verify.add_argument("--task", type=Path, required=True)
    project = sub.add_parser("project")
    project.add_argument("--task", type=Path, required=True)
    project.add_argument("--receipt", type=Path, required=True)
    for name in ["record", "run"]:
        p = sub.add_parser(name)
        p.add_argument("--task", type=Path, required=True)
        p.add_argument("--output", type=Path, required=True)
        p.add_argument("--model-runtime-identity", required=True)
        p.add_argument("--root", type=Path, default=ROOT)
        if name == "record":
            p.add_argument("--response", type=Path, required=True)
        else:
            p.add_argument("review_command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.command == "export":
        task = export_task(args.root, args.paper, args.out, subject_id=args.subject, proposal_path=args.proposal,
            predecessor_path=args.predecessor, version_id=args.version, mode=args.mode,
            task_split="production" if args.mode == "production" else "development",
            model_runtime_identity=args.model_runtime_identity, registry_path=args.registry,
            lesson_catalog_path=args.lesson_catalog, feedback_log_path=args.feedback_log)
        print(task["task_sha256"])
    elif args.command == "verify":
        print(verify_task(args.task)[0]["task_sha256"])
    elif args.command == "project":
        print(json.dumps(observation_tables(args.task, args.receipt), indent=2))
    elif args.command == "record":
        print(record_output(args.task, args.response.read_bytes(), args.output,
            model_runtime_identity=args.model_runtime_identity, repository_root=args.root)["receipt_id"])
    else:
        command = args.review_command
        if command[:1] == ["--"]:
            command = command[1:]
        if not command:
            parser.error("run requires a reviewer command after --")
        print(run_worker(args.task, command, args.output,
            model_runtime_identity=args.model_runtime_identity, repository_root=args.root)["receipt_id"])


if __name__ == "__main__":
    try:
        main()
    except (issuance.JudgeIssuanceError, transport.AuditError, ValueError, OSError, KeyError) as exc:
        raise SystemExit("presentation worker: " + str(exc)) from exc

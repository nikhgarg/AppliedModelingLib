"""Record pending migration work without assigning a relationship or proof status.

Intake records pin existing files and map navigation IDs. They are not
classification decisions, source evidence, or public display records.
"""
from __future__ import annotations

import copy
import hashlib
from pathlib import Path

from scripts import classification_rules as rc

INTAKE_PATH = "audit/result_classification_intake.json"
INPUT_PATHS = (
    "FINAL_VALIDATION_REPORT.md", "audit/paper_statement_map.json",
    "PaperInterface.lean", "ProofInterface.lean",
)
TRANSPORT_STATES = {"current_basis_available", "historical_only", "unavailable"}


def source_clause_ids(source_map: dict) -> dict[str, set[str]]:
    """Map declared clause navigation to its exact source-item owner.

    This supplies coordinates only. It authenticates neither a source-error
    argument nor any Lean target, proof or classification decision.
    """
    declared = {}
    items = source_map.get("items", {})
    if not isinstance(items, dict):
        raise ValueError("intake clause navigation needs a source-item dictionary")
    for sid, item in items.items():
        if not isinstance(item, dict):
            raise ValueError("intake clause navigation needs source-item objects")
        atoms = item.get("source_claim_atoms", [])
        if not isinstance(atoms, list) or any(
            not isinstance(a, dict) or not isinstance(a.get("id"), str) or not a["id"] for a in atoms
        ):
            raise ValueError("intake clause navigation needs declared atom identities")
        ids = [a["id"] for a in atoms]
        if len(ids) != len(set(ids)):
            raise ValueError("intake clause navigation contains duplicate atom identities")
        declared[sid] = set(ids)
    return declared


def _clause_scope_errors(scope: dict, declared: dict[str, set[str]]) -> tuple[str, ...]:
    from scripts.audit_learning_observations import ObservationError, validate_scope_clauses

    try:
        validate_scope_clauses(scope, declared)
    except ObservationError as exc:
        return (f"intake clauses do not resolve: {exc}",)
    return ()


def retained_input_paths(folder: Path, payload: dict) -> tuple[Path, ...]:
    """Locate only declared discovery archives within the owning paper folder."""
    paths = []
    for entry in payload.get("retained_inputs", []):
        relative = Path(entry["artifact_ref"]["path"])
        if (folder.is_symlink() or relative.is_absolute() or not relative.parts or ".." in relative.parts
                or relative.as_posix() != entry["artifact_ref"]["path"]
                or any(part in {".git", ".lake", ".cache", ".review_traces"}
                       for part in relative.parts)
                or any((folder / Path(*relative.parts[:i])).is_symlink()
                       for i in range(1, len(relative.parts) + 1))):
            raise rc.ClassificationError("retained intake input must be a bounded paper-owned regular file")
        path = folder / relative
        if not path.is_file() or not path.resolve().is_relative_to(folder.resolve()):
            raise rc.ClassificationError("retained intake input is missing or escapes the paper folder")
        paths.append(path)
    return tuple(paths)


def evidence_input_paths(folder: Path, payload: dict) -> tuple[Path, ...]:
    """Locate declared extra evidence without reading its uncaptured bytes."""
    from scripts.audit_learning_observations import _path

    root = folder.parent.parent
    seen = {folder / relative for relative in payload.get("input_files", {})}
    paths = []
    for reference in payload.get("evidence_refs", []):
        path = _path(root, reference["path"])
        if path.relative_to(root).as_posix() != reference["path"]:
            raise rc.ClassificationError("intake evidence needs a literal repository-relative path")
        if path in seen:
            raise rc.ClassificationError("intake evidence path is duplicated or conflicts with an input")
        seen.add(path)
        if not path.is_file():
            raise rc.ClassificationError("intake evidence needs a retained regular file")
        paths.append(path)
    return tuple(paths)


def prepare(folder: Path, *, transport_state: str, reason: str,
            resolution_needed: list[str], blocker_codes: list[str] | None = None,
            requested_material: list[dict] | None = None,
            allow_missing_source_map: bool = False) -> dict:
    """Read retained bytes only; callers own evidence transport diagnostics."""
    if transport_state not in TRANSPORT_STATES:
        raise rc.ClassificationError("unknown evidence transport state")
    if not reason.strip() or not resolution_needed or not all(s.strip() for s in resolution_needed):
        raise rc.ClassificationError("pending intake needs a reason and next actions")
    files = {}
    for relative in INPUT_PATHS:
        path = folder / relative
        if path.is_file():
            if not path.resolve().is_relative_to(folder.resolve()):
                raise rc.ClassificationError("pending intake input escapes the paper folder")
            files[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
    map_path = folder / "audit/paper_statement_map.json"
    source_ids = []
    if map_path.is_file():
        source_map = rc.read_object(map_path)
        items = source_map.get("items", {})
        if (not isinstance(items, dict) or any(not isinstance(sid, str) or not sid
                or not isinstance(item, dict) for sid, item in items.items())):
            raise rc.ClassificationError("source-map item navigation is unavailable")
        source_ids = sorted(items)
    missing_map = not map_path.exists() and not map_path.is_symlink()
    if missing_map and allow_missing_source_map:
        if transport_state != "unavailable" or "FINAL_VALIDATION_REPORT.md" not in files:
            raise rc.ClassificationError("missing inventory capture requires an unavailable report intake")
        blocker_codes = list(dict.fromkeys([*(blocker_codes or []), "source_inventory_unavailable"]))
    if not files or (not source_ids and not (missing_map and allow_missing_source_map)):
        raise rc.ClassificationError(
            "pending intake requires retained input bytes and a nonempty source map; complete source intake first"
        )
    scope = {"paper": folder.name, "source_item_ids": source_ids, "clause_ids": []}
    finding_id = folder.name + ":reporting-inputs"
    finding = {
        "id": finding_id,
        "kind": "procedural_issue" if transport_state == "current_basis_available" else "unavailable_evidence",
        "stage": "intake", "affected_scopes": [scope], "clause_scope": "whole_items",
        "lean_targets": [],
        "evidence": [{"artifact_ref": {"path": f"papers/{folder.name}/{path}", "sha256": pin},
                      "selector": "whole artifact", "kind": "transport"} for path, pin in files.items()],
        "consequence": "review_blocked", "uncertainty": {"state": "missing_evidence", "reason": reason},
        "capture_mode": "contemporaneous",
    }
    requested_material = requested_material or [{
        "requested_kind": "review_issuance" if transport_state == "current_basis_available" else "retained_graph",
        "supplier_owner": "reporting judge issuance" if transport_state == "current_basis_available" else "retained Lean audit evidence",
        "artifact_path": "audit/result_classification.json" if transport_state == "current_basis_available" else None,
        "expected_sha256": None,
    }]
    requests = [{
        "id": finding_id + f":request-{i}", "finding_id": finding_id,
        "requested_kind": material["requested_kind"], "supplier_owner": material["supplier_owner"],
        "selector": {"paper": folder.name, "source_item_ids": source_ids, "clause_ids": [],
                     "lean_declarations": [], "artifact_path": material["artifact_path"],
                     "expected_sha256": material["expected_sha256"]},
        "reason": reason,
    } for i, material in enumerate(requested_material, 1)]
    for request, material in zip(requests, requested_material):
        if "expected_original_audit" in material:
            # This is a request identity, never a recovered proof or acceptance.
            request["selector"]["expected_original_audit"] = copy.deepcopy(material["expected_original_audit"])
    return {
        "schema": 2, "artifact_kind": "pending_result_classification_intake",
        "paper": folder.name, "state": "pending", "acceptance_credential": False,
        "input_files": files, "source_map_item_ids": source_ids,
        "transport_state": transport_state, "reason": reason,
        "blocker_codes": blocker_codes or ["review_not_started" if transport_state == "current_basis_available"
                                           else "retained_basis_unavailable"],
        "resolution_needed": resolution_needed, "assessment": None,
        "findings": [finding], "context_requests": requests,
    }


def errors(folder: Path, payload: object, *, schemas: dict[Path, dict] | None = None) -> tuple[str, ...]:
    """Check intake integrity; unavailable transport is not a failed proof."""
    import jsonschema

    schema_path = rc.ROOT / "config/result_classification_intake.schema.json"
    from referencing import Registry, Resource
    from referencing.exceptions import Unresolvable
    from referencing.jsonschema import DRAFT7

    if schemas is None:
        schemas = {path: rc.read_object(path) for path in (
            schema_path, schema_path.parent / "audit_learning_observation.schema.json",
            schema_path.parent / "report_sections.schema.json",
        )}
    if schema_path not in schemas:
        raise rc.ClassificationError("captured intake schema is missing")
    registry = Registry().with_resources(
        (path.as_uri(), Resource.from_contents(value, default_specification=DRAFT7))
        for path, value in schemas.items()
    )
    schema = {"$id": schema_path.as_uri(), **schemas[schema_path]}
    try:
        validator = jsonschema.Draft7Validator(schema, registry=registry)
        shape = tuple(e.message for e in validator.iter_errors(payload))
    except Unresolvable as exc:
        raise rc.ClassificationError("uncaptured intake schema reference: " + str(exc)) from exc
    if shape:
        return shape
    problems = []
    allowed = {(f"papers/{folder.name}/{path}", pin) for path, pin in payload["input_files"].items()}
    try:
        evidence_paths = evidence_input_paths(folder, payload)
        for reference, path in zip(payload.get("evidence_refs", []), evidence_paths):
            if hashlib.sha256(path.read_bytes()).hexdigest() != reference["sha256"]:
                problems.append("intake evidence input changed: " + reference["path"])
            else:
                allowed.add((reference["path"], reference["sha256"]))
    except (OSError, ValueError) as exc:
        problems.append(str(exc))
    evidence_refs = {(ref["path"], ref["sha256"]) for ref in payload.get("evidence_refs", [])}
    for reference in payload.get("historical_judgment_refs", []):
        key = (reference["path"], reference["sha256"])
        relative = Path(reference["path"])
        if (key not in evidence_refs or not relative.is_relative_to(Path("papers") / folder.name)
                or relative == Path("papers") / folder.name / rc.CLASSIFICATION_PATH):
            problems.append("historical judgment must be a pinned, paper-owned noncurrent evidence reference")
            continue
        try:
            record = rc.read_object(folder.parent.parent / relative)
            if record.get("paper") != folder.name or record.get("schema") not in (2, 3) or rc.shape_errors(record):
                problems.append("historical judgment must be a valid same-paper result record")
        except (OSError, ValueError, TypeError) as exc:
            problems.append("historical judgment is unavailable: " + str(exc))
    discovery_refs = {(e["artifact_ref"]["path"], e["artifact_ref"]["sha256"])
                      for finding in payload.get("findings", []) for e in finding["evidence"]}
    seen = set()
    for entry in payload.get("retained_inputs", []):
        original, archive = entry["input_ref"], entry["artifact_ref"]
        key = (original["path"], original["sha256"])
        if key in seen:
            problems.append("retained intake input mapping is duplicated or conflicting")
        seen.add(key)
        if (original["path"] not in {f"papers/{folder.name}/{p}" for p in INPUT_PATHS}
                or key not in discovery_refs or key in allowed):
            problems.append("retained intake input does not identify historical discovery evidence")
            continue
        try:
            path, = retained_input_paths(folder, {"retained_inputs": [entry]})
            raw = path.read_bytes()
        except (OSError, ValueError) as exc:
            problems.append(str(exc))
            continue
        if (archive["sha256"] != original["sha256"]
                or hashlib.sha256(raw).hexdigest() != original["sha256"]
                or len(raw) != entry["byte_length"]):
            problems.append("retained intake input bytes differ from their discovery reference")
        else:
            allowed.add(key)
    if payload["paper"] != folder.name:
        problems.append("pending intake belongs to a different paper")
    if set(payload["input_files"]) != {p for p in INPUT_PATHS if (folder / p).is_file()}:
        problems.append("pending intake does not pin the complete existing input-file set")
    for relative, expected in payload["input_files"].items():
        path = folder / relative
        if not path.is_file() or not path.resolve().is_relative_to(folder.resolve()):
            problems.append("pending intake input is missing or escapes the paper folder")
        elif hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            problems.append(f"pending intake input changed: {relative}")
    map_path = folder / "audit/paper_statement_map.json"
    source_map = {}
    if not map_path.exists() and not map_path.is_symlink():
        if (payload["transport_state"] != "unavailable"
            or "source_inventory_unavailable" not in payload["blocker_codes"]
            or "FINAL_VALIDATION_REPORT.md" not in payload["input_files"]):
            problems.append("absent source inventory needs explicit unavailable report intake")
    elif not map_path.is_file():
        problems.append("source map is not a retained file")
    try:
        source_map = rc.read_object(map_path) if map_path.is_file() else {}
        items = source_map.get("items", {})
        if (not isinstance(items, dict) or any(not isinstance(sid, str) or not sid
                or not isinstance(item, dict) for sid, item in items.items())):
            raise rc.ClassificationError("source-map item navigation is unavailable")
        expected_ids = sorted(items)
        if map_path.is_file() and not expected_ids:
            problems.append("retained source map has no inventory navigation")
        if payload["source_map_item_ids"] != expected_ids:
            problems.append("pending intake source-map navigation changed")
    except (OSError, ValueError, TypeError) as exc:
        problems.append(f"pending intake source map: {exc}")
    if payload["schema"] == 2:
        from scripts.audit_learning_observations import (
            ObservationError, context_supply_errors, validate_finding, validate_reported_fact_bindings, validate_request,
        )
        findings = {f["id"]: f for f in payload["findings"]}
        requests = {r["id"]: r for r in payload["context_requests"]}
        if len(findings) != len(payload["findings"]) or len(requests) != len(payload["context_requests"]):
            problems.append("intake finding/request identities are duplicated")
        problems.extend(context_supply_errors(payload.get("context_supplies", []), payload["context_requests"]))
        try:
            has_clauses = any(scope["clause_ids"] for finding in findings.values()
                              for scope in finding["affected_scopes"]) or any(
                                  request["selector"]["clause_ids"] for request in requests.values())
            declared = source_clause_ids(source_map) if has_clauses else {}
            scopes = [{"paper": folder.name, "source_item_ids": payload["source_map_item_ids"],
                       "clause_ids": sorted(set().union(*declared.values()))}]
            for finding in findings.values():
                validate_finding(finding, scopes, schemas=schemas)
                for scope in finding["affected_scopes"]:
                    problems.extend(_clause_scope_errors(scope, declared))
                    if finding["clause_scope"] == "selected_clauses" and any(
                        not (set(scope["clause_ids"]) & declared.get(sid, set()))
                        for sid in scope["source_item_ids"]
                    ):
                        problems.append("selected-clause item has no affected mapped clause")
                if any((e["artifact_ref"]["path"], e["artifact_ref"]["sha256"]) not in allowed for e in finding["evidence"]):
                    problems.append("intake finding does not reference its pinned inputs")
                validate_reported_fact_bindings(finding, folder, source_map)
            for request in requests.values():
                if request["finding_id"] not in findings:
                    problems.append("intake request references unknown finding")
                else:
                    validate_request(request, findings[request["finding_id"]])
                    problems.extend(_clause_scope_errors(request["selector"], declared))
        except (ObservationError, ValueError, TypeError) as exc:
            problems.append(str(exc))
    return tuple(problems)


def document_errors(folder: Path, *, required: bool = False) -> tuple[str, ...]:
    path = folder / INTAKE_PATH
    if not path.is_file():
        return ("result classification has not been reviewed",) if required else ()
    try:
        problems = errors(folder, rc.read_object(path))
    except (OSError, ValueError, TypeError) as exc:
        return (f"invalid pending classification intake: {exc}",)
    if problems:
        return problems
    return ("result classification intake is pending; it assigns no public label",) if required else ()


def check_pending(root: Path) -> int:
    """Validate every present intake without inferring coverage for missing ones."""
    root = root.resolve()
    paths = sorted((root / "papers").glob("*/" + INTAKE_PATH))
    problems = []
    for path in paths:
        folder = path.parents[1]
        if not path.is_file() or path.resolve() != path:
            problems.append(f"{folder.name}: expected a regular intake file")
            continue
        problems.extend(f"{folder.name}: {msg}" for msg in document_errors(folder))
    if problems:
        raise ValueError("\n".join(problems))
    return len(paths)


if __name__ == "__main__":
    try:
        count = check_pending(rc.ROOT)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
    print(f"Checked {count} pending intakes. No review decisions changed.")

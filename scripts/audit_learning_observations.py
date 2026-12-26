"""Shared finding scope and retained-evidence checks; these do not accept reviews."""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
from typing import Any

import jsonschema

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = ROOT / "config/audit_learning_observation.schema.json"


class ObservationError(ValueError):
    """Invalid observation or unsupported accounting claim."""


def _path(root: Path, relative: str) -> Path:
    path = Path(relative)
    if path.is_absolute() or ".." in path.parts or not path.parts:
        raise ObservationError("artifact path must be repository-relative and bounded")
    if any(part in {".git", ".lake", ".cache", ".review_traces"} for part in path.parts):
        raise ObservationError("artifact evidence must be retained outside Git metadata and runtime caches")
    result = root / path
    if any((root / Path(*path.parts[:i])).is_symlink() for i in range(1, len(path.parts) + 1)):
        raise ObservationError("retained artifact paths must not traverse symlinks")
    if not result.resolve().is_relative_to(root.resolve()):
        raise ObservationError("artifact path escapes repository")
    return result


def retained_path(root: Path, relative: str) -> Path:
    """Locate retained evidence without admitting runtime bytecode."""
    path = _path(root, relative)
    if "__pycache__" in Path(relative).parts or Path(relative).suffix in {".pyc", ".pyo"}:
        raise ObservationError("runtime bytecode cannot be retained analysis evidence")
    return path


def _refs(value: Any):
    if isinstance(value, dict):
        if set(value) == {"path", "sha256"}:
            yield value
        else:
            for key, child in value.items():
                # Report-fact document refs are paper-relative; their finding
                # owner validates them against explicit evidence and scope.
                if key != "reported_facts":
                    yield from _refs(child)
    elif isinstance(value, list):
        for child in value:
            yield from _refs(child)


def _schema_validator(schema: dict, schemas: dict[Path, dict] | None = None):
    captured = schemas if schemas is not None else {
        SCHEMA: json.loads(SCHEMA.read_text()),
        SCHEMA.parent / "report_sections.schema.json": json.loads(
            (SCHEMA.parent / "report_sections.schema.json").read_text()),
    }

    class SnapshotResolver(jsonschema.RefResolver):
        def resolve_remote(self, uri):
            raise ObservationError("uncaptured observation schema reference: " + uri)

    resolver = SnapshotResolver(base_uri=SCHEMA.as_uri(), referrer=schema,
                                store={path.as_uri(): value for path, value in captured.items()})
    return jsonschema.Draft7Validator(schema, resolver=resolver)


def reported_facts(*, schemas: dict[Path, dict] | None = None, **facts) -> dict:
    """Reuse report assertion types before a final report; issue no review.

    Scope and retained evidence are checked when the finding owner consumes
    this payload. Existing report constructors supply the individual values.
    """
    schema = (json.loads(SCHEMA.read_text()) if schemas is None else schemas[SCHEMA])
    wrapper = {"$ref": "#/definitions/reported_facts", "definitions": schema["definitions"]}
    errors = sorted(_schema_validator(wrapper, schemas).iter_errors(facts), key=str)
    if errors:
        raise ObservationError("reported fact schema: " + errors[0].message)
    return copy.deepcopy(facts)


def validate_finding(finding: dict, scopes: list[dict], *, schemas=None) -> None:
    """Check scope, without turning an observed claim into an adjudication."""
    for scope in finding["affected_scopes"]:
        if not any(scope["paper"] == allowed["paper"] and all(
            set(scope[field]) <= set(allowed[field])
            for field in ("source_item_ids", "clause_ids")
        ) for allowed in scopes):
            raise ObservationError("finding scope exceeds its owning observation")
    if finding["clause_scope"] == "selected_clauses" and any(
        not s["clause_ids"] for s in finding["affected_scopes"]
    ):
        raise ObservationError("selected-clause finding needs explicit clause identities")
    if finding["clause_scope"] == "whole_items" and any(
        s["clause_ids"] for s in finding["affected_scopes"]
    ):
        raise ObservationError("whole-item finding cannot select clauses")
    if finding["uncertainty"]["state"] != "resolved" and not finding["uncertainty"]["reason"].strip():
        raise ObservationError("unresolved finding needs its uncertainty reason")
    affected = finding["affected_scopes"]
    for reference in finding.get("native_finding_refs", []):
        items = {sid for scope in affected if scope["paper"] == reference["paper"]
                 for sid in scope["source_item_ids"]}
        if not any(scope["paper"] == reference["paper"] for scope in affected) or not set(reference["source_item_ids"]) <= items:
            raise ObservationError("native finding reference exceeds its affected source scope")
    facts = finding.get("reported_facts")
    if facts is not None:
        if not isinstance(facts, dict):
            raise ObservationError("reported facts need a typed object")
        reported_facts(schemas=schemas, **facts)
        relationship = facts.get("reported_proof_relationship")
        if relationship is not None:
            if len({scope["paper"] for scope in affected}) != 1:
                raise ObservationError("reported proof relationship needs one explicit paper scope")
            for nested in relationship["source_scope"]:
                if not any(nested["source_item_id"] in scope["source_item_ids"] and
                    (finding["clause_scope"] != "selected_clauses" or
                     nested["clause_scope"] == "selected_clauses" and
                     set(nested["clause_ids"]) <= set(scope["clause_ids"]))
                    for scope in affected):
                    raise ObservationError("reported proof relationship exceeds its finding source scope")


def validate_scope_clauses(scope: dict, declared: dict[str, set[str]]) -> None:
    """Require each selected clause to identify exactly one item in this scope."""
    for clause in scope["clause_ids"]:
        if sum(clause in declared.get(sid, set()) for sid in scope["source_item_ids"]) != 1:
            raise ObservationError("clause must identify exactly one affected source item; split ambiguous scopes")


def validate_reported_fact_bindings(finding: dict, folder: Path, source_map: dict) -> None:
    """Check declared coordinates and quoted bytes, never proof correspondence."""
    facts = finding.get("reported_facts")
    if not facts:
        return
    if source_map.get("paper", folder.name) != folder.name:
        raise ObservationError("reported facts need their same-paper source map")
    relationship = facts.get("reported_proof_relationship")
    if relationship is None:
        return
    from scripts import report_json_projection as report
    from scripts.result_proof_relationship import _span_errors

    coordinates = report._map_coordinates(source_map)
    for scope in relationship["source_scope"]:
        declared = coordinates.get(scope["source_item_id"])
        if declared is None or not set(scope["clause_ids"]) <= set(declared["clause_ids"]):
            raise ObservationError("reported proof relationship clauses do not belong to their source item")
        if scope["clause_scope"] == "whole_item" and set(scope["clause_ids"]) != set(declared["clause_ids"]):
            raise ObservationError("whole-item reported proof relationship needs all declared source clauses")
    evidence = relationship["evidence"]
    ref = evidence["document_ref"]
    relative = f"papers/{folder.name}/{ref['path']}"
    if not any(e["artifact_ref"] == {"path": relative, "sha256": ref["sha256"]}
               for e in finding["evidence"]):
        raise ObservationError("reported proof relationship lacks its finding's exact document evidence")
    raw = report._local_snapshot(folder, ref["path"])
    selector = evidence["selector"]
    if (hashlib.sha256(raw).hexdigest() != ref["sha256"] or _span_errors(raw, selector)
        or not report._reported_proof_paragraph_visible(raw, selector["start_byte"],
                                                      selector["end_byte_exclusive"])):
        raise ObservationError("reported proof relationship evidence is not one exact visible paragraph")


def context_supply_errors(supplies: list[dict], requests: list[dict]) -> tuple[str, ...]:
    """Check local links, without authenticating host artifacts or accepting reviews."""
    errors = []
    request_ids = {request["id"] for request in requests}
    if len({supply["id"] for supply in supplies}) != len(supplies):
        errors.append("duplicate context supply ID")
    if any(supply["request_id"] not in request_ids for supply in supplies):
        errors.append("context supply references an unknown request")
    return tuple(errors)


def validate_request(request: dict, finding: dict) -> None:
    selector = request["selector"]
    if request["finding_id"] != finding["id"]:
        raise ObservationError("context request needs its exact finding")
    if not any(selector["paper"] == scope["paper"]
        and set(selector["source_item_ids"]) <= set(scope["source_item_ids"])
        and (finding["clause_scope"] == "whole_items"
             or set(selector["clause_ids"]) <= set(scope["clause_ids"]))
        for scope in finding["affected_scopes"]):
        raise ObservationError("context request scope exceeds its finding")
    if not any((selector["source_item_ids"], selector["lean_declarations"], selector["artifact_path"])):
        raise ObservationError("context request needs a concrete material selector")
    if selector["artifact_path"] is not None:
        path = Path(selector["artifact_path"])
        if path.is_absolute() or ".." in path.parts:
            raise ObservationError("requested artifact must have a bounded relative path")
    expected = selector.get("expected_original_audit")
    if expected is not None:
        if request["requested_kind"] != "proof_evidence":
            raise ObservationError("original final-audit expectation requires a proof-evidence request")
        if expected["closure_receipt_ref"]["path"] != f"papers/{selector['paper']}/FINAL_CLOSURE_RECEIPT.md":
            raise ObservationError("original audit expectation belongs to another paper receipt")
        if selector["expected_sha256"] == expected["review_material_sha256"]:
            raise ObservationError("a semantic audit identity cannot stand in for its unknown raw file hash")

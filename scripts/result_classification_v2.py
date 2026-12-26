"""Shared-reference reporting contract; no new mathematical acceptance lane.

Proof bindings and reader wording have separate identities. Existing recorded
policy versions remain readable.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import mimetypes
import os
import re
import subprocess
from collections import defaultdict
from collections.abc import Mapping
from contextlib import ExitStack
from functools import lru_cache
from pathlib import Path
from urllib.parse import unquote, urlsplit

from scripts import result_classification as rc
from scripts.tomllib_compat import tomllib
from scripts.result_classification import private_reference_errors, public_memo_errors
from scripts.result_classification import retained_material_bytes as _source_error_bytes
from scripts.result_classification import retained_material_path as _source_error_path

SEMANTIC_KEYS = ("source_bundle_sha256", "expanded_target_sha256",
                 "material_dependencies_sha256", "governing_context_sha256")
ORIGINAL_AUDIT_KIND = "accepted_graph_original_audit"
LABEL_ORDER = ("incorrect", "formalization_gap", "corrected_result", "additional_assumptions",
               "typos", "source_clarification", "exact")
SELECTED_INVENTORY_RULE = "selected-source-inventory-v1"
CANDIDATE_UNIVERSE_SCOPE = "acquired_theorem_roster"
SUPPLEMENT_TASK_FORMAT = "git-native-supplement-review-task-v1"
SUPPLEMENT_TASK_KIND = "git_native_supplement_review_task"
CONTENT_INVENTORY_TASK_FORMAT = "content-native-supplement-inventory-task-v1"
CONTENT_INVENTORY_TASK_KIND = "content_native_supplement_inventory_task"
CONTENT_RELATIONSHIP_TASK_FORMAT = "content-native-supplement-relationship-task-v1"
CONTENT_RELATIONSHIP_TASK_KIND = "content_native_supplement_relationship_task"
SUPPLEMENT_TASK_KINDS = frozenset({"supplement_relationship", "supplement_inventory"})
SUPPLEMENT_REPORT_HOMES_FORMAT = "owner-references-v1"
SUPPLEMENT_PROMPTS = {
    "supplement_relationship": "templates/SUPPLEMENT_RELATIONSHIP_PROMPT.md",
    "supplement_inventory": "templates/SUPPLEMENT_INVENTORY_PROMPT.md",
}
SUPPLEMENT_INVENTORY_STATUS_PROMPT = "templates/SUPPLEMENT_INVENTORY_STATUS_PROMPT.md"
INVENTORY_NATIVE_PREPARATION_VIEW_FORMAT = "inventory-native-preparation-view-v1"


def dependency_keys(item):
    if item.get("evidence_basis_kind") == ORIGINAL_AUDIT_KIND:
        return ("evidence_basis_kind", "dependency_evidence")
    return ("material_dependencies_sha256",)


def comparison_basis(item):
    keys = ("source_bundle_sha256", "expanded_target_sha256", "governing_context_sha256",
            *dependency_keys(item), "proof_evidence")
    return {key: copy.deepcopy(item[key]) for key in keys}


def _plain_json(value):
    if isinstance(value, Mapping):
        return {key: _plain_json(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [_plain_json(item) for item in value]
    return value


def original_audit_dependency_reference(authority):
    """Reference the owning graph without pretending its closure is exposed."""
    keys = ("graph_sha256", "closure_leaf_sha256", "paper_index_sha256",
            "spec_leaf_sha256", "semantic_judgment_leaf_sha256")
    return {"kind": "accepted_graph_authority", **{key: authority[key] for key in keys},
            "material_dependency_detail": "not_exposed"}


def original_audit_proof_evidence(reference, *, standard_axioms):
    """Only called after the original proof contract is graph-authenticated."""
    contract = _plain_json(reference["proof_contract"])
    axioms = sorted(contract["evidence_axiom_closure"])
    coverage = "assumed_external" if set(axioms) - standard_axioms else "proved"
    if contract["mode"] == "refutes":
        coverage = "partial"
    selected = {key: _plain_json(reference[key]) for key in (
        "kind", "graph_sha256", "final_audit_surface_sha256", "surface_object_ref",
        "reviewed_target_identity", "expanded_target_detail", "source_identity_reading",
        "spec_declaration", "evidence_declaration", "material_dependency_detail", "extra_theorem_inventory")}
    selected["source_and_target_binding_sha256"] = rc.digest(reference["source_and_target_binding"])
    selected["proof_contract"] = contract
    return {
        "proof_endpoint_sha256": reference["proof_endpoint_leaf_sha256"],
        "proof_realization_sha256": reference["proof_realization_leaf_sha256"],
        "relation": contract["mode"], "coverage": coverage, "axiom_closure": axioms,
        "original_audit_reference": selected,
    }


def proof_declaration(item):
    proof = item["proof_evidence"]
    owner = proof.get("original_audit_reference", proof.get("realization_record"))
    return owner["evidence_declaration"]


def original_audit_evidence_errors(item):
    if item.get("evidence_basis_kind") != ORIGINAL_AUDIT_KIND:
        return ()
    proof = item["proof_evidence"]
    reference = proof["original_audit_reference"]
    dependency = item["dependency_evidence"]
    contract = reference["proof_contract"]
    target = reference["reviewed_target_identity"]
    errors = []
    if dependency["graph_sha256"] != reference["graph_sha256"]:
        errors.append("dependency and proof references belong to different accepted graphs")
    if target["reviewed_semantic_target_sha256"] != item["expanded_target_sha256"]:
        errors.append("original audit composition belongs to a different expanded target")
    if (contract["mode"] != proof["relation"] or contract["matches"] is not True
            or contract["evidence_is_unsafe"] is not False
            or contract["evidence_value_has_sorry"] is not False
            or contract["evidence_axiom_closure_checked"] is not True
            or sorted(contract["evidence_axiom_closure"]) != proof["axiom_closure"]):
        errors.append("reported proof detail contradicts the original checked contract")
    from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS
    coverage = "assumed_external" if set(contract["evidence_axiom_closure"]) - APPROVED_LEAN_AXIOMS else "proved"
    if contract["mode"] == "refutes":
        coverage = "partial"
    if proof["coverage"] != coverage:
        errors.append("reported coverage is not the original proof contract's checked boundary")
    return tuple(errors)


def semantic_input(item):
    proof = item["proof_evidence"]
    keys = ("source_bundle_sha256", "expanded_target_sha256", "governing_context_sha256",
            *dependency_keys(item))
    return {**{k: item[k] for k in keys},
            "source_component_sha256s": item["source_component_sha256s"],
            "target_projections": item["target_projections"],
            "semantic_review_ref": item["semantic_review_ref"],
            "proof_status": proof["coverage"], "axiom_boundary": sorted(proof["axiom_closure"])}


def _approved_corrected_status(semantic):
    return (semantic["basis"] == "approved_corrected_target_match"
        or (semantic["basis"] == "source_status"
            and semantic["judgment"] == "matches_approved_corrected_target"))


def evidence_item(item):
    keys = ("source_bundle_sha256", "expanded_target_sha256", "governing_context_sha256",
            *dependency_keys(item), "source_claim_atom_ids", "source_component_sha256s",
            "semantic_review_ref", "proof_evidence", "target_projections")
    return {k: copy.deepcopy(item[k]) for k in keys}


def comparison_identity(component):
    return rc.digest({k: component[k] for k in (
        "source_item_id", "source_claim_atom_ids", "evidence_ref", "scope",
        "comparison_input_sha256", "facts", "additional_findings")})


def component_label(payload, component):
    return component_labels(payload, component)[0]


def component_labels(payload, component):
    """Compose reviewed findings; a compatibility primary never erases one."""
    item = payload["evidence_items"][component["evidence_ref"]]
    p = rc.policy_for_record(payload)
    facts = {**component["facts"], "proof_coverage": item["proof_evidence"]["coverage"]}
    if (facts["proof_coverage"] == "proved" and facts["relationship"] == "unresolved"
            and not facts["unresolved_obligations"]):
        raise rc.ClassificationError("undecided relationship stays pending; it is not an established formalization gap")
    labels = {rc.resolve_facts(facts, comparison_policy=p)}
    if (labels == {"formalization_gap"} and facts["proof_coverage"] != "proved"
            and not facts["unresolved_obligations"]
            and facts["relationship"] in {"additional_assumptions", "clarified_interpretation"}):
        statement_label = rc.resolve_facts({**facts, "proof_coverage": "proved"}, comparison_policy=p)
        if statement_label in {"additional_assumptions", "source_clarification"}:
            labels.add(statement_label)
    if "incorrect" in labels:
        for change in facts["material_differences"]:
            if change["scope"] == "statement" and "finding_locator" in change:
                if set(change["finding_locator"]["source_claim_atom_ids"]) != set(
                        change["source_error_evidence"]["source_claim_atom_ids"]):
                    raise rc.ClassificationError("Incorrect finding and refutation evidence must identify the same clauses")
        refuted_atoms = {atom for change in facts["material_differences"]
                         if change["scope"] == "statement"
                         for atom in change["source_error_evidence"]["source_claim_atom_ids"]}
        if refuted_atoms != set(component["source_claim_atom_ids"]):
            raise rc.ClassificationError("Incorrect must identify every selected clause in its unit; split other clauses")
    for finding in component["additional_findings"]:
        if ("incorrect" in labels or rc.resolve_facts(
                {**finding["facts"], "proof_coverage": facts["proof_coverage"]},
                comparison_policy=p) == "incorrect"):
            raise rc.ClassificationError("Incorrect is a primary unit assessment; split independently scoped clauses")
        # Classify the source/target difference separately from checked proof
        # coverage. A gap in proving that target is still displayed explicitly.
        label = rc.resolve_facts({**finding["facts"], "proof_coverage": "proved"}, comparison_policy=p)
        if label == "exact" and finding["facts"]["relationship"] == "strengthening":
            # A verified strengthening is a typed observation, not another
            # qualification or an unqualified Exact label for the whole unit.
            continue
        if label in {"exact", "formalization_gap"}:
            raise rc.ClassificationError("additional findings must identify a distinct material qualification")
        if "exact" in labels:
            raise rc.ClassificationError("unqualified Exact cannot coexist with a material qualification")
        labels.add(label)
    return [label for label in LABEL_ORDER if label in labels]


def label_text(labels, *, comparison_policy=None):
    p = rc.policy() if comparison_policy is None else comparison_policy
    if len(labels) == 1:
        return p["labels"][labels[0]]
    terms = {"source_clarification": "source clarification", "typos": "typos",
             "additional_assumptions": "additional assumptions", "corrected_result": "corrected result"}
    first, *rest = labels
    return p["labels"][first] + "; " + "; ".join(terms[label] for label in rest)


def qualification_certainty(component, *, payload=None):
    """Project statement certainty; proof findings never upgrade the theorem.

    Missing grades are unassessed. Return no display metadata for wholly
    historical records so their retained report bindings remain reproducible.
    """
    if "facts" not in component:
        return component.get("qualification_certainty", {})
    p = rc.policy() if payload is None else rc.policy_for_record(payload)
    if payload is not None and component_label(payload, component) == "incorrect":
        return {"incorrect": "confirmed"}
    groups = {}
    findings = [component["facts"], *[f["facts"] for f in component["additional_findings"]]]
    recorded = any("qualification_evidence" in e for facts in findings
                   for e in [*facts["material_differences"], *facts["premise_findings"]])
    for facts in findings:
        label = rc.resolve_facts({**facts, "proof_coverage": "proved"}, comparison_policy=p)
        entries = [d for d in facts["material_differences"] if d["scope"] == "statement"]
        if label in {"typos", "corrected_result"}:
            pass
        elif label in {"additional_assumptions", "source_clarification"}:
            provenance = "additional" if label == "additional_assumptions" else "supported_interpretation"
            entries.extend(p for p in facts["premise_findings"] if p["provenance"] == provenance)
        else:
            continue
        grades = [e.get("qualification_evidence", {}).get("certainty", "unassessed") for e in entries]
        groups.setdefault(label, []).extend(grades or ["unassessed"])
    if not recorded:
        return {}
    return {label: "suspected" if "suspected" in grades else
            "unassessed" if "unassessed" in grades else "confirmed"
            for label, grades in groups.items()}


def qualified_label_text(labels, certainty, *, comparison_policy=None):
    p = rc.policy() if comparison_policy is None else comparison_policy
    if not certainty or all(c == "confirmed" for c in certainty.values()):
        return label_text(labels, comparison_policy=p)
    terms = {"corrected_result": "Correction", "typos": "Typo",
             "additional_assumptions": "Additional assumptions", "source_clarification": "Source clarification"}
    parts = []
    for label in labels:
        grade = certainty.get(label)
        if grade in {"suspected", "unassessed"}:
            suffix = ("necessity suspected" if label in {"corrected_result", "typos"}
                      else "suspected") if grade == "suspected" else "evidence unassessed"
            parts.append(terms[label] + f" ({suffix})")
        else:
            parts.append(p["labels"][label])
    return "; ".join(parts)


def decision(kind, actor_kind, actor, input_sha256, outcome, upstream_ref, *,
             issuance_ref=None, visible_input_sha256=None):
    value = {"kind": kind, "actor_kind": actor_kind, "actor": actor,
            "protocol": "result-comparison-v2", "input_sha256": input_sha256,
            "outcome": outcome, "upstream_decision_ref": upstream_ref}
    if issuance_ref is not None:
        value["issuance_ref"] = copy.deepcopy(issuance_ref)
        value["visible_input_sha256"] = visible_input_sha256
    return value


def resolved_uncertainty():
    return {"state": "resolved", "kind": "none", "candidate_label_sets": [],
            "reason": "", "resolution_needed": []}


def propose_proof_change(payload, component_id, difference_index, attribution, *, reviewer, reason, evidence_refs):
    """Prepare a pending attribution; never inherit the old facts' acceptance."""
    errors = rc.shape_errors(payload)
    if errors or payload.get("schema") not in (2, 3):
        raise rc.ClassificationError("proof attribution requires a valid v2 record: " + "; ".join(errors))
    rc._text(reviewer, "attribution proposer")
    rc._text(reason, "attribution reason")
    rc._refs(evidence_refs, "attribution")
    attribution = rc.proof_change(attribution)
    if (component_id not in payload["components"] or type(difference_index) is not int or difference_index < 0):
        raise rc.ClassificationError("proof attribution needs an existing difference coordinate")
    original = payload["components"][component_id]
    if difference_index >= len(original["facts"]["material_differences"]):
        raise rc.ClassificationError("proof attribution difference coordinate is absent")
    if component_review_binding_errors(payload, original, component_id=component_id):
        raise rc.ClassificationError("proof attribution predecessor review binding is stale")
    labels = component_labels(payload, original)
    result = copy.deepcopy(payload)
    component = result["components"][component_id]
    component["facts"]["material_differences"][difference_index]["proof_change"] = attribution
    if component_labels(result, component) != labels:
        raise rc.ClassificationError("proof attribution cannot change the mathematical label set")
    identity = comparison_identity(component)
    component["review"] = {"state": "pending", "reviewer": reviewer, "rationale": reason,
        "evidence_refs": list(evidence_refs), "facts_sha256": identity, "proposed_label": labels[0],
        "public_attribution": False,
        "uncertainty": {"state": "not_assessed", "kind": "missing_evidence", "candidate_label_sets": [labels],
            "reason": "New proof-change attribution has no independent current review.",
            "resolution_needed": ["Review the attribution and current source/proof basis before acceptance."]},
        "decision": decision("result_relationship", "legacy_import", reviewer, identity, labels, rc.digest(original["review"]))}
    result["state"] = "pending"
    result["presentation_review"]["state"] = "pending"
    if rc.shape_errors(result) or component_review_binding_errors(result, component, component_id=component_id):
        raise rc.ClassificationError("prepared proof attribution has invalid pending bindings")
    return result


def uncertainty_errors(value, *, accepted, comparison_policy=None):
    if comparison_policy is not None:
        for labels in value["candidate_label_sets"]:
            if not set(labels) <= set(comparison_policy["labels"]):
                return ("uncertainty contains labels outside the bound comparison policy",)
            if "incorrect" in labels and labels != ["incorrect"]:
                return ("Incorrect uncertainty must identify a single primary-unit outcome",)
    if value["state"] == "resolved":
        if value["kind"] != "none" or value["candidate_label_sets"] or value["resolution_needed"]:
            return ("resolved uncertainty has unresolved alternatives or requests",)
    elif (value["kind"] == "none" or not value["reason"] or not value["resolution_needed"]):
        return ("uncertainty needs its reason and resolution request",)
    if accepted and value["state"] != "resolved":
        return ("uncertain findings stay pending rather than receiving an accepted public label",)
    return ()


def decision_errors(value, *, kind, input_sha256, outcome):
    required = {"kind", "actor_kind", "actor", "protocol", "input_sha256", "outcome", "upstream_decision_ref"}
    managed_fields = {"issuance_ref", "visible_input_sha256"}
    if not isinstance(value, dict) or not required <= set(value) or set(value) - required - managed_fields:
        return ("invalid typed review decision",)
    if (value["kind"] != kind or value["actor_kind"] not in {"llm", "human", "legacy_import", "mechanical"}
            or not value["actor"] or value["protocol"] != "result-comparison-v2"
            or value["input_sha256"] != input_sha256 or value["outcome"] != outcome
            or not rc.SHA.fullmatch(value["upstream_decision_ref"])):
        return ("review decision does not bind its kind, scope, outcome and predecessor",)
    if value["actor_kind"] == "mechanical" and not (
            (kind == "supplement_inventory" and value["actor"] == SELECTED_INVENTORY_RULE and outcome == "accepted")
            or (kind == "result_relationship" and value["actor"] == "verified-native-comparison-composition-v1")):
        return ("mechanical decision does not name a supported owning rule",)
    if value["actor_kind"] == "llm" and (not isinstance(value.get("issuance_ref"), dict)
            or not isinstance(value.get("visible_input_sha256"), str)
            or not rc.SHA.fullmatch(value["visible_input_sha256"])):
        return ("fresh LLM review needs a managed dispatch/output issuance reference",)
    if value["actor_kind"] != "llm" and set(value) & managed_fields:
        return ("non-LLM review must not claim a fresh managed LLM issuance",)
    return ()


def decision_scope_identity(paper, kind, subject_id):
    return rc.digest({"paper": paper, "judgment_kind": kind, "subject_id": subject_id})


def component_material_identity(component):
    """Pre-prediction input binding; excludes the judge's findings and wording."""
    return rc.digest({k: component[k] for k in (
        "source_item_id", "source_claim_atom_ids", "evidence_ref", "scope", "comparison_input_sha256")})


COMPARISON_PROMPT = "templates/RESULT_RELATIONSHIP_PROMPT.md"
COMPARISON_SCHEMA = "config/result_classification_v2.schema.json"
COMPARISON_ASSESSMENT_FIELDS = ("facts", "additional_findings", "public_explanation", "memo_ref", "uncertainty")
COMPARISON_INPUT_PROTOCOL_V6 = "git-pinned-native-result-comparison-v6"
COMPARISON_INPUT_PROTOCOL_V7 = "git-pinned-native-result-comparison-v7"
COMPARISON_INPUT_PROTOCOL = COMPARISON_INPUT_PROTOCOL_V6
PENDING_RESULT_OWNER_KIND = "current_pending_result_classification_owner_v1"
COMPARISON_PROMPT_VERSION_COORDINATES = "structured-result-input-v8"
FRESH_COMPARISON_PROTOCOL_PROMPTS = frozenset({
    (COMPARISON_INPUT_PROTOCOL_V6, COMPARISON_PROMPT_VERSION_COORDINATES),
    # A candidate-owned predecessor changes only the authenticated record
    # owner.  The reviewer-visible mathematical material and its qualified
    # coordinate prompt remain the same v8 pair.
    (COMPARISON_INPUT_PROTOCOL_V7, COMPARISON_PROMPT_VERSION_COORDINATES),
})
COMPARISON_INPUT_FIELDS = {"comparison_input_protocol", "paper", "component_id", "predecessor_ref", "comparison_subject",
    "source_material_refs", "retention_manifest_ref", "native_graph_ref", "prompt_ref", "response_schema_ref", "policy_ref",
    "source_inputs", "expanded_target", "supporting_declarations", "checked_proof_coverage"}


def is_native_comparison_input(visible):
    return isinstance(visible, Mapping) and "comparison_input_protocol" in visible


def validate_comparison_prompt_version(visible, manifest):
    """Require the current coordinate-bearing interface for native reviews."""
    from scripts import judge_issuance as issuance
    if not is_native_comparison_input(visible):
        return
    if visible.get("comparison_input_protocol") not in {COMPARISON_INPUT_PROTOCOL_V6, COMPARISON_INPUT_PROTOCOL_V7}:
        raise issuance.JudgeIssuanceError("unsupported native comparison input protocol")
    if (manifest["mode"] == "production" or
            visible.get("policy_ref", {}).get("path") == "config/result_classification_policy_uncorrected.json"):
        if manifest["prompt_version"] != COMPARISON_PROMPT_VERSION_COORDINATES:
            raise issuance.JudgeIssuanceError("native coordinate comparison needs its qualified prompt version")
    if (manifest["mode"] == "production" and
            (manifest.get("schema") != 3 or "execution_prompt_ref" not in manifest)):
        raise issuance.JudgeIssuanceError("proof-context production needs version-owned execution prompt bytes")


def validate_fresh_comparison_protocol_prompt(visible, manifest):
    """Allow fresh result successors only for the supported native input/prompt pairs."""
    from scripts import judge_issuance as issuance
    validate_comparison_prompt_version(visible, manifest)
    if (not is_native_comparison_input(visible)
            or (visible.get("comparison_input_protocol"), manifest.get("prompt_version"))
            not in FRESH_COMPARISON_PROTOCOL_PROMPTS):
        raise issuance.JudgeIssuanceError(
            "fresh native comparison requires a supported input protocol and prompt")


def validate_comparison_assessment_shape(value):
    """Reuse the native component fields; this check issues no judgment."""
    import jsonschema
    from scripts import judge_issuance as issuance
    path = rc.ROOT / COMPARISON_SCHEMA
    schema = rc.read_object(path)
    resolver = jsonschema.RefResolver(base_uri=path.as_uri(), referrer=schema)
    validator = jsonschema.Draft7Validator(
        {"$ref": "#/definitions/result_relationship_assessment", "definitions": schema["definitions"]},
        resolver=resolver)
    errors = list(validator.iter_errors(value))
    if errors:
        raise issuance.JudgeIssuanceError("result relationship assessment: " + errors[0].message)


def _comparison_artifact_bytes(root, commit, reference):
    """Resolve exact retained content; use Git only for an older missing input."""
    from scripts import judge_issuance as issuance
    from scripts.retained_artifact_bytes import literal_artifact_path, read_historical_artifact
    if (not isinstance(reference, dict) or set(reference) != {"path", "sha256"}
            or not isinstance(reference["path"], str) or not rc.SHA.fullmatch(str(reference["sha256"]))):
        raise issuance.JudgeIssuanceError("comparison artifact needs an exact path and digest")
    try:
        relative = literal_artifact_path(reference["path"])
    except ValueError as exc:
        raise issuance.JudgeIssuanceError("comparison artifacts require canonical repository paths") from exc
    requested = Path(relative)
    path = root / requested
    try:
        raw = read_historical_artifact(root, reference)
    except (OSError, ValueError) as retained_error:
        if commit is None:
            raise issuance.JudgeIssuanceError(
                f"comparison artifact is unavailable by content: {relative} "
                f"(sha256 {reference['sha256']}); retain those exact bytes and index them in "
                "audit/retained-review-inputs.json before replay"
            ) from retained_error
        try:
            raw = subprocess.check_output(["git", "show", commit + ":" + relative], cwd=root, stderr=subprocess.DEVNULL)
        except (OSError, subprocess.CalledProcessError) as exc:
            raise issuance.JudgeIssuanceError(
                "comparison artifact is unavailable from its retained inputs or Git commit"
            ) from exc
        if hashlib.sha256(raw).hexdigest() != reference["sha256"]:
            raise issuance.JudgeIssuanceError(
                "comparison artifact differs from its immutable Git bytes and no exact retained input is available"
            )
    return path, raw


@lru_cache(maxsize=4)
def _comparison_prepared_native_surface(raw):
    """Retain a bounded set of fully validated pure graph projections by exact input bytes.

    This has no currentness or receipt authority. Selected nested outputs must
    be copied before exposure; all per-receipt owner checks remain outside.
    """
    from scripts.lean_signature_manifest import semantic_review_claim_surfaces_from_inventory
    from scripts.lean_review_surface import lean_owned_semantic_review_display_surface_from_inventory
    from scripts.current_closeout.lean_review_graph import (
        _well_formed_operational_graph_carrier_inventory, V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE)
    carrier = json.loads(raw)
    inventory = _well_formed_operational_graph_carrier_inventory(carrier,
        paper=carrier["paper"], source_semantic_lane=V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE)
    request = carrier["graph_request"]
    surface = lean_owned_semantic_review_display_surface_from_inventory(inventory,
        expected_specifications=request["specification_names"])
    claims = semantic_review_claim_surfaces_from_inventory(
        {"semantic_review_claims": inventory.get("semantic_review_claims")},
        expected_declarations=request["semantic_review_claim_declaration_names"])
    # Supporting-source replay only reads these graph fields. Retain them with
    # the existing exact-byte preparation to avoid reparsing the full carrier.
    source_carrier = {"paper": carrier["paper"],
        "graph_request": {key: request[key] for key in ("lean_import_closure_sha256",) if key in request},
        "inventory": {key: inventory[key] for key in ("declarations",) if key in inventory}}
    return surface, claims, source_carrier


def _comparison_native_targets(carrier, spec, *, include_coordinates=False):
    """Project displays and reachable prerequisites through Lean's typed owner."""
    # Key by the complete carrier bytes, not a digest or selected subset.
    # Parsed inputs are frozen first; changed bytes re-run pure validation.
    raw = (carrier if isinstance(carrier, bytes) else
           json.dumps(carrier, ensure_ascii=True, separators=(",", ":")).encode("utf-8"))
    surface, all_claims, _ = _comparison_prepared_native_surface(raw)
    target = _plain_json(surface.specifications[spec])
    claims = copy.deepcopy(all_claims[spec])
    target["review_claim_atoms"] = [{k: atom[k] for k in ("ref", "role", "display", "binder_info") if k in atom}
                                    for atom in claims["claim_atoms"]]
    if include_coordinates:
        coordinates = claims.get("review_coordinates")
        if not isinstance(coordinates, Mapping) or coordinates["declaration"] != spec:
            raise rc.ClassificationError("comparison needs native parent-rooted coordinate acquisition")
        roots = {atom["ref"]: atom for atom in target["review_claim_atoms"]}
        target["review_claim_atoms"] = [
            {**roots.get(node["ref"], {"role": "subclaim"}),
             **{key: value for key, value in node.items() if key != "canonical"}}
            for node in coordinates["nodes"]]
        target["review_coordinates_sha256"] = coordinates["sha256"]
    pending = [("paper", n) for n in target["prerequisite_declarations"]]
    pending += [("library", n) for n in target["library_declarations"]]
    reached = {}
    while pending:
        role, name = pending.pop()
        if (role, name) in reached:
            continue
        cards = surface.paper_declarations if role == "paper" else surface.library_declarations
        if name not in cards:
            raise rc.ClassificationError("native comparison prerequisite has no complete display: " + name)
        card = _plain_json(cards[name])
        reached[(role, name)] = {"role": role, "declaration": name, **card}
        pending += [("paper", n) for n in card.get("direct_paper_declarations", [])]
        pending += [("library", n) for n in card.get("direct_library_declarations", [])]
    return {"declaration": spec, **target}, [reached[k] for k in sorted(reached)]


def _comparison_supporting_source_context(root, commit, paper, carrier, supporting):
    """Retain normal declaration-source records from the graph-pinned closure."""
    from scripts import judge_issuance as issuance
    from scripts.lean_import_closure import validated_lean_import_closure_receipt_payload
    from scripts.lean_signature_manifest import lean_inventory_source_declaration_records

    relative = f"papers/{paper}/audit/LEAN_IMPORT_CLOSURE_RECEIPT.json"
    try:
        raw = None
        if commit is not None:
            try:
                raw = subprocess.check_output(["git", "show", commit + ":" + relative],
                    cwd=root, stderr=subprocess.DEVNULL)
            except (OSError, subprocess.CalledProcessError):
                pass
        if raw is None:
            from scripts.retained_artifact_bytes import read_matching_retained_artifact
            def matches_closure(candidate):
                try:
                    receipt = validated_lean_import_closure_receipt_payload(json.loads(candidate), paper=paper)
                    return receipt["lean_import_closure_sha256"] == carrier["graph_request"]["lean_import_closure_sha256"]
                except (ValueError, TypeError, KeyError):
                    return False
            raw = read_matching_retained_artifact(root, relative, matches_closure)
        receipt = validated_lean_import_closure_receipt_payload(json.loads(raw), paper=paper)
        if receipt["lean_import_closure_sha256"] != carrier["graph_request"]["lean_import_closure_sha256"]:
            raise ValueError("declaration source closure differs from the native graph request")
        names = {card["declaration"] for card in supporting}
        modules = {node["module"] for node in carrier["inventory"]["declarations"]
                   if node["declaration"] in names}
        source_rows = {row["module"]: row for row in receipt["lean_import_closure"]["sources"]}
        if not modules <= set(source_rows):
            raise ValueError("declaration source module is absent from the native closure")
        module_sources = {}
        for module in sorted(modules):
            row = source_rows[module]
            module_sources[module] = _comparison_artifact_bytes(root, commit,
                {key: row[key] for key in ("path", "sha256")})
        records = lean_inventory_source_declaration_records(carrier["inventory"],
            module_sources, declaration_names=names)
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as exc:
        raise issuance.JudgeIssuanceError("comparison declaration source owner: " + str(exc)) from exc
    return [{**card, "declaration_source": records[card["declaration"]]["source"],
             "declaration_source_sha256": records[card["declaration"]]["source_sha256"]}
            for card in supporting]


def _comparison_readable_source_refs(root, folder, source_map, source_ids, refs, frozen):
    """Expose text and visuals selected by the already validated source owners."""
    from scripts import judge_issuance as issuance
    from scripts.source_artifact_companion import resolve_paper_source_artifact_path, semantic_review_source_identity
    from scripts.source_edition_metadata import CLAIM_BINDING_FIELD
    source_path, source_sha = semantic_review_source_identity(source_map)
    readable = {"source_text_refs": {}, "source_visual_refs": {}}

    def add(reference):
        path, error = resolve_paper_source_artifact_path(folder, reference["path"], repository_root=root)
        if error:
            raise issuance.JudgeIssuanceError(error)
        suffix = path.suffix.lower()
        if suffix not in {".tex", ".txt", ".md", ".pdf"}:
            return
        field = "source_visual_refs" if suffix == ".pdf" else "source_text_refs"
        pin = {"path": path.relative_to(root).as_posix(), "sha256": reference["sha256"]}
        if pin not in refs:
            raise issuance.JudgeIssuanceError("comparison readable source is absent from its frozen owner roster")
        if field == "source_text_refs":
            frozen[path.resolve()].decode("utf-8")
        readable[field][pin["path"]] = pin

    for source_id in sorted(source_ids):
        edition_binding = source_map["items"][source_id].get(CLAIM_BINDING_FIELD)
        if edition_binding is not None:
            add(edition_binding["source_artifact_ref"])
            edition = next(e for e in source_map["source_edition_metadata"]["editions"]
                           if e["id"] == edition_binding["edition_id"])
            for reference in edition["artifact_refs"]:
                if Path(reference["path"]).suffix.lower() == ".pdf":
                    add(reference)
        else:
            add({"path": source_path, "sha256": source_sha})
            for reference in (source_map.get("source_pdf_artifact"),
                              source_map.get("source_text_companion", {}).get("visual_primary_scan")):
                if reference is not None:
                    add(reference)
    return {field: [values[path] for path in sorted(values)] for field, values in readable.items()}


def _comparison_definition_roster(cards):
    """Select optional definition names; the native owner reconstructs every body."""
    from scripts import judge_issuance as issuance
    names = set()
    for card in cards:
        if "definition_context" not in card:
            continue
        context = card["definition_context"]
        if not isinstance(context, list) or not context or any(not isinstance(row, Mapping) for row in context):
            raise issuance.JudgeIssuanceError("comparison definition context needs native definition cards")
        current = [row.get("qualified_name") for row in context]
        if (any(not isinstance(name, str) or not name for name in current)
                or current != sorted(set(current))):
            raise issuance.JudgeIssuanceError("comparison definition context roster is not sorted and unique")
        names.update(current)
    return tuple(sorted(names))


def _comparison_lean_evidence_context(root, commit, paper, cards, item, target, supporting):
    """Reconstruct evidence cards from the exact retained dispatch inputs."""
    from scripts import judge_issuance as issuance
    from scripts.foundation_registry import REGISTRY_RELATIVE_PATH, foundation_registry_from_bytes
    from scripts.lean_signature_manifest import RepositoryBuildInputSnapshotProvider

    if not isinstance(cards, list):
        raise issuance.JudgeIssuanceError("comparison Lean evidence context must be a list")
    if not cards:
        return []
    if any(not isinstance(card, Mapping) for card in cards):
        raise issuance.JudgeIssuanceError("comparison Lean evidence cards must be objects")
    names = [card.get("qualified_name") for card in cards]
    if (any(not isinstance(name, str) or not name for name in names)
            or names != sorted(set(names))):
        raise issuance.JudgeIssuanceError("comparison Lean evidence roster must be sorted and unique")
    excluded = {target["declaration"], proof_declaration(item), *[c["declaration"] for c in supporting]}
    if set(names) & excluded:
        raise issuance.JudgeIssuanceError("comparison cannot supply its selected target or support as its own refutation")
    reference = issuance._artifact_ref(cards[0].get("inventory_ref"), label="comparison Lean evidence inventory")
    if (reference["path"] != f"papers/{paper}/audit/supplementary_lean_inventory.json"
            or any(card.get("inventory_ref") != reference for card in cards)):
        raise issuance.JudgeIssuanceError("comparison Lean evidence needs its one same-paper inventory")
    path, raw = _comparison_artifact_bytes(root, commit, reference)
    record = rc._object_from_bytes(raw, path)
    frozen = {path: raw}
    closure_ref = record["lean_import_closure_ref"]
    if closure_ref.get("path") != f"papers/{paper}/audit/LEAN_IMPORT_CLOSURE_RECEIPT.json":
        raise issuance.JudgeIssuanceError("comparison Lean evidence import closure belongs to another paper")
    path, raw = _comparison_artifact_bytes(root, commit, closure_ref)
    frozen[path] = raw
    from scripts.lean_import_closure import validated_lean_import_closure_receipt_payload
    closure = validated_lean_import_closure_receipt_payload(json.loads(raw), paper=paper)["lean_import_closure"]
    for row in [*closure["sources"], *record["native_producer"]["sources"]]:
        path, raw = _comparison_artifact_bytes(root, commit, {k: row[k] for k in ("path", "sha256")})
        if path in frozen and frozen[path] != raw:
            raise issuance.JudgeIssuanceError("comparison Lean evidence contains conflicting input bytes")
        frozen[path] = raw
    controls = {row["path"]: row for row in closure["build_controls"]}
    for relative in [REGISTRY_RELATIVE_PATH.as_posix(), *RepositoryBuildInputSnapshotProvider._CONTROL_PATHS]:
        raw = None
        if commit is not None:
            try:
                raw = subprocess.check_output(["git", "show", commit + ":" + relative], cwd=root, stderr=subprocess.DEVNULL)
            except (OSError, subprocess.CalledProcessError):
                pass
        if raw is None:
            if relative == REGISTRY_RELATIVE_PATH.as_posix():
                from scripts.retained_artifact_bytes import read_matching_retained_artifact
                def matches_registry(candidate):
                    try:
                        return foundation_registry_from_bytes(candidate).sha256 == record["foundation_registry_sha256"]
                    except (ValueError, TypeError, KeyError, UnicodeError):
                        return False
                try:
                    raw = read_matching_retained_artifact(root, relative, matches_registry)
                except (OSError, ValueError) as exc:
                    raise issuance.JudgeIssuanceError("comparison Lean evidence lacks its foundation registry") from exc
            else:
                row = controls.get(relative)
                if row is None:
                    raise issuance.JudgeIssuanceError("comparison Lean evidence lacks a pinned build control")
                _, raw = _comparison_artifact_bytes(root, commit, {k: row[k] for k in ("path", "sha256")})
                if len(raw) != row["byte_length"]:
                    raise issuance.JudgeIssuanceError("comparison Lean evidence build control length differs")
        frozen[root / relative] = raw
    try:
        return rc.source_error_lean_evidence_context(root / "papers" / paper, names,
            file_bytes_override=frozen, definition_declarations=_comparison_definition_roster(cards))
    except (OSError, ValueError, TypeError, KeyError) as exc:
        raise issuance.JudgeIssuanceError("comparison Lean evidence owner: " + str(exc)) from exc


def validate_current_comparison_evidence_context(root, visible):
    """Fresh issuance/capture rechecks the live owner, separate from Git replay."""
    from scripts import judge_issuance as issuance
    cards = visible.get("lean_evidence_context", [])
    if not cards:
        return
    try:
        current = rc.source_error_lean_evidence_context(Path(root) / "papers" / visible["paper"],
            [card["qualified_name"] for card in cards],
            definition_declarations=_comparison_definition_roster(cards))
    except (OSError, ValueError, TypeError, KeyError) as exc:
        raise issuance.JudgeIssuanceError("current comparison Lean evidence owner: " + str(exc)) from exc
    if current != cards:
        raise issuance.JudgeIssuanceError("comparison Lean evidence changed after dispatch")


def _comparison_source_status(root, commit, paper, source_id, record, item, target):
    """Bind nonaccepting source status to its exact frozen native comparison."""
    from scripts import judge_issuance as issuance
    from scripts.direct_semantic_review_binding import reusable_direct_source_spec_status, LEAN_TARGET_PROTOCOL
    from scripts.source_review_input import source_semantic_input_bundle, statement_digest
    from scripts.corrected_target_identity import corrected_target_review_digest
    from scripts.obligation_routes import EvidenceRoute
    from scripts.v11_screening_contract import validate_v11_screening_container

    semantic = item["semantic_review_ref"]
    if semantic["basis"] != "source_status":
        return None
    reference = semantic["source_status_ledger_ref"]
    if reference["path"] != f"papers/{paper}/audit/v11_raw_source_spec_screening.json":
        raise issuance.JudgeIssuanceError("comparison source-status ledger belongs to another owner")
    _, raw = _comparison_artifact_bytes(root, commit, {k: reference[k] for k in ("path", "sha256")})
    if len(raw) != reference["byte_length"]:
        raise issuance.JudgeIssuanceError("comparison source-status ledger byte length changed")
    ledger = json.loads(raw)
    validation = validate_v11_screening_container(ledger, paper=paper)
    if ledger.get("schema") != 3 or not validation.current:
        raise issuance.JudgeIssuanceError("comparison source-status ledger is not current")
    text, bundle, error = source_semantic_input_bundle(record, require_context_roles=True)
    if error:
        raise issuance.JudgeIssuanceError(error)
    corrected = record.get("corrected_target", {})
    identity = {"source_input_bundle_sha256": bundle,
        "paper_statement_sha256": statement_digest(text),
        "lean_expanded_statement_sha256": target["display_sha256"],
        "lean_target_protocol": target.get("lean_target_protocol", LEAN_TARGET_PROTOCOL),
        "coverage_status": record.get("coverage_status", ""),
        "corrected_target_sha256": corrected.get("corrected_target_sha256", ""),
        "corrected_target_review_sha256": corrected_target_review_digest(corrected) if corrected else ""}
    candidates = [row for row in ledger["items"].values()
                  if reusable_direct_source_spec_status(row, identity) is not None]
    if len(candidates) != 1:
        raise issuance.JudgeIssuanceError("comparison source-status opinion is missing, stale or ambiguous")
    route = EvidenceRoute.from_source_item(source_id, record)
    if route.spec_declaration != target["declaration"]:
        raise issuance.JudgeIssuanceError("comparison source-status target differs from its typed route")
    row = dict(candidates[0], source_item=source_id, semantic_target_declaration=target["declaration"])
    if route.semantic_review_declaration == target["declaration"]:
        row.pop("semantic_review_declaration", None)
    else:
        row["semantic_review_declaration"] = route.semantic_review_declaration
    expected = rc._semantic_reporting_fields(record, row,
        source_status_ledger_ref=reference)["semantic_review_ref"]
    if semantic != expected:
        raise issuance.JudgeIssuanceError("comparison source-status reference differs from its exact opinion")
    return {"acceptance_credential": False, **copy.deepcopy(semantic), "reason": row["reason"]}


def _comparison_visible_projection(root, visible, *, parent_context=None, current_context=None,
                                   retained_source_id=None):
    """Reproduce only input material from pinned owners, never earlier verdicts."""
    from scripts import judge_issuance as issuance
    from scripts.source_review_input import approved_corrected_target_review_context
    protocol = visible.get("comparison_input_protocol") if isinstance(visible, Mapping) else None
    if protocol not in {COMPARISON_INPUT_PROTOCOL_V6, COMPARISON_INPUT_PROTOCOL_V7}:
        raise issuance.JudgeIssuanceError("unsupported native comparison input protocol")
    fields = COMPARISON_INPUT_FIELDS | {"source_visual_refs", "source_text_refs", "lean_evidence_context"}
    if protocol == COMPARISON_INPUT_PROTOCOL_V7:
        fields |= {"pending_owner_ref"}
    issuance._fields(visible, required=fields, label="native comparison input")
    pred_ref = visible["predecessor_ref"]
    try:
        if (protocol in {COMPARISON_INPUT_PROTOCOL_V6, COMPARISON_INPUT_PROTOCOL_V7}
                and isinstance(pred_ref, dict) and "commit_oid" not in pred_ref):
            old = _content_predecessor(pred_ref, root)
        else:
            old = _git_predecessor(pred_ref, root, trusted_revision="HEAD")
    except (OSError, subprocess.CalledProcessError, rc.ClassificationError) as exc:
        if (protocol in {COMPARISON_INPUT_PROTOCOL_V6, COMPARISON_INPUT_PROTOCOL_V7}
                and isinstance(pred_ref, dict) and set(pred_ref) == {"path", "sha256"}
                and isinstance(pred_ref["path"], str) and rc.SHA.fullmatch(str(pred_ref["sha256"]))):
            raise issuance.JudgeIssuanceError(
                f"comparison predecessor is unavailable by content: {pred_ref['path']} "
                f"(sha256 {pred_ref['sha256']}); retain the exact paper-local input before replay"
            ) from exc
        raise issuance.JudgeIssuanceError("comparison predecessor material is unavailable") from exc
    if rc.shape_errors(old):
        raise issuance.JudgeIssuanceError("comparison predecessor has an invalid native shape")
    paper, cid = old["paper"], visible["component_id"]
    if (old["schema"] not in {2, 3} or visible["paper"] != paper or not isinstance(cid, str) or not cid.strip()):
        raise issuance.JudgeIssuanceError("comparison needs its exact native predecessor")
    if protocol == COMPARISON_INPUT_PROTOCOL_V7:
        if parent_context is not None:
            raise issuance.JudgeIssuanceError("candidate-owned comparison cannot be a supplement parent")
        _validate_current_pending_result_owner_binding(
            root, visible, old, context=current_context, retained_source_id=retained_source_id)
    elif pred_ref["path"] != f"papers/{paper}/audit/result_classification.json":
        raise issuance.JudgeIssuanceError("comparison needs its exact native predecessor")
    if parent_context is None and (old["state"] != "pending"
            or old["presentation_review"]["state"] != "pending"
            or old["presentation_review"]["origin"] != "not_issued"):
        raise issuance.JudgeIssuanceError("comparison needs its exact pending native predecessor and unissued reader")
    subject = visible["comparison_subject"]
    issuance._fields(subject, required={"source_item_id", "source_claim_atom_ids", "evidence_ref", "scope",
        "comparison_input_sha256"}, label="comparison subject")
    sid = subject["source_item_id"]
    item = old["evidence_items"].get(sid)
    atoms = subject["source_claim_atom_ids"]
    if (item is None or subject["evidence_ref"] != sid or not isinstance(atoms, list) or not atoms
            or len(atoms) != len(set(atoms)) or not set(atoms) <= set(item["source_claim_atom_ids"])
            or subject["scope"] != {"kind": "whole", "target_selector": "whole"}
            or subject["comparison_input_sha256"] != rc.digest(semantic_input(item))):
        raise issuance.JudgeIssuanceError("comparison subject differs from its source, atoms or authenticated whole target")
    previous = old["components"].get(cid)
    if parent_context is None and previous is not None and (previous["review"]["state"] != "pending"
            or component_material_identity(previous) != component_material_identity(subject)):
        raise issuance.JudgeIssuanceError("fresh comparison cannot replace an accepted component or change its material scope")
    if parent_context is not None:
        payload, basis = parent_context
        parent = payload["components"].get(cid)
        if (not basis.authenticated or basis.paper != paper or payload["paper"] != paper
                or payload["evidence_items"] != {sid: evidence_item(item) for sid, item in basis.items.items()}
                or sid not in payload["evidence_items"]
                or semantic_input(item) != semantic_input(payload["evidence_items"][sid])
                or parent is None
                or (previous is not None and (
                    previous["review"]["state"] not in {"accepted", "pending"}
                    or component_material_identity(previous) != component_material_identity(subject)))
                or parent["review"]["state"] not in {"accepted", "pending"}
                or component_material_identity(parent) != component_material_identity(subject)):
            raise issuance.JudgeIssuanceError("supplement parent differs from its authenticated current material")
    commit = pred_ref.get("commit_oid")
    frozen = {}
    refs = visible["source_material_refs"]
    if not isinstance(refs, list):
        raise issuance.JudgeIssuanceError("comparison source artifacts must be a list")
    refs = [issuance._artifact_ref(ref, label="comparison source artifact") for ref in refs]
    if len({ref["path"] for ref in refs}) != len(refs):
        raise issuance.JudgeIssuanceError("comparison source artifact roster must be unique")
    for reference in refs:
        path, raw = _comparison_artifact_bytes(root, commit, reference)
        frozen[path.resolve()] = raw
    folder = root / "papers" / paper
    source_map = rc._object_from_bytes(frozen[(folder / "audit/paper_statement_map.json").resolve()],
                                     folder / "audit/paper_statement_map.json")
    manifest = json.loads(_comparison_artifact_bytes(root, commit, visible["retention_manifest_ref"])[1])
    if visible["retention_manifest_ref"]["path"] != f"papers/{paper}/audit/retained_closeout_evidence.json":
        raise issuance.JudgeIssuanceError("comparison retention manifest belongs to another paper")
    native_ref = visible["native_graph_ref"]
    roots = [r for r in manifest["roots"] if r["kind"] == "v11_lean_review_graph"]
    if manifest["paper"] != paper or len(roots) != 1 or any(native_ref[k] != roots[0][k] for k in ("path", "sha256")):
        raise issuance.JudgeIssuanceError("comparison graph is not the paper's retained native root")
    carrier_raw = _comparison_artifact_bytes(root, commit, native_ref)[1]
    _, _, carrier = _comparison_prepared_native_surface(carrier_raw)
    if carrier["paper"] != paper:
        raise issuance.JudgeIssuanceError("comparison native graph belongs to another paper")
    proof = item["proof_evidence"]
    spec = proof.get("realization_record", proof.get("original_audit_reference", {}))["spec_declaration"]
    target, supporting = _comparison_native_targets(carrier_raw, spec, include_coordinates=True)
    supporting = _comparison_supporting_source_context(root, commit, paper, carrier, supporting)
    if target["display_sha256"] != item["expanded_target_sha256"]:
        raise issuance.JudgeIssuanceError("comparison display differs from the selected target identity")
    source_ids = {sid}
    roles = {"paper", "library"}
    for card in supporting:
        routes = source_map.get(f"{card['role']}_semantic_prerequisite_sources", {})
        if card["role"] in roles and card["declaration"] in routes:
            source_ids.add(routes[card["declaration"]])
    source = _source_review_basis(folder, sorted(source_ids), repository_root=root,
                                 file_bytes_override=frozen, comparison_subject_id=sid,
                                 include_declared_pdf=True, include_source_region_inputs=True)
    if refs != source["retained_input_refs"]:
        raise issuance.JudgeIssuanceError("comparison source artifacts differ from their owning projection")
    for key in ("source_bundle_sha256", "governing_context_sha256", "source_component_sha256s"):
        if source["items"][sid][key] != item[key]:
            raise issuance.JudgeIssuanceError("comparison source preimage differs from its native evidence item")
    # Authenticate the retained source-status opinion as owner evidence, but
    # do not expose its verdict or reason to this independent comparison.
    _comparison_source_status(root, commit, paper, sid, source_map["items"][sid], item, target)
    inputs = []
    for source_id in sorted(source_ids):
        corrected, error = approved_corrected_target_review_context(source_map["items"][source_id])
        if error:
            raise issuance.JudgeIssuanceError(error)
        inputs.append({"source_item_id": source_id, **source["packet_inputs"][source_id],
            "approved_corrected_target": corrected,
            "source_bundle_sha256": source["items"][source_id]["source_bundle_sha256"],
            "governing_context_sha256": source["items"][source_id]["governing_context_sha256"],
            "source_claim_atom_ids": source["items"][source_id]["source_claim_atom_ids"],
            "source_component_sha256s": source["items"][source_id]["source_component_sha256s"]})
    for field, relative in (("prompt_ref", COMPARISON_PROMPT), ("response_schema_ref", COMPARISON_SCHEMA),
                            ("policy_ref", rc.policy_path(old["policy_version"]).relative_to(rc.ROOT).as_posix())):
        if visible[field]["path"] != relative:
            raise issuance.JudgeIssuanceError("comparison dispatch uses another protocol asset")
        asset_path, asset_raw = _comparison_artifact_bytes(root, commit, visible[field])
        if field == "policy_ref" and rc._object_from_bytes(asset_raw, asset_path) != rc.policy_for_record(old):
            raise issuance.JudgeIssuanceError("comparison policy bytes differ from the predecessor's version/digest binding")
    result = {**visible, "source_inputs": inputs, "expanded_target": target,
        "supporting_declarations": supporting, "checked_proof_coverage": proof["coverage"]}
    from scripts.source_artifact_companion import resolve_paper_source_artifact_path
    visual = source_map.get("source_pdf_artifact")
    result["source_visual_refs"] = []
    if visual:
        path, error = resolve_paper_source_artifact_path(folder, visual["path"], repository_root=root)
        if error:
            raise issuance.JudgeIssuanceError(error)
        result["source_visual_refs"] = [ref for ref in refs if ref["path"] == path.relative_to(root).as_posix()]
    result.update(_comparison_readable_source_refs(root, folder, source_map, source_ids, refs, frozen))
    result["lean_evidence_context"] = _comparison_lean_evidence_context(root, commit, paper,
        visible["lean_evidence_context"], item, target, supporting)
    return result, old


def _validated_current_v11_context(root, paper, current_context):
    """Accept private cache reuse only from this paper's issued V11 transaction."""

    if current_context is None:
        return None
    from scripts import judge_issuance as issuance
    from scripts.evidence_run_context import V11EvidenceRunContext

    if (not isinstance(current_context, V11EvidenceRunContext)
            or not current_context.issued_by_builder
            or current_context.folder.resolve() != (Path(root) / "papers" / paper).resolve()):
        raise issuance.JudgeIssuanceError(
            "native comparison context is not this caller root's issued V11 transaction"
        )
    return current_context


def _validate_comparison_input(visible, binding, *, repository_root=None, parent_context=None,
                               current_context=None, retained_source_id=None):
    from scripts import judge_issuance as issuance
    root = Path(repository_root or rc.ROOT).resolve()
    expected, old = _comparison_visible_projection(root, visible,
                                                  parent_context=parent_context,
                                                  current_context=current_context,
                                                  **({"retained_source_id": retained_source_id}
                                                     if retained_source_id is not None else {}))
    if (visible != expected or binding["material_identity_sha256"] != component_material_identity(visible["comparison_subject"])
            or binding["subject_scope_sha256"] != decision_scope_identity(visible["paper"], "result_relationship", visible["component_id"])):
        raise issuance.JudgeIssuanceError("comparison input differs from its exact owner projection or task binding")
    return old


def validate_managed_comparison_input(
    visible, binding, *, repository_root=None, _native_current_context=None,
    _retained_source_id=None,
):
    """Authenticate a fresh comparison; supplement context cannot relax this gate."""
    root = Path(repository_root or rc.ROOT).resolve()
    current_context = None
    if (_native_current_context is not None and isinstance(visible, Mapping)
            and isinstance(visible.get("paper"), str)):
        current_context = _validated_current_v11_context(
            root, visible["paper"], _native_current_context,
        )
    return _validate_comparison_input(
        visible, binding, repository_root=root, current_context=current_context,
        **({"retained_source_id": _retained_source_id} if _retained_source_id is not None else {}),
    )


def _validate_current_pending_result_owner_binding(root, visible, old, *, context=None,
                                                   retained_source_id=None):
    """Recheck the live V7 owner without replaying its immutable source projection."""

    if visible.get("comparison_input_protocol") != COMPARISON_INPUT_PROTOCOL_V7:
        return
    if (retained_source_id is not None
            and visible.get("comparison_subject", {}).get("source_item_id") != retained_source_id):
        raise ValueError("retained comparison names a different current source")
    try:
        paper, predecessor = old["paper"], visible["predecessor_ref"]
    except (KeyError, TypeError) as exc:
        raise ValueError("candidate-owned comparison lacks its authenticated predecessor") from exc
    owned, owned_ref = resolve_current_pending_result_owner(
        root, paper, visible["pending_owner_ref"], context=context,
        **({"retained_source_id": retained_source_id} if retained_source_id is not None else {}))
    if old != owned or predecessor != owned_ref:
        from scripts import judge_issuance as issuance
        raise issuance.JudgeIssuanceError("comparison differs from its exact pending owner predecessor")
    if retained_source_id is not None:
        validate_current_comparison_evidence_context(root, visible)


def managed_comparison_binding(visible, *, repository_root=None, _native_current_context=None):
    """Project the native task identities and authenticate their frozen inputs."""
    binding = {
        "subject_scope_sha256": decision_scope_identity(visible["paper"], "result_relationship", visible["component_id"]),
        "material_identity_sha256": component_material_identity(visible["comparison_subject"]),
    }
    validate_managed_comparison_input(visible, binding, repository_root=repository_root,
                                      _native_current_context=_native_current_context)
    return binding


def comparison_review_material(root, paper, component_id, source_item_id, *, context=None,
                               pending_owner_ref=None, lean_evidence_declarations=(),
                               lean_evidence_definition_declarations=()):
    """Freeze current native material for one fresh whole-result comparison."""
    return _comparison_material(root, paper, component_id, source_item_id, context=context,
                                pending_owner_ref=pending_owner_ref,
                                lean_evidence_declarations=lean_evidence_declarations,
                                lean_evidence_definition_declarations=lean_evidence_definition_declarations)


def supplement_parent_comparison_material(root, paper, component_id, *, context=None):
    """Read a parent's material without its verdict; retain exact bytes for later replay."""
    return _comparison_material(root, paper, component_id, None, context=context,
                                supplement_parent=True)


def _comparison_material(root, paper, component_id, source_item_id, *, context=None,
                         lean_evidence_declarations=(), lean_evidence_definition_declarations=(),
                         supplement_parent=False, pending_owner_ref=None):
    from scripts.current_closeout.evidence_transaction import build_current_v11_context_with_graph_checkpoint
    root = Path(root).resolve()
    if lean_evidence_definition_declarations and not lean_evidence_declarations:
        raise rc.ClassificationError("definition context needs a supplied evidence theorem")
    folder = root / "papers" / paper
    context = context or build_current_v11_context_with_graph_checkpoint(folder, repository_root=root)
    if supplement_parent and pending_owner_ref is not None:
        raise rc.ClassificationError("supplement comparison cannot replace a pending owner record")
    if pending_owner_ref is not None:
        # Fresh candidate-owned comparisons bind the live owner by content.
        # The commit locator on an older caller's reference grants no authority.
        if not isinstance(pending_owner_ref, Mapping) or set(pending_owner_ref) not in (
                {"path", "sha256"}, {"commit_oid", "path", "sha256"}):
            raise rc.ClassificationError("pending owner needs an exact path and digest")
        pending_owner_ref = {key: pending_owner_ref[key] for key in ("path", "sha256")}
    if pending_owner_ref is None:
        from scripts.retained_artifact_bytes import literal_artifact_path
        path = folder / "audit/result_classification.json"
        try:
            relative = literal_artifact_path(path.relative_to(root).as_posix())
        except ValueError as exc:
            raise rc.ClassificationError("comparison predecessor needs a bounded literal path") from exc
        if any((root / Path(*Path(relative).parts[:i])).is_symlink()
                for i in range(1, len(Path(relative).parts) + 1)) or not path.is_file():
            raise rc.ClassificationError("comparison preparation needs a literal live predecessor")
        raw = path.read_bytes()
        old = rc._object_from_bytes(raw, path)
        pred = {"path": relative, "sha256": hashlib.sha256(raw).hexdigest()}
    else:
        old, pred = resolve_current_pending_result_owner(root, paper, pending_owner_ref, context=context)
        path = root / pred["path"]
        raw = path.read_bytes()
    basis = rc.basis_for_record(folder, old, **({} if supplement_parent else {"context": context}))
    if (not basis.authenticated or basis.paper != paper
            or old["evidence_items"] != {sid: evidence_item(item) for sid, item in basis.items.items()}):
        raise rc.ClassificationError("comparison dispatch needs the complete authenticated current evidence map")
    if supplement_parent:
        component = old["components"].get(component_id)
        if component is None:
            raise rc.ClassificationError("supplement parent must be an existing native component")
        source_item_id = component["source_item_id"]
    item = old["evidence_items"][source_item_id]
    subject = {"source_item_id": source_item_id, "source_claim_atom_ids": item["source_claim_atom_ids"],
        "evidence_ref": source_item_id, "scope": {"kind": "whole", "target_selector": "whole"},
        "comparison_input_sha256": rc.digest(semantic_input(item))}
    if hashlib.sha256(raw).hexdigest() != pred["sha256"]:
        raise rc.ClassificationError("checkpoint native predecessor before comparison dispatch")
    snapshot = context.v11_lean_review_graph_snapshot
    if snapshot is None or snapshot.raw_bytes is None:
        raise rc.ClassificationError("comparison dispatch needs retained native graph bytes")
    spec = item["proof_evidence"]["realization_record"]["spec_declaration"]
    _, support = _comparison_native_targets(snapshot.raw_bytes, spec)
    source_ids = {source_item_id}
    for card in support:
        routes = context.statement_map.get(f"{card['role']}_semantic_prerequisite_sources", {})
        if card["role"] in {"paper", "library"} and card["declaration"] in routes:
            source_ids.add(routes[card["declaration"]])
    source = _source_review_basis(folder, sorted(source_ids), repository_root=root,
                                 file_bytes_override=context.file_bytes_override(),
                                 comparison_subject_id=source_item_id, include_declared_pdf=True)
    def pin(relative):
        path = root / relative
        if any((root / Path(*Path(relative).parts[:i])).is_symlink()
                for i in range(1, len(Path(relative).parts) + 1)) or not path.is_file():
            raise rc.ClassificationError("comparison preparation needs literal live artifacts")
        ref = {"path": relative, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        path, retained = _comparison_artifact_bytes(root, None, ref)
        if path.read_bytes() != retained:
            raise rc.ClassificationError("checkpoint comparison input before dispatch: " + relative)
        return ref
    protocol = (COMPARISON_INPUT_PROTOCOL_V7 if pending_owner_ref is not None
                else COMPARISON_INPUT_PROTOCOL)
    visible = {"comparison_input_protocol": protocol,
        "paper": paper, "component_id": component_id, "predecessor_ref": pred,
        "comparison_subject": subject, "source_material_refs": source["retained_input_refs"],
        "source_visual_refs": [],
        "source_text_refs": [],
        "retention_manifest_ref": pin(f"papers/{paper}/audit/retained_closeout_evidence.json"),
        "native_graph_ref": pin(snapshot.path.relative_to(root).as_posix()),
        "prompt_ref": pin(COMPARISON_PROMPT), "response_schema_ref": pin(COMPARISON_SCHEMA),
        "policy_ref": pin(rc.policy_path(old["policy_version"]).relative_to(rc.ROOT).as_posix()),
        "source_inputs": [], "expanded_target": {}, "supporting_declarations": [], "checked_proof_coverage": "",
        "lean_evidence_context": (rc.source_error_lean_evidence_context(folder, lean_evidence_declarations,
                                  definition_declarations=lean_evidence_definition_declarations)
                                  if lean_evidence_declarations else [])}
    if pending_owner_ref is not None:
        visible["pending_owner_ref"] = copy.deepcopy(pending_owner_ref)
    parent_context = (old, basis) if supplement_parent else None
    visible, _ = _comparison_visible_projection(root, visible, parent_context=parent_context,
                                                 current_context=context)
    for reference in visible["source_material_refs"]:
        pin(reference["path"])
    binding = {"subject_scope_sha256": decision_scope_identity(paper, "result_relationship", component_id),
        "material_identity_sha256": component_material_identity(subject)}
    _validate_comparison_input(visible, binding, repository_root=root, parent_context=parent_context,
                               current_context=context)
    validate_current_comparison_evidence_context(root, visible)
    if path.read_bytes() != raw or context.changed_input_paths():
        raise rc.ClassificationError("comparison inputs changed during capture")
    # Preserve only the exact predecessor needed to replay this comparison.
    from scripts.retained_artifact_bytes import retain_paper_input
    retain_paper_input(root, pred)
    return visible


def located_comparison_findings(assessment):
    """Key scoped facts without aligning prose or unlocated historical rows."""
    rows = {}
    for facts in [assessment["facts"], *[f["facts"] for f in assessment["additional_findings"]]]:
        for family, field in (("premise", "premise_findings"), ("material_difference", "material_differences")):
            for entry in facts[field]:
                locator = rc.finding_locator(entry)
                if locator is None:
                    continue
                key = (family, *(() if family == "premise" else (entry["scope"], entry["kind"])),
                       tuple(locator["source_claim_atom_ids"]), tuple(locator["target_claim_atom_refs"]))
                if key in rows:
                    raise rc.ClassificationError("duplicate scoped finding locator across comparison facts")
                rows[key] = entry
    return rows


def comparison_finding_locator_errors(assessment, visible, *, require_locators=False):
    """Authenticate selected coordinates, not the reviewer's mathematical choice."""
    errors = []
    source_atoms = set(visible["comparison_subject"]["source_claim_atom_ids"])
    target_atoms = [a["ref"] for a in visible.get("expanded_target", {}).get("review_claim_atoms", [])]
    for facts in [assessment["facts"], *[f["facts"] for f in assessment["additional_findings"]]]:
        for field in ("premise_findings", "material_differences"):
            for entry in facts[field]:
                try:
                    locator = rc.finding_locator(entry)
                    if locator is None:
                        if require_locators:
                            errors.append("successor comparison requires a finding locator for every premise and difference")
                        continue
                    if not set(locator["source_claim_atom_ids"]) <= source_atoms:
                        errors.append("finding locator contains an out-of-subject source atom")
                    if any(target_atoms.count(ref) != 1 for ref in locator["target_claim_atom_refs"]):
                        errors.append("finding locator needs unique supplied Lean target atoms")
                    qualified = (entry.get("provenance") in {"additional", "supported_interpretation"}
                        if field == "premise_findings" else facts["relationship"] in {
                            "clarified_interpretation", "local_typo", "additional_assumptions", "changed_conclusion"})
                    if require_locators and qualified and "qualification_evidence" not in entry:
                        errors.append("successor qualification requires an explicit evidence grade")
                except rc.ClassificationError as exc:
                    errors.append(str(exc))
    try:
        located_comparison_findings(assessment)
    except rc.ClassificationError as exc:
        errors.append(str(exc))
    return tuple(dict.fromkeys(errors))


def managed_comparison_identity(bundle, assessment):
    return comparison_identity({**bundle["judge_visible_input"]["comparison_subject"],
        "facts": assessment["facts"], "additional_findings": assessment["additional_findings"]})


def validate_managed_comparison_assessment(
    bundle, output, *, repository_root=None, _native_current_context=None,
):
    root = Path(repository_root or rc.ROOT).resolve()
    old = validate_managed_comparison_input(
        bundle["judge_visible_input"], bundle["assessment_binding"], repository_root=root,
        _native_current_context=_native_current_context,
    )
    return _validate_managed_comparison_assessment_from_predecessor(
        bundle, output, old, repository_root=root,
        _native_current_context=_native_current_context,
    )


def _validate_managed_comparison_assessment_from_predecessor(
    bundle, output, old, *, repository_root=None, _native_current_context=None,
    _retained_source_id=None,
):
    """Validate native facts using the predecessor authenticated by this bundle call."""

    from scripts import judge_issuance as issuance
    root = Path(repository_root or rc.ROOT).resolve()
    assessment = output["result_relationship_assessment"]
    validate_comparison_assessment_shape(assessment)
    visible = bundle["judge_visible_input"]
    current_context = _validated_current_v11_context(
        root, visible["paper"], _native_current_context,
    ) if _native_current_context is not None else None
    _validate_current_pending_result_owner_binding(root, visible, old, context=current_context,
        **({"retained_source_id": _retained_source_id} if _retained_source_id is not None else {}))
    inspected = assessment.get("inspected_visual_source_refs")
    supplied = visible["source_visual_refs"]
    if (not isinstance(inspected, list) or any(ref not in supplied for ref in inspected)
            or (output["decision"] != "uncertain" and inspected != supplied)):
        raise issuance.JudgeIssuanceError("comparison must acknowledge its exact supplied visual source artifacts")
    if assessment["material_identity_sha256"] != bundle["assessment_binding"]["material_identity_sha256"]:
        raise issuance.JudgeIssuanceError("comparison assessment binds another material")
    outer, native = output["uncertainty"], assessment["uncertainty"]
    p = rc.policy_for_record(old)
    if any(not set(labels) <= set(p["labels"]) for labels in outer["candidate_outcomes"]):
        raise issuance.JudgeIssuanceError("comparison uncertainty contains labels outside the bound policy")
    kinds = {"none": "none", "missing_evidence": "missing_evidence",
        "borderline_classification": "borderline_policy", "conflicting_evidence": "other"}
    if (outer["state"] != ("resolved" if native["state"] == "resolved" else "unresolved")
            or outer["kind"] != kinds[native["kind"]]
            or outer["candidate_outcomes"] != native["candidate_label_sets"]
            or any(outer[k] != native[k] for k in ("reason", "resolution_needed"))):
        raise issuance.JudgeIssuanceError("generic and native comparison uncertainty differ")
    if any(k in output for k in ("public_explanation", "memo_ref")):
        raise issuance.JudgeIssuanceError("native comparison assessment owns its public wording")
    component = {**bundle["judge_visible_input"]["comparison_subject"], **{k: assessment[k] for k in COMPARISON_ASSESSMENT_FIELDS if k != "uncertainty"},
        "review": {"state": "pending"}}
    visible = bundle["judge_visible_input"]
    frozen_corrigenda = {}
    for facts in [component["facts"], *[f["facts"] for f in component["additional_findings"]]]:
        for entry in [*facts["material_differences"], *facts["premise_findings"]]:
            for support in entry.get("source_error_evidence", {}).get("corrigendum_evidence", []):
                reference = support["artifact_ref"]
                if reference in visible["source_material_refs"]:
                    path, raw = _comparison_artifact_bytes(root, visible["predecessor_ref"].get("commit_oid"), reference)
                    frozen_corrigenda[path.resolve()] = raw
    problems = list(source_error_evidence_errors(old, component,
        require_corrected_target_disclosure=output["decision"] != "uncertain",
        repository_root=root, file_bytes_override=frozen_corrigenda,
        source_material_refs=visible["source_material_refs"],
        supplied_lean_proofs={card["proof_basis_ref"]["declaration"]: card["proof_basis_ref"]
                            for card in visible.get("lean_evidence_context", [])}))
    problems.extend(comparison_finding_locator_errors(assessment, visible,
        require_locators=bundle["run_manifest"]["prompt_version"] == COMPARISON_PROMPT_VERSION_COORDINATES))
    if len({f["id"] for f in assessment["additional_findings"]}) != len(assessment["additional_findings"]):
        problems.append("native comparison finding IDs must be unique")
    problems.extend(public_memo_errors(assessment["memo_ref"]))
    for uncertainty in (native, *[f["uncertainty"] for f in assessment["additional_findings"]]):
        problems.extend(uncertainty_errors(uncertainty, accepted=False, comparison_policy=p))
    for facts in (assessment["facts"], *[f["facts"] for f in assessment["additional_findings"]]):
        if any(change["scope"] == "proof" or change["kind"] == "proof" or "proof_change" in change
               for change in facts["material_differences"]):
            problems.append("statement comparison cannot assert an unsupplied source/Lean proof relationship")
    if problems:
        raise issuance.JudgeIssuanceError("comparison native facts: " + "; ".join(problems))
    if output["decision"] == "uncertain":
        if native["state"] != "uncertain" or assessment["public_explanation"] or assessment["memo_ref"]:
            raise issuance.JudgeIssuanceError("unresolved comparison cannot claim a resolved finding or public wording")
        return assessment
    if native["state"] != "resolved" or any(f["uncertainty"]["state"] != "resolved" for f in assessment["additional_findings"]):
        raise issuance.JudgeIssuanceError("resolved comparison requires resolved native findings")
    labels = component_labels(old, component)
    semantic = old["evidence_items"][component["evidence_ref"]]["semantic_review_ref"]
    if labels == ["exact"] and semantic["basis"] == "source_status" and semantic["judgment"] != "matches":
        raise issuance.JudgeIssuanceError("adverse, uncertain or corrected source status cannot be issued as Exact")
    if output["decision"] != labels[0] or [f["label"] for f in output["findings"]] != labels:
        raise issuance.JudgeIssuanceError("comparison decisions differ from their native facts and checked proof coverage")
    if labels == ["exact"] and (assessment["public_explanation"] or assessment["memo_ref"]):
        raise issuance.JudgeIssuanceError("Exact comparison needs no public explanation or memo")
    if labels != ["exact"] and not assessment["public_explanation"].strip():
        raise issuance.JudgeIssuanceError("qualified comparison needs its native public explanation")
    return assessment


def prepare_comparison_successor(payload, basis, component_ids, *, reviewer, reason, evidence_refs):
    """Reopen explicit accepted whole-result proposals without issuing a decision.

    The caller supplies the existing authenticated current basis. Original
    findings, review decisions and issuance remain intact; only the selected
    acceptance states change. The editorial history records the request, and
    ordinary comparison capture later retains the actual old/new decisions.
    This helper writes nothing and adds no predecessor-ancestry requirement.
    """
    problems = rc.shape_errors(payload)
    if problems or payload.get("schema") not in (2, 3):
        raise rc.ClassificationError("comparison successor predecessor: " + "; ".join(problems))
    reader = payload["presentation_review"]
    if (payload["state"] != "pending" or reader["state"] != "pending"
            or reader["origin"] != "not_issued" or reader["reviewer"]
            or reader["exact_cells_have_no_unnecessary_description"]
            or reader["non_exact_assessments"]
            or any(key in reader for key in ("issuance_ref", "visible_input_sha256", "task_ref"))):
        raise rc.ClassificationError("comparison successor needs a genuinely unissued pending reader")
    if payload["schema"] == 3:
        from scripts.result_proof_relationship import is_result_only_record
        if not is_result_only_record(payload):
            raise rc.ClassificationError("comparison successor cannot reopen a populated or issued proof lane")
    if (not basis.authenticated or basis.paper != payload["paper"]
            or payload["evidence_items"] != {sid: evidence_item(item) for sid, item in basis.items.items()}):
        raise rc.ClassificationError("comparison successor needs the exact authenticated current evidence map")
    if (not isinstance(component_ids, (list, tuple)) or not component_ids
            or any(not isinstance(cid, str) or not cid.strip() for cid in component_ids)
            or len(set(component_ids)) != len(component_ids)
            or not set(component_ids) <= set(payload["components"])):
        raise rc.ClassificationError("comparison successor needs explicit unique existing component IDs")
    rc._text(reviewer, "comparison successor proposer")
    rc._text(reason, "comparison successor reason")
    rc._refs(evidence_refs, "comparison successor")
    for cid in component_ids:
        component = payload["components"][cid]
        item = payload["evidence_items"].get(component["evidence_ref"])
        if (component["review"]["state"] != "accepted"
                or item is None
                or component["source_item_id"] != component["evidence_ref"]
                or component["scope"] != {"kind": "whole", "target_selector": "whole"}
                or component["source_claim_atom_ids"] != item["source_claim_atom_ids"]):
            raise rc.ClassificationError(f"{cid}: comparison successor needs accepted whole-result source material")
    problems = consistency_errors(payload, basis=basis, require_complete=False)
    if problems:
        raise rc.ClassificationError("comparison successor predecessor: " + "; ".join(problems))
    if reader["display_sha256"] != rc.digest(display_rows(payload)):
        raise rc.ClassificationError("comparison successor needs a genuinely unissued pending reader with current display")
    result = copy.deepcopy(payload)
    for cid in component_ids:
        component = result["components"][cid]
        component["review"]["state"] = "pending"
        result["history"].append({"kind": "editorial", "component_ids": [cid],
            "old_decision": copy.deepcopy(component["review"]["decision"]),
            "new_decision": copy.deepcopy(component["review"]["decision"]),
            "reason": reason, "evidence_refs": list(evidence_refs),
            "basis_sha256": rc.digest(payload), "reviewer": reviewer})
    result["presentation_review"]["display_sha256"] = rc.digest(display_rows(result))
    problems = consistency_errors(result, basis=basis, require_complete=False)
    if problems:
        raise rc.ClassificationError("prepared comparison successor: " + "; ".join(problems))
    return result


def _validate_native_metadata_capture_predecessor(root, old, payload, visible, assessment, basis, context):
    """Authenticate original proof pins separately from the current native basis."""
    from scripts.current_closeout.lean_review_graph import (
        _well_formed_operational_graph_carrier_inventory, V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE)
    from scripts.lean_signature_manifest import semantic_signature_sha256s_from_inventory
    from scripts.obligation_evidence_contracts import (
        LEAN_IDENTITY_BOUND_REVIEWED_SEMANTIC_TARGET_CONTRACT, PROOF_REALIZATION_CONTRACT)
    from scripts.obligation_evidence_graph import lean_reviewed_semantic_target_leaf, proof_realization_leaf
    from scripts.obligation_routes import EvidenceRouteSet
    from scripts.portable_evidence_identity import portable_evidence_sha256
    from scripts.result_classification_semantic_reuse import proof_scoped
    from scripts.source_claim_atom_schema import graph_native_source_spec_realization_identity_sha256

    if proof_scoped(assessment):
        raise rc.ClassificationError("native metadata capture cannot transport proof-scoped findings")
    snapshot = context.v11_lean_review_graph_snapshot
    if snapshot is None or snapshot.raw_bytes is None:
        raise rc.ClassificationError("native metadata capture needs current retained graph bytes")
    current_graph = json.loads(snapshot.raw_bytes)
    old_graph = json.loads(_comparison_artifact_bytes(root,
        visible["predecessor_ref"].get("commit_oid"), visible["native_graph_ref"])[1])
    for graph in (old_graph, current_graph):
        _well_formed_operational_graph_carrier_inventory(graph, paper=payload["paper"],
            source_semantic_lane=V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE)
    if ({k: v for k, v in old_graph.items() if k not in {"context_input_sha256", "receipt_integrity_sha256"}}
            != {k: v for k, v in current_graph.items() if k not in {"context_input_sha256", "receipt_integrity_sha256"}}):
        raise rc.ClassificationError("native metadata capture needs exact complete inventories and typed requests")
    if set(old["evidence_items"]) != set(payload["evidence_items"]):
        raise rc.ClassificationError("native metadata capture cannot change its source roster")
    signatures = semantic_signature_sha256s_from_inventory(current_graph["inventory"])
    routes = {route.source_item_id: route for route in EvidenceRouteSet.from_source_map(
        context.statement_map).result_routes()}
    for sid, previous in old["evidence_items"].items():
        current = payload["evidence_items"][sid]
        if ({k: v for k, v in previous.items() if k != "proof_evidence"}
                != {k: v for k, v in current.items() if k != "proof_evidence"}):
            raise rc.ClassificationError("native metadata capture source, target or approved context changed")
        proof = current["proof_evidence"]
        native = dict(proof["realization_record"])
        if native["closure_environment_sha256"] != current_graph["context_input_sha256"]:
            raise rc.ClassificationError("current proof environment differs from its current native graph")
        source = context.statement_map["items"][sid]
        # Reconstruct the original immutable pin for comparison only. The
        # current evidence map and context retain their actual environment.
        native["closure_environment_sha256"] = old_graph["context_input_sha256"]
        native["item_identity_sha256"] = graph_native_source_spec_realization_identity_sha256(
            source["semantic_contract"], source_atoms_sha256=native["source_atoms_sha256"],
            spec_closure_sha256=native["spec_closure_sha256"],
            spec_surface_sha256=native["spec_surface_sha256"],
            closure_environment_sha256=native["closure_environment_sha256"])
        route = routes[sid]
        spec = lean_reviewed_semantic_target_leaf(
            contract_sha256=LEAN_IDENTITY_BOUND_REVIEWED_SEMANTIC_TARGET_CONTRACT.contract_sha256,
            semantic_target_kind=route.semantic_review_target_kind.value,
            reviewed_semantic_target_sha256=current["expanded_target_sha256"],
            elaborated_signature_sha256=signatures[route.semantic_review_declaration])
        relation = portable_evidence_sha256({"schema": 1, "authority": "v11_graph_native_realization",
            "item_identity_sha256": native["item_identity_sha256"], "spec_leaf_sha256": spec.leaf_sha256,
            "endpoint_leaf_sha256": proof["proof_endpoint_sha256"], "relation": proof["relation"]})
        realization = proof_realization_leaf(contract_sha256=PROOF_REALIZATION_CONTRACT.contract_sha256,
            spec_declaration_sha256=spec.leaf_sha256, proof_endpoint_sha256=proof["proof_endpoint_sha256"],
            relation=proof["relation"], lean_relation_sha256=relation)
        if previous["proof_evidence"] != {**proof, "realization_record": native,
                "proof_realization_sha256": realization.leaf_sha256}:
            raise rc.ClassificationError("native metadata capture original proof or axiom boundary changed")
    refreshed = refresh_pending_native_basis(old, basis, reviewer="native metadata capture",
        reason="Receive original frozen comparisons for unchanged native mathematical inputs.",
        evidence_refs=[visible["predecessor_ref"]["path"]])
    if refreshed != payload:
        raise rc.ClassificationError("native metadata capture differs from the exact normal metadata successor")


def _empty_composition_capture_predecessor(root, payload, basis, context):
    """Return the exact empty predecessor of a complete mixed first capture.

    This is deliberately narrower than a general historical-capture route.
    The live payload must itself validate as the complete first capture, and a
    replacement receipt must reconstruct that same empty proposal.
    """
    from scripts import result_classification_semantic_reuse as semantic_reuse

    ref = payload.get("semantic_reuse_composition_ref")
    if not ref:
        raise rc.ClassificationError("empty-composition replacement needs a mixed composition reference")
    record = semantic_reuse.read_ref(root, ref)
    if (type(record.get("schema")) is not int or record["schema"] != 2
            or record.get("producer_rule") != semantic_reuse.MIXED_RULE):
        raise rc.ClassificationError("empty-composition replacement requires a schema2 mixed composition")
    expected = semantic_reuse.prepare_successor(root, ref, basis, current_context=context)
    if expected["components"]:
        raise rc.ClassificationError("empty-composition replacement needs an exact empty predecessor")
    problems = semantic_reuse.composition_errors(payload, root=root, basis=basis, current_context=context)
    if problems:
        raise rc.ClassificationError("empty-composition replacement current capture: " + "; ".join(problems))
    return expected


def _parallel_pending_capture_errors(root, predecessor, current, *, basis, context):
    """Accept prior same-material pending captures without reissuing other reviews."""
    if (not _genuinely_unissued_pending_reader(predecessor)
            or not _genuinely_unissued_pending_reader(current)):
        return ("parallel comparison capture needs unissued pending readers",)
    changed_fields = {"components", "report_rows", "presentation_review", "history"}
    if (set(predecessor) != set(current)
            or any(predecessor[k] != current[k] for k in predecessor if k not in changed_fields)):
        return ("parallel comparison capture changed source, policy or inventory",)
    old_components, new_components = predecessor["components"], current["components"]
    if not set(old_components) <= set(new_components):
        return ("parallel comparison capture removed an existing component",)
    events = []
    changed_components = set()
    for cid, old in old_components.items():
        new = new_components[cid]
        if old == new:
            continue
        changed_components.add(cid)
        review = new["review"]
        if (old["review"]["state"] != "pending" or review["state"] != "pending"
                or review["decision"]["actor_kind"] != "llm"
                or component_material_identity(old) != component_material_identity(new)):
            return ("parallel comparison capture altered existing comparison material",)
        events.append({"kind": "classification_adjudication", "component_ids": [cid],
            "old_decision": old["review"]["decision"], "new_decision": review["decision"],
            "reason": "Fresh whole-result review replaces the pending proposal for unchanged material.",
            "basis_sha256": rc.digest(predecessor), "reviewer": review["reviewer"]})
    for cid in set(new_components) - set(old_components):
        review = new_components[cid]["review"]
        if review["state"] != "pending" or review["decision"]["actor_kind"] != "llm":
            return ("parallel comparison additions need retained pending managed reviews",)
    if (current["history"][:len(predecessor["history"])] != predecessor["history"]
            or len(current["history"]) != len(predecessor["history"]) + len(events)
            or any(event not in current["history"][len(predecessor["history"]):] for event in events)):
        return ("parallel comparison capture changed review history",)
    old_rows = predecessor["report_rows"]
    new_rows = current["report_rows"]
    if len(new_rows) < len(old_rows):
        return ("parallel comparison capture removed a report row",)
    for old, new in zip(old_rows, new_rows):
        if ({k: v for k, v in old.items() if k not in {"result", "explanations"}}
                != {k: v for k, v in new.items() if k not in {"result", "explanations"}}):
            return ("parallel comparison capture changed report-row membership",)
        explanations = old.get("explanations", {})
        if not isinstance(explanations, dict):
            return ("parallel comparison capture has invalid row explanations",)
        retained = {cid: text for cid, text in explanations.items()
                    if cid not in changed_components
                    or component_labels(current, new_components[cid]) != ["exact"]}
        if new.get("explanations", {}) != retained:
            return ("parallel comparison capture changed unrelated row explanations",)
    if any(set(row.get("component_ids", [])) - (set(new_components) - set(old_components))
            for row in new_rows[len(old_rows):]):
        return ("parallel comparison capture added an unrelated report row",)
    problems = consistency_errors(current, basis=basis, require_complete=False)
    if problems:
        return problems
    return issuance_errors(current, repository_root=root, require_production=False,
        _native_repository_root=root, _native_current_context=context)


def _prune_exact_row_explanations(payload, component_ids):
    """Remove only stale explanation overrides for freshly Exact components."""
    for row in payload["report_rows"]:
        explanations = row.get("explanations")
        if not isinstance(explanations, dict):
            continue
        for cid in set(explanations) & set(component_ids):
            if component_labels(payload, payload["components"][cid]) == ["exact"]:
                del explanations[cid]
        if not explanations:
            row.pop("explanations")


def same_pending_comparison_evidence(predecessor, current, subject):
    """Compare one frozen subject, without attributing unrelated decisions to it."""
    try:
        source_id = subject["source_item_id"]
        return (
            predecessor["paper"] == current["paper"]
            and predecessor["policy_version"] == current["policy_version"]
            and predecessor["policy_sha256"] == current["policy_sha256"]
            and predecessor["evidence_items"][source_id] == current["evidence_items"][source_id]
            and subject["evidence_ref"] == source_id
            and subject["source_claim_atom_ids"] == current["evidence_items"][source_id]["source_claim_atom_ids"]
            and subject["scope"] == {"kind": "whole", "target_selector": "whole"}
            and subject["comparison_input_sha256"] == rc.digest(semantic_input(current["evidence_items"][source_id]))
        )
    except (KeyError, TypeError, ValueError):
        return False


def capture_comparison_outputs(root, payload, issuance_refs, *, context=None, native_metadata_refresh=False,
                               empty_composition_replacement=False, noncomparison_metadata_refresh=False):
    """Capture authenticated comparisons as fresh pending components.

    Uncertain outputs remain retained receipts, never a manufactured gap. This
    replaces same-material pending proposals in place, retaining their decisions
    in history and their report memberships. It does not accept or publish.
    Explicit native_metadata_refresh accepts only the exact normal metadata
    successor of the independently authenticated original frozen predecessor.
    Explicit empty_composition_replacement replaces pending slots only in a
    current, complete first capture of an exact empty mixed composition; its
    receipt still binds that original empty predecessor.
    Explicit noncomparison_metadata_refresh accepts only a literal source and
    comparison-preserving successor whose row labels, derived reader display,
    and selected-source inventory were mechanically refreshed.
    A mixed successor may also receive a V7 review from a separate pending
    owner when the selected result's complete frozen evidence is unchanged.
    Every source artifact supplied to that review must still match live bytes,
    including the complete source map and visual inputs.
    """
    from scripts import judge_issuance as issuance
    from scripts.current_closeout.evidence_transaction import build_current_v11_context_with_graph_checkpoint
    root = Path(root).resolve()
    folder = root / "papers" / payload["paper"]
    context = context or build_current_v11_context_with_graph_checkpoint(folder, repository_root=root)
    basis = rc.basis_for_record(folder, payload, context=context)
    if (payload["state"] != "pending" or payload["presentation_review"]["origin"] != "not_issued"
            or payload["presentation_review"]["state"] != "pending"):
        raise rc.ClassificationError("fresh comparison capture needs an unissued pending reader")
    expected_evidence = {sid: evidence_item(item) for sid, item in basis.items.items()}
    if not basis.authenticated or basis.paper != payload["paper"] or payload["evidence_items"] != expected_evidence:
        raise rc.ClassificationError("comparison capture needs current authenticated evidence")
    live_predecessor_sha256 = None
    if (type(native_metadata_refresh) is not bool
            or type(empty_composition_replacement) is not bool
            or type(noncomparison_metadata_refresh) is not bool):
        raise rc.ClassificationError("native metadata capture mode must be explicit")
    if sum((native_metadata_refresh, empty_composition_replacement, noncomparison_metadata_refresh)) > 1:
        raise rc.ClassificationError("comparison capture modes are mutually exclusive")
    empty_predecessor = None
    if native_metadata_refresh or empty_composition_replacement or noncomparison_metadata_refresh:
        path = issuance._bounded_file(root, f"papers/{payload['paper']}/{rc.CLASSIFICATION_PATH}",
                                      label="current comparison capture predecessor")
        live_raw = path.read_bytes()
        if rc._object_from_bytes(live_raw, path) != payload:
            raise rc.ClassificationError("comparison capture needs its exact live current predecessor")
        live_predecessor_sha256 = hashlib.sha256(live_raw).hexdigest()
    if empty_composition_replacement:
        empty_predecessor = _empty_composition_capture_predecessor(root, payload, basis, context)
    # The initial resolution is the capture's explicit caller-root check.  It
    # authenticates the exact bundle and native predecessor.  Reuse only that
    # predecessor while assembling this same capture; issuance_errors below
    # independently re-resolves every receipt, including its byte digest.
    resolved = [(
        ref,
        issuance.resolve_issuance_ref(
            root, ref, _include_native_predecessor=True,
            _native_repository_root=root, _native_current_context=context,
        ),
    ) for ref in issuance_refs]
    if any(run["bundle"]["judgment_kind"] != "result_relationship" for _, run in resolved):
        raise rc.ClassificationError("comparison capture received another judgment kind")
    resolved.sort(key=lambda pair: pair[1]["bundle"]["judge_visible_input"]["component_id"])
    ids, predecessor = set(), None
    mixed_checked = False
    checked_pins = {}
    result = copy.deepcopy(payload)
    for ref, run in resolved:
        bundle, receipt = run["bundle"], run["output_receipt"]
        visible, output = bundle["judge_visible_input"], receipt["output"]
        cid = visible["component_id"]
        if cid in ids:
            raise rc.ClassificationError("comparison capture refuses duplicate components")
        ids.add(cid)
        old = run.get("_native_predecessor")
        if old is None:
            # Non-native inputs still receive the established direct check.
            old = validate_managed_comparison_input(
                visible, bundle["assessment_binding"], repository_root=root,
                _native_current_context=context,
            )
        validate_fresh_comparison_protocol_prompt(visible, bundle["run_manifest"])
        validate_current_comparison_evidence_context(root, visible)
        # Different V7 owners may supply independently authenticated mixed
        # components. Other batches retain their shared-predecessor rule.
        pinned = visible["predecessor_ref"]
        mixed = (not (native_metadata_refresh or empty_composition_replacement or noncomparison_metadata_refresh)
            and payload.get("semantic_reuse_composition_ref")
            and visible.get("comparison_input_protocol") == COMPARISON_INPUT_PROTOCOL_V7)
        if predecessor is not None and any(pinned[key] != predecessor[key] for key in ("path", "sha256")) and not mixed:
            raise rc.ClassificationError("comparison batch differs from its exact shared predecessor")
        if empty_composition_replacement:
            if old != empty_predecessor:
                raise rc.ClassificationError("empty-composition replacement differs from its exact original predecessor")
        elif old != payload:
            if noncomparison_metadata_refresh:
                from scripts import result_classification_semantic_reuse as semantic_reuse
                metadata_errors = semantic_reuse.noncomparison_metadata_successor_errors(old, payload, basis=basis)
                if metadata_errors:
                    raise rc.ClassificationError("comparison capture metadata predecessor: " + "; ".join(metadata_errors))
            elif mixed:
                from scripts import result_classification_semantic_reuse as semantic_reuse
                if not mixed_checked:
                    problems = semantic_reuse.composition_errors(payload, root=root, basis=basis, current_context=context)
                    if problems:
                        raise rc.ClassificationError("comparison capture mixed predecessor: " + "; ".join(problems))
                    mixed_checked = True
                if not same_pending_comparison_evidence(old, payload, visible["comparison_subject"]):
                    raise rc.ClassificationError("comparison capture changed the selected frozen evidence")
                issuance._validate_fresh_comparison_inputs(root, visible)
                previous = payload["components"].get(cid)
                if previous is None and (cid != visible["comparison_subject"]["source_item_id"]
                        or any(c["source_item_id"] == cid for c in payload["components"].values())):
                    raise rc.ClassificationError("comparison capture duplicates a represented source item")
            elif not native_metadata_refresh:
                if payload["components"].get(cid) != old["components"].get(cid):
                    raise rc.ClassificationError("comparison batch differs from its exact shared predecessor: reviewed pending proposal changed")
                problems = _parallel_pending_capture_errors(root, old, payload, basis=basis, context=context)
                if problems:
                    raise rc.ClassificationError("comparison batch differs from its exact shared predecessor: " + "; ".join(problems))
                path = root / predecessor["path"] if predecessor is not None else root / pinned["path"]
                live_raw = path.read_bytes()
                if rc._object_from_bytes(live_raw, path) != payload:
                    raise rc.ClassificationError("parallel comparison capture needs its exact live predecessor")
                live_predecessor_sha256 = hashlib.sha256(live_raw).hexdigest()
            else:
                _validate_native_metadata_capture_predecessor(root, old, payload, visible,
                    output["result_relationship_assessment"], basis, context)
        predecessor = visible["predecessor_ref"]
        expected_live_sha256 = predecessor["sha256"] if mixed else (live_predecessor_sha256 or predecessor["sha256"])
        if hashlib.sha256((root / predecessor["path"]).read_bytes()).hexdigest() != expected_live_sha256:
            raise rc.ClassificationError("comparison predecessor changed before capture")
        if predecessor["path"] in checked_pins and checked_pins[predecessor["path"]] != expected_live_sha256:
            raise rc.ClassificationError("comparison predecessor changed between reviews")
        checked_pins[predecessor["path"]] = expected_live_sha256
        previous = payload["components"].get(cid)
        if previous is not None and (previous["review"]["state"] != "pending"
                or component_material_identity(previous) != component_material_identity(visible["comparison_subject"])):
            raise rc.ClassificationError("comparison replacement needs a fresh review of unchanged pending material")
        if output["decision"] == "uncertain":
            continue
        # The resolved receipt already validates the complete native assessment.
        assessment = output["result_relationship_assessment"]
        component = {**copy.deepcopy(visible["comparison_subject"]),
            **{k: copy.deepcopy(assessment[k]) for k in COMPARISON_ASSESSMENT_FIELDS if k != "uncertainty"}}
        comparison = comparison_identity(component)
        labels = component_labels(payload, component)
        actor = receipt["model_runtime_identity"]
        component["review"] = {"state": "pending", "reviewer": actor, "facts_sha256": comparison,
            "proposed_label": labels[0], "rationale": output["rationale"],
            "evidence_refs": [ref["bundle"]["path"], ref["output_receipt"]["path"]],
            "public_attribution": False, "uncertainty": copy.deepcopy(assessment["uncertainty"]),
            "decision": decision("result_relationship", "llm", actor, comparison, labels, rc.digest(old),
                issuance_ref=ref, visible_input_sha256=bundle["visible_input_sha256"])}
        result["components"][cid] = component
        if previous is None:
            result["report_rows"].append({"result": cid, "component_ids": [cid]})
        elif not empty_composition_replacement:
            result["history"].append({"kind": "classification_adjudication", "component_ids": [cid],
                "old_decision": copy.deepcopy(previous["review"]["decision"]),
                "new_decision": copy.deepcopy(component["review"]["decision"]),
                "reason": "Fresh whole-result review replaces the pending proposal for unchanged material.",
                "basis_sha256": rc.digest(old), "reviewer": actor})
    _prune_exact_row_explanations(result, ids)
    result["presentation_review"]["display_sha256"] = rc.digest(display_rows(result))
    inventory = result["supplement_inventory_review"]
    current_candidates = candidate_universe(basis)
    if inventory["candidate_universe"] != current_candidates:
        # Reporting-only acquisitions may add typed endpoints while a result
        # review is in flight. Refresh an unissued mechanical roster only;
        # a judged inventory or a changed existing proof needs its own repair.
        prior_candidates = inventory["candidate_universe"]
        if (not any(run["output_receipt"]["output"]["decision"] != "uncertain"
                    for _, run in resolved)
                or inventory["complete"] or inventory["decision"] is not None
                or inventory["reviewer"] or inventory["evidence_refs"]
                or not isinstance(prior_candidates, dict)
                or not isinstance(current_candidates, dict)
                or inventory["candidate_universe_sha256"] != rc.digest(prior_candidates)
                or inventory["review_input_sha256"] != inventory_identity(payload)
                or not set(inventory["candidate_dispositions"]) <= set(prior_candidates)
                or any(current_candidates.get(name) != identity
                       for name, identity in prior_candidates.items())):
            raise rc.ClassificationError("comparison capture cannot refresh a judged or changed candidate inventory")
        inventory["candidate_universe"] = current_candidates
        inventory["candidate_universe_sha256"] = rc.digest(current_candidates)
        inventory["review_input_sha256"] = inventory_identity(result)
    if not (native_metadata_refresh or empty_composition_replacement or noncomparison_metadata_refresh):
        result = stage_status_aware_inventory_successor(payload, result, root=root)
    problems = consistency_errors(result, basis=basis, require_complete=False)
    problems += issuance_errors(
        result, repository_root=root, require_production=False,
        _native_repository_root=root, _native_current_context=context,
    )
    if problems:
        raise rc.ClassificationError("pending comparison successor: " + "; ".join(problems))
    # Uncertain outputs deliberately leave no component in ``result``.  They
    # therefore do not pass through issuance_errors above, but their receipt
    # must still be reread before the final predecessor/context drift checks.
    for ref, run in resolved:
        if run["output_receipt"]["output"]["decision"] == "uncertain":
            issuance.resolve_issuance_ref(
                root, ref, _native_repository_root=root, _native_current_context=context,
            )
    if any(hashlib.sha256((root / path).read_bytes()).hexdigest() != digest for path, digest in checked_pins.items()):
        raise rc.ClassificationError("comparison predecessor changed during capture")
    if context.changed_input_paths():
        raise rc.ClassificationError("native comparison inputs changed during capture")
    for _ref, run in resolved:
        validate_current_comparison_evidence_context(root, run["bundle"]["judge_visible_input"])
    return result


def stage_status_aware_inventory_successor(predecessor, candidate, *, root):
    """Stage an unissued inventory proposal after a changed relationship capture.

    A status-aware inventory task binds the whole retained result record as a
    historical predecessor.  When receipt-bound relationship capture changes
    that predecessor, its prior inventory decision remains authenticated
    evidence of the old record, but cannot remain a decision about the new
    one.  Preserve its complete candidate/disposition roster as a proposal
    and require the ordinary inventory route to review it afresh.

    This is deliberately narrower than a general inventory reset: it accepts
    only a fully authenticated, accepted status-aware LLM inventory on the
    exact live predecessor, touches no inventory subject field, and runs only
    when the retained historical subject actually changes.
    """

    previous = predecessor["supplement_inventory_review"]
    current = candidate["supplement_inventory_review"]
    if _historical_inventory_predecessor_identity(predecessor) == _historical_inventory_predecessor_identity(candidate):
        return candidate
    decision_value = previous["decision"]
    # Only managed LLM inventories can bind a native status-ledger predecessor.
    # Other decisions keep their ordinary validation route.
    if decision_value is None or decision_value.get("actor_kind") != "llm":
        return candidate
    if current != previous:
        raise rc.ClassificationError(
            "comparison capture must retain the exact inventory subject before successor staging"
        )
    if inventory_identity(predecessor) != inventory_identity(candidate):
        raise rc.ClassificationError(
            "comparison capture cannot stage an inventory whose semantic subject changed"
        )
    if (previous["supplements_sha256"] != rc.digest({
                "supplements": predecessor["supplements"], "annotations": predecessor["annotations"],
            })
            or previous["candidate_universe_sha256"] != rc.digest(previous["candidate_universe"])
            or previous["review_input_sha256"] != inventory_identity(predecessor)):
        raise rc.ClassificationError(
            "comparison capture status-aware inventory subject bindings are stale"
        )
    if previous["complete"] is not True or previous["reviewer"] != decision_value.get("actor"):
        raise rc.ClassificationError(
            "comparison capture needs a complete status-aware inventory decision"
        )
    decision_problems = decision_errors(
        decision_value,
        kind="supplement_inventory",
        input_sha256=inventory_identity(predecessor),
        outcome="accepted",
    )
    if decision_problems:
        raise rc.ClassificationError(
            "comparison capture status-aware inventory decision: "
            + "; ".join(decision_problems)
        )
    # Ordinary LLM inventories do not bind the whole historical result record;
    # leave them on their ordinary route.  A status-aware decision is retired
    # only after its existing narrow owner authenticates that exact predecessor.
    from scripts import judge_issuance as issuance
    try:
        native = _status_aware_inventory_issuance(predecessor, decision_value, Path(root))
        if native is None:
            return candidate
        resolved, binding = native
        issuance.validate_resolved_issuance(
            resolved,
            expected_lane="result_relationship",
            expected_judgment_kind="supplement_inventory",
            expected_subject_scope_sha256=decision_scope_identity(
                predecessor["paper"], "supplement_inventory", "all_candidates"
            ),
            expected_material_identity_sha256=binding["material_identity_sha256"],
            expected_visible_input_sha256=decision_value["visible_input_sha256"],
            expected_comparison_identity_sha256=binding["comparison_identity_sha256"],
            expected_outcome="accepted",
        )
    except (OSError, ValueError, TypeError, KeyError, issuance.JudgeIssuanceError) as exc:
        raise rc.ClassificationError(
            "comparison capture status-aware inventory authentication: " + str(exc)
        ) from exc
    result = copy.deepcopy(candidate)
    inventory = result["supplement_inventory_review"]
    inventory.update(
        complete=False,
        reviewer="",
        evidence_refs=[],
        reason=(
            "Fresh inventory review is required because receipt-bound relationship capture "
            "changed the retained result-record predecessor."
        ),
        decision=None,
    )
    return result


def inventory_material_identity(payload):
    """Bind candidates and proposed claims without leaking disposition answers."""
    inventory = payload["supplement_inventory_review"]
    boundary = {key: inventory[key] for key in ("candidate_universe_state", "candidate_universe_scope")
                if key in inventory}
    return rc.digest({"candidate_universe": inventory["candidate_universe"], **boundary,
        "evidence_inputs": {sid: semantic_input(item) for sid, item in payload["evidence_items"].items()},
        "supplement_claims": {sid: supplement_claim_identity(s) for sid, s in payload["supplements"].items()},
        "annotations": payload["annotations"]})


def presentation_assessment_identity(payload):
    review = payload["presentation_review"]
    return rc.digest({"display_sha256": rc.digest(display_rows(payload)),
        "exact_cells_have_no_unnecessary_description": review["exact_cells_have_no_unnecessary_description"],
        "non_exact_assessments": review["non_exact_assessments"]})


def presentation_input_owner_errors(payload: Mapping, *, basis=None, allow_pending_inventory=False) -> tuple[str, ...]:
    """Check upstream reporting decisions without reviewing mathematics or the reader."""
    problems = []
    try:
        if payload["state"] not in {"pending", "accepted"}:
            problems.append("presentation input needs a pending or accepted private reporting record")
        for cid, component in payload["components"].items():
            if component["review"]["state"] != "accepted":
                problems.append(f"{cid}: upstream relationship review is pending")
            problems.extend(component_review_binding_errors(payload, component, component_id=cid))
        inventory = payload["supplement_inventory_review"]
        problems.extend(mechanical_inventory_errors(payload, basis=basis))
        universe = inventory["candidate_universe"]
        pending_inventory = (allow_pending_inventory and inventory["complete"] is False
            and inventory["decision"] is None and not inventory["reviewer"]
            and not inventory["evidence_refs"])
        if (inventory.get("candidate_universe_state", "available") != "available"
                or not isinstance(universe, dict)
                or (inventory["complete"] is not True and not pending_inventory)
                or set(inventory["candidate_dispositions"]) != set(universe)):
            problems.append("presentation input needs a complete available supplement inventory")
        if (inventory["candidate_universe_sha256"] != rc.digest(universe)
                or inventory["supplements_sha256"] != rc.digest({"supplements": payload["supplements"], "annotations": payload["annotations"]})
                or inventory["review_input_sha256"] != inventory_identity(payload)):
            problems.append("presentation input supplement inventory binding is stale")
        if inventory["decision"] is None and not pending_inventory:
            problems.append("presentation input inventory decision is missing")
        elif inventory["decision"] is not None:
            if inventory["reviewer"] != inventory["decision"]["actor"]:
                problems.append("presentation input inventory actor differs from its review")
            problems.extend(decision_errors(inventory["decision"], kind="supplement_inventory",
                input_sha256=inventory_identity(payload), outcome="accepted"))
        for sid, supplement in payload["supplements"].items():
            review = supplement["claim_review"]
            identity = supplement_claim_identity(supplement)
            if review["state"] != "accepted" or review["claim_sha256"] != identity:
                problems.append(f"{sid}: upstream supplement claim review is pending or stale")
            if review["decision"] is None:
                problems.append(f"{sid}: upstream supplement decision is not issued")
                continue
            if review["reviewer"] != review["decision"]["actor"]:
                problems.append(f"{sid}: upstream supplement actor differs from its review")
            problems.extend(decision_errors(review["decision"], kind="supplement_relationship",
                input_sha256=supplement_review_input_identity(payload, supplement), outcome="accepted"))
    except (KeyError, TypeError, ValueError) as exc:
        problems.append("presentation input owner: " + str(exc))
    return tuple(problems)


def _visible_closure_receipt_graph_artifacts(folder: Path, closure_receipt: str) -> tuple[str, dict[str, bytes], str]:
    """Return the selector and immutable graph named by a visible closure receipt.

    A complete-report reader may be shown a closeout receipt which says that an
    accepted graph is its machine credential. The receipt alone is only a
    selector, so package that selector and its immutable graph together. This
    is deliberately limited to the current paper's canonical closeout layout;
    it is not a new graph-discovery or acceptance path.
    """
    receipt_path = folder / closure_receipt
    raw = receipt_path.read_bytes()
    if not raw.startswith(b"+++\n"):
        raise rc.ClassificationError("visible closure receipt lacks TOML front matter")
    try:
        front_matter = raw.split(b"\n+++\n", 1)[0][4:].decode("utf-8")
        accepted_graph = tomllib.loads(front_matter)["accepted_graph"]
        pointer = accepted_graph["pointer"]
        graph_sha256 = accepted_graph["graph_sha256"]
    except (KeyError, TypeError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise rc.ClassificationError("visible closure receipt has malformed accepted-graph metadata") from exc
    expected_pointer = f"papers/{folder.name}/audit/obligation_evidence/current_accepted_graph.json"
    if pointer != expected_pointer or not isinstance(graph_sha256, str) or not re.fullmatch(r"[0-9a-f]{64}", graph_sha256):
        raise rc.ClassificationError("visible closure receipt names an unsupported accepted graph")
    selector = "audit/obligation_evidence/current_accepted_graph.json"
    selector_path = folder / selector
    from scripts.obligation_evidence_store import (
        ObligationEvidenceStoreError, validate_current_accepted_graph_selection,
    )
    try:
        selector_raw = selector_path.read_bytes()
        _, selected_graph = validate_current_accepted_graph_selection(selector_raw)
    except (OSError, ObligationEvidenceStoreError) as exc:
        raise rc.ClassificationError("visible closure receipt accepted-graph selector is invalid: " + str(exc)) from exc
    if selected_graph != graph_sha256:
        raise rc.ClassificationError("visible closure receipt accepted-graph selector disagrees with its receipt")
    immutable = f"audit/obligation_evidence/accepted_graphs/sha256/{graph_sha256[:2]}/{graph_sha256}.json"
    return immutable, {closure_receipt: raw, selector: selector_raw}, graph_sha256


def presentation_review_task_material(folder: Path, payload: Mapping, *, subject_id="result_table", context=None, allow_pending_inventory=False) -> tuple[dict, dict[str, bytes]]:
    """Project reader inputs through their owner, excluding earlier reader answers.

    This is pre-prediction material, not an assessment or acceptance credential.
    A transport must copy the returned frozen bytes and check them before dispatch. The fresh
    assessment identity can only be computed after the new reader's criteria
    are recorded; presentation_assessment_identity is deliberately absent here.
    """
    from scripts.judge_issuance import assert_managed_input_only
    from scripts import report_json_projection as report_owner

    if subject_id not in {"result_table", "complete_report"}:
        raise rc.ClassificationError("unknown presentation review subject")
    folder = folder.resolve()
    if type(payload.get("schema")) is not int or payload.get("schema") not in (2, 3) or payload.get("paper") != folder.name:
        raise rc.ClassificationError("reader material requires the matching private v2 paper record")
    problems = rc.shape_errors(payload)
    if problems:
        raise rc.ClassificationError("reader input record shape: " + "; ".join(problems))
    inventory_decision = payload["supplement_inventory_review"]["decision"]
    basis = (rc.basis_for_record(folder, payload, context=context) if inventory_decision is not None
             and inventory_decision["actor_kind"] == "mechanical" else None)
    problems = presentation_input_owner_errors(payload, basis=basis,
        allow_pending_inventory=allow_pending_inventory)
    if problems:
        raise rc.ClassificationError("; ".join(problems))
    rows = display_rows(payload)
    shown = {cid for row in rows for cid in row["component_ids"]}
    if shown != set(payload["components"]) or payload["policy_sha256"] != rc.digest(rc.policy_for_record(payload)):
        raise rc.ClassificationError("reader rows must cover the current-policy component roster")
    sources, clauses = set(), set()
    component_scopes = []
    for cid in shown:
        component = payload["components"][cid]
        sources.add(component["source_item_id"])
        clauses.update(component["source_claim_atom_ids"])
        component_scopes.append({"component_id": cid, "source_item_id": component["source_item_id"],
            "clause_ids": copy.deepcopy(component["source_claim_atom_ids"]), "scope": copy.deepcopy(component["scope"])})
    component_scopes.sort(key=lambda scope: scope["component_id"])
    notes = [{"owner_kind": kind, "owner_id": sid, **{key: copy.deepcopy(value[key]) for key in
        ("summary", "parent_components", "report_home", "memo")},
        **({"supplement_kind": value["kind"]} if kind == "supplements" else {})}
        for kind in ("supplements", "annotations") for sid, value in payload[kind].items()]
    targets = {"FINAL_VALIDATION_REPORT.md"}
    references = [{"owner_kind": "component", "owner_id": cid,
                   "reference": payload["components"][cid]["memo_ref"]} for cid in sorted(shown)] + [
        {"owner_kind": value["owner_kind"], "owner_id": value["owner_id"], "reference": value["memo"]}
        for value in notes]
    record_path = folder / report_owner.SECTION_RECORD_PATH
    if not record_path.is_file():
        raise rc.ClassificationError("reader material requires its canonical section record")
    record_raw = record_path.read_bytes()
    report_record = rc._object_from_bytes(record_raw, record_path)
    if report_record["paper"] != payload["paper"]:
        raise rc.ClassificationError("reader report record belongs to another paper")
    source_document_pins = []
    if "source_map_ref" in report_record:
        source_document_pins.append(report_record["source_map_ref"])
    historical_report_evidence_pins = []
    report_references = []
    for link in report_owner.reference_projection(report_record):
        report_references.append({key: copy.deepcopy(link[key]) for key in (
            "id", "section", "kind", "form", "source_item_ids", "visibility", "affected_coordinates",
            "supplement_ids", "annotation_ids", "label", "memo_ref", "memo_sha256", "target",
            "reported_result_classification", "reported_proof_relationship") if key in link})
        historical_report_evidence_pins.extend(link[key]["evidence"]["document_ref"] for key in (
            "reported_result_classification", "reported_proof_relationship") if key in link)
        reference = (link["target"]["document_ref"]["path"] if link.get("form") == "existing_section_heading"
                     else link["memo_ref"])
        references.append({"owner_kind": "report_reference", "owner_id": link["id"], "reference": reference})
    reader_document_pins = source_document_pins + (
        [] if subject_id == "complete_report" else historical_report_evidence_pins)
    targets.update(pin["path"] for pin in reader_document_pins)
    bindings = []
    for edge in references:
        reference = edge["reference"]
        if not reference:
            continue
        if public_memo_errors(reference):
            raise rc.ClassificationError("reader reference violates its public memo owner")
        link = urlsplit(reference)
        if link.scheme or link.netloc:
            bindings.append({**edge, "target_kind": "external", "path": None, "fragment": link.fragment or None})
            continue
        path = Path(unquote(link.path)) if link.path else Path("FINAL_VALIDATION_REPORT.md")
        if path.is_absolute() or ".." in path.parts:
            raise rc.ClassificationError("reader memo must remain inside its paper")
        targets.add(path.as_posix())
        bindings.append({**edge, "target_kind": "local_file", "path": path.as_posix(),
                         "fragment": unquote(link.fragment) or None})
    graph_material = None
    if subject_id == "complete_report":
        report_text = (folder / "FINAL_VALIDATION_REPORT.md").read_text(encoding="utf-8")
        # A full-report reader must receive each literal local document that
        # the report itself offers as supporting context, even where older
        # section metadata has not typed that link as a report reference.
        targets.update(report_owner.visible_local_markdown_document_paths(report_text))
        if "FINAL_CLOSURE_RECEIPT.md" in targets:
            graph_material = _visible_closure_receipt_graph_artifacts(folder, "FINAL_CLOSURE_RECEIPT.md")
            graph_path, selection_bytes, _ = graph_material
            targets.add(graph_path)
            targets.update(selection_bytes)
    artifacts, blobs = [], {}
    for relative in sorted(targets):
        path = folder / relative
        if not path.resolve().is_relative_to(folder) or not path.is_file():
            raise rc.ClassificationError(f"missing or escaping reader material: {relative}")
        raw = path.read_bytes()
        blobs[relative] = raw
        artifacts.append({"path": relative, "sha256": hashlib.sha256(raw).hexdigest(),
                          "byte_length": len(raw), "media_type": mimetypes.guess_type(relative)[0] or "application/octet-stream"})
    if graph_material is not None:
        from scripts.obligation_evidence_store import (
            ObligationEvidenceStoreError, validate_packed_accepted_graph_material,
        )
        graph_path, selection_bytes, graph_sha256 = graph_material
        if any(blobs[path] != raw for path, raw in selection_bytes.items()):
            raise rc.ClassificationError("visible closure receipt or accepted-graph selector changed during projection")
        try:
            validate_packed_accepted_graph_material(blobs[graph_path], folder.name, graph_sha256)
        except ObligationEvidenceStoreError as exc:
            raise rc.ClassificationError("visible closure receipt accepted graph is invalid: " + str(exc)) from exc
    if any(hashlib.sha256(blobs[pin["path"]]).hexdigest() != pin["sha256"] for pin in reader_document_pins):
        raise rc.ClassificationError("reader report source map or historical preimage is stale")
    report_text = blobs["FINAL_VALIDATION_REPORT.md"].decode("utf-8")
    if rc.replace_owned_table(report_text, rc.markdown_table(report_owner.result_table_rows(report_record, payload))) != report_text:
        raise rc.ClassificationError("reader report table differs from the owner display")
    problems = report_owner.reader_material_errors(folder, report_record, payload)
    if problems:
        raise rc.ClassificationError("reader report references or rendered section record are stale: " + "; ".join(problems))
    from scripts.final_validation_report_sections import _visible_lines
    visible_report = "\n".join(_visible_lines(report_text))
    for note in notes:
        section = re.search(rf"(?ms)^## {note['report_home']}\. .*?(?=^## |\Z)", visible_report)
        if not section or note["summary"] not in section[0] or note["memo"] not in section[0]:
            raise rc.ClassificationError("reader supplementary summary or memo is absent from its report home")
    local_refs = [{"form": "visible_memo_link", "memo_ref": edge["reference"],
                   "memo_sha256": hashlib.sha256(blobs[edge["path"]]).hexdigest()}
                  for edge in bindings if edge["target_kind"] == "local_file"]
    problems = report_owner.reference_document_errors(folder, {"paper": payload["paper"],
        "sections": [{"number": 4, "references": local_refs}]})
    if problems:
        raise rc.ClassificationError("reader memo references: " + "; ".join(problems))
    visible = {"paper": payload["paper"], "rows": copy.deepcopy(rows),
        "component_scopes": component_scopes, "supplementary_presentations": notes,
        "report_references": report_references, "memo_bindings": bindings,
        "criteria": {"version": 1, "exact_component_ids": sorted(cid for cid in shown if component_label(payload, payload['components'][cid]) == 'exact'),
                     "exact_dimension": "no_unnecessary_description",
                     "non_exact_component_ids": sorted(cid for cid in shown if component_label(payload, payload['components'][cid]) != 'exact'),
                     "dimensions": ["concise", "understandable", "necessary", "detail_sufficient"]},
        "material_refs": copy.deepcopy(artifacts)}
    if "source_map_ref" in report_record:
        visible["source_map_ref"] = copy.deepcopy(report_record["source_map_ref"])
    section_scopes = []
    if subject_id == "complete_report":
        visible_section_paths = {
            section["number"]: report_owner.visible_section_local_markdown_document_paths(
                blobs["FINAL_VALIDATION_REPORT.md"], section["number"])
            for section in report_record["sections"]
        }
        for section in report_record["sections"]:
            selected = {}
            def include(sid, atoms):
                selected.setdefault(sid, set()).update(atoms)
            for part in section["parts"]:
                cids = sorted(shown) if part.get("ref") == "result_table" else []
                for cid in cids:
                    c = payload["components"][cid]; include(c["source_item_id"], c["source_claim_atom_ids"])
            for link in section.get("references", []):
                for sid in link["source_item_ids"]:
                    include(sid, [])
                for coordinate in link.get("affected_coordinates", []):
                    include(coordinate["source_item_id"], coordinate["clause_ids"])
            note_ids = {kind: sorted({p["id"] for p in section["parts"] if p.get("ref") == kind} |
                {identifier for link in section.get("references", []) for identifier in link.get(kind[:-1]+"_ids", [])})
                        for kind in ("supplements", "annotations")}
            for kind, identifiers in note_ids.items():
                for identifier in identifiers:
                    for cid in payload[kind][identifier]["parent_components"]:
                        c = payload["components"][cid]; include(c["source_item_id"], c["source_claim_atom_ids"])
            section_links = section.get("references", [])
            reference_ids = [link["id"] for link in section_links]
            paths = {"FINAL_VALIDATION_REPORT.md"}
            paths.update(visible_section_paths[section["number"]])
            for edge in bindings:
                if edge["target_kind"] == "local_file" and (
                    edge["owner_kind"] == "component" and section["number"] == 4
                    or edge["owner_kind"] in note_ids and edge["owner_id"] in note_ids[edge["owner_kind"]]
                    or edge["owner_kind"] == "report_reference" and edge["owner_id"] in reference_ids):
                    paths.add(edge["path"])
            if subject_id != "complete_report":
                for link in section_links:
                    for key in ("reported_result_classification", "reported_proof_relationship"):
                        if key in link:
                            paths.add(link[key]["evidence"]["document_ref"]["path"])
            section_scopes.append({"number": section["number"], "heading": section["heading"],
                "supplement_ids": note_ids["supplements"], "annotation_ids": note_ids["annotations"],
                "reference_ids": reference_ids, "artifact_paths": sorted(paths),
                "source_scopes": [{"source_item_id": sid, "clause_ids": sorted(atoms)} for sid, atoms in sorted(selected.items())]})
        visible.update(subject_id=subject_id, report_sections=section_scopes,
                       report_reader_identity_sha256=report_owner.reader_identity(report_record, payload))
        sources.update(s["source_item_id"] for section in section_scopes for s in section["source_scopes"])
        clauses.update(a for section in section_scopes for s in section["source_scopes"] for a in s["clause_ids"])
    assert_managed_input_only(visible, lane="presentation")
    for relative, raw in blobs.items():
        if (folder / relative).read_bytes() != raw:
            raise rc.ClassificationError("reader materials changed during projection")
    if record_path.read_bytes() != record_raw:
        raise rc.ClassificationError("reader section record changed during projection")
    projection = {"schema": 1, "artifact_kind": "presentation_review_task_material",
        "acceptance_credential": False, "owner": "result_classification_v2", "role": "presentation",
        "paper": payload["paper"], "subject_id": subject_id,
        "subject_scope": {"paper": payload["paper"], "source_item_ids": sorted(sources),
                          "clause_ids": sorted(clauses)},
        "issuance_subject_scope_sha256": decision_scope_identity(payload["paper"], "presentation", subject_id),
        "source_scope_sha256": rc.digest(component_scopes), "display_sha256": rc.digest(rows),
        "report_reader_identity_sha256": report_owner.reader_identity(report_record, payload),
        "visible_input": visible, "required_artifacts": artifacts,
        "external_context_state": "not_bundled" if any(edge["target_kind"] == "external" for edge in bindings) else "none_declared"}
    projection["material_identity_sha256"] = rc.digest(projection)
    return projection, blobs


def _status_aware_inventory_issuance(payload, decision, root):
    """Return the verified native binding for a status-aware inventory task.

    Inventory-only tasks deliberately bind a current native preparation view,
    rather than the ordinary all-positive result-record identities.  The
    ordinary issuance resolver is the authority for the task, dispatch,
    currentness and credential checks.  This consumer additionally requires
    the current canonical record to retain the complete proposed roster that
    the task actually reviewed.
    """

    from scripts import judge_issuance as issuance

    resolved = issuance.resolve_issuance_ref(root, decision["issuance_ref"])
    visible = resolved["bundle"].get("judge_visible_input", {})
    status_fields = {"source_status_ledger", "inventory_native_basis_sha256"}
    if not isinstance(visible, Mapping) or not status_fields <= set(visible):
        return None
    case = resolved.get("independent_case_review")
    if not isinstance(case, Mapping):
        raise issuance.JudgeIssuanceError(
            "status-aware inventory issuance needs its verified native task"
        )
    task = case.get("native_task")
    binding = case.get("native_task_binding")
    if (not isinstance(task, Mapping) or not isinstance(binding, Mapping)
            or task.get("judgment_kind") != "supplement_inventory"
            or task.get("subject_id") != "all_candidates"
            or task.get("paper") != payload["paper"]
            or set(binding) != {"subject_scope_sha256", "material_identity_sha256",
                                "comparison_identity_sha256"}):
        raise issuance.JudgeIssuanceError(
            "status-aware inventory issuance has no verified native inventory binding"
        )
    current_path = issuance._bounded_file(
        root, f"papers/{payload['paper']}/{rc.CLASSIFICATION_PATH}",
        label="current status-aware inventory classification"
    )
    current = rc._object_from_bytes(current_path.read_bytes(), current_path)
    # Reader adoption and final record acceptance are downstream of this
    # inventory task and are validated on in-memory proposals before writing.
    # Retain every other field, including the complete inventory review.
    lifecycle_fields = {"state", "presentation_review"}
    if ({key: value for key, value in current.items() if key not in lifecycle_fields}
            != {key: value for key, value in payload.items() if key not in lifecycle_fields}):
        raise issuance.JudgeIssuanceError(
            "status-aware inventory consumer differs from its canonical current classification owner"
        )
    proposed = visible.get("proposed_candidate_dispositions")
    current_dispositions = current["supplement_inventory_review"]["candidate_dispositions"]
    if not isinstance(proposed, Mapping) or current_dispositions != proposed:
        raise issuance.JudgeIssuanceError(
            "current inventory candidate dispositions differ from the complete reviewed proposed roster"
        )
    return resolved, binding


def issuance_errors(payload, *, repository_root=None, require_production=True, _retained_component_ids=None,
                    _native_repository_root=None, _native_current_context=None,
                    _skip_table_presentation=False):
    """Resolve new LLM run artifacts; this does not confer source/proof credit."""
    from scripts import judge_issuance as issuance

    checks, problems = [], []
    if _skip_table_presentation:
        if _retained_component_ids is not None or not require_production:
            return ("retained report issuance requires the full production roster",)
        try:
            path = Path(repository_root or rc.ROOT) / "papers" / payload["paper"] / rc.CLASSIFICATION_PATH
            accepted = rc._object_from_bytes(path.read_bytes(), path)
            if accepted.get("state") != "accepted" or payload != accepted:
                return ("retained report payload differs from the accepted classification owner",)
        except (OSError, ValueError, TypeError, KeyError) as exc:
            return ("retained report classification owner: " + str(exc),)
    if "semantic_reuse_composition_ref" in payload or any(
            c["review"]["decision"]["actor_kind"] == "mechanical" for c in payload["components"].values()):
        try:
            from scripts.current_closeout.evidence_transaction import build_current_v11_context_with_graph_checkpoint
            from scripts.result_classification_semantic_reuse import composition_errors
            root = Path(repository_root or rc.ROOT)
            context = build_current_v11_context_with_graph_checkpoint(root / "papers" / payload["paper"], repository_root=root)
            basis = rc.basis_for_record(root / "papers" / payload["paper"], payload, context=context)
            problems.extend(composition_errors(payload, root=root, basis=basis, current_context=context))
        except (OSError, ValueError, TypeError, KeyError) as exc:
            problems.append("classification composition current owner: " + str(exc))
    if _retained_component_ids is not None and not set(_retained_component_ids) <= set(payload["components"]):
        return ("retained comparison component roster is invalid",)
    for cid, c in payload["components"].items():
        if _retained_component_ids is not None and cid not in _retained_component_ids:
            continue
        checks.append(("result_relationship", cid, c["review"]["decision"],
            component_material_identity(c), comparison_identity(c), component_labels(payload, c), None))
    if _retained_component_ids is None:
        for sid, s in payload["supplements"].items():
            review = s["claim_review"]
            if review["decision"] is None:
                if (payload["state"] != "pending" or review["state"] != "pending"
                        or review["reviewer"] or review["rationale"]):
                    problems.append(f"{sid}: unissued supplement review must remain pending and unattributed")
                continue
            checks.append(("supplement_relationship", sid, s["claim_review"]["decision"],
                supplement_review_input_identity(payload, s), supplement_claim_identity(s), s["claim_review"]["state"], None))
        inv = payload["supplement_inventory_review"]
        if inv["decision"] is not None:
            material, comparison, resolved = (
                inventory_material_identity(payload), inventory_identity(payload), None
            )
            if inv["decision"]["actor_kind"] == "llm":
                try:
                    native = _status_aware_inventory_issuance(
                        payload, inv["decision"], Path(repository_root or rc.ROOT)
                    )
                    if native is not None:
                        resolved, binding = native
                        material = binding["material_identity_sha256"]
                        comparison = binding["comparison_identity_sha256"]
                except (OSError, ValueError, TypeError, KeyError) as exc:
                    problems.append(f"all_candidates: managed judge issuance: {exc}")
                    resolved = False
            if resolved is not False:
                checks.append(("supplement_inventory", "all_candidates", inv["decision"],
                    material, comparison, "accepted" if inv["complete"] else "pending", resolved))
        if not _skip_table_presentation:
            reader = payload["presentation_review"]
            reader_material = rc.digest(display_rows(payload))
            reader_task_valid = True
            if "task_ref" in reader:
                try:
                    from scripts.presentation_audit import current_material_identity
                    reader_material = current_material_identity(repository_root or rc.ROOT, payload, reader["task_ref"],
                                                                context=_native_current_context)
                except (OSError, ValueError, TypeError, KeyError) as exc:
                    problems.append("reader worker current material: " + str(exc))
                    reader_task_valid = False
            checks.append(("presentation", "result_table", {"actor_kind": reader["origin"],
                "issuance_ref": reader.get("issuance_ref"), "visible_input_sha256": reader.get("visible_input_sha256")},
                reader_material, presentation_assessment_identity(payload),
                "passes" if reader["state"] == "accepted" else "pending", None))
    for kind, identifier, value, material, comparison, outcome, resolved in checks:
        if value["actor_kind"] != "llm":
            continue
        try:
            expected = {
                "expected_lane": "presentation" if kind == "presentation" else "result_relationship",
                "expected_judgment_kind": kind,
                "expected_subject_scope_sha256": decision_scope_identity(payload["paper"], kind, identifier),
                "expected_material_identity_sha256": material,
                "expected_visible_input_sha256": value["visible_input_sha256"],
                "expected_comparison_identity_sha256": comparison,
                "expected_outcome": outcome,
            }
            if resolved is None:
                retained_component = {}
                if (kind == "result_relationship"
                        and payload["components"][identifier]["review"]["state"] == "accepted"):
                    owner_path = Path(repository_root or rc.ROOT) / "papers" / payload["paper"] / rc.CLASSIFICATION_PATH
                    try:
                        owner = rc._object_from_bytes(owner_path.read_bytes(), owner_path)
                        if owner.get("components", {}).get(identifier) == payload["components"][identifier]:
                            retained_component = {"_retained_component_id": identifier}
                    except (OSError, ValueError, TypeError, KeyError):
                        pass
                resolved = issuance.validate_issuance_ref(
                    repository_root or rc.ROOT, value["issuance_ref"],
                    _native_repository_root=_native_repository_root,
                    _native_current_context=_native_current_context, **retained_component, **expected,
                )
            else:
                resolved = issuance.validate_resolved_issuance(resolved, **expected)
            manifest = resolved["bundle"]["run_manifest"]
            if kind == "result_relationship" and "result_relationship_assessment" in resolved["output_receipt"]["output"]:
                if not is_native_comparison_input(resolved["bundle"]["judge_visible_input"]):
                    raise issuance.JudgeIssuanceError("portable review is an observation, not native classification authority")
                output = resolved["output_receipt"]["output"]
                assessment = output["result_relationship_assessment"]
                component = payload["components"][identifier]
                native = {**{k: component[k] for k in COMPARISON_ASSESSMENT_FIELDS if k != "uncertainty"},
                    "uncertainty": component["review"]["uncertainty"]}
                predecessor_ref = resolved["bundle"]["judge_visible_input"]["predecessor_ref"]
                predecessor = (_content_predecessor(predecessor_ref, repository_root or rc.ROOT)
                    if "commit_oid" not in predecessor_ref else _git_predecessor(
                        predecessor_ref, repository_root or rc.ROOT, trusted_revision="HEAD"))
                if (any(native[k] != assessment[k] for k in COMPARISON_ASSESSMENT_FIELDS)
                        or component["review"]["rationale"] != output["rationale"]
                        or component["review"]["reviewer"] != resolved["output_receipt"]["model_runtime_identity"]
                        or value["upstream_decision_ref"] != rc.digest(predecessor)):
                    problems.append(f"{identifier}: managed comparison output differs from native assessment fields")
            if kind == "presentation" and "task_ref" in reader and reader_task_valid:
                from scripts.presentation_audit import proposed_review
                task_path = Path(repository_root or rc.ROOT) / reader["task_ref"]["path"]
                candidate = proposed_review(task_path, resolved["output_receipt"])
                if candidate is None or any(reader.get(k) != v for k, v in candidate.items()):
                    problems.append("reader worker output differs from native presentation fields")
            independent_case = resolved.get("independent_case_review") is not None
            if require_production and not independent_case and (
                manifest["mode"] != "production"
                or manifest["judge_version_status"] != "released"
            ):
                problems.append(
                    f"{identifier}: accepted reporting needs a production issuance "
                    "from a released judge version; development decisions stay private candidates"
                )
        except (OSError, ValueError, TypeError, KeyError) as exc:
            problems.append(f"{identifier}: managed judge issuance: {exc}")
    return tuple(problems)


def write_pending_record(basis, *, policy_version=None):
    """Freeze available reporting inputs without inventing a prior judgment."""
    if not basis.authenticated:
        raise rc.ClassificationError("pending reporting record needs authenticated available inputs")
    if getattr(basis, "inventory_native_only", False):
        raise rc.ClassificationError(
            "inventory-only native basis cannot create a positive result classification record"
        )
    p = rc.policy(policy_version)
    evidence = {sid: evidence_item(item) for sid, item in basis.items.items()}
    universe = candidate_universe(basis)
    payload = {"schema": 2, "paper": basis.paper, "policy_version": p["version"],
        "policy_sha256": rc.digest(p), "state": "pending", "components": {},
        "evidence_items": evidence, "evidence_binding_sha256": rc.digest(evidence),
        "legacy_source_sha256": None, "report_rows": [], "supplements": {},
        "annotations": {}, "history": [],
        "presentation_review": {"state": "pending", "reviewer": "", "display_sha256": rc.digest([]),
            "exact_cells_have_no_unnecessary_description": False, "non_exact_assessments": {},
            "origin": "not_issued"},
        "supplement_inventory_review": {"complete": False, "reviewer": "", "evidence_refs": [],
            "reason": "Inventory and reporting judgments have not been issued.",
            "supplements_sha256": rc.digest({"supplements": {}, "annotations": {}}),
            "candidate_universe": universe, "candidate_dispositions": {},
            "candidate_universe_scope": CANDIDATE_UNIVERSE_SCOPE,
            "candidate_universe_sha256": rc.digest(universe), "decision": None}}
    if universe is None:
        payload["supplement_inventory_review"]["candidate_universe_state"] = "unavailable"
    payload["supplement_inventory_review"]["review_input_sha256"] = inventory_identity(payload)
    return payload


def _new_pending_owner_reference(root, path):
    """Return one literal live content reference for a nonaccepting owner."""
    from scripts.retained_artifact_bytes import literal_artifact_path

    root = Path(root).resolve()
    path = Path(path)
    try:
        relative = literal_artifact_path(path.relative_to(root).as_posix())
    except ValueError as exc:
        raise rc.ClassificationError("pending owner output needs a bounded repository path") from exc
    if any((root / Path(*Path(relative).parts[:i])).is_symlink()
           for i in range(1, len(Path(relative).parts) + 1)) or not path.is_file():
        raise rc.ClassificationError("pending owner output needs a literal regular file")
    raw = path.read_bytes()
    return {"path": relative, "sha256": hashlib.sha256(raw).hexdigest()}


def prepare_current_pending_result_owner(folder, *, context=None):
    """Create one current, nonaccepting candidate-owned result record.

    This is the ordering bridge for a source/proof surface that is current
    enough to begin a fresh relationship review but whose accepted obligation
    graph is intentionally unavailable or stale.  It deliberately uses the
    reporting basis: that basis authenticates the current source-status and
    retained Lean-inventory inputs, while exposing neither an accepted graph
    nor argument material.  The canonical classification and every accepted
    graph pointer remain untouched.

    The three outputs are reserved together under ``audit/native``.  A caller
    must retain any historical canonical bytes before replacing that canonical
    path; this producer only records their exact current content reference.
    """
    from scripts.closeout_content_store import retained_closeout_reference, retained_manifest_path
    from scripts.current_closeout.evidence_transaction import (
        build_current_v11_context_with_graph_checkpoint,
    )

    folder = Path(folder).resolve()
    if folder.parent.name != "papers" or not folder.is_dir():
        raise rc.ClassificationError("pending owner needs one bounded paper folder")
    root = folder.parent.parent.resolve()
    paper = folder.name
    canonical_path = folder / rc.CLASSIFICATION_PATH
    if not canonical_path.is_file() or canonical_path.is_symlink():
        raise rc.ClassificationError("pending owner needs a literal canonical classification")
    try:
        historical = rc._object_from_bytes(canonical_path.read_bytes(), canonical_path)
    except (OSError, ValueError, TypeError) as exc:
        raise rc.ClassificationError("pending owner canonical classification is malformed") from exc
    if (historical.get("paper") != paper or historical.get("schema") not in {2, 3}
            or rc.shape_errors(historical)):
        raise rc.ClassificationError("pending owner canonical classification has an invalid native shape")

    context = context or build_current_v11_context_with_graph_checkpoint(
        folder, repository_root=root)
    if context.changed_input_paths():
        raise rc.ClassificationError("pending owner inputs changed before preparation")
    basis = rc.current_reporting_basis(folder, context=context)
    if (not basis.authenticated or not basis.reporting_only or basis.paper != paper
            or basis.graph_sha256 or basis.argument_materials):
        raise rc.ClassificationError(
            "pending owner needs a current reporting-only basis without accepted-graph authority")
    candidate = write_pending_record(basis, policy_version=historical["policy_version"])
    candidate_errors = consistency_errors(candidate, basis=basis, require_complete=False,
                                          repository_root=root)
    if candidate_errors:
        raise rc.ClassificationError("pending owner candidate is invalid: " + "; ".join(candidate_errors))

    graph = retained_closeout_reference(root, paper, kind="v11_lean_review_graph")
    snapshot = context.v11_lean_review_graph_snapshot
    if (graph is None or snapshot is None or snapshot.raw_bytes is None
            or not isinstance(graph.get("path"), str)
            or snapshot.path.resolve() != (root / graph["path"]).resolve()):
        raise rc.ClassificationError("pending owner needs the current retained Lean graph")
    try:
        graph_raw = (root / graph["path"]).read_bytes()
    except OSError as exc:
        raise rc.ClassificationError("pending owner retained Lean graph is unavailable") from exc
    if (graph_raw != snapshot.raw_bytes or len(graph_raw) != graph.get("byte_length")
            or hashlib.sha256(graph_raw).hexdigest() != graph.get("sha256")):
        raise rc.ClassificationError("pending owner retained Lean graph differs from its current snapshot")
    manifest_path = retained_manifest_path(root, paper)
    if not manifest_path.is_file() or manifest_path.is_symlink():
        raise rc.ClassificationError("pending owner needs a literal retained-evidence manifest")

    native = folder / "audit" / "native"
    if native.exists() and (not native.is_dir() or native.is_symlink()):
        raise rc.ClassificationError("pending owner native output directory is unsafe")
    native.mkdir(exist_ok=True)
    candidate_path = native / "current_pending_result.json"
    preparation_path = native / "current_pending_preparation.json"
    owner_path = native / "CURRENT_PENDING_RESULT_OWNER.json"
    if any(path.exists() or path.is_symlink() for path in (candidate_path, preparation_path, owner_path)):
        raise rc.ClassificationError("pending owner outputs already exist; preserve or explicitly supersede them")

    # The multi-file writer below reserves all paths before writing any bytes;
    # calculate the same pretty JSON representation it persists before binding
    # the two downstream references.
    def prepared_ref(path, value):
        raw = (json.dumps(value, indent=2) + "\n").encode()
        return {"path": path.relative_to(root).as_posix(), "sha256": hashlib.sha256(raw).hexdigest()}

    candidate_ref = prepared_ref(candidate_path, candidate)
    historical_ref = _new_pending_owner_reference(root, canonical_path)
    preparation = {
        "schema": 1,
        "artifact_kind": "nonaccepting_current_result_classification_candidate",
        "acceptance_credential": False,
        "paper": paper,
        "candidate_path": candidate_ref["path"],
        "candidate_sha256": candidate_ref["sha256"],
        "candidate_state": "pending",
        "current_graph": {"path": graph["path"], "sha256": graph["sha256"]},
        "historical_predecessor": historical_ref,
        "inventory_complete": True,
        "inventory_reviewer": "current-reporting-basis-v1",
        "reader_origin": "not_issued",
        "reader_state": "pending",
        "selected_result_count": len(candidate["evidence_items"]),
        "selected_source_atom_count": sum(
            len(item["source_claim_atom_ids"]) for item in candidate["evidence_items"].values()),
        "limits": [
            "Current source-status and retained Lean-inventory inputs are authenticated.",
            "No result relationship, presentation review, accepted graph or closeout acceptance was issued.",
        ],
    }
    preparation_ref = prepared_ref(preparation_path, preparation)
    owner = {
        "schema": 1,
        "artifact_kind": PENDING_RESULT_OWNER_KIND,
        "acceptance_credential": False,
        "paper": paper,
        "candidate_ref": candidate_ref,
        "candidate_evidence_binding_sha256": candidate["evidence_binding_sha256"],
        "candidate_state": "pending",
        "preparation_ref": preparation_ref,
        "historical_canonical_ref": historical_ref,
        "retained_manifest_ref": _new_pending_owner_reference(root, manifest_path),
        "retained_graph_root": graph,
        "limits": ["This owner is not an acceptance credential."],
    }
    if context.changed_input_paths():
        raise rc.ClassificationError("pending owner inputs changed during preparation")
    _write_new_source_error_outputs([
        (candidate_path, candidate),
        (preparation_path, preparation),
        (owner_path, owner),
    ])
    return {
        "candidate": candidate,
        "candidate_ref": candidate_ref,
        "owner_ref": _new_pending_owner_reference(root, owner_path),
        "paths": tuple(path.relative_to(root).as_posix()
                       for path in (candidate_path, preparation_path, owner_path)),
    }


def refresh_pending_native_basis(payload, basis, *, reviewer, reason, evidence_refs):
    """Refresh native metadata, retaining only unchanged comparison reviews.

    This prepares a pending record, not a judgment or a compatibility bridge.
    Source, target, approved context and checked proof boundaries must remain
    unchanged. A changed proof also invalidates findings about that proof,
    even when the statement comparison is unchanged. Changed material imports
    the old findings only as a pending proposal; its original decision remains
    in history. Judged supplements,
    inventories and readers need their own successor workflow. A selected-only
    mechanical inventory is rederived from the new authenticated basis; its
    previous decision supplies no current authority. Schema 3 is supported only
    when its proof lane is empty and unissued.
    """
    problems = rc.shape_errors(payload)
    if problems or payload.get("schema") not in (2, 3):
        raise rc.ClassificationError("native metadata predecessor: " + "; ".join(problems))
    if payload.get("schema") == 3:
        from scripts.result_proof_relationship import is_result_only_record
        if not is_result_only_record(payload):
            raise rc.ClassificationError("metadata refresh cannot rebind a populated or issued proof lane")
    inventory = payload["supplement_inventory_review"]
    mechanical = inventory["decision"] is not None and inventory["decision"]["actor_kind"] == "mechanical"
    predecessor = payload
    if mechanical:
        expected = _selected_source_inventory_projection(payload)
        if inventory != expected["supplement_inventory_review"]:
            raise rc.ClassificationError("metadata predecessor differs from its selected-source inventory rule")
        # Validate the old record internally without treating its old mechanical
        # decision as a current-basis claim. Current authority is derived below.
        predecessor = copy.deepcopy(payload)
        predecessor["supplement_inventory_review"].update(
            complete=False, reviewer="", evidence_refs=[], decision=None)
    problems = consistency_errors(predecessor, require_complete=False)
    if problems:
        raise rc.ClassificationError("native metadata predecessor: " + "; ".join(problems))
    rc._text(reviewer, "metadata refresh proposer")
    rc._text(reason, "metadata refresh reason")
    rc._refs(evidence_refs, "metadata refresh")
    reader = payload["presentation_review"]
    inventory = payload["supplement_inventory_review"]
    if (payload["state"] != "pending" or reader["state"] != "pending"
            or reader["origin"] != "not_issued" or reader["reviewer"]
            or (not mechanical and (inventory["complete"] or inventory["decision"] is not None
                                    or inventory["reviewer"] or inventory["evidence_refs"]))):
        raise rc.ClassificationError("metadata refresh needs an unissued pending reader and inventory")
    if (not basis.authenticated or basis.paper != payload["paper"]
            or set(basis.items) != set(payload["evidence_items"])):
        raise rc.ClassificationError("metadata refresh needs the same authenticated native source roster")
    evidence = {sid: evidence_item(item) for sid, item in basis.items.items()}
    for sid, old in payload["evidence_items"].items():
        new = evidence[sid]
        if (old.get("evidence_basis_kind") == ORIGINAL_AUDIT_KIND
                or new.get("evidence_basis_kind") == ORIGINAL_AUDIT_KIND
                or {k: v for k, v in old.items() if k not in {"material_dependencies_sha256", "proof_evidence"}}
                   != {k: v for k, v in new.items() if k not in {"material_dependencies_sha256", "proof_evidence"}}
                or any(old["proof_evidence"][k] != new["proof_evidence"][k]
                       for k in ("relation", "coverage", "axiom_closure"))):
            raise rc.ClassificationError(f"{sid}: source, target, context or proof boundary changed")
    universe = candidate_universe(basis)
    if (not isinstance(universe, dict) or not isinstance(inventory["candidate_universe"], dict)
            or set(universe) != set(inventory["candidate_universe"])):
        raise rc.ClassificationError("metadata refresh cannot change the candidate roster")
    for sid, supplement in payload["supplements"].items():
        review = supplement["claim_review"]
        if (review["state"] != "pending" or review["decision"] is not None
                or review["reviewer"] or review["rationale"]):
            raise rc.ClassificationError(f"{sid}: metadata refresh cannot rebind an issued supplement review")

    result = copy.deepcopy(payload)
    result["evidence_items"] = evidence
    result["evidence_binding_sha256"] = rc.digest(evidence)
    for cid, component in result["components"].items():
        sid = component["evidence_ref"]
        identity = rc.digest(semantic_input(evidence[sid]))
        proof_changed = payload["evidence_items"][sid]["proof_evidence"] != evidence[sid]["proof_evidence"]
        findings = [component["facts"], *[f["facts"] for f in component["additional_findings"]]]
        proof_scoped = any(change["scope"] == "proof" or change["kind"] == "proof" or "proof_change" in change
                           for facts in findings for change in facts["material_differences"])
        if identity == component["comparison_input_sha256"] and not (proof_changed and proof_scoped):
            continue
        old_review = copy.deepcopy(component["review"])
        component["comparison_input_sha256"] = identity
        labels = component_labels(result, component)
        comparison = comparison_identity(component)
        component["review"] = {"state": "pending", "reviewer": reviewer,
            "rationale": reason, "evidence_refs": list(evidence_refs),
            "facts_sha256": comparison, "proposed_label": labels[0], "public_attribution": False,
            "uncertainty": {"state": "not_assessed", "kind": "missing_evidence",
                "candidate_label_sets": [labels],
                "reason": "Changed comparison material has no current independent reporting judgment.",
                "resolution_needed": ["Issue a fresh result-relationship review of the current material."]},
            "decision": decision("result_relationship", "legacy_import", reviewer,
                comparison, labels, rc.digest(old_review))}
        result["history"].append({"kind": "classification_adjudication", "component_ids": [cid],
            "old_decision": old_review["decision"], "new_decision": component["review"]["decision"],
            "reason": reason, "basis_sha256": rc.digest(payload), "reviewer": reviewer})
    for supplement in result["supplements"].values():
        for index, proof in enumerate(supplement["proof_basis"]):
            if "declaration" in proof:
                current = basis.supplementary_proofs[proof["declaration"]]
                if proof["axiom_closure"] != current["axiom_closure"]:
                    raise rc.ClassificationError("metadata refresh cannot change a supplementary axiom boundary")
                supplement["proof_basis"][index] = copy.deepcopy(current)
            else:
                current = evidence[proof["source_item_id"]]["proof_evidence"]
                for key in ("proof_endpoint_sha256", "proof_realization_sha256"):
                    proof[key] = current[key]
        supplement["claim_review"]["claim_sha256"] = supplement_claim_identity(supplement)
    inventory = result["supplement_inventory_review"]
    inventory["candidate_universe"] = universe
    inventory["candidate_universe_sha256"] = rc.digest(universe)
    inventory["supplements_sha256"] = rc.digest({"supplements": result["supplements"], "annotations": result["annotations"]})
    inventory["review_input_sha256"] = inventory_identity(result)
    result["presentation_review"]["display_sha256"] = rc.digest(display_rows(result))
    if mechanical:
        result = complete_mechanically_selected_source_inventory(result, basis)
    problems = consistency_errors(result, basis=basis, require_complete=False)
    if problems:
        raise rc.ClassificationError("current native metadata successor: " + "; ".join(problems))
    return result


def candidate_universe(basis):
    """Eligible acquired theorem roster; no claim of paper-wide discovery."""
    if not basis.supplementary_inventory_available:
        return None
    return {name: rc.digest(proof) for name, proof in basis.supplementary_proofs.items()}


def selected_declarations(payload):
    return {proof_declaration(item)
            for item in payload["evidence_items"].values()}


def inventory_identity(payload):
    inventory = payload["supplement_inventory_review"]
    boundary = {key: inventory[key] for key in ("candidate_universe_state", "candidate_universe_scope")
                if key in inventory}
    return rc.digest({"candidate_universe": inventory["candidate_universe"],
        **boundary,
        "candidate_dispositions": inventory["candidate_dispositions"],
        "supplements": payload["supplements"], "annotations": payload["annotations"]})


def inventory_native_basis_identity(basis):
    """Digest the current inventory-only status/proof boundary.

    This is deliberately separate from ``inventory_identity``: the latter is
    the paper record's proposal identity, while this one records the live
    source-status and native-proof material that an inventory task must show
    without treating it as a positive result basis.
    """

    if not getattr(basis, "inventory_native_only", False):
        raise rc.ClassificationError("inventory-native identity needs its dedicated basis")
    return rc.digest({
        "paper": basis.paper,
        "supplementary_proofs": basis.supplementary_proofs,
        "source_status_ledger": basis.inventory_source_status_ledger,
        "route_bindings": basis.inventory_route_bindings,
    })


def _historical_inventory_predecessor_identity(payload):
    """Identify the exact result record retained as history by a native view.

    The Git-native task's classification preimage retains the whole record's
    exact bytes.  These semantic sub-identities make the role of the retained
    result opinions, report material, and history explicit in the derived
    inventory view without presenting any of them as current result evidence.
    """

    return {
        "classification_record_sha256": rc.digest(payload),
        "evidence_items_sha256": rc.digest(payload["evidence_items"]),
        "component_reviews_sha256": rc.digest({
            component_id: component["review"]
            for component_id, component in payload["components"].items()
        }),
        "report_rows_sha256": rc.digest(payload["report_rows"]),
        "supplements_sha256": rc.digest(payload["supplements"]),
        "annotations_sha256": rc.digest(payload["annotations"]),
        "history_sha256": rc.digest(payload["history"]),
    }


def inventory_native_preparation_view(payload, basis, *, proposal_material=None, folder=None,
                                      context=None):
    """Derive an unissued current inventory proposal from a native basis.

    A classification record remains a whole historical predecessor here: it
    supplies no current evidence item, source comparison, or disposition.
    Current candidates, typed displays, selected-source proposals, routes, and
    statuses instead come entirely from the authenticated inventory-native
    owner.  This is the narrow representation needed when a truthful current
    status ledger cannot be expressed by the all-positive result-record schema.
    """

    errors = list(rc.shape_errors(payload))
    if payload.get("schema") not in (2, 3):
        errors.append("inventory preparation needs a v2/v3 historical classification record")
    if (not getattr(basis, "authenticated", False)
            or not getattr(basis, "inventory_native_only", False)
            or basis.paper != payload.get("paper") or basis.items):
        errors.append("inventory preparation needs an inventory-only authenticated native basis")
    if not errors:
        # This verifies the historical record's own structure and opinions
        # without treating its stale result items as a current proof basis.
        errors.extend(consistency_errors(payload, basis=None, require_complete=False,
                                         _retained_predecessor=True))
    if errors:
        raise rc.ClassificationError("; ".join(dict.fromkeys(errors)))

    universe = candidate_universe(basis)
    # The typed display is a current source-derived fact, not an unreviewed
    # field carried by proposal material.  Supplying a folder explicitly lets
    # Git-native task verification derive it from the checkout it is checking.
    from scripts.evidence_run_context import V11EvidenceRunContext
    basis_context = getattr(basis, "inventory_context", None)
    if not isinstance(basis_context, V11EvidenceRunContext) or not basis_context.issued_by_builder:
        raise rc.ClassificationError("inventory native basis lacks its exact builder-issued context")
    if context is not None and context is not basis_context:
        raise rc.ClassificationError("inventory preparation context differs from its exact native basis")
    context = basis_context
    source_folder = Path(folder) if folder is not None else context.folder
    if source_folder.name != payload["paper"]:
        raise rc.ClassificationError("inventory preparation folder belongs to another paper")
    candidate_types = _supplement_candidate_theorem_types(
        source_folder, basis.supplementary_proofs, context=context,
        current_inventory=True)
    # The basis retains the complete direct-review ledger.  A managed
    # inventory reviewer receives its status-only projection, which preserves
    # every source status but cannot carry an optional prior result answer.
    from scripts.direct_semantic_review_binding import inventory_judge_status_ledger
    raw_ledger = basis.inventory_source_status_ledger
    bindings = basis.inventory_route_bindings
    status_items = raw_ledger.get("items") if isinstance(raw_ledger, Mapping) else None
    if (universe is None or not isinstance(bindings, Mapping)
            or not isinstance(status_items, Mapping)
            or len(bindings) != len(status_items)):
        raise rc.ClassificationError("inventory preparation needs a complete native route/status roster")

    routes = []
    declarations = set()
    for source_id, native_route in sorted(bindings.items()):
        if not isinstance(source_id, str) or not isinstance(native_route, Mapping):
            raise rc.ClassificationError("inventory preparation has an invalid native source route")
        declaration = native_route.get("evidence_declaration")
        target = native_route.get("semantic_target_declaration")
        status = native_route.get("source_status")
        if (not isinstance(declaration, str) or declaration not in basis.supplementary_proofs
                or declaration in declarations or not isinstance(target, str)
                or not isinstance(status, Mapping) or status.get("source_item") != source_id
                or status_items.get(target) != status):
            raise rc.ClassificationError(
                "inventory preparation route differs from its complete native status/proof roster"
            )
        declarations.add(declaration)
        routes.append({
            "source_item_id": source_id,
            "source_claim_atom_ids": copy.deepcopy(native_route["source_claim_atom_ids"]),
            "evidence_declaration": declaration,
            "proof_reference": copy.deepcopy(basis.supplementary_proofs[declaration]),
            "source_status": copy.deepcopy(status),
        })
    # Only after every complete raw row matches may the judge receive a
    # separate status-only projection. Unknown identity fields remain bound.
    ledger = inventory_judge_status_ledger(raw_ledger)
    for route in routes:
        target = bindings[route["source_item_id"]]["semantic_target_declaration"]
        route["source_status"] = copy.deepcopy(ledger["items"][target])

    # These are unissued proposals only.  A selected_source role records the
    # current route/proof relation, never a source-statement judgment; every
    # extra current candidate remains an explicit omission unless a separately
    # pinned current proposal material supplies an evidence-backed disposition.
    # Supplement claims and annotations have no corresponding inventory-native
    # source owner. They therefore remain historical context unless they are
    # byte-for-byte the retained predecessor material; a proposal cannot smuggle
    # in a new current claim under those historical labels.
    default_proposals = {
        declaration: {
            "disposition": "selected_source",
            "supplement_id": "",
            "reason": "Candidate is the current authenticated proof endpoint of a selected source route.",
        }
        for declaration in sorted(declarations)
    }
    proposal_material_sha256 = None
    if proposal_material is None:
        proposals = default_proposals
    else:
        if not isinstance(proposal_material, Mapping):
            raise rc.ClassificationError("inventory proposal material must be an object")
        required = {
            "paper", "proposal_state", "candidate_universe_scope", "candidate_universe",
            "proposed_candidate_dispositions", "native_proofs", "candidate_theorem_types",
            "source_routes", "source_status_ledger", "supplement_claims", "annotations",
            "decision", "reviewer", "acceptance_credential", "proposal_scope",
        }
        if (set(proposal_material) != required
                or proposal_material["paper"] != payload["paper"]
                or proposal_material["proposal_state"] != "unissued"
                or proposal_material["candidate_universe_scope"] != CANDIDATE_UNIVERSE_SCOPE
                or proposal_material["candidate_universe"] != universe
                or proposal_material["native_proofs"] != basis.supplementary_proofs
                or proposal_material["candidate_theorem_types"] != candidate_types
                or proposal_material["source_routes"] != routes
                or proposal_material["source_status_ledger"] != ledger
                or proposal_material["supplement_claims"] != {
                    sid: {key: copy.deepcopy(supplement[key]) for key in (
                        "kind", "summary", "proof_status", "proof_basis", "parent_components",
                        "report_home", "memo")}
                    for sid, supplement in payload["supplements"].items()}
                or proposal_material["annotations"] != payload["annotations"]
                or proposal_material["decision"] is not None
                or proposal_material["reviewer"] != ""
                or proposal_material["acceptance_credential"] is not False
                or not isinstance(proposal_material["proposal_scope"], str)
                or not proposal_material["proposal_scope"].strip()):
            raise rc.ClassificationError(
                "inventory proposal material differs from the current native inventory owner or historical context"
            )
        proposals = proposal_material["proposed_candidate_dispositions"]
        if (not isinstance(proposals, Mapping) or set(proposals) != set(universe)
                or any(not isinstance(disposition, Mapping)
                       or set(disposition) != {"disposition", "supplement_id", "reason"}
                       or disposition["disposition"] not in {"selected_source", "included", "excluded"}
                       or not isinstance(disposition["supplement_id"], str)
                       or not isinstance(disposition["reason"], str)
                       or not disposition["reason"].strip()
                       for disposition in proposals.values())
                or any((name in declarations) != (
                           proposals[name]["disposition"] == "selected_source")
                       or (proposals[name]["disposition"] == "selected_source"
                           and proposals[name]["supplement_id"])
                       for name in proposals)):
            raise rc.ClassificationError(
                "inventory proposal material has an incomplete or unsupported current disposition roster"
            )
        proposals = copy.deepcopy(dict(proposals))
        proposal_material_sha256 = rc.digest(proposal_material)
    return {
        "format": INVENTORY_NATIVE_PREPARATION_VIEW_FORMAT,
        "paper": payload["paper"],
        "historical_predecessor": _historical_inventory_predecessor_identity(payload),
        "inventory_preparation_state": "unissued",
        "candidate_universe": copy.deepcopy(universe),
        "candidate_universe_scope": CANDIDATE_UNIVERSE_SCOPE,
        "candidate_universe_sha256": rc.digest(universe),
        "proposed_candidate_dispositions": proposals,
        "native_proofs": copy.deepcopy(basis.supplementary_proofs),
        "candidate_theorem_types": candidate_types,
        "source_routes": routes,
        "source_status_ledger": copy.deepcopy(ledger),
        "inventory_native_basis_sha256": inventory_native_basis_identity(basis),
        "inventory_proposal_material_sha256": proposal_material_sha256,
    }


def inventory_native_preparation_view_identity(view):
    """Stable material identity for a derived current inventory view."""

    if (not isinstance(view, Mapping)
            or view.get("format") != INVENTORY_NATIVE_PREPARATION_VIEW_FORMAT):
        raise rc.ClassificationError("inventory preparation view has an unknown format")
    return rc.digest(view)


def _inventory_live_owner_view(view):
    """Project a native view for the live-owner drift comparison.

    The task's Git preimage and its visible input retain the exact full
    historical record digest.  An ordinary inventory review adoption changes
    only that enclosing digest, however, while the individual historical
    subject identities and every native current fact stay unchanged.  Ignore
    that lifecycle-only wrapper in the frozen-versus-live comparison without
    weakening either the immutable task binding or the remaining identities.
    """

    projected = copy.deepcopy(view)
    predecessor = projected.get("historical_predecessor")
    if isinstance(predecessor, Mapping):
        projected["historical_predecessor"] = {
            key: value for key, value in predecessor.items()
            if key != "classification_record_sha256"
        }
    return projected


def inventory_native_basis_errors(payload, *, basis) -> tuple[str, ...]:
    """Validate an unadjudicated inventory against status-preserving inputs.

    The usual full consistency owner remains the only source of positive
    result/closeout evidence.  This check reuses its structural validation
    without giving it a basis, then joins the pending inventory to the
    inventory-only proof routes and complete direct-status ledger.
    """

    errors = []
    try:
        if (not getattr(basis, "authenticated", False)
                or not getattr(basis, "inventory_native_only", False)
                or basis.paper != payload["paper"] or basis.items):
            errors.append("inventory task needs an inventory-only authenticated native basis")
            return tuple(errors)
        # Preserve the record's ordinary schema, history, pending-review and
        # disposition checks, but never pass the status-only basis into the
        # all-positive result consistency path.
        errors.extend(consistency_errors(payload, basis=None, require_complete=False))
        inventory = payload["supplement_inventory_review"]
        availability = inventory.get("candidate_universe_state", "available")
        universe = candidate_universe(basis)
        if (availability != "available" or inventory["candidate_universe"] != universe
                or inventory["candidate_universe_sha256"] != rc.digest(universe)):
            errors.append("supplement candidate universe differs from the inventory-native proof roster")
        ledger = basis.inventory_source_status_ledger
        status_items = ledger.get("items") if isinstance(ledger, Mapping) else None
        bindings = basis.inventory_route_bindings
        if (not isinstance(status_items, Mapping) or not isinstance(bindings, Mapping)
                or len(status_items) != len(bindings)):
            errors.append("inventory source-status ledger is incomplete")
        evidence_items = payload.get("evidence_items")
        if not isinstance(evidence_items, Mapping):
            errors.append("inventory record has no evidence-item source-route roster")
            evidence_items = {}
        elif not isinstance(bindings, Mapping) or set(evidence_items) != set(bindings):
            errors.append(
                "inventory evidence-item roster differs from the inventory-native source-route roster"
            )
        for source_id, item in evidence_items.items():
            route = bindings.get(source_id) if isinstance(bindings, Mapping) else None
            if not isinstance(route, Mapping):
                errors.append(f"{source_id}: selected source route is absent from the current status ledger")
                continue
            expected = {
                key: route[key]
                for key in (
                    "source_bundle_sha256", "expanded_target_sha256",
                    "governing_context_sha256", "material_dependencies_sha256",
                    "source_claim_atom_ids", "source_component_sha256s", "proof_evidence",
                )
            }
            if any(item.get(key) != value for key, value in expected.items()):
                errors.append(f"{source_id}: source, target, proof or source-atom route differs from the inventory-native basis")
            if (proof_declaration(item) != route["evidence_declaration"]
                    or item.get("target_projections") != {"whole": {
                        "kind": "whole", "expanded_target_sha256": route["expanded_target_sha256"],
                    }}):
                errors.append(f"{source_id}: recorded endpoint differs from the inventory-native route")
            status = route.get("source_status")
            if (not isinstance(status, Mapping)
                    or status.get("source_item") != source_id
                    or status_items.get(route["semantic_target_declaration"]) != status):
                errors.append(f"{source_id}: current direct source status is not bound to its route")
    except (KeyError, TypeError, ValueError) as exc:
        errors.append("inventory-native basis: " + str(exc))
    return tuple(dict.fromkeys(errors))


def mechanically_selected_source_inventory(payload, universe):
    """Return the only non-discretionary complete inventory disposition.

    When every Lean theorem candidate is already an authenticated selected
    source endpoint, assigning ``selected_source`` is a projection of the
    source-route binding, not a supplementary-result relevance judgment.  The
    caller still has to authenticate the old source record and the current
    candidate universe before importing this observation.
    """

    if (not isinstance(universe, dict) or payload["supplements"]
            or payload["annotations"]
            or set(universe) != selected_declarations(payload)):
        return None
    return {
        declaration: {
            "disposition": "selected_source",
            "supplement_id": "",
            "reason": "Candidate is already the authenticated proof endpoint of a selected source result.",
        }
        for declaration in sorted(universe)
    }


def complete_mechanically_selected_source_inventory(payload, basis):
    """Complete dispositions within the authenticated acquired theorem roster.

    This does not review relationships, notes or reader wording. Call after
    assembling the reporting record; an extra candidate or note needs a judge.
    It certifies no discovery of supplementary theorems outside that roster.
    """
    errors = rc.shape_errors(payload)
    if errors:
        raise rc.ClassificationError("mechanical inventory record: " + "; ".join(errors))
    evidence = {sid: evidence_item(item) for sid, item in basis.items.items()}
    if (not basis.authenticated or basis.paper != payload["paper"]
            or payload["evidence_items"] != evidence
            or payload["evidence_binding_sha256"] != rc.digest(evidence)):
        raise rc.ClassificationError("mechanical inventory needs the complete authenticated evidence map")
    inventory = payload["supplement_inventory_review"]
    if "candidate_universe_scope" not in inventory and inventory["decision"] is None:
        raise rc.ClassificationError("new mechanical inventory needs the acquired theorem roster scope")
    universe = candidate_universe(basis)
    if (universe is None or inventory.get("candidate_universe_state", "available") != "available"
            or inventory["candidate_universe"] != universe
            or inventory["candidate_universe_sha256"] != rc.digest(universe)):
        raise rc.ClassificationError("mechanical inventory needs the full available authenticated candidate map")
    dispositions = mechanically_selected_source_inventory(payload, universe)
    if dispositions is None:
        raise rc.ClassificationError("mechanical inventory requires selected endpoints only and no supplements or annotations")
    if inventory["decision"] is not None and inventory["decision"]["actor_kind"] != "mechanical":
        raise rc.ClassificationError("mechanical inventory must not overwrite an existing review decision")
    return _selected_source_inventory_projection(payload)


def _selected_source_inventory_projection(payload):
    """Derive fields only; the public owner authenticates the complete basis."""
    dispositions = mechanically_selected_source_inventory(
        payload, payload["supplement_inventory_review"]["candidate_universe"])
    if dispositions is None:
        raise rc.ClassificationError("selected-source inventory projection needs only selected endpoints")
    result = copy.deepcopy(payload)
    inventory = result["supplement_inventory_review"]
    # Preserve the literal historical projection and its frozen bindings when
    # the optional scope field is absent. Both formats have bounded semantics.
    reason = ("Every candidate in the authenticated acquired theorem roster is a selected source proof endpoint; no supplementary relevance judgment is needed within that roster."
              if "candidate_universe_scope" in inventory else
              "Every candidate in the authenticated full inventory is a selected source proof endpoint; no supplementary relevance judgment is needed.")
    inventory.update(complete=True, reviewer=SELECTED_INVENTORY_RULE,
        candidate_dispositions=dispositions,
        evidence_refs=["evidence-binding:" + result["evidence_binding_sha256"],
                       "candidate-universe:" + inventory["candidate_universe_sha256"]],
        reason=reason,
        supplements_sha256=rc.digest({"supplements": result["supplements"], "annotations": result["annotations"]}))
    inventory["review_input_sha256"] = inventory_identity(result)
    inventory["decision"] = decision("supplement_inventory", "mechanical", SELECTED_INVENTORY_RULE,
        inventory["review_input_sha256"], "accepted", rc.digest({"rule": SELECTED_INVENTORY_RULE,
            "material_sha256": inventory_material_identity(result)}))
    return result


def mechanical_inventory_errors(payload, *, basis=None):
    """Reauthenticate a derived inventory before any consumer credits it."""
    inventory = payload["supplement_inventory_review"]
    if inventory["decision"] is None or inventory["decision"].get("actor_kind") != "mechanical":
        return ()
    try:
        if basis is None:
            basis = rc.basis_for_record(rc.ROOT / "papers" / payload["paper"], payload)
        expected = complete_mechanically_selected_source_inventory(payload, basis)
        if inventory != expected["supplement_inventory_review"]:
            return ("mechanical inventory differs from its authenticated rule projection",)
    except (OSError, ValueError, TypeError, KeyError) as exc:
        return ("mechanical inventory: " + str(exc),)
    return ()


def _recorded_mechanical_inventory_errors(payload):
    """Check a retained rule projection without granting current inventory credit."""
    inventory = payload["supplement_inventory_review"]
    if inventory["decision"] is None or inventory["decision"].get("actor_kind") != "mechanical":
        return ()
    try:
        expected = _selected_source_inventory_projection(payload)
        if inventory != expected["supplement_inventory_review"]:
            return ("recorded mechanical inventory differs from its rule projection",)
    except (OSError, ValueError, TypeError, KeyError) as exc:
        return ("recorded mechanical inventory: " + str(exc),)
    return ()


def mechanically_selected_source_inventory_import_errors(payload, old):
    """Validate the narrow historical import with no unselected candidates."""

    inventory = payload["supplement_inventory_review"]
    expected = mechanically_selected_source_inventory(
        payload, inventory["candidate_universe"],
    )
    old_inventory = old["supplement_inventory_review"]
    errors = []
    if expected is None:
        return ("legacy inventory is not a complete selected-source denominator",)
    if (old["supplements"] or old_inventory["complete"] is not True
            or inventory["complete"] is not True
            or inventory["candidate_dispositions"] != expected):
        errors.append("legacy selected-source inventory differs from its mechanical disposition")
    if any(inventory[key] != old_inventory[key]
           for key in ("reviewer", "evidence_refs", "reason")):
        errors.append("legacy selected-source inventory metadata differs from its source record")
    decision = inventory["decision"]
    if (decision["actor_kind"] != "legacy_import"
            or decision["actor"] != old_inventory["reviewer"]
            or decision["outcome"] != "accepted"
            or decision["upstream_decision_ref"] != rc.digest(old_inventory)):
        errors.append("legacy selected-source inventory decision does not bind its source record")
    return tuple(errors)


def git_predecessor_ref(repository_root, path, *, revision="origin/main"):
    """Pin existing Git bytes; this neither issues a review nor approves a paper."""
    root = Path(repository_root)
    oid = subprocess.check_output(["git", "rev-parse", "--verify", revision + "^{commit}"],
        cwd=root, stderr=subprocess.DEVNULL, text=True).strip()
    raw = subprocess.check_output(["git", "show", f"{oid}:{path}"],
        cwd=root, stderr=subprocess.DEVNULL)
    return {"commit_oid": oid, "path": path, "sha256": hashlib.sha256(raw).hexdigest()}


def _content_predecessor(reference, repository_root):
    """Read a pending predecessor by exact content; this grants no review authority."""
    from scripts.retained_artifact_bytes import read_historical_artifact
    if not isinstance(reference, dict) or set(reference) != {"path", "sha256"}:
        raise rc.ClassificationError("invalid content predecessor reference")
    try:
        raw = read_historical_artifact(Path(repository_root), reference)
        value = json.loads(raw)
    except (OSError, ValueError, TypeError) as exc:
        raise rc.ClassificationError("retained content predecessor is unavailable") from exc
    if not isinstance(value, dict):
        raise rc.ClassificationError("content predecessor is not an object")
    return value


def _git_predecessor(reference, repository_root, *, trusted_revision=None):
    if (not isinstance(reference, dict) or set(reference) != {"commit_oid", "path", "sha256"}
            or not re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", reference["commit_oid"])
            or not rc.SHA.fullmatch(reference["sha256"])
            or reference["path"].startswith("/") or "\\" in reference["path"]
            or ".." in reference["path"].split("/")):
        raise rc.ClassificationError("invalid immutable legacy predecessor reference")
    # Explicit legacy imports still use their recorded trusted-origin authority.
    # Current managed review reuse is content-bound and survives rebases.
    if trusted_revision not in {None, "HEAD"}:
        subprocess.run(["git", "merge-base", "--is-ancestor", reference["commit_oid"], trusted_revision],
            cwd=repository_root, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    from scripts.retained_artifact_bytes import (
        MissingGitArtifactError, RetainedArtifactError, read_exact_artifact, read_historical_artifact,
        read_literal_git_artifact,
    )
    try:
        raw = read_exact_artifact(reference, lambda ref: read_literal_git_artifact(
            repository_root, ref["commit_oid"], ref["path"]))
    except (OSError, subprocess.CalledProcessError, MissingGitArtifactError):
        if trusted_revision not in {None, "HEAD"}:
            raise
        try:
            raw = read_historical_artifact(Path(repository_root), reference)
        except (OSError, ValueError) as exc:
            raise rc.ClassificationError("retained predecessor is unavailable") from exc
    except RetainedArtifactError as exc:
        raise rc.ClassificationError("retained predecessor: " + str(exc)) from exc
    value = json.loads(raw)
    if not isinstance(value, dict):
        raise rc.ClassificationError("legacy predecessor is not an object")
    return value


def _genuinely_unissued_pending_reader(record):
    """Recognize a pending reader that has not received presentation authority."""
    reader = record.get("presentation_review") if isinstance(record, Mapping) else None
    return (
        isinstance(reader, Mapping)
        and record.get("state") == "pending"
        and reader.get("state") == "pending"
        and reader.get("origin") == "not_issued"
        and reader.get("reviewer") == ""
        and reader.get("exact_cells_have_no_unnecessary_description") is False
        and reader.get("non_exact_assessments") == {}
        and not ({"issuance_ref", "visible_input_sha256", "task_ref"} & set(reader))
    )


def resolve_current_pending_result_owner(root, paper, owner_ref, *, context=None,
                                         retained_source_id=None):
    """Resolve one explicitly retained pending result-record owner.

    A current candidate can begin a new review cycle without overwriting an
    accepted canonical predecessor.  The owner receipt is content-pinned,
    binds the exact candidate, its nonaccepting preparation, the documentary
    canonical record, and the retained current graph.  It is not an acceptance
    credential and cannot be inferred from an arbitrary pending JSON file.
    """
    from scripts import judge_issuance as issuance
    from scripts.current_closeout.evidence_transaction import (
        build_current_v11_context_with_graph_checkpoint,
    )

    root = Path(root).resolve()
    if not isinstance(paper, str) or not paper:
        raise issuance.JudgeIssuanceError("pending result owner has an invalid paper")
    try:
        owner = (_content_predecessor(owner_ref, root) if isinstance(owner_ref, dict) and "commit_oid" not in owner_ref
                 else _git_predecessor(owner_ref, root, trusted_revision="HEAD"))
        owner_path = issuance._bounded_file(root, owner_ref["path"], label="pending result owner")
        _, owner_raw = _comparison_artifact_bytes(root, owner_ref.get("commit_oid"),
            {key: owner_ref[key] for key in ("path", "sha256")})
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as exc:
        raise issuance.JudgeIssuanceError("pending result owner is unavailable") from exc
    if owner_path.read_bytes() != owner_raw:
        raise issuance.JudgeIssuanceError("pending result owner changed after its Git pin")
    owner_prefix = f"papers/{paper}/audit/"
    required = {
        "schema", "artifact_kind", "acceptance_credential", "paper", "candidate_ref",
        "candidate_evidence_binding_sha256", "candidate_state", "preparation_ref",
        "historical_canonical_ref", "retained_manifest_ref", "retained_graph_root", "limits",
    }
    if (set(owner) != required or owner.get("schema") != 1
            or owner.get("artifact_kind") != PENDING_RESULT_OWNER_KIND
            or owner.get("acceptance_credential") is not False or owner.get("paper") != paper
            or not owner_ref["path"].startswith(owner_prefix)):
        raise issuance.JudgeIssuanceError("pending result owner has an invalid identity or authority")
    if (not isinstance(owner["candidate_evidence_binding_sha256"], str)
            or not rc.SHA.fullmatch(owner["candidate_evidence_binding_sha256"])
            or owner["candidate_state"] != "pending"
            or not isinstance(owner["limits"], list)
            or any(not isinstance(limit, str) or not limit.strip() for limit in owner["limits"])):
        raise issuance.JudgeIssuanceError("pending result owner has invalid pending metadata")

    def pinned_pair(name, *, expected_path=None, require_live=True):
        """Read one owner-pinned input, retaining live checks for active inputs.

        The historical canonical record is authenticated from its immutable Git
        pin and is documentary input.  Unlike the candidate and every active
        owner input, it is deliberately allowed to have a live successor after
        a successful adoption.
        """
        reference = owner[name]
        if (not isinstance(reference, dict) or set(reference) != {"path", "sha256"}
                or (expected_path is not None and reference.get("path") != expected_path)):
            raise issuance.JudgeIssuanceError("pending result owner has an invalid " + name)
        try:
            path, raw = _comparison_artifact_bytes(root, owner_ref.get("commit_oid"), reference)
            live = (issuance._bounded_file(root, reference["path"], label="pending result " + name)
                    if require_live else None)
        except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as exc:
            if not require_live and "commit_oid" not in owner_ref:
                raise issuance.JudgeIssuanceError(
                    f"pending result {name} is unavailable by content: {reference['path']} "
                    f"(sha256 {reference['sha256']}); retain those exact bytes and index them in "
                    "audit/retained-review-inputs.json before preparing a content-pinned comparison"
                ) from exc
            raise issuance.JudgeIssuanceError("pending result " + name + " is unavailable") from exc
        if require_live and live.read_bytes() != raw:
            raise issuance.JudgeIssuanceError("pending result " + name + " changed after its Git pin")
        return path, raw

    candidate_ref = owner["candidate_ref"]
    candidate_path_text = candidate_ref.get("path") if isinstance(candidate_ref, dict) else ""
    canonical_path = f"papers/{paper}/{rc.CLASSIFICATION_PATH.as_posix()}"
    if (not isinstance(candidate_path_text, str) or not candidate_path_text.startswith(owner_prefix)
            or candidate_path_text == canonical_path):
        raise issuance.JudgeIssuanceError("pending result candidate is not a noncanonical paper-owned record")
    candidate_path, candidate_raw = pinned_pair("candidate_ref")
    # pinned_pair has already authenticated the candidate's exact owner-bound
    # bytes, whether retrieved from Git or the retained artifact store.
    candidate_pin = ({"commit_oid": owner_ref["commit_oid"], **candidate_ref}
                     if "commit_oid" in owner_ref else dict(candidate_ref))
    preparation_path, preparation_raw = pinned_pair("preparation_ref")
    historical_path, historical_raw = pinned_pair(
        "historical_canonical_ref", expected_path=canonical_path, require_live=False)
    manifest_path, manifest_raw = pinned_pair(
        "retained_manifest_ref", expected_path=f"papers/{paper}/audit/retained_closeout_evidence.json")
    try:
        candidate = rc._object_from_bytes(candidate_raw, candidate_path)
        preparation = rc._object_from_bytes(preparation_raw, preparation_path)
        historical = rc._object_from_bytes(historical_raw, historical_path)
    except (OSError, ValueError, TypeError, KeyError) as exc:
        raise issuance.JudgeIssuanceError("pending result owner has malformed retained records") from exc
    graph = owner["retained_graph_root"]
    expected_graph_keys = {
        "schema", "acceptance_credential", "operational_scheduling_only", "kind", "sha256", "byte_length", "path",
    }
    if not isinstance(graph, dict) or not isinstance(graph.get("sha256"), str):
        raise issuance.JudgeIssuanceError("pending result owner has an invalid retained graph root")
    graph_sha = graph["sha256"]
    expected_graph_path = f"audit/retained-closeout-objects/sha256/{graph_sha[:2]}/{graph_sha}.json"
    if (not isinstance(graph, dict) or set(graph) != expected_graph_keys or graph.get("schema") != 1
            or graph.get("acceptance_credential") is not False or graph.get("operational_scheduling_only") is not True
            or graph.get("kind") != "v11_lean_review_graph" or not rc.SHA.fullmatch(str(graph_sha))
            or graph.get("path") != expected_graph_path or not isinstance(graph.get("byte_length"), int)
            or isinstance(graph.get("byte_length"), bool) or graph["byte_length"] < 0):
        raise issuance.JudgeIssuanceError("pending result owner has an invalid retained graph root")
    try:
        graph_path = issuance._bounded_file(root, graph["path"], label="pending result retained graph")
        graph_raw = graph_path.read_bytes()
    except OSError as exc:
        raise issuance.JudgeIssuanceError("pending result retained graph is unavailable") from exc
    if (len(graph_raw) != graph["byte_length"]
            or hashlib.sha256(graph_raw).hexdigest() != graph_sha):
        raise issuance.JudgeIssuanceError("pending result retained graph bytes differ from its owner")
    if (preparation.get("artifact_kind") != "nonaccepting_current_result_classification_candidate"
            or preparation.get("acceptance_credential") is not False
            or preparation.get("paper") != paper
            or preparation.get("candidate_path") != candidate_ref["path"]
            or preparation.get("candidate_sha256") != candidate_ref["sha256"]
            or preparation.get("historical_predecessor") != owner["historical_canonical_ref"]
            or preparation.get("current_graph", {}).get("sha256") != graph_sha):
        raise issuance.JudgeIssuanceError("pending result preparation does not bind its candidate, history and graph")
    if (candidate.get("paper") != paper or candidate.get("state") != "pending"
            or candidate.get("evidence_binding_sha256") != owner["candidate_evidence_binding_sha256"]
            or historical.get("paper") != paper or rc.shape_errors(historical)
            or candidate.get("policy_version") != historical.get("policy_version")):
        raise issuance.JudgeIssuanceError("pending result candidate differs from its documented predecessor")
    historical_state = historical.get("state")
    if historical_state == "accepted":
        if historical.get("presentation_review", {}).get("state") != "accepted":
            raise issuance.JudgeIssuanceError(
                "accepted pending-owner predecessor lacks its accepted presentation reader")
        historical_require_complete = True
    elif historical_state == "pending":
        if not _genuinely_unissued_pending_reader(historical):
            raise issuance.JudgeIssuanceError(
                "pending pending-owner predecessor needs a genuinely unissued reader")
        historical_require_complete = False
    else:
        raise issuance.JudgeIssuanceError(
            "pending result candidate differs from its documented predecessor")
    # The canonical predecessor is documentary history, not the candidate's
    # current mathematical basis.  A completed accepted predecessor retains
    # its full historical consistency gate.  A pending predecessor may begin
    # the explicit candidate-owned comparison route only while its reader is
    # genuinely unissued; it transports no classification or presentation
    # authority and still has to pass every same-paper, policy, graph, source
    # and checked-proof gate below.
    historical_errors = consistency_errors(
        historical, require_complete=historical_require_complete, _retained_predecessor=True,
        _pending_owner_history=True, repository_root=root)
    if historical_errors:
        raise issuance.JudgeIssuanceError(
            "pending result historical canonical consistency: " + "; ".join(historical_errors))
    try:
        from scripts.closeout_content_store import (
            CloseoutContentStoreError, _object_loader, _retained_closeout_reference,
        )
        from scripts.evidence_run_context import run_scoped_cached_value
        read = run_scoped_cached_value(context, folder=root / "papers" / paper,
            key=("pending_result_owner", "retained_object_loader"), compute=_object_loader)
        nested = run_scoped_cached_value(context, folder=root / "papers" / paper,
            key=("pending_result_owner", "retained_nested_references"), compute=dict)
        selected_graph = _retained_closeout_reference(root, paper, kind=graph["kind"],
                                                     _read=read, _nested_by_digest=nested)
    except (CloseoutContentStoreError, UnicodeDecodeError, json.JSONDecodeError,
            TypeError, ValueError) as exc:
        raise issuance.JudgeIssuanceError("pending result retained manifest is invalid") from exc
    if graph != selected_graph:
        raise issuance.JudgeIssuanceError("pending result retained manifest does not select the owner graph")
    if not _genuinely_unissued_pending_reader(candidate):
        raise issuance.JudgeIssuanceError("pending result candidate has an issued presentation reader")
    candidate_components = candidate.get("components")
    if (not isinstance(candidate_components, Mapping)
            or any(not isinstance(component, Mapping)
                   or not isinstance(component.get("review"), Mapping)
                   or component["review"].get("state") != "pending"
                   for component in candidate_components.values())):
        raise issuance.JudgeIssuanceError(
            "pending result candidate has a nonpending classification component")
    if candidate.get("schema") == 3:
        from scripts.result_proof_relationship import is_result_only_record
        if not is_result_only_record(candidate):
            raise issuance.JudgeIssuanceError("pending result candidate has a populated proof relationship lane")
    if candidate.get("schema") not in {2, 3} or rc.shape_errors(candidate):
        raise issuance.JudgeIssuanceError("pending result candidate has an invalid native shape")
    context = context or build_current_v11_context_with_graph_checkpoint(
        root / "papers" / paper, repository_root=root)
    if context.changed_input_paths():
        raise issuance.JudgeIssuanceError("pending result inputs changed after owner preparation")
    snapshot = context.v11_lean_review_graph_snapshot
    if (snapshot is None or snapshot.raw_bytes is None
            or snapshot.path.relative_to(root).as_posix() != graph["path"]
            or snapshot.raw_bytes != graph_raw):
        raise issuance.JudgeIssuanceError("pending result owner graph is not the current retained graph")
    if manifest_raw != (root / owner["retained_manifest_ref"]["path"]).read_bytes():
        raise issuance.JudgeIssuanceError("pending result retained manifest changed after owner preparation")
    if retained_source_id is None:
        basis = rc.basis_for_record(root / "papers" / paper, candidate, context=context)
        expected_evidence = {sid: evidence_item(item) for sid, item in basis.items.items()}
        if (not basis.authenticated or basis.paper != paper
                or candidate.get("evidence_items") != expected_evidence
                or candidate.get("evidence_binding_sha256") != rc.digest(expected_evidence)):
            raise issuance.JudgeIssuanceError("pending result candidate is not bound to the current authenticated evidence")
        errors = consistency_errors(candidate, basis=basis, require_complete=False, repository_root=root)
    else:
        # The issued opinion's other candidate rows are historical.  The
        # issuer authorizes this path only for an existing accepted component;
        # the selected current source and proof remain fully authenticated.
        # This equality intentionally retains an adverse row's whole-ledger
        # pin; a changed ledger requires its own authenticated rebind.
        basis = rc.current_reporting_basis(root / "papers" / paper, context=context)
        current = basis.items.get(retained_source_id)
        canonical_path = issuance._bounded_file(root, f"papers/{paper}/{rc.CLASSIFICATION_PATH}",
                                                label="retained comparison classification")
        canonical = rc._object_from_bytes(canonical_path.read_bytes(), canonical_path)
        if (not basis.authenticated or basis.paper != paper or current is None
                or candidate["evidence_items"].get(retained_source_id) != evidence_item(current)
                or canonical.get("evidence_items", {}).get(retained_source_id) != evidence_item(current)):
            raise issuance.JudgeIssuanceError("retained comparison source or proof evidence changed")
        errors = consistency_errors(candidate, require_complete=False, repository_root=root,
                                    _retained_predecessor=True)
    if errors:
        raise issuance.JudgeIssuanceError("pending result candidate consistency: " + "; ".join(errors))
    # Do not return a current owner if its active inputs changed while the
    # basis was being authenticated. The historical canonical predecessor is
    # intentionally excluded: its successor may occupy that live path.
    active = ((owner_ref["path"], owner_raw), (candidate_ref["path"], candidate_raw),
              (owner["preparation_ref"]["path"], preparation_raw),
              (owner["retained_manifest_ref"]["path"], manifest_raw), (graph["path"], graph_raw))
    try:
        for relative, expected in active:
            current = issuance._bounded_file(root, relative, label="pending result active input")
            if current.read_bytes() != expected:
                raise issuance.JudgeIssuanceError("pending result active inputs changed during validation")
        if context.changed_input_paths():
            raise issuance.JudgeIssuanceError("pending result inputs changed during validation")
    except OSError as exc:
        raise issuance.JudgeIssuanceError("pending result active inputs unavailable during validation") from exc
    return candidate, candidate_pin


def _legacy_review_authority(paper, provenance):
    """Select historical review authority from the selected project engine.

    The caller's evidence repository and the candidate record do not select
    this policy. The engine registration binds its project-controlled bytes.
    The policy preserves recorded legacy opinions; it does not attest a new
    review or a cryptographic reviewer signature.
    """
    from scripts.check_formalization_engine_revision import (
        EngineRevisionError, validated_runtime_engine_snapshot,
    )
    try:
        # Consume the exact policy bytes in the validated engine snapshot,
        # not a mutable policy reread after registration. The selected engine
        # belongs to the implementation project, never the evidence root.
        _registration, _ledger, authority_bytes = validated_runtime_engine_snapshot(rc.ROOT)
    except (EngineRevisionError, OSError, ValueError, TypeError) as exc:
        raise rc.ClassificationError("selected engine legacy review authority is not registered: " + str(exc)) from exc
    if authority_bytes is None:
        raise rc.ClassificationError("selected registered engine has no legacy review authority")
    try:
        policy = json.loads(authority_bytes)
    except (ValueError, TypeError) as exc:
        raise rc.ClassificationError("selected engine's legacy review authority is malformed") from exc
    if (not isinstance(policy, dict)
            or set(policy) != {"schema", "kind", "user_direction", "scope", "reviewer_provenance", "papers"}
            or type(policy.get("schema")) is not int or policy["schema"] != 1
            or policy.get("kind") != "maintainer_authorized_legacy_review_records"
            or any(not isinstance(policy.get(k), str) or not policy[k].strip()
                   for k in ("user_direction", "scope", "reviewer_provenance"))
            or not isinstance(policy.get("papers"), dict)):
        raise rc.ClassificationError("selected engine's legacy review authority is malformed")
    selected = policy["papers"].get(paper)
    if (not isinstance(selected, dict) or "source_record" not in selected
            or set(selected) - {"source_record", "reporting_review"}):
        raise rc.ClassificationError("paper has no selected legacy review authority")
    for key in ("source_record", *(["reporting_review"] if "reporting_review" in provenance else [])):
        pinned = selected.get(key)
        recorded = provenance.get(key)
        if (not isinstance(pinned, dict) or set(pinned) != {"path", "sha256"}
                or not isinstance(recorded, dict)
                or pinned["sha256"] != recorded.get("sha256")
                or (key == "reporting_review" and pinned["path"] != recorded.get("path"))):
            raise rc.ClassificationError("legacy review authority differs from the recorded " + key)
    return selected


def legacy_import_errors(payload, *, repository_root=None, documentary=False):
    """Check imports; documentary checks authenticate bytes without granting authority."""
    imported = {cid: c for cid, c in payload["components"].items()
                if c["review"]["state"] == "accepted"
                and c["review"]["decision"]["actor_kind"] == "legacy_import"}
    reader_import = (payload["presentation_review"]["state"] == "accepted"
                     and payload["presentation_review"]["origin"] == "legacy_import")
    inventory = payload["supplement_inventory_review"]
    inventory_import = (inventory["complete"] and inventory["decision"] is not None
                        and inventory["decision"]["actor_kind"] == "legacy_import")
    supplements = {sid: s for sid, s in payload["supplements"].items()
                   if s["claim_review"]["state"] == "accepted"
                   and s["claim_review"]["decision"] is not None
                   and s["claim_review"]["decision"]["actor_kind"] == "legacy_import"}
    if not (imported or reader_import or inventory_import or supplements):
        return ()
    try:
        provenance = payload.get("legacy_import_provenance")
        if not isinstance(provenance, dict):
            return ("accepted legacy imports need authenticated predecessor provenance",)
        root = Path(repository_root or rc.ROOT)
        source_ref = provenance["source_record"]
        if source_ref["path"] != f"papers/{payload['paper']}/{rc.CLASSIFICATION_PATH}":
            return ("legacy source predecessor must be this paper's canonical record",)
        selected = None if documentary else _legacy_review_authority(payload["paper"], provenance)
        old = (_content_predecessor({k: source_ref[k] for k in ("path", "sha256")}, root)
               if documentary else _content_predecessor(selected["source_record"], root))
        if (old.get("schema") != 1 or rc.shape_errors(old) or old.get("state") != "accepted"
                or old.get("paper") != payload["paper"] or rc.digest(old) != payload["legacy_source_sha256"]):
            return ("legacy source record is missing, changed or not accepted v1 history",)
        errors = []
        for cid, component in imported.items():
            previous = old["components"][cid]
            review = component["review"]; prior = previous["review"]
            facts = {k: v for k, v in previous["facts"].items() if k != "proof_coverage"}
            if (prior["state"] != "accepted" or review["decision"]["actor"] != prior["reviewer"]
                    or review["decision"]["upstream_decision_ref"] != rc.digest(prior)
                    or review["decision"]["outcome"] != [rc.resolve_facts(previous["facts"], comparison_policy=rc.policy_for_record(old))]
                    or any(component[key] != previous[key] for key in ("source_item_id", "source_claim_atom_ids"))
                    or component["facts"] != facts or component["additional_findings"]
                    or component["scope"] != {"kind": "whole", "target_selector": "whole"}
                    or any(review[key] != prior[key] for key in ("reviewer", "rationale", "state"))):
                errors.append(f"{cid}: legacy component decision does not match its actual predecessor")
            # Do not carry an old opinion onto changed mathematical material.
            # Current-basis verification remains a separate required gate.
            earlier = previous["basis"]
            current = payload["evidence_items"][component["evidence_ref"]]
            if any(earlier[key] != current[key] for key in (
                    "source_bundle_sha256", "expanded_target_sha256", "material_dependencies_sha256",
                    "governing_context_sha256")):
                errors.append(f"{cid}: legacy source, target or dependency identity changed")
            if any(earlier["proof_evidence"][key] != current["proof_evidence"][key] for key in (
                    "proof_endpoint_sha256", "proof_realization_sha256", "relation", "coverage", "axiom_closure")):
                errors.append(f"{cid}: legacy proof or axiom identity changed")
        if reader_import:
            current = {k: v for k, v in payload["presentation_review"].items() if k != "origin"}
            if current != old["presentation_review"] or current["state"] != "accepted":
                errors.append("legacy reader decision does not match its actual predecessor")
        mechanically_determined_inventory = (
            inventory_import and not supplements
            and "reporting_review" not in provenance
            and mechanically_selected_source_inventory(
                payload, inventory["candidate_universe"],
            ) is not None
        )
        if mechanically_determined_inventory:
            errors.extend(mechanically_selected_source_inventory_import_errors(payload, old))
        elif inventory_import or supplements:
            receipt_ref = provenance.get("reporting_review")
            if (not isinstance(receipt_ref, dict)
                    or f"/{payload['paper']}/" not in receipt_ref["path"]):
                return (*errors, "imported inventory/supplement decisions need a preserved subject-specific review receipt")
            # This receipt was preserved locally. Its commit is not represented
            # as contemporaneous dispatch or a managed production judge run.
            receipt = (_content_predecessor({k: receipt_ref[k] for k in ("path", "sha256")}, root)
                       if documentary else _content_predecessor(selected["reporting_review"], root))
            if receipt.get("schema") != 1 or not receipt.get("reviewer"):
                return (*errors, "invalid preserved reporting review receipt")
            if inventory_import and (
                    inventory["reviewer"] != receipt["reviewer"]
                    or inventory["candidate_universe_sha256"] != receipt["inventory_candidate_universe_sha256"]
                    or inventory["candidate_dispositions"] != receipt["candidate_dispositions"]
                    or inventory["decision"]["upstream_decision_ref"] != rc.digest(receipt["candidate_dispositions"])
                    or inventory["decision"]["outcome"] != "accepted"):
                errors.append("legacy inventory decision does not match its preserved receipt")
            for sid, supplement in supplements.items():
                prior = receipt["supplement_decisions"][sid]
                review = supplement["claim_review"]
                if (prior["state"] != "accepted" or supplement["summary"] != prior["summary"]
                        or supplement_claim_identity(supplement) != prior["claim_sha256"]
                        or review["reviewer"] != receipt["reviewer"] or review["rationale"] != prior["reason"]
                        or review["decision"]["upstream_decision_ref"] != rc.digest(prior)
                        or review["decision"]["outcome"] != "accepted"):
                    errors.append(f"{sid}: legacy supplement decision does not match its preserved receipt")
        return tuple(errors)
    except (OSError, subprocess.CalledProcessError, KeyError, TypeError, ValueError) as exc:
        return (f"legacy predecessor authentication failed: {exc}",)


def supplement_claim_identity(supplement):
    return rc.digest({k: supplement[k] for k in ("kind", "summary", "proof_basis", "parent_components")})


def supplement_material_identity(payload, supplement):
    """Bind fresh relevance review to the claim and its parents' mathematical inputs."""
    return rc.digest({"claim_sha256": supplement_claim_identity(supplement),
        "parent_material_sha256s": {cid: component_material_identity(payload["components"][cid])
            for cid in sorted(supplement["parent_components"])}})


def _supplement_review_neutral_record(payload):
    """Project only the mathematical and claim structure owned by this task.

    A frozen qualification task may outlive repair of its proposed inventory or
    claim verdict, proposal repair, component review, reader review and
    generated display.  Its source, target, proof, component scope and
    candidate basis remain the native subject and must not drift underneath
    that task.  The Git preimage and visible bundle separately preserve the
    exact historical supplement/annotation proposal being evaluated.
    """
    inventory = payload["supplement_inventory_review"]
    return {
        "paper": payload["paper"],
        "evidence_items": copy.deepcopy(payload["evidence_items"]),
        "components": {cid: {key: copy.deepcopy(component[key]) for key in (
            "source_item_id", "source_claim_atom_ids", "evidence_ref", "scope",
            "comparison_input_sha256")}
            for cid, component in payload["components"].items()},
        "candidate_universe_state": inventory.get("candidate_universe_state", "available"),
        "candidate_universe": copy.deepcopy(inventory["candidate_universe"]),
        "candidate_universe_sha256": inventory["candidate_universe_sha256"],
        **({"candidate_universe_scope": inventory["candidate_universe_scope"]}
           if "candidate_universe_scope" in inventory else {}),
    }


def _supplement_candidate_theorem_types(folder, candidates, *, include_source=False, context=None,
                                        current_inventory=False):
    """Reproduce typed candidate displays from the explicitly selected inventory."""
    from scripts.closeout_content_store import retained_closeout_reference
    from scripts.current_closeout.evidence_transaction import CurrentV11EvidenceSnapshotRoot
    from scripts.current_closeout.lean_review_graph import retained_historical_reporting_inventory
    from scripts.evidence_run_context import V11EvidenceRunContext
    from scripts.lean_signature_manifest import (
        read_retained_supplementary_lean_inventory_record,
        read_supplementary_lean_inventory_record, supplementary_declaration_roles,
    )

    root = folder.parent.parent.resolve()
    rows = {}
    reference = (None if current_inventory else
                 retained_closeout_reference(root, folder.name, kind="v11_lean_review_graph"))
    if reference is not None and context is None:
        context = CurrentV11EvidenceSnapshotRoot.acquire(
            folder, repository_root=root).build_v11(None)
    if context is not None and (
            not isinstance(context, V11EvidenceRunContext) or not context.issued_by_builder
            or context.folder != folder.resolve()
            or folder.resolve() != root / "papers" / folder.name):
        raise rc.ClassificationError("typed supplement display needs its builder-issued canonical transaction")
    if current_inventory:
        if context is None:
            raise rc.ClassificationError("current inventory display needs its exact builder-issued context")
        from scripts.obligation_routes import EvidenceRouteSet
        from scripts.current_closeout.review_surface import read_diagnostic_v11_review_surface
        try:
            routes = EvidenceRouteSet.from_source_map(context.statement_map)
            surface = read_diagnostic_v11_review_surface(
                root, folder, routes.result_specifications(), context=context)
            rows.update({row["declaration"]: _plain_json(row)
                         for row in surface.declaration_inventory["declarations"]})
        except (KeyError, OSError, RuntimeError, TypeError, ValueError) as exc:
            raise rc.ClassificationError(
                "current inventory typed display is unavailable: " + str(exc)) from exc
    elif reference is not None:
        historical = retained_historical_reporting_inventory(
            root, folder, context, reference)
        rows.update({row["declaration"]: _plain_json(row)
                     for row in historical.inventory["declarations"]})
    try:
        retained = read_supplementary_lean_inventory_record(folder)
    except ValueError as exc:
        if str(exc) != "supplementary inventory native producer differs from its recorded provenance":
            raise
        owner = rc.read_object(folder / rc.CLASSIFICATION_PATH)
        if (owner.get("state") != "accepted"
                or owner.get("supplement_inventory_review", {}).get("candidate_universe")
                != {name: rc.digest(proof) for name, proof in candidates.items()}):
            raise rc.ClassificationError("retained supplement display requires the accepted candidate roster") from exc
        retained = read_retained_supplementary_lean_inventory_record(folder)
    if retained is not None:
        roles = supplementary_declaration_roles(retained)
        for row in retained["inventory"]["declarations"]:
            if row["declaration"] in candidates and roles[row["declaration"]] != "supplementary_candidate":
                raise rc.ClassificationError("evidence-only theorem cannot be a supplementary result candidate")
            row = _plain_json(row)
            prior = rows.get(row["declaration"])
            if prior is not None and rc.digest(prior) != rc.digest(row):
                raise rc.ClassificationError(
                    "supplementary theorem display conflicts with the retained graph")
            rows[row["declaration"]] = row
    if set(candidates) - set(rows):
        raise rc.ClassificationError(
            "retained supplement candidate lacks its typed theorem display")
    result = {}
    for name in sorted(candidates):
        row = rows[name]
        proof = candidates[name]
        if (not isinstance(proof, Mapping)
                or proof.get("declaration") != name
                or proof.get("declaration_sha256") != rc.digest(row)):
            raise rc.ClassificationError(
                "retained supplement theorem display differs from its proof identity")
        keys = ["type_display", "declaration_kind", "axiom_closure"]
        if include_source:
            keys.extend(["module", "owner_module", "source_range", "owner_source_range",
                         "source_presented", "is_transparent_definition"])
        result[name] = {key: copy.deepcopy(row[key]) for key in keys}
    if context is not None and context.changed_input_paths():
        raise rc.ClassificationError("typed supplement display inputs changed during derivation")
    return result


def _supplement_git_bytes(root, commit, reference, *, label, require_current=False):
    """Read a task artifact from its dispatch commit and optionally reject drift."""
    from scripts import judge_issuance as issuance

    reference = issuance._artifact_ref(reference, label=label)
    if commit is None:
        from scripts.retained_artifact_bytes import durable_artifact_path, read_literal_artifact
        try:
            durable_artifact_path(reference["path"])
            raw = read_literal_artifact(root, reference)
        except (OSError, ValueError) as exc:
            raise issuance.JudgeIssuanceError(f"{label} is unavailable by exact content") from exc
        path = root / reference["path"]
    else:
        path, raw = _comparison_artifact_bytes(root, commit, reference)
    if require_current:
        bounded = issuance._bounded_file(root, reference["path"], label=label)
        if bounded.resolve() != path.resolve() or bounded.read_bytes() != raw:
            raise issuance.JudgeIssuanceError(f"{label} changed after supplement dispatch")
    return raw


def _supplement_prompt(visible, kind, root, commit, *, inventory_status=False):
    from scripts import judge_issuance as issuance

    reference = issuance._artifact_ref(visible.get("prompt_ref"), label="supplement prompt")
    expected_path = (SUPPLEMENT_INVENTORY_STATUS_PROMPT
                     if kind == "supplement_inventory" and inventory_status
                     else SUPPLEMENT_PROMPTS[kind])
    if reference["path"] != expected_path:
        raise issuance.JudgeIssuanceError("supplement task uses another kind's prompt")
    if commit is None:
        from scripts.retained_artifact_bytes import read_historical_artifact
        try:
            read_historical_artifact(root, reference, durable=True)
        except (OSError, ValueError) as exc:
            raise issuance.JudgeIssuanceError("supplement prompt is unavailable by durable content") from exc
    else:
        _supplement_git_bytes(root, commit, reference, label="supplement prompt")


def supplement_inventory_report_homes(record, payload):
    """Render inventory context with the report owner's complete reference roles."""
    from scripts import judge_issuance as issuance
    from scripts import report_json_projection as report_owner

    homes = []
    for section in record["sections"]:
        header = f"## {section['number']}. {section['heading']}\n"
        try:
            rendered = report_owner.render_text({**record, "preamble": "", "sections": [section]}, payload)
        except (KeyError, TypeError, ValueError) as exc:
            raise issuance.JudgeIssuanceError("invalid supplement report section material") from exc
        if not rendered.startswith(header):
            raise issuance.JudgeIssuanceError("supplement report section rendering changed")
        homes.append({"number": section["number"], "heading": section["heading"],
            "text": rendered[len(header):],
            "references": copy.deepcopy(section.get("references", []))})
    return homes


def _inventory_home_content(value, *, field=""):
    """Compare validated report evidence by content, not its retained location."""
    if isinstance(value, Mapping):
        return {key: _inventory_home_content(item, field=key) for key, item in value.items()
                if not (field == "document_ref" and key == "path" and "sha256" in value)}
    if isinstance(value, list):
        return [_inventory_home_content(item) for item in value]
    return value


def _inventory_proposal_material_from_visible(visible, root, commit):
    """Read an optional, pinned unissued proposal without treating it as a verdict."""
    from scripts import judge_issuance as issuance

    reference = visible.get("inventory_proposal_material_ref")
    if reference is None:
        return None
    reference = issuance._artifact_ref(reference, label="inventory proposal material")
    raw = _supplement_git_bytes(root, commit, reference, label="inventory proposal material")
    return rc._object_from_bytes(raw, root / reference["path"])


def _supplement_inventory_visible_input(visible, payload, basis, root, commit, *, context=None,
                                        report_owner_ref=None, current_payload=None):
    """Authenticate a proposed inventory without importing its later verdict."""
    from scripts import judge_issuance as issuance

    issuance._fields(visible, required={"paper", "inventory_scope", "candidate_universe",
        "proposed_candidate_dispositions", "native_proofs", "candidate_theorem_types",
        "source_routes", "supplement_claims", "annotations", "report_homes",
        "memo_material", "prompt_ref"}, optional={"report_homes_format", "candidate_universe_scope",
        "source_status_ledger", "inventory_native_basis_sha256", "historical_predecessor",
        "inventory_preparation_state", "inventory_preparation_view_sha256",
        "inventory_proposal_material_ref", "inventory_proposal_material_sha256", "report_owner_ref",
        "report_preamble"},
        label="supplement inventory input")
    typed_homes = "report_homes_format" in visible
    if typed_homes and visible["report_homes_format"] != SUPPLEMENT_REPORT_HOMES_FORMAT:
        raise issuance.JudgeIssuanceError("unknown supplement report homes format")
    if report_owner_ref is not None and not typed_homes:
        raise issuance.JudgeIssuanceError("content inventory needs typed report homes")
    inventory = payload["supplement_inventory_review"]
    expected_claims = {sid: {key: copy.deepcopy(supplement[key]) for key in (
            "kind", "summary", "proof_status", "proof_basis", "parent_components",
            "report_home", "memo")}
        for sid, supplement in payload["supplements"].items()}
    inventory_native = bool(getattr(basis, "inventory_native_only", False))
    status_fields = {"source_status_ledger", "inventory_native_basis_sha256"}
    required_view_fields = {"historical_predecessor", "inventory_preparation_state",
                            "inventory_preparation_view_sha256",
                            "inventory_proposal_material_sha256"}
    view_fields = required_view_fields | {"inventory_proposal_material_ref"}
    has_status_fields = status_fields <= set(visible)
    if inventory_native != has_status_fields:
        raise issuance.JudgeIssuanceError(
            "supplement inventory source-status material does not match its basis kind"
        )
    if not inventory_native and status_fields & set(visible):
        raise issuance.JudgeIssuanceError(
            "positive result basis cannot carry an inventory-only source-status ledger"
        )
    if inventory_native:
        try:
            proposal_material = _inventory_proposal_material_from_visible(visible, root, commit)
            native_view = inventory_native_preparation_view(
                payload, basis, proposal_material=proposal_material,
                folder=root / "papers" / payload["paper"], context=context)
        except rc.ClassificationError as exc:
            raise issuance.JudgeIssuanceError(
                "supplement inventory lacks a valid native preparation view: " + str(exc)
            ) from exc
        if (required_view_fields - set(visible)
                or visible["historical_predecessor"] != native_view["historical_predecessor"]
                or visible["inventory_preparation_state"] != native_view["inventory_preparation_state"]
                or visible["inventory_preparation_view_sha256"]
                != inventory_native_preparation_view_identity(native_view)
                or visible["inventory_proposal_material_sha256"]
                != native_view["inventory_proposal_material_sha256"]
                or ((proposal_material is None)
                    != ("inventory_proposal_material_ref" not in visible))):
            raise issuance.JudgeIssuanceError(
                "supplement inventory historical predecessor or native preparation view differs"
            )
        expected_inventory = native_view
        expected_routes = native_view["source_routes"]
        expected_dispositions = native_view["proposed_candidate_dispositions"]
        expected_native_proofs = native_view["native_proofs"]
    else:
        if view_fields & set(visible):
            raise issuance.JudgeIssuanceError(
                "positive result basis cannot carry an inventory-only preparation view"
            )
        expected_inventory = inventory
        expected_dispositions = inventory["candidate_dispositions"]
        expected_native_proofs = basis.supplementary_proofs
        expected_routes = []
        for sid, item in sorted(payload["evidence_items"].items()):
            expected_routes.append({"source_item_id": sid,
                "source_claim_atom_ids": copy.deepcopy(item["source_claim_atom_ids"]),
                "evidence_declaration": proof_declaration(item),
                "proof_reference": copy.deepcopy(basis.supplementary_proofs[proof_declaration(item)])})
    if ({key: visible[key] for key in ("candidate_universe_scope",) if key in visible}
            != {key: expected_inventory[key] for key in ("candidate_universe_scope",)
                if key in expected_inventory}):
        raise issuance.JudgeIssuanceError("supplement inventory scope differs from its native acquired roster")
    expected_types = (native_view["candidate_theorem_types"] if inventory_native
                      else _supplement_candidate_theorem_types(
                          root / "papers" / payload["paper"], basis.supplementary_proofs))
    if (not isinstance(visible["inventory_scope"], str) or not visible["inventory_scope"].strip()
            or visible["candidate_universe"] != expected_inventory["candidate_universe"]
            or visible["proposed_candidate_dispositions"]
            != expected_dispositions
            or visible["native_proofs"] != expected_native_proofs
            or visible["candidate_theorem_types"] != expected_types
            or visible["source_routes"] != expected_routes
            or visible["supplement_claims"] != expected_claims
            or visible["annotations"] != payload["annotations"]):
        raise issuance.JudgeIssuanceError(
            "supplement inventory differs from its native candidates, proposal, proofs or routes")
    if inventory_native and (
            visible["source_status_ledger"] != expected_inventory["source_status_ledger"]
            or visible["inventory_native_basis_sha256"]
            != expected_inventory["inventory_native_basis_sha256"]):
        raise issuance.JudgeIssuanceError(
            "supplement inventory source-status ledger differs from its native basis"
        )

    from scripts import report_json_projection as report_owner

    report_paths = [f"papers/{payload['paper']}/{relative}" for relative in (
        report_owner.SECTION_RECORD_PATH, report_owner.PENDING_SECTION_RECORD_PATH)]
    if report_owner_ref is None:
        if "report_owner_ref" in visible or "report_preamble" in visible:
            raise issuance.JudgeIssuanceError("legacy supplement task cannot supply a content report owner")
        retained_paths = subprocess.check_output(
            ["git", "ls-tree", "--name-only", commit, "--", *report_paths],
            cwd=root, stderr=subprocess.DEVNULL).decode("utf-8").splitlines()
        if len(retained_paths) != 1:
            raise issuance.JudgeIssuanceError(
                "supplement inventory needs one report owner at its dispatch commit")
        report_relative = retained_paths[0]
        report_raw = subprocess.check_output(["git", "show", f"{commit}:{report_relative}"],
            cwd=root, stderr=subprocess.DEVNULL)
    else:
        if (not isinstance(report_owner_ref, Mapping)
                or set(report_owner_ref) != {"role", "artifact_ref"}
                or report_owner_ref.get("role") not in {"canonical", "pending"}
                or visible.get("report_owner_ref") != report_owner_ref):
            raise issuance.JudgeIssuanceError("content inventory needs its bound report owner and role")
        report_ref = issuance._artifact_ref(report_owner_ref["artifact_ref"], label="inventory report owner")
        if not report_ref["path"].startswith(f"papers/{payload['paper']}/audit/"):
            raise issuance.JudgeIssuanceError("inventory report snapshot belongs to another paper")
        report_relative = report_paths[0 if report_owner_ref["role"] == "canonical" else 1]
        report_raw = _supplement_git_bytes(root, None, report_ref, label="inventory report snapshot")
    report_path = root / report_relative
    report = rc._object_from_bytes(report_raw, report_path)
    expected_schemas = {1, 2, 4} if report_relative == report_paths[0] else {3}
    report_fields = {"schema", "paper", "preamble", "sections", "source_report_sha256", "review"}
    if report.get("schema") in (2, 4) and "source_map_ref" in report:
        report_fields.add("source_map_ref")
    if report.get("schema") == 3:
        report_fields.add("navigation")
    if (report.get("paper") != payload["paper"]
            or type(report.get("schema")) is not int
            or report["schema"] not in expected_schemas
            or set(report) != report_fields
            or not isinstance(report.get("preamble"), str)
            or not isinstance(report.get("review"), Mapping)
            or not isinstance(report.get("sections"), list)):
        raise issuance.JudgeIssuanceError("supplement report differs from its paper or owner format")
    sections = {}
    for section in report["sections"]:
        if (not isinstance(section, Mapping) or type(section.get("number")) is not int
                or set(section) != ({"number", "heading", "parts"}
                    | ({"references"} if report["schema"] >= 2 else set()))
                or (report["schema"] >= 2 and not isinstance(section["references"], list))
                or section["number"] in sections
                or not isinstance(section.get("heading"), str)
                or not section["heading"].strip()
                or not isinstance(section.get("parts"), list)):
            raise issuance.JudgeIssuanceError("invalid or repeated supplement report section")
        for part in section["parts"]:
            if isinstance(part, Mapping) and set(part) == {"text"} and isinstance(part["text"], str):
                continue
            if (report["schema"] != 3 and isinstance(part, Mapping)
                    and part.get("ref") == "result_table" and section["number"] == 4):
                report_owner.result_table_rows(report, payload)
                continue
            if (report["schema"] != 3 and isinstance(part, Mapping) and set(part) == {"ref", "id"}
                    and isinstance(part["ref"], str) and part["ref"] in {"annotations", "supplements"}
                    and isinstance(part["id"], str)
                    and payload[part["ref"]].get(part["id"], {}).get("report_home") == section["number"]):
                continue
            raise issuance.JudgeIssuanceError("invalid supplement report section material")
        sections[section["number"]] = section
    if list(sections) != list(range(1, 22)):
        raise issuance.JudgeIssuanceError("supplement report must preserve all 21 ordered sections")
    if report_owner_ref is not None:
        if visible.get("report_preamble") != report["preamble"]:
            raise issuance.JudgeIssuanceError("content inventory report preamble differs from its snapshot")
        frozen_text = report_owner.render_text(report, payload).encode("utf-8")
        frozen_errors = report_owner.reference_document_errors(
            root / "papers" / payload["paper"], report, report_bytes=frozen_text)
        if frozen_errors:
            raise issuance.JudgeIssuanceError("frozen inventory report references are invalid: "
                                               + "; ".join(frozen_errors))
    sections = {home["number"]: home for home in supplement_inventory_report_homes(report, payload)}
    if not typed_homes:
        # Issued historical bundles retain their exact three-field context.
        sections = {number: {key: value for key, value in home.items() if key != "references"}
                    for number, home in sections.items()}
    homes = visible["report_homes"]
    if (not isinstance(homes, list) or not homes
            or len({home.get("number") for home in homes if isinstance(home, Mapping)}) != len(homes)
            or any(not isinstance(home, Mapping) or sections.get(home.get("number")) != home
                   for home in homes)):
        raise issuance.JudgeIssuanceError("supplement report homes differ from the native report intake")
    if report_owner_ref is not None:
        if not isinstance(current_payload, Mapping):
            raise issuance.JudgeIssuanceError("content inventory needs the current classification owner")
        canonical, pending = (root / name for name in report_paths)
        current_report_path = canonical if canonical.exists() or canonical.is_symlink() else pending
        parts = current_report_path.relative_to(root).parts
        if any(root.joinpath(*parts[:i]).is_symlink() for i in range(1, len(parts) + 1)):
            raise issuance.JudgeIssuanceError("current inventory report must use a literal path")
        try:
            current_report = rc._object_from_bytes(current_report_path.read_bytes(), current_report_path)
            current_classification = None if current_report.get("schema") == 3 else current_payload
            report_errors = report_owner.errors(current_report, current_classification,
                require_review=False, folder=root / "papers" / payload["paper"])
            if current_classification is not None:
                report_errors += report_owner.reader_material_errors(
                    root / "papers" / payload["paper"], current_report, current_payload)
            if report_errors:
                raise ValueError("; ".join(report_errors))
            current_homes = {home["number"]: home for home in
                supplement_inventory_report_homes(current_report, current_payload)}
        except (OSError, ValueError, TypeError, KeyError) as exc:
            raise issuance.JudgeIssuanceError("current inventory report is unavailable or invalid") from exc
        if any(_inventory_home_content(current_homes.get(home["number"]))
               != _inventory_home_content(home) for home in homes):
            raise issuance.JudgeIssuanceError("current inventory report material changed after dispatch")
        if current_report["preamble"] != visible["report_preamble"]:
            raise issuance.JudgeIssuanceError("current inventory report preamble changed after dispatch")
    supplied_homes = {home["number"] for home in homes}
    if report_owner_ref is not None and supplied_homes != set(range(1, 22)):
        raise issuance.JudgeIssuanceError("content inventory must inspect every report section")
    required_homes = {item["report_home"] for item in (
        *payload["supplements"].values(), *payload["annotations"].values())}
    if not required_homes <= supplied_homes:
        raise issuance.JudgeIssuanceError("supplement task omits a recorded report home")

    memos = visible["memo_material"]
    if not isinstance(memos, Mapping):
        raise issuance.JudgeIssuanceError("supplement memo material must be an object")
    for relative, material in memos.items():
        if (not isinstance(relative, str) or Path(relative).is_absolute()
                or ".." in Path(relative).parts or not isinstance(material, Mapping)
                or set(material) != {"artifact_ref", "text"}):
            raise issuance.JudgeIssuanceError("invalid supplement memo material")
        reference = material["artifact_ref"]
        if (not isinstance(reference, Mapping)
                or reference.get("path") != f"papers/{payload['paper']}/{relative}"):
            raise issuance.JudgeIssuanceError("supplement memo belongs to another paper")
        raw = _supplement_git_bytes(root, commit, reference, label="supplement memo")
        if material["text"] != raw.decode("utf-8"):
            raise issuance.JudgeIssuanceError("supplement memo text differs from its exact bytes")
    required_memos = {urlsplit(item["memo"]).path for item in (
        *payload["supplements"].values(), *payload["annotations"].values()) if item["memo"]}
    if not required_memos <= set(memos):
        raise issuance.JudgeIssuanceError("supplement task omits a recorded memo")


def _supplement_relationship_visible_input(visible, payload, basis, root, commit, subject_id):
    """Authenticate a proposed claim and all parent/proof material shown to the judge."""
    from scripts import judge_issuance as issuance

    issuance._fields(visible, required={"paper", "supplement_id", "claim", "parent_results",
        "lean_endpoints", "prompt_ref"}, optional={"native_inventory_ref", "lean_context_refs",
                                                 "lean_import_closure_ref"},
        label="supplement relationship input")
    supplement = payload["supplements"].get(subject_id)
    if supplement is None:
        raise issuance.JudgeIssuanceError("supplement relationship subject is absent")
    expected_claim = {key: copy.deepcopy(supplement[key]) for key in (
        "kind", "summary", "proof_status", "parent_components", "proof_basis")}
    if (visible["supplement_id"] != subject_id or visible["claim"] != expected_claim):
        raise issuance.JudgeIssuanceError("supplement claim differs from its native proposal")
    parents = visible["parent_results"]
    if not isinstance(parents, list) or len(parents) != len(supplement["parent_components"]):
        raise issuance.JudgeIssuanceError("supplement parent roster differs from its claim")
    parent_ids = []
    for parent in parents:
        issuance._fields(parent, required={"component_id", "material_sha256", "input"},
                         label="supplement parent result")
        component_id = parent["component_id"]
        component = payload["components"].get(component_id)
        if (component is None or parent["material_sha256"] != component_material_identity(component)):
            raise issuance.JudgeIssuanceError("supplement parent material differs from its native result")
        binding = {"subject_scope_sha256": decision_scope_identity(
                payload["paper"], "result_relationship", component_id),
            "material_identity_sha256": parent["material_sha256"]}
        _validate_comparison_input(parent["input"], binding, repository_root=root,
                                   parent_context=(payload, basis))
        parent_ids.append(component_id)
    if parent_ids != supplement["parent_components"]:
        raise issuance.JudgeIssuanceError("supplement parents are reordered or belong to another claim")

    endpoints = visible["lean_endpoints"]
    if not isinstance(endpoints, list):
        raise issuance.JudgeIssuanceError("supplement Lean endpoints must be a list")
    declarations = supplement_declarations(payload, supplement)
    proof_by_name = {name: basis.supplementary_proofs.get(name) for name in declarations}
    if any(proof is None for proof in proof_by_name.values()):
        raise issuance.JudgeIssuanceError(
            "supplement proof basis is absent from the authenticated candidate inventory")
    if supplement["proof_status"] == "unproved":
        if endpoints or supplement["proof_basis"] or proof_by_name:
            raise issuance.JudgeIssuanceError("unproved supplement cannot claim Lean endpoint credit")
    elif (not proof_by_name
            or set(proof_by_name) != {endpoint.get("qualified_name") for endpoint in endpoints
                                      if isinstance(endpoint, Mapping)}):
        raise issuance.JudgeIssuanceError("supplement Lean endpoints differ from its proof basis")
    theorem_types = _supplement_candidate_theorem_types(
        root / "papers" / payload["paper"], proof_by_name, include_source=True)
    for endpoint in endpoints:
        issuance._fields(endpoint, required={"declaration_kind", "is_transparent_definition",
            "proof_basis", "qualified_name", "short_name", "source", "source_module",
            "source_path", "source_range", "source_sha256", "type_display"},
            label="supplement Lean endpoint")
        name = endpoint["qualified_name"]
        proof = basis.supplementary_proofs.get(name)
        if (proof is None or proof != proof_by_name.get(name) or endpoint["proof_basis"] != proof
                or endpoint["short_name"] != name.rsplit(".", 1)[-1]
                or endpoint["declaration_kind"] != theorem_types[name]["declaration_kind"]
                or endpoint["type_display"] != theorem_types[name]["type_display"]
                or endpoint["is_transparent_definition"] != theorem_types[name]["is_transparent_definition"]
                or endpoint["source_module"] != theorem_types[name]["module"]
                or endpoint["source_range"] != theorem_types[name]["source_range"]):
            raise issuance.JudgeIssuanceError("supplement Lean endpoint differs from its typed proof")
        source_ref = {"path": endpoint["source_path"], "sha256": endpoint["source_sha256"]}
        raw = _supplement_git_bytes(root, commit, source_ref,
            label="supplement Lean source", require_current=True)
        source_path = Path(endpoint["source_path"])
        module_parts = source_path.with_suffix("").parts
        if module_parts and module_parts[0] == "papers":
            module_parts = module_parts[1:]
        if endpoint["source_module"] != ".".join(module_parts):
            raise issuance.JudgeIssuanceError("supplement Lean endpoint names another source module")
        source_range = endpoint["source_range"]
        if (not isinstance(source_range, Mapping)
                or set(source_range) != {"line_start", "line_end", "column_start", "column_end"}
                or any(type(source_range[key]) is not int for key in source_range)
                or source_range["line_start"] < 1
                or source_range["line_end"] < source_range["line_start"]
                or source_range["column_start"] != 0):
            raise issuance.JudgeIssuanceError("invalid supplement Lean source range")
        lines = raw.decode("utf-8").splitlines()
        if (source_range["line_end"] > len(lines)
                or source_range["column_end"] != len(lines[source_range["line_end"] - 1])
                or endpoint["source"] != "\n".join(
                    lines[source_range["line_start"] - 1:source_range["line_end"]])):
            raise issuance.JudgeIssuanceError("supplement Lean source excerpt differs from its exact bytes")
    if "lean_context_refs" in visible:
        from scripts.lean_import_closure import validated_lean_import_closure_receipt_payload

        references = visible["lean_context_refs"]
        if not isinstance(references, list) or not references:
            raise issuance.JudgeIssuanceError("supplement Lean context must be a nonempty reference list")
        closure_path = f"papers/{payload['paper']}/audit/LEAN_IMPORT_CLOSURE_RECEIPT.json"
        if commit is None:
            closure_ref = issuance._artifact_ref(visible.get("lean_import_closure_ref"),
                                                  label="supplement Lean context import closure")
            if closure_ref["path"] != closure_path:
                raise issuance.JudgeIssuanceError("supplement Lean context closure belongs to another paper")
            closure_raw = _supplement_git_bytes(root, None, closure_ref,
                label="supplement Lean context import closure", require_current=True)
        else:
            if "lean_import_closure_ref" in visible:
                raise issuance.JudgeIssuanceError("legacy supplement task cannot add a content closure reference")
            closure_raw = subprocess.check_output(
                ["git", "show", f"{commit}:{closure_path}"], cwd=root, stderr=subprocess.DEVNULL)
            _supplement_git_bytes(root, commit, {"path": closure_path,
                "sha256": hashlib.sha256(closure_raw).hexdigest()},
                label="supplement Lean context import closure", require_current=True)
        closure = validated_lean_import_closure_receipt_payload(
            rc._object_from_bytes(closure_raw, root / closure_path), paper=payload["paper"])
        sources = {source["path"]: source for source in closure["lean_import_closure"]["sources"]}
        seen = set()
        for reference in references:
            reference = issuance._artifact_ref(reference, label="supplement Lean context")
            source = sources.get(reference["path"])
            if (source is None or source["sha256"] != reference["sha256"]
                    or reference["path"] in seen):
                raise issuance.JudgeIssuanceError(
                    "supplement Lean context differs from its checked import closure or is repeated")
            _supplement_git_bytes(root, commit, reference,
                label="supplement Lean context", require_current=True)
            seen.add(reference["path"])
    elif "lean_import_closure_ref" in visible:
        raise issuance.JudgeIssuanceError("supplement Lean closure reference needs context references")
    if "native_inventory_ref" in visible:
        reference = visible["native_inventory_ref"]
        if reference.get("path") != f"papers/{payload['paper']}/audit/supplementary_lean_inventory.json":
            raise issuance.JudgeIssuanceError("supplement native inventory belongs to another paper")
        _supplement_git_bytes(root, commit, reference,
            label="supplement native inventory", require_current=True)


def verify_supplement_task(path, *, task_bytes=None, repository_root=None):
    """Verify one immutable pre-prediction supplement task against its native owner.

    The Git classification preimage freezes the proposal.  The live owner may
    later record a verdict or repair its proposal, but its mathematical,
    component-scope and candidate-basis structure must still be the same
    authenticated subject.
    """
    from scripts import judge_issuance as issuance

    root = Path(repository_root or rc.ROOT).resolve()
    path = Path(path)
    raw = path.read_bytes() if task_bytes is None else task_bytes
    task = rc._object_from_bytes(raw, path)
    fields = {"schema", "artifact_kind", "format", "acceptance_credential", "paper",
              "judgment_kind", "subject_id", "classification_preimage_ref",
              "dispatch_bundle_ref", "task_sha256"}
    content_inventory = (task.get("artifact_kind") == CONTENT_INVENTORY_TASK_KIND
                         and task.get("format") == CONTENT_INVENTORY_TASK_FORMAT)
    content_relationship = (task.get("artifact_kind") == CONTENT_RELATIONSHIP_TASK_KIND
                            and task.get("format") == CONTENT_RELATIONSHIP_TASK_FORMAT)
    content_task = content_inventory or content_relationship
    legacy_task = (task.get("artifact_kind") == SUPPLEMENT_TASK_KIND
                   and task.get("format") == SUPPLEMENT_TASK_FORMAT)
    if (set(task) != (fields | {"report_owner_ref"} if content_inventory else fields)
            or type(task["schema"]) is not int or task["schema"] != 1
            or not (content_task or legacy_task)
            or task["acceptance_credential"] is not False
            or task["judgment_kind"] not in SUPPLEMENT_TASK_KINDS
            or (content_inventory and task["judgment_kind"] != "supplement_inventory")
            or (content_relationship and task["judgment_kind"] != "supplement_relationship")
            or task["task_sha256"] != rc.digest({key: value for key, value in task.items()
                                                 if key != "task_sha256"})):
        raise issuance.JudgeIssuanceError("invalid or changed supplement task")
    paper, kind, subject_id = task["paper"], task["judgment_kind"], task["subject_id"]
    if (not isinstance(paper, str) or Path(paper).parts != (paper,) or paper in {".", ".."}
            or not isinstance(subject_id, str) or not subject_id.strip()
            or (kind == "supplement_inventory") != (subject_id == "all_candidates")):
        raise issuance.JudgeIssuanceError("supplement task has an invalid paper, kind or subject")
    classification_ref = task["classification_preimage_ref"]
    canonical_path = f"papers/{paper}/{rc.CLASSIFICATION_PATH}"
    if (not isinstance(classification_ref, dict)
            or ((legacy_task or content_relationship) and classification_ref.get("path") != canonical_path)
            or (content_inventory and not str(classification_ref.get("path", "")).startswith(f"papers/{paper}/audit/"))):
        raise issuance.JudgeIssuanceError("supplement task classification preimage belongs to another paper")
    if content_task:
        dispatch_ref = task["dispatch_bundle_ref"]
        if (not isinstance(dispatch_ref, dict)
                or not str(dispatch_ref.get("path", "")).startswith(f"papers/{paper}/audit/")):
            raise issuance.JudgeIssuanceError("supplement task dispatch belongs to another paper")
        if content_relationship:
            from scripts.retained_artifact_bytes import read_historical_artifact
            issuance._artifact_ref(classification_ref, label="supplement classification predecessor")
            try:
                frozen_raw = read_historical_artifact(root, classification_ref, durable=True)
            except (OSError, ValueError) as exc:
                raise issuance.JudgeIssuanceError("supplement classification predecessor is unavailable by exact content") from exc
        else:
            frozen_raw = _supplement_git_bytes(root, None, classification_ref, label="supplement classification snapshot")
        frozen = rc._object_from_bytes(frozen_raw, root / classification_ref["path"])
        bundle = rc._object_from_bytes(
            _supplement_git_bytes(root, None, dispatch_ref, label="supplement dispatch"),
            root / dispatch_ref["path"])
        commit = None
    else:
        frozen = _git_predecessor(classification_ref, root, trusted_revision="HEAD")
        bundle = _git_predecessor(task["dispatch_bundle_ref"], root, trusted_revision="HEAD")
        commit = task["dispatch_bundle_ref"]["commit_oid"]
    bundle = issuance.validate_managed_dispatch_bundle(bundle)
    visible = bundle["judge_visible_input"]
    if (frozen.get("paper") != paper or frozen.get("schema") not in {2, 3}
            or rc.shape_errors(frozen)):
        raise issuance.JudgeIssuanceError("supplement task has an invalid native classification preimage")
    folder = root / "papers" / paper
    canonical_parts = Path(canonical_path).parts
    if content_task and any(root.joinpath(*canonical_parts[:i]).is_symlink()
                            for i in range(1, len(canonical_parts) + 1)):
        raise issuance.JudgeIssuanceError("current supplement owner must use a literal path")
    current_path = issuance._bounded_file(root, canonical_path,
                                          label="current supplement classification")
    current_raw = current_path.read_bytes()
    current = rc._object_from_bytes(current_raw, current_path)
    if current.get("paper") != paper or current.get("schema") not in {2, 3} or rc.shape_errors(current):
        raise issuance.JudgeIssuanceError("current supplement classification owner is invalid")
    inventory_status_task = (
        kind == "supplement_inventory"
        and isinstance(visible, Mapping)
        and {"source_status_ledger", "inventory_native_basis_sha256"} <= set(visible)
    )
    if content_inventory:
        if not inventory_status_task:
            raise issuance.JudgeIssuanceError("content inventory task needs its native status roster")
        if (visible.get("report_owner_ref") != task["report_owner_ref"]
                or bundle["run_manifest"].get("execution_prompt_ref") != visible.get("prompt_ref")):
            raise issuance.JudgeIssuanceError("content inventory task differs from its report or executed prompt")
        report_folder = root / "papers" / paper
        canonical_report = report_folder / "audit/report_sections.json"
        pending_report = report_folder / "audit/report_sections_intake.json"
        current_report_path = canonical_report if canonical_report.exists() or canonical_report.is_symlink() else pending_report
        try:
            report_raw = current_report_path.read_bytes()
            markdown_raw = (report_folder / "FINAL_VALIDATION_REPORT.md").read_bytes()
        except OSError as exc:
            raise issuance.JudgeIssuanceError("current inventory report is unavailable") from exc
    if inventory_status_task:
        try:
            # The classification preimage is retained historical material for
            # this lane.  It intentionally need not pass the current
            # result-record route roster check: that would force stale positive
            # evidence back into the inventory path.  The view below binds its
            # exact predecessor while all current inventory facts come from the
            # inventory-native owner.
            basis = rc.inventory_native_basis(folder)
            native_context = getattr(basis, "inventory_context", None)
            proposal_material = _inventory_proposal_material_from_visible(
                visible, root, commit)
            frozen_view = inventory_native_preparation_view(
                frozen, basis, proposal_material=proposal_material, folder=folder,
                context=native_context)
            current_view = inventory_native_preparation_view(
                current, basis, proposal_material=proposal_material, folder=folder,
                context=native_context)
        except (OSError, ValueError, TypeError, KeyError, rc.ClassificationError) as exc:
            raise issuance.JudgeIssuanceError(
                "supplement task lacks an authenticated native preparation view: " + str(exc)
            ) from exc
        if _inventory_live_owner_view(frozen_view) != _inventory_live_owner_view(current_view):
            raise issuance.JudgeIssuanceError(
                "supplement historical predecessor or current inventory view changed after dispatch"
            )
        basis_errors = ()
    else:
        # A claim review binds its own parents, not every other result in the
        # paper. Authenticate the current basis; keep its exact historical task
        # and recheck the selected claim/parents below against current owners.
        basis = rc.basis_for_record(folder, current if kind == "supplement_relationship" else frozen)
        basis_errors = consistency_errors(current, basis=basis, require_complete=False)
        basis_errors += consistency_errors(frozen, require_complete=False,
            _retained_predecessor=True) if kind == "supplement_relationship" else (
                consistency_errors(frozen, basis=basis, require_complete=False))
    if (not basis.authenticated or basis.paper != paper or basis_errors):
        raise issuance.JudgeIssuanceError("supplement task lacks an authenticated native basis")
    if (kind == "supplement_inventory" and not inventory_status_task
            and _supplement_review_neutral_record(frozen) != _supplement_review_neutral_record(current)):
        raise issuance.JudgeIssuanceError(
            "supplement source, target, proof, component scope or candidate basis changed after dispatch")

    if (bundle["lane"] != "result_relationship" or bundle["judgment_kind"] != kind
            or visible.get("paper") != paper):
        raise issuance.JudgeIssuanceError("supplement dispatch belongs to another paper or kind")
    if kind == "supplement_inventory":
        material = (inventory_native_preparation_view_identity(frozen_view)
                    if inventory_status_task else inventory_material_identity(frozen))
        comparison = (inventory_native_preparation_view_identity(frozen_view)
                      if inventory_status_task else inventory_identity(frozen))
        _supplement_inventory_visible_input(visible, frozen, basis, root,
                                            commit, context=getattr(basis, "inventory_context", None),
                                            report_owner_ref=task["report_owner_ref"] if content_task else None,
                                            current_payload=current if content_task else None)
    else:
        supplement = frozen["supplements"].get(subject_id)
        if supplement is None:
            raise issuance.JudgeIssuanceError("supplement task subject is absent from its preimage")
        material = supplement_material_identity(frozen, supplement)
        comparison = supplement_claim_identity(supplement)
        current_supplement = current["supplements"].get(subject_id)
        if (current_supplement is None
                or supplement_material_identity(current, current_supplement) != material):
            raise issuance.JudgeIssuanceError(
                "supplement claim or parent mathematical material changed after dispatch")
        _supplement_relationship_visible_input(visible, current, basis, root,
            commit, subject_id)
    expected_binding = {"subject_scope_sha256": decision_scope_identity(paper, kind, subject_id),
                        "material_identity_sha256": material}
    if bundle["assessment_binding"] != expected_binding:
        raise issuance.JudgeIssuanceError("supplement dispatch binding differs from its native owner")
    _supplement_prompt(visible, kind, root, commit,
                       inventory_status=inventory_status_task)
    if content_inventory:
        # Recheck every externally referenced document after validation, not
        # just the graph-owned inputs. The report validator owns link parsing.
        _inventory_proposal_material_from_visible(visible, root, None)
        for material in visible["memo_material"].values():
            _supplement_git_bytes(root, None, material["artifact_ref"], label="supplement memo")
        _supplement_prompt(visible, kind, root, None, inventory_status=True)
        from scripts import report_json_projection as report_owner
        report_ref = task["report_owner_ref"]["artifact_ref"]
        report_snapshot = rc._object_from_bytes(
            _supplement_git_bytes(root, None, report_ref, label="inventory report snapshot"),
            root / report_ref["path"])
        frozen_report_errors = report_owner.reference_document_errors(
            report_folder, report_snapshot,
            report_bytes=report_owner.render_text(report_snapshot, frozen).encode("utf-8"))
        current_report = rc._object_from_bytes(report_raw, current_report_path)
        report_payload = None if current_report["schema"] == 3 else current
        report_errors = report_owner.errors(current_report, report_payload, require_review=False, folder=report_folder)
        if report_payload is not None:
            report_errors += report_owner.reader_material_errors(report_folder, current_report, current)
        if frozen_report_errors or report_errors:
            raise issuance.JudgeIssuanceError("inventory report references changed during verification")
        selected_report = canonical_report if canonical_report.exists() or canonical_report.is_symlink() else pending_report
        for selected in (current_path, current_report_path):
            parts = selected.relative_to(root).parts
            if any(root.joinpath(*parts[:i]).is_symlink() for i in range(1, len(parts) + 1)):
                raise issuance.JudgeIssuanceError("current inventory owner changed to a symlink")
        if native_context.changed_input_paths() or current_path.read_bytes() != current_raw or path.read_bytes() != raw:
            raise issuance.JudgeIssuanceError("inventory task inputs changed during verification")
        if (selected_report != current_report_path or current_report_path.read_bytes() != report_raw
                or (report_folder / "FINAL_VALIDATION_REPORT.md").read_bytes() != markdown_raw):
            raise issuance.JudgeIssuanceError("inventory report changed during verification")
        for ref, label in ((classification_ref, "supplement classification snapshot"),
                           (task["dispatch_bundle_ref"], "supplement dispatch"),
                           (task["report_owner_ref"]["artifact_ref"], "inventory report snapshot")):
            _supplement_git_bytes(root, None, ref, label=label)
    elif content_relationship:
        if bundle["run_manifest"].get("execution_prompt_ref") != visible.get("prompt_ref"):
            raise issuance.JudgeIssuanceError("content relationship task differs from its executed prompt")
        if current_path.read_bytes() != current_raw or path.read_bytes() != raw:
            raise issuance.JudgeIssuanceError("relationship task inputs changed during verification")
        try:
            read_historical_artifact(root, classification_ref, durable=True)
        except (OSError, ValueError) as exc:
            raise issuance.JudgeIssuanceError("supplement classification predecessor changed during verification") from exc
        _supplement_git_bytes(root, None, task["dispatch_bundle_ref"], label="supplement dispatch")
        _supplement_prompt(visible, kind, root, None)
    return task, frozen, bundle, {**expected_binding,
        "comparison_identity_sha256": comparison}


def supplement_review_input_identity(payload, supplement):
    """Historical/human claim bindings retain their original contract."""
    decision = supplement["claim_review"]["decision"]
    if decision is not None and decision["actor_kind"] == "llm":
        return supplement_material_identity(payload, supplement)
    return supplement_claim_identity(supplement)


def legacy_view(payload):
    """Read-only compatibility projection for existing authenticated graph checks."""
    result = {k: copy.deepcopy(v) for k, v in payload.items() if k not in {
        "evidence_items", "evidence_binding_sha256", "legacy_source_sha256", "legacy_import_provenance", "annotations",
        "semantic_reuse_composition_ref",
        "source_proof_presentations", "proof_relationship_units", "proof_relationship_inventory_review"}}
    result["schema"] = 1
    # Version replacement is a presentation relationship. Legacy proof checks
    # still see each mathematical assessment separately, with its own facts.
    result['report_rows'] = [entry for row in payload['report_rows'] for entry in (
        [{'result': row['result'] + f' ({cid})', 'component_ids': [cid]}
         for cid in row['component_ids']] if 'presentation' in row else [{k: copy.deepcopy(v) for k, v in row.items() if k != 'explanations'}])]
    for key in ("origin", "issuance_ref", "visible_input_sha256", "task_ref"):
        result["presentation_review"].pop(key, None)
    policy = rc.policy_for_record(payload) if result["components"] else None
    for component in result["components"].values():
        item = payload["evidence_items"][component.pop("evidence_ref")]
        component["basis"] = comparison_basis(item)
        component["facts"]["proof_coverage"] = item["proof_evidence"]["coverage"]
        component.pop("additional_findings")
        for key in ("scope", "comparison_input_sha256", "public_explanation", "memo_ref"):
            component.pop(key)
        component["review"].pop("decision")
        component["review"].pop("uncertainty")
        component["review"]["facts_sha256"] = rc.facts_identity(component)
        component["review"]["proposed_label"] = rc.resolve_facts(component["facts"], comparison_policy=policy)
    for supplement in result["supplements"].values():
        supplement.pop("claim_review")
    for sid, annotation in payload["annotations"].items():
        if annotation["report_home"] == 7:
            result["supplements"][sid] = {**copy.deepcopy(annotation), "kind": "proof_deviation",
                "proof_status": "unproved", "proof_basis": []}
    inv = result["supplement_inventory_review"]
    for key in ("candidate_universe", "candidate_universe_state", "candidate_universe_scope", "candidate_dispositions", "candidate_universe_sha256", "review_input_sha256", "decision"):
        inv.pop(key, None)
    inv["supplements_sha256"] = rc.digest(result["supplements"])
    return result


def scope_errors(payload):
    covered = defaultdict(list)
    errors = []
    for cid, component in payload["components"].items():
        item = payload["evidence_items"][component["evidence_ref"]]
        scope = component["scope"]
        projection = item["target_projections"].get(scope["target_selector"])
        if (not projection or projection["kind"] != scope["kind"]
                or (scope["kind"] == "iff_direction" and projection.get("direction") != scope["direction"])):
            errors.append(f"{cid}: logical scope has no authenticated target projection")
        if scope["kind"] == "iff_direction":
            if len(component["source_claim_atom_ids"]) != 1 or scope.get("direction") not in {"forward", "reverse"}:
                errors.append(f"{cid}: an iff projection requires one atom and an explicit direction")
            if scope["target_selector"] == "whole":
                errors.append(f"{cid}: a direction needs its reviewed target selector")
        for atom in component["source_claim_atom_ids"]:
            sha = item["source_component_sha256s"].get(atom)
            if not sha or not rc.SHA.fullmatch(sha):
                errors.append(f"{cid}: missing exact source-component identity")
            else:
                covered[(component["evidence_ref"], sha)].append(scope)
    for key, scopes in covered.items():
        kinds = {s["kind"] for s in scopes}
        if kinds == {"whole"} and len(scopes) == 1:
            continue
        if kinds == {"iff_direction"} and len(scopes) == 2 and {s["direction"] for s in scopes} == {"forward", "reverse"}:
            continue
        errors.append(f"{key[0]}: overlapping or incomplete whole/direction claim coverage")
    return errors


def _verified_archival_implication(item, component, facts, *, policy_record=None):
    """Check one source implication with its actual native proof and scope."""
    if (facts["relationship"] not in {"equivalent", "strengthening"}
            or component["scope"] != {"kind": "whole", "target_selector": "whole"}
            or item["proof_evidence"]["coverage"] != "proved"):
        return False
    if facts["relationship"] == "strengthening":
        changes = [change for change in facts["material_differences"] if change["scope"] == "statement"]
        if not (("logical_specialization" in facts and any(change["kind"] != "rate" for change in changes))
                or ("rate_comparison" in facts and any(change["kind"] == "rate" for change in changes))):
            return False
    try:
        comparison_policy = (rc.policy_for_record(policy_record)
                             if policy_record is not None and
                             {"policy_version", "policy_sha256"} & policy_record.keys()
                             else None)
        return rc.resolve_facts({**facts, "proof_coverage": "proved"},
                                comparison_policy=comparison_policy) == "exact"
    except rc.ClassificationError:
        return False


def source_error_evidence_errors(payload, component, *, basis=None, require_corrected_target_disclosure=True,
                                 repository_root=None, file_bytes_override=None, source_material_refs=None,
                                 supplied_lean_proofs=None):
    """Bind an error demonstration to source clauses and existing proof owners.

    The relationship reviewer checks the argument and full source domain. These
    mechanical checks authenticate its scope and Lean references, not its meaning.
    Proving a replacement is not, by itself, evidence against the archival claim.
    """
    from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS

    item = payload["evidence_items"][component["evidence_ref"]]
    accepted = component["review"]["state"] == "accepted"
    errors = []
    findings = [component["facts"], *[f["facts"] for f in component["additional_findings"]]]

    def refutation_atoms_match(change, evidence):
        locator = change.get("finding_locator")
        source_atoms = evidence.get("source_claim_atom_ids")
        located_atoms = locator.get("source_claim_atom_ids") if isinstance(locator, Mapping) else None
        return (isinstance(source_atoms, list) and bool(source_atoms) and isinstance(located_atoms, list)
                and all(isinstance(atom, str) and atom for atom in (*source_atoms, *located_atoms))
                and sorted(source_atoms) == sorted(located_atoms))

    # Explicit additional premises already disclose the narrower target; do
    # not require a second copy in material_differences or assert necessity.
    # A verified stronger target can instead establish the archival conclusion;
    # its explicit difference and implication disclose that effect, not an error.
    # A graded source-context reading discloses an interpretation without
    # asserting that the archival theorem is false.
    # An unresolved replacement may also disclose a demonstrated source
    # refutation; the separate evidence checks below still authenticate it.
    archival_disclosure = any(
        _verified_archival_implication(item, component, facts, policy_record=payload)
        or (facts["relationship"] == "clarified_interpretation"
            and any(
                (grade := rc.qualification_evidence(entry, scope="statement"))
                and grade["evidence_level"] == "source_context_interpretation"
                and grade["certainty"] in {"confirmed", "suspected"}
                for entry in [
                    *[p for p in facts["premise_findings"]
                      if p["provenance"] == "supported_interpretation"],
                    *[c for c in facts["material_differences"]
                      if c["scope"] == "statement" and not c["source_refuted"]]]))
        or (facts["relationship"] == "additional_assumptions"
         and any(premise["provenance"] == "additional" for premise in facts["premise_findings"]))
        or (any(change["scope"] == "statement" for change in facts["material_differences"])
        and (facts["relationship"] in {"local_typo", "changed_conclusion", "additional_assumptions"}
             or (facts["relationship"] == "unresolved" and facts["unresolved_obligations"]
                 and all(not change["source_refuted"] or (
                     change["scope"] == "statement"
                     and isinstance((evidence := change.get("source_error_evidence")), Mapping)
                     and evidence.get("state") == "demonstrated"
                     and evidence.get("full_source_domain_checked") is True
                     and refutation_atoms_match(change, evidence))
                     for change in facts["material_differences"]))))
        for facts in findings)
    if (require_corrected_target_disclosure
            and _approved_corrected_status(item["semantic_review_ref"])
            and not archival_disclosure):
        errors.append("disclose the archival effect of the approved correction")
    for finding_index, facts in enumerate(findings):
        # A raw changed_conclusion relation can still resolve to a
        # formalization gap when proof coverage or an unresolved source bridge
        # is retained.  Only the existing controlled per-finding label, or an
        # explicit refutation, claims a source error.
        try:
            comparison_policy = (rc.policy_for_record(payload)
                if {"policy_version", "policy_sha256"} <= set(payload) else None)
            # A secondary material finding is independently classified under
            # proved coverage in component_labels: the primary proof gap is
            # retained as its own displayed qualification.  Use that same
            # controlled-label input for the source-error gate, or a
            # correction/typo secondary finding could evade its evidence
            # requirement merely because the primary proof is incomplete.
            # Source-only reviews have no proof endpoint or coverage at all:
            # their explicit refutation is the gate's governing fact.  For
            # the auxiliary controlled-label computation, use the same proved
            # coverage used for an independently stated secondary finding.
            proof_evidence = item.get("proof_evidence")
            finding_coverage = (proof_evidence["coverage"]
                if finding_index == 0 and proof_evidence is not None else "proved")
            resolved_label = rc.resolve_facts(
                {**facts, "proof_coverage": finding_coverage},
                comparison_policy=comparison_policy,
            )
        except rc.ClassificationError:
            resolved_label = None
        entries = [(change, change["source_refuted"] or (
            change["scope"] == "statement"
            and resolved_label in {"corrected_result", "typos"}))
            for change in facts["material_differences"]]
        entries.extend((premise, premise["provenance"] == "additional" and premise["necessity"] == "necessary")
                       for premise in facts["premise_findings"])
        demonstrated_change = any(c.get("source_refuted") and
            c.get("source_error_evidence", {}).get("state") == "demonstrated"
            for c in facts["material_differences"])
        for change, claims_error in entries:
            evidence = change.get("source_error_evidence")
            if (change.get("scope", "statement") == "statement" and isinstance(evidence, Mapping)
                    and evidence.get("state") == "demonstrated" and "finding_locator" in change
                    and not refutation_atoms_match(change, evidence)):
                errors.append("demonstrated source-error evidence differs from its finding locator's source atoms")
            if (evidence and evidence["state"] == "demonstrated"
                    and change.get("scope", "statement") == "statement"
                    and facts["relationship"] in {"equivalent", "strengthening", "clarified_interpretation"}):
                errors.append("a demonstrated statement error cannot be reported as equivalence, strengthening or source clarification")
            grade = rc.qualification_evidence(change, scope=change.get("scope", "statement"))
            suspected = grade is not None and grade["certainty"] == "suspected"
            if grade and grade["certainty"] != "unassessed":
                level = grade["evidence_level"]
                if suspected and evidence and evidence["state"] == "demonstrated":
                    errors.append("suspected qualification contradicts a demonstrated source-error record")
                if level == "lean_refutation" and (not evidence or evidence["kind"] != "lean_refutation"
                        or not evidence["lean_proof_refs"]):
                    errors.append("Lean refutation grade needs authenticated source-error proof references")
                if level == "lean_refutation" and evidence and (
                        evidence["state"] != "demonstrated" or not evidence["full_source_domain_checked"]):
                    errors.append("Lean refutation grade needs a demonstrated full-source-domain refutation")
                if level == "author_correction" and (not evidence or evidence["kind"] != "source_corrigendum"):
                    errors.append("author correction grade needs the retained author corrigendum")
                if level == "author_correction" and evidence:
                    supports = evidence.get("corrigendum_evidence", [])
                    if not supports:
                        errors.append("author correction grade needs typed byte-pinned corrigendum evidence")
                    root = Path(repository_root or rc.ROOT)
                    for support in supports:
                        reference = support["artifact_ref"]
                        try:
                            if source_material_refs is not None and reference not in source_material_refs:
                                raise rc.ClassificationError("corrigendum is outside the supplied source material")
                            path = _source_error_path(root, reference["path"])
                            parts = Path(reference["path"]).parts
                            if any((root / Path(*parts[:i])).is_symlink() for i in range(1, len(parts) + 1)):
                                raise rc.ClassificationError("corrigendum artifact must use a literal retained path")
                            if _source_error_ref(root, path, file_bytes_override) != reference:
                                raise rc.ClassificationError("corrigendum artifact bytes are stale")
                        except (OSError, ValueError, TypeError, KeyError) as exc:
                            errors.append("author correction evidence: " + str(exc))
            if evidence is None:
                # A reviewed, explicitly scoped suspicion does not claim a
                # full-domain refutation. A local typo can likewise be
                # established directly from the source. Other changed
                # hypotheses in a finding that already has a demonstrated
                # refutation need not each be called source errors.
                locator = change.get("finding_locator", {})
                atoms = locator.get("source_claim_atom_ids", [])
                bound = bool(atoms) and set(atoms) <= set(component["source_claim_atom_ids"])
                graded = bool(grade and bound and not change.get("source_refuted") and (
                    suspected or (facts["relationship"] == "local_typo"
                        and grade["certainty"] == "confirmed"
                        and grade["evidence_level"] == "direct_source_evidence")
                    or (demonstrated_change and change.get("kind") == "hypothesis"
                        and grade["certainty"] == "confirmed"
                        and grade["evidence_level"] == "direct_source_evidence")))
                if accepted and claims_error and not graded:
                    errors.append("source correction needs source_error_evidence; an unproved source claim is not a demonstrated error")
                continue
            rc._text(evidence["argument"], "source-error argument")
            rc._refs(evidence["evidence_refs"], "source-error support")
            atoms = evidence["source_claim_atom_ids"]
            if (not set(atoms) <= set(component["source_claim_atom_ids"])
                    or evidence["source_component_sha256s"] != {
                        a: item["source_component_sha256s"].get(a) for a in atoms}
                    or any(evidence[key] != item[key] for key in (
                        "source_bundle_sha256", "governing_context_sha256"))):
                errors.append("source-error evidence has stale or out-of-scope source/domain identities")
            if accepted and claims_error and not suspected and (evidence["state"] != "demonstrated"
                    or not evidence["full_source_domain_checked"]):
                errors.append("source correction remains pending until its error is demonstrated in the full source domain")
            if evidence["state"] == "demonstrated":
                if not evidence["full_source_domain_checked"]:
                    errors.append("a source-error demonstration must check the full source domain")
                if evidence["kind"] == "lean_refutation" and not evidence["lean_proof_refs"]:
                    errors.append("Lean refutation needs an authenticated proof reference")
            for proof in evidence["lean_proof_refs"]:
                if "declaration" in proof:
                    if set(proof["axiom_closure"]) - APPROVED_LEAN_AXIOMS:
                        errors.append("source-error proof relies on a nonstandard axiom")
                    if supplied_lean_proofs is not None and proof != supplied_lean_proofs.get(proof["declaration"]):
                        errors.append("source-error proof cites an unsupplied or stale Lean declaration")
                    supplied = (getattr(basis, "source_error_proofs", {}).get(proof["declaration"])
                                or basis.supplementary_proofs.get(proof["declaration"])) if basis else None
                    if basis and proof != supplied:
                        errors.append("source-error proof declaration is missing or stale in the retained Lean inventory")
                    # A checked declaration can prove a concrete counterexample
                    # without having a selected source-refutation route. The
                    # relationship reviewer must inspect its actual proposition.
                    continue
                target = payload["evidence_items"].get(proof["source_item_id"], {})
                checked = target.get("proof_evidence", {})
                if (checked.get("relation") != "refutes"
                        or target.get("semantic_review_ref", {}).get("basis") != "source_match"
                        or not set(atoms) <= set(target.get("source_claim_atom_ids", []))
                        or any(target.get("source_component_sha256s", {}).get(a)
                               != evidence["source_component_sha256s"].get(a) for a in atoms)
                        or any(target.get(key) != evidence[key] for key in (
                            "source_bundle_sha256", "governing_context_sha256"))
                        or checked.get("coverage") != "partial"
                        or set(checked.get("axiom_closure", [])) - APPROVED_LEAN_AXIOMS
                        or any(proof[key] != checked.get(key) for key in (
                            "proof_endpoint_sha256", "proof_realization_sha256"))):
                    errors.append("source-error endpoint must be a checked refutation of the source, not a proof of a replacement")
    return tuple(dict.fromkeys(errors))


def component_review_binding_errors(payload, component, *, component_id):
    """Existing internal review checks, without provenance or proof acceptance.

    Readers may reuse these checks to refuse stale facts/decisions. Passing
    does not authenticate issuance, legacy provenance or mathematical inputs.
    An adverse or uncertain source-status basis can support a separately
    reviewed descriptive restriction without approving a replacement target.
    """
    cid = component_id
    labels = component_labels(payload, component)
    review = component["review"]
    p = rc.policy_for_record(payload)
    errors = list(uncertainty_errors(review["uncertainty"], accepted=review["state"] == "accepted", comparison_policy=p))
    findings = [component["facts"], *[f["facts"] for f in component["additional_findings"]]]
    semantic = payload["evidence_items"][component["evidence_ref"]]["semantic_review_ref"]
    if (review["state"] == "accepted" and payload["state"] == "accepted"
            and any(f["relationship"] == "additional_assumptions" for f in findings)
            # An approved corrected target already authorizes its complete
            # statement, including its premises. Full basis validation still
            # authenticates that route; this internal check grants no authority.
            and not _approved_corrected_status(semantic)
            and not (semantic["basis"] == "source_status"
                     and semantic.get("judgment") in {"mismatch", "uncertain"})
            and not any(c["kind"] == "maintainer_approved_additional_assumptions"
                        for c in semantic["approved_context_refs"])):
        errors.append(f"{cid}: additional assumptions need the owning approved-context reference")
    if review["reviewer"] != review["decision"]["actor"]:
        errors.append(f"{cid}: reviewer and decision actor disagree")
    for finding in component["additional_findings"]:
        errors.extend(uncertainty_errors(finding["uncertainty"], accepted=review["state"] == "accepted", comparison_policy=p))
    if review["facts_sha256"] != comparison_identity(component) or review["proposed_label"] != labels[0]:
        errors.append(f"{cid}: active review does not bind all current findings")
    if len({f["id"] for f in component["additional_findings"]}) != len(component["additional_findings"]):
        errors.append(f"{cid}: duplicate finding identity")
    errors.extend(f"{cid}: {e}" for e in decision_errors(review["decision"],
        kind="result_relationship", input_sha256=comparison_identity(component), outcome=labels))
    return tuple(errors)


def consistency_errors(payload, *, basis=None, require_complete=True, repository_root=None,
                       _documentary_v2_upgrade=False, _retained_predecessor=False,
                       _pending_owner_history=False):
    if basis is not None and getattr(basis, "inventory_native_only", False):
        return ("positive result consistency cannot consume an inventory-only native basis",)
    errors = list(rc.shape_errors(payload))
    if errors:
        return tuple(errors)
    if _documentary_v2_upgrade and (
            payload.get("schema") != 2 or basis is not None or require_complete):
        return ("documentary upgrade requires a v2 record, no live basis and incomplete validation",)
    if _retained_predecessor and basis is not None:
        return ("retained predecessor validation cannot credit a live inventory",)
    if _pending_owner_history and (basis is not None or not _retained_predecessor):
        return ("pending-owner history cannot credit current evidence",)
    if set(payload["supplements"]) & set(payload["annotations"]):
        return ("supplement and annotation IDs must be disjoint",)
    if payload.get("schema") == 3:
        from scripts.result_proof_relationship import record_errors
        errors.extend(record_errors(payload, basis=basis))
    try:
        if payload["evidence_binding_sha256"] != rc.digest(payload["evidence_items"]):
            errors.append("mechanical evidence binding is stale")
        errors.extend(legacy_import_errors(payload, repository_root=repository_root,
                                           documentary=_pending_owner_history))
        if basis:
            expected = {sid: evidence_item(item) for sid, item in basis.items.items()}
            if payload["evidence_items"] != expected:
                errors.append("source, semantic-review or proof references are not current")
        for sid, item in payload["evidence_items"].items():
            errors.extend(f"{sid}: {problem}" for problem in original_audit_evidence_errors(item))
        errors.extend(scope_errors(payload))
        errors.extend(version_row_errors(payload, basis=basis))
        for row in payload['report_rows']:
            _row_explanations(row, payload['components'], lambda c: component_labels(payload, c))
        for cid, component in payload["components"].items():
            item = payload["evidence_items"][component["evidence_ref"]]
            if component["source_item_id"] != component["evidence_ref"]:
                errors.append(f"{cid}: source item and evidence reference disagree")
            if component["comparison_input_sha256"] != rc.digest(semantic_input(item)):
                errors.append(f"{cid}: mathematical comparison inputs changed")
            labels = component_labels(payload, component)
            label = labels[0]
            semantic_ref = item["semantic_review_ref"]
            if (label == "exact" and semantic_ref["basis"] == "source_status"
                    and semantic_ref["judgment"] != "matches"):
                errors.append(f"{cid}: adverse, uncertain or corrected source status cannot be promoted to Exact by reporting")
            if basis and label == "exact":
                semantic = basis.items[component["evidence_ref"]]["semantic_judgment"]
                findings = [component["facts"], *[f["facts"] for f in component["additional_findings"]]]
                if (semantic != "matches" and not (
                        semantic == "matches_approved_corrected_target"
                        and item["semantic_review_ref"]["basis"] == "approved_corrected_target_match"
                        and any(_verified_archival_implication(item, component, facts,
                                policy_record=payload) for facts in findings))):
                    errors.append(f"{cid}: a corrected/uncertain semantic target cannot be promoted to Exact by reporting")
            errors.extend(f"{cid}: {e}" for e in source_error_evidence_errors(payload, component, basis=basis))
            if label == "exact":
                if component["public_explanation"] or component["memo_ref"]:
                    errors.append(f"{cid}: Exact needs no repeated explanation")
            else:
                rc._text(component["public_explanation"], "concise public explanation")
            errors.extend(component_review_binding_errors(payload, component, component_id=cid))
        for aid, annotation in payload["annotations"].items():
            if not set(annotation["parent_components"]) <= set(payload["components"]):
                errors.append(f"{aid}: annotation needs known parent components")
            rc._text(annotation["summary"], "annotation summary")
            rc._refs(annotation["evidence_refs"], "annotation")
            if annotation["memo"]:
                rc._text(annotation["memo"], "annotation explanation link")
        legacy = legacy_view(payload)
        # The existing consistency lane validates the canonical proof bindings.
        # Projection-specific labels may differ while using one checked target.
        # Native Exact semantics were checked above with the real scope; the
        # legacy projection erases that scope and must not check it a second time.
        errors.extend(rc._record_consistency_errors(legacy, basis=basis,
            require_complete=require_complete, _v2_compatibility_projection=True))
        inventory = payload["supplement_inventory_review"]
        errors.extend(_recorded_mechanical_inventory_errors(payload)
                      if _documentary_v2_upgrade or _retained_predecessor else
                      mechanical_inventory_errors(payload, basis=basis))
        if inventory["decision"] is None and (
                payload["state"] != "pending" or inventory["complete"] or inventory["reviewer"]):
            errors.append("unissued inventory decision must remain private and pending")
        universe = inventory["candidate_universe"]
        availability = inventory.get("candidate_universe_state", "available")
        if (availability == "available") != isinstance(universe, dict):
            errors.append("supplement inventory availability contradicts its retained candidate set")
        if availability == "unavailable" and (inventory["complete"] or inventory["candidate_dispositions"]):
            errors.append("an unavailable supplement inventory cannot be complete or carry candidate dispositions")
        if require_complete and availability != "available":
            errors.append("supplement candidate inventory is unavailable; reporting remains pending")
        known_universe = universe if isinstance(universe, dict) else {}
        if inventory["candidate_universe_sha256"] != rc.digest(universe):
            errors.append("supplement candidate universe identity is stale")
        if basis and (universe != candidate_universe(basis) or (
                availability == "available") != basis.supplementary_inventory_available):
            errors.append("supplement candidate universe differs from retained declarations")
        if require_complete and set(inventory["candidate_dispositions"]) != set(known_universe):
            errors.append("every retained supplement candidate needs a reviewed disposition")
        for name, disposition in inventory["candidate_dispositions"].items():
            if name not in known_universe or disposition["disposition"] not in {"selected_source", "included", "excluded"}:
                errors.append("unknown supplement candidate/disposition")
            rc._text(disposition["reason"], "candidate disposition reason")
            if (name in selected_declarations(payload)) != (disposition["disposition"] == "selected_source"):
                errors.append("selected-source disposition disagrees with the authenticated source route")
            if disposition["disposition"] == "included" and disposition["supplement_id"] not in payload["supplements"]:
                errors.append("included candidate needs its supplement")
            if disposition["disposition"] == "included" and disposition["supplement_id"] in payload["supplements"]:
                supplement = payload["supplements"][disposition["supplement_id"]]
                if name not in supplement_declarations(payload, supplement):
                    errors.append("included candidate is not used by its supplement proof")
        if inventory["supplements_sha256"] != rc.digest({"supplements": payload["supplements"], "annotations": payload["annotations"]}):
            errors.append("supplement/annotation inventory review is stale")
        if inventory["review_input_sha256"] != inventory_identity(payload):
            errors.append("candidate disposition review is stale")
        if require_complete:
            if inventory["decision"] is None:
                errors.append("supplement inventory decision is missing")
            else:
                if inventory["reviewer"] != inventory["decision"]["actor"]:
                    errors.append("inventory reviewer and decision actor disagree")
                errors.extend(decision_errors(inventory["decision"], kind="supplement_inventory",
                    input_sha256=inventory_identity(payload), outcome="accepted"))
        for sid, supplement in payload["supplements"].items():
            review = supplement["claim_review"]
            if require_complete and review["state"] != "accepted":
                errors.append(f"{sid}: supplement statement-to-proof binding is pending")
            if review["claim_sha256"] != supplement_claim_identity(supplement):
                errors.append(f"{sid}: supplement claim/proof relevance review is stale")
            if review["decision"] is None:
                if (payload["state"] != "pending" or review["state"] != "pending"
                        or review["reviewer"] or review["rationale"]):
                    errors.append(f"{sid}: unissued supplement review must remain pending and unattributed")
            elif review["state"] == "accepted":
                rc._text(review["reviewer"], "supplement reviewer")
                rc._text(review["rationale"], "supplement claim binding reason")
                if review["reviewer"] != review["decision"]["actor"]:
                    errors.append(f"{sid}: supplement reviewer and decision actor disagree")
                errors.extend(decision_errors(review["decision"], kind="supplement_relationship",
                    input_sha256=supplement_review_input_identity(payload, supplement), outcome="accepted"))
            if supplement["proof_status"] == "unproved" and supplement["proof_basis"]:
                errors.append(f"{sid}: unproved claims cannot carry proved endpoint credit")
            if supplement["proof_status"] == "proved":
                candidates = supplement_declarations(payload, supplement)
                if not candidates or not any(name in known_universe and (
                    inventory["candidate_dispositions"].get(name, {}).get("disposition") == "selected_source"
                    or (inventory["candidate_dispositions"].get(name, {}).get("disposition") == "included"
                        and inventory["candidate_dispositions"][name].get("supplement_id") == sid)) for name in candidates):
                    errors.append(f"{sid}: supplement has no authenticated included/selected candidate")
        for event in payload["history"]:
            if not event["component_ids"] or not set(event["component_ids"]) <= set(payload["components"]):
                errors.append("adjudication history has unknown or empty component scope")
            # Historical decisions retain their original binding; they need
            # not match a later comparison. Only the active review is current.
    except (KeyError, TypeError, ValueError) as exc:
        errors.append(str(exc))
    return tuple(dict.fromkeys(errors))


def supplement_declarations(payload, supplement):
    declarations = set()
    for proof in supplement["proof_basis"]:
        if "declaration" in proof:
            declarations.add(proof["declaration"])
        elif proof.get("source_item_id") in payload["evidence_items"]:
            declarations.add(proof_declaration(payload["evidence_items"][proof["source_item_id"]]))
    return declarations


def reader_errors(payload):
    review = payload["presentation_review"]
    rows = display_rows(payload)
    errors = []
    if (review["state"] != "accepted" or not review["reviewer"]
            or review["display_sha256"] != rc.digest(rows)):
        errors.append("reader review is missing or stale for public wording")
    if review["origin"] not in {"legacy_import", "human", "llm"}:
        errors.append("reader review has not been issued")
    if review["origin"] == "llm" and (not isinstance(review.get("issuance_ref"), dict)
            or not isinstance(review.get("visible_input_sha256"), str)
            or not rc.SHA.fullmatch(review["visible_input_sha256"])):
        errors.append("fresh LLM reader review needs a managed issuance reference")
    if review["origin"] != "llm" and {"issuance_ref", "visible_input_sha256", "task_ref"} & set(review):
        errors.append("legacy/human reader must not claim fresh LLM issuance")
    expected = {cid for row in rows for cid in row['component_ids']
                if component_label(payload, payload['components'][cid]) != 'exact'}
    if set(review["non_exact_assessments"]) != expected:
        errors.append("each non-Exact explanation needs a reader assessment")
    for assessment in review["non_exact_assessments"].values():
        if not assessment["rationale"] or not all(assessment[k] is True for k in (
                "concise", "understandable", "necessary", "detail_sufficient")):
            errors.append("public explanation requires a reader edit")
    if review["exact_cells_have_no_unnecessary_description"] is not True:
        errors.append("Exact has unnecessary descriptions")
    return tuple(errors)


def version_row_roles(row, components):
    """Check presentation membership without transferring a theorem label."""
    if set(row) - {'explanations'} != {'result', 'component_ids', 'presentation'}:
        raise rc.ClassificationError('invalid version replacement row')
    p = row['presentation']
    fields = {'kind', 'source_map_sha256', 'version_edge_id', 'version_edge_sha256',
              'predecessor_component_ids', 'successor_component_ids', 'predecessor_result', 'successor_result'}
    if not isinstance(p, Mapping) or set(p) != fields or p['kind'] != 'version_replacement':
        raise rc.ClassificationError('invalid version replacement presentation')
    for key in ('source_map_sha256', 'version_edge_sha256'):
        if not isinstance(p[key], str) or not rc.SHA.fullmatch(p[key]):
            raise rc.ClassificationError('version replacement needs exact map and edge identities')
    for key in ('version_edge_id', 'predecessor_result', 'successor_result'):
        rc._text(p[key], key)
    ids = []
    roles = {}
    for role in ('predecessor', 'successor'):
        selected = p[role + '_component_ids']
        if (not isinstance(selected, list) or not selected or any(not isinstance(cid, str) for cid in selected)
                or len(set(selected)) != len(selected) or not set(selected) <= set(components)):
            raise rc.ClassificationError('version replacement needs known, unique components in each role')
        sources = {components[cid]['source_item_id'] for cid in selected}
        if len(sources) != 1:
            raise rc.ClassificationError('each version replacement role must describe one source claim')
        roles[role] = next(iter(sources))
        ids.extend(selected)
    if roles['predecessor'] == roles['successor'] or len(set(ids)) != len(ids) or row['component_ids'] != ids:
        raise rc.ClassificationError('version replacement roles must partition the visible row')
    if row['result'] != p['predecessor_result'] + ' → ' + p['successor_result']:
        raise rc.ClassificationError('version result name must be generated from its two edition result names')
    return roles


def version_replacement_row(payload, basis, edge_id, *, predecessor_result, successor_result):
    """Construct the ordinary report membership for any authenticated edge."""
    if not basis.authenticated:
        raise rc.ClassificationError('version row construction requires authenticated source-map relations')
    edge = next(e for e in basis.source_claim_versions['edges'] if e['id'] == edge_id)
    p = {'kind': 'version_replacement', 'source_map_sha256': basis.source_claim_versions['source_map_sha256'],
        'version_edge_id': edge_id, 'version_edge_sha256': rc.digest(edge),
        'predecessor_result': predecessor_result, 'successor_result': successor_result}
    for role in ('predecessor', 'successor'):
        sid = edge[role + '_source_item_id']
        p[role + '_component_ids'] = [cid for cid, c in payload['components'].items() if c['source_item_id'] == sid]
    row = {'result': predecessor_result + ' → ' + successor_result,
        'component_ids': p['predecessor_component_ids'] + p['successor_component_ids'], 'presentation': p}
    version_row_roles(row, payload['components'])
    return row


def version_row_errors(payload, *, basis=None):
    errors = []
    for row in payload['report_rows']:
        if 'presentation' not in row:
            continue
        try:
            roles = version_row_roles(row, payload['components'])
            p = row['presentation']
            if basis is not None:
                versions = basis.source_claim_versions
                edge = next((e for e in versions.get('edges', []) if e['id'] == p['version_edge_id']), None)
                if (not basis.authenticated or versions.get('source_map_sha256') != p['source_map_sha256']
                        or edge is None or rc.digest(edge) != p['version_edge_sha256']
                        or edge['predecessor_source_item_id'] != roles['predecessor']
                        or edge['successor_source_item_id'] != roles['successor']):
                    raise rc.ClassificationError('version replacement row does not bind the authenticated source-map edge')
            for role, sid in roles.items():
                chosen = p[role + '_component_ids']
                all_ids = {cid for cid, c in payload['components'].items() if c['source_item_id'] == sid}
                if set(chosen) != all_ids:
                    raise rc.ClassificationError('version replacement row must show every assessed clause of each claim')
        except (KeyError, TypeError, ValueError) as exc:
            errors.append(str(exc))
    return tuple(errors)


def _row_explanations(row, components, labels_for):
    """Author display text is separate from the immutable source assessment."""
    if 'explanations' not in row:
        return {}
    values = row['explanations']
    if (not isinstance(values, Mapping) or not values
            or not set(values) <= set(row['component_ids'])):
        raise rc.ClassificationError('report explanations need nonempty known row component scope')
    for cid, text in values.items():
        rc._text(text, 'report explanation')
        if labels_for(components[cid]) == ['exact']:
            raise rc.ClassificationError('Exact needs no report explanation')
    return values


def display_rows(payload):
    rows = []
    policy = rc.policy_for_record(payload) if payload['report_rows'] else None
    public = payload.get('projection') == 'public_result_classification_v2'
    labels_for = (lambda c: c['labels']) if public else (lambda c: component_labels(payload, c))

    def comparison(ids, explanations):
        cs = [payload['components'][cid] for cid in ids]
        sets = {tuple(labels_for(c)) for c in cs}
        if len(sets) != 1:
            raise rc.ClassificationError('mixed comparisons need separate rows')
        labels = list(sets.pop())
        grades = [{label: grade for label, grade in qualification_certainty(c, payload=payload).items()
                   if label in labels} for c in cs]
        if any(g != grades[0] for g in grades):
            raise rc.ClassificationError('mixed evidence certainty needs separate rows')
        heading = qualified_label_text(labels, grades[0], comparison_policy=policy)
        text = heading
        if labels[0] != 'exact':
            texts = {(explanations.get(cid, payload['components'][cid]['public_explanation']),
                      payload['components'][cid]['memo_ref']) for cid in ids}
            if len(texts) != 1:
                raise rc.ClassificationError('grouped components need one relationship explanation')
            explanation, memo = texts.pop()
            text += '. ' + rc._text(explanation, 'public explanation')
            if memo:
                text += f' [Details]({memo}).'
        return labels, heading, text

    for row in payload["report_rows"]:
        if (not isinstance(row, Mapping) or not isinstance(row.get('result'), str) or not row['result'].strip()
                or not isinstance(row.get('component_ids'), list) or not row['component_ids']
                or any(not isinstance(cid, str) for cid in row['component_ids'])
                or len(set(row['component_ids'])) != len(row['component_ids'])
                or not set(row['component_ids']) <= set(payload['components'])):
            raise rc.ClassificationError('result rows need a name and unique known component coverage')
        explanations = _row_explanations(row, payload['components'], labels_for)
        if 'presentation' in row:
            version_row_roles(row, payload['components'])
            p = row['presentation']
            old_labels, _, old_text = comparison(p['predecessor_component_ids'], explanations)
            new_labels, new_heading, new_text = comparison(p['successor_component_ids'], explanations)
            text = f"**Version replaced; {p['successor_result']}: {new_heading}.**"
            text += ' Original assessment: ' + old_text + ('.' if not old_text.endswith('.') else '')
            if new_labels[0] != 'exact':
                text += ' Successor assessment: ' + new_text
            rows.append({'result': p['predecessor_result'] + ' → ' + p['successor_result'],
                'comparison': text, 'label': None, 'component_ids': list(row['component_ids']),
                'version_replacement': {'version_edge_id': p['version_edge_id'],
                    'predecessor_component_ids': list(p['predecessor_component_ids']),
                    'successor_component_ids': list(p['successor_component_ids']),
                    'predecessor_labels': old_labels, 'successor_labels': new_labels}})
            continue
        if set(row) - {'explanations'} != {'result', 'component_ids'}:
            raise rc.ClassificationError('invalid ordinary result row')
        labels, heading, relationship = comparison(row['component_ids'], explanations)
        label = labels[0]
        text = '**' + heading + '.**'
        if label != 'exact':
            text += relationship[len(heading) + 1:]
        row_result = {"result": row["result"], "comparison": text, "label": label,
                     "component_ids": list(row["component_ids"])}
        if len(labels) > 1: row_result["labels"] = labels
        rows.append(row_result)
    return rows


def public_statement_qualification_evidence(payload, component):
    """Keep each recorded statement finding's evidence grade and coordinates."""
    result = []
    facts_groups = [component["facts"], *(item["facts"] for item in component["additional_findings"])]
    for index, facts in enumerate(facts_groups):
        finding_label = ("incorrect" if index == 0 and component_labels(payload, component) == ["incorrect"]
                         else rc.resolve_facts({**facts, "proof_coverage": "proved"},
                                               comparison_policy=rc.policy_for_record(payload)))
        groups = (
            ("material_difference", facts["material_differences"]),
            ("premise_finding", facts["premise_findings"]),
        )
        for finding_type, entries in groups:
            for entry in entries:
                if finding_type == "material_difference" and entry["scope"] != "statement":
                    continue
                grade = rc.qualification_evidence(entry, scope="statement")
                if grade is None:
                    continue
                item = {
                    "finding_type": finding_type,
                    "finding_kind": entry["kind"] if finding_type == "material_difference" else entry["provenance"],
                    "certainty": grade["certainty"],
                    "evidence_level": grade["evidence_level"],
                    "explanation": grade["explanation"],
                }
                # A facts group can contain supporting premises that are not
                # themselves the qualification. Label only contributing entries.
                relevant = (finding_type == "material_difference" and (
                    finding_label in {"typos", "corrected_result", "additional_assumptions", "source_clarification"}
                    or (finding_label == "incorrect" and entry.get("source_refuted") is True))) or (
                    finding_type == "premise_finding" and (
                        (finding_label == "additional_assumptions" and entry["provenance"] == "additional")
                        or (finding_label == "source_clarification" and entry["provenance"] == "supported_interpretation")))
                if relevant:
                    item["finding_label"] = finding_label
                locator = rc.finding_locator(entry)
                if locator is not None:
                    item["finding_locator"] = copy.deepcopy(locator)
                result.append(item)
    return result


def _require_public_result_scope(payload):
    if payload.get("schema") == 3:
        # The v2 public format describes result comparisons only. It can carry
        # a schema-3 record when no proof comparison has been collected; it
        # must never silently discard an actual proof comparison.
        from scripts.result_proof_relationship import is_result_only_record
        try:
            result_only = is_result_only_record(payload)
        except (KeyError, TypeError):
            result_only = False
        if not result_only:
            raise rc.ClassificationError("schema3 proof comparisons need a public proof projection")


def public_projection(payload):
    _require_public_result_scope(payload)
    errors = consistency_errors(payload) + reader_errors(payload)
    if not errors:
        errors += issuance_errors(payload)
    if errors or payload["state"] != "accepted" or payload["presentation_review"]["state"] != "accepted":
        raise rc.ClassificationError("; ".join(errors) or "pending reporting review")
    return _public_projection_validated(payload)


def _public_projection_validated(payload):
    """Project a record after the caller has checked consistency and issuance."""
    _require_public_result_scope(payload)
    # Public fields are projections, never copies of internal review objects.
    components = {cid: {"source_item_id": c["source_item_id"],
        "source_claim_atom_ids": c["source_claim_atom_ids"],
        "scope": {k: c["scope"][k] for k in ("kind", "target_selector", "direction") if k in c["scope"]},
        "label": component_label(payload, c), "public_explanation": c["public_explanation"],
        "labels": component_labels(payload, c),
        "relationship": c["facts"]["relationship"],
        "memo_ref": c["memo_ref"], "comparison_sha256": comparison_identity(c)}
        for cid, c in payload["components"].items()}
    for cid, component in payload["components"].items():
        grades = {label: grade for label, grade in qualification_certainty(component, payload=payload).items()
                  if label in components[cid]["labels"]}
        if grades:
            components[cid]["qualification_certainty"] = grades
        evidence_grades = public_statement_qualification_evidence(payload, component)
        if evidence_grades:
            components[cid]["statement_qualification_evidence"] = evidence_grades
    evidence = {sid: {"source_bundle_sha256": i["source_bundle_sha256"],
        "expanded_target_sha256": i["expanded_target_sha256"],
        "source_component_sha256s": i["source_component_sha256s"],
        "semantic_basis": i["semantic_review_ref"]["basis"],
        "proof_status": i["proof_evidence"]["coverage"],
        "proof_endpoint_sha256": i["proof_evidence"]["proof_endpoint_sha256"],
        "proof_realization_sha256": i["proof_evidence"]["proof_realization_sha256"],
        "axiom_closure": i["proof_evidence"]["axiom_closure"], "target_projections": i["target_projections"]}
        for sid, i in payload["evidence_items"].items()}
    for sid, item in payload["evidence_items"].items():
        proof = item["proof_evidence"]
        owner = proof.get("original_audit_reference", proof.get("realization_record"))
        if isinstance(owner, Mapping) and owner.get("spec_declaration") and owner.get("evidence_declaration"):
            evidence[sid].update(target_id=owner["spec_declaration"],
                                 lean_declaration=owner["evidence_declaration"],
                                 proof_relation=proof["relation"])
        if item["semantic_review_ref"]["basis"] == "source_status":
            evidence[sid]["source_status"] = item["semantic_review_ref"]["judgment"]
    result = {"schema": 2, "projection": "public_result_classification_v2",
        "paper": payload["paper"], "policy_version": payload["policy_version"],
        "policy_sha256": payload["policy_sha256"], "state": "accepted",
        "evidence_items": evidence, "components": components,
        "report_rows": copy.deepcopy(payload["report_rows"]), "display_rows": display_rows(payload),
        "supplements": {sid: {k: s[k] for k in ("kind", "proof_status", "parent_components", "summary", "report_home", "memo")}
            for sid, s in payload["supplements"].items()},
        "annotations": {sid: {k: a[k] for k in ("parent_components", "summary", "report_home", "memo")}
            for sid, a in payload["annotations"].items()}}
    result["public_content_sha256"] = rc.digest(result)
    errors = _public_record_structure_errors(result)
    if errors:
        raise rc.ClassificationError("; ".join(errors))
    return result


def public_record_errors(payload):
    """Validate the projection and its binding when it has been released."""
    errors = _public_record_structure_errors(payload)
    if errors:
        return errors
    from scripts.public_release_review import check_content
    try:
        check_content(payload, required=False)
    except (OSError, ValueError) as exc:
        return (str(exc),)
    return ()


def _public_record_structure_errors(payload):
    try:
        private_errors = private_reference_errors(payload)
        if private_errors: return private_errors
        if set(payload) != {"schema", "projection", "paper", "policy_version", "policy_sha256", "state",
            "evidence_items", "components", "report_rows", "display_rows", "supplements", "annotations", "public_content_sha256"}:
            return ("public projection has unrestricted/private fields",)
        if payload["schema"] != 2 or payload["projection"] != "public_result_classification_v2" or payload["state"] != "accepted":
            return ("invalid public reporting projection",)
        if (not isinstance(payload["paper"], str)
                or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", payload["paper"])
                or any(not isinstance(payload[key], dict) or not payload[key]
                       for key in ("evidence_items", "components"))
                or any(not isinstance(payload[key], list) or not payload[key]
                       for key in ("report_rows", "display_rows"))
                or any(not isinstance(payload[key], dict) for key in ("supplements", "annotations"))):
            return ("public reporting needs a paper, evidence, components and result rows",)
        policy = rc.policy_for_record(payload)
        if payload["policy_sha256"] != rc.digest(policy):
            return ("public classification policy is stale",)
        if payload["public_content_sha256"] != rc.digest({k: v for k, v in payload.items() if k != "public_content_sha256"}):
            return ("public content digest is stale",)
        grade_validator = None
        for c in payload["components"].values():
            required_component = {"source_item_id", "source_claim_atom_ids", "scope", "label", "labels", "public_explanation", "memo_ref", "comparison_sha256"}
            if not required_component <= set(c) or set(c) - required_component - {"relationship", "qualification_certainty", "statement_qualification_evidence"}:
                return ("public component contains private review fields",)
            if "relationship" in c and c["relationship"] not in policy["relationships"]:
                return ("invalid public comparison relationship",)
            if c.get("relationship") not in {None, "equivalent", "strengthening"} and c["labels"] == ["exact"]:
                return ("public Exact contradicts its comparison relationship",)
            grades = c.get("qualification_certainty", {})
            if (not isinstance(grades, dict) or not set(grades) <= set(c["labels"]) - {"exact", "formalization_gap"}
                    or any(g not in {"confirmed", "suspected", "unassessed"} for g in grades.values())):
                return ("invalid public qualification certainty",)
            findings = c.get("statement_qualification_evidence", [])
            if not isinstance(findings, list):
                return ("invalid public statement qualification evidence",)
            for finding in findings:
                required = {"finding_type", "finding_kind", "certainty", "evidence_level", "explanation"}
                if (not isinstance(finding, dict) or not required <= set(finding)
                        or set(finding) - required - {"finding_locator", "finding_label"}):
                    return ("invalid public statement qualification evidence",)
                if "finding_label" in finding and finding["finding_label"] not in policy["labels"]:
                    return ("invalid public finding label",)
                kinds = ({"hypothesis", "quantifier", "formula", "domain", "constant", "rate", "conclusion", "proof"}
                         if finding["finding_type"] == "material_difference"
                         else set(policy["premise_provenance"])
                         if finding["finding_type"] == "premise_finding" else set())
                if finding["finding_kind"] not in kinds:
                    return ("invalid public qualification finding kind",)
                # Reuse the private grade schema, excluding its private references.
                if grade_validator is None:
                    import jsonschema
                    grade_schema = rc.read_object(rc.ROOT / "config/result_classification_v2.schema.json")[
                        "definitions"]["qualification_evidence"]
                    grade_schema["required"].remove("evidence_refs")
                    grade_schema["properties"].pop("evidence_refs")
                    grade_validator = jsonschema.Draft7Validator(grade_schema)
                grade = {key: finding[key] for key in ("certainty", "evidence_level", "explanation")}
                if (list(grade_validator.iter_errors(grade))
                        or (grade["certainty"] == "confirmed" and grade["evidence_level"] == "source_proof_defect")):
                    return ("invalid public qualification evidence grade",)
                if "finding_locator" in finding:
                    locator = rc.finding_locator({"finding_locator": finding["finding_locator"]})
                    if not set(locator["source_claim_atom_ids"]) <= set(c["source_claim_atom_ids"]):
                        return ("public qualification locator names another source clause",)
            if not set(c["labels"]) <= set(policy["labels"]):
                return ("uncontrolled public label",)
            if "incorrect" in c["labels"] and (c["labels"] != ["incorrect"] or grades != {"incorrect": "confirmed"}):
                return ("public Incorrect requires a confirmed primary-unit assessment",)
            if not isinstance(c["public_explanation"], str) or public_memo_errors(c["memo_ref"]):
                return ("invalid public explanation or memo reference",)
            if (not isinstance(c["labels"], list) or not c["labels"]
                    or c["labels"] != [label for label in LABEL_ORDER if label in c["labels"]]
                    or c["label"] != c["labels"][0]
                    or ("exact" in c["labels"] and len(c["labels"]) != 1)):
                return ("invalid or contradictory public label set",)
            if not rc.SHA.fullmatch(c["comparison_sha256"]):
                return ("invalid public comparison identity",)
            scope = c["scope"]
            expected = {"kind", "target_selector"} | ({"direction"} if scope.get("kind") == "iff_direction" else set())
            if set(scope) != expected or scope["kind"] not in {"whole", "iff_direction"}:
                return ("public scope contains private review fields",)
            if scope["kind"] == "iff_direction" and scope["direction"] not in {"forward", "reverse"}:
                return ("invalid public logical projection",)
        target_identities = {}
        for i in payload["evidence_items"].values():
            reporting = i.get("semantic_basis") == "source_status"
            required = {"source_bundle_sha256", "expanded_target_sha256", "source_component_sha256s", "semantic_basis", "proof_status", "proof_endpoint_sha256", "proof_realization_sha256", "axiom_closure", "target_projections"} | ({"source_status"} if reporting else set())
            target_fields = {"target_id", "lean_declaration", "proof_relation"}
            if target_fields & set(i) and not target_fields <= set(i):
                return ("incomplete public target identity",)
            if set(i) not in (required, required | target_fields):
                return ("public evidence contains private review fields",)
            if target_fields <= set(i) and (any(not isinstance(i[k], str) or not i[k].strip()
                                                for k in ("target_id", "lean_declaration"))
                    or i["proof_relation"] not in {"proves", "definitionally_realizes", "refutes"}):
                return ("invalid public target or proof relation",)
            if target_fields <= set(i):
                target = i["target_id"]
                if target in target_identities and target_identities[target] != i["expanded_target_sha256"]:
                    return ("conflicting public target identity",)
                target_identities[target] = i["expanded_target_sha256"]
            if (i["semantic_basis"] not in {"source_match", "approved_corrected_target_match", "source_status"}
                    or reporting and i["source_status"] not in {"matches", "matches_approved_corrected_target", "mismatch", "uncertain"}
                    or i["proof_status"] not in policy["proof_coverage"]):
                return ("invalid public semantic/proof status",)
            for key in ("source_bundle_sha256", "expanded_target_sha256", "proof_endpoint_sha256", "proof_realization_sha256"):
                if not rc.SHA.fullmatch(i[key]): return ("invalid public evidence identity",)
            if not isinstance(i["source_component_sha256s"], dict) or not all(rc.SHA.fullmatch(h) for h in i["source_component_sha256s"].values()):
                return ("invalid public source-component identity",)
            if not isinstance(i["axiom_closure"], list) or not all(isinstance(a, str) for a in i["axiom_closure"]):
                return ("invalid public axiom boundary",)
            from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS
            if i["proof_status"] == "proved" and set(i["axiom_closure"]) - APPROVED_LEAN_AXIOMS:
                return ("public proof status contradicts its axiom boundary",)
            for name, projection in i["target_projections"].items():
                required = {"kind", "expanded_target_sha256"} | ({"direction"} if projection.get("kind") == "iff_direction" else set())
                if (set(projection) != required or projection["kind"] not in {"whole", "iff_direction"}
                        or not rc.SHA.fullmatch(projection["expanded_target_sha256"])
                        or (projection["kind"] == "iff_direction" and projection["direction"] not in {"forward", "reverse"})
                        or (projection["kind"] == "whole" and (name != "whole" or projection["expanded_target_sha256"] != i["expanded_target_sha256"]))):
                    return ("invalid or private target-projection fields",)
            if "whole" not in i["target_projections"]:
                return ("missing canonical whole-target projection",)
        for s in payload["supplements"].values():
            if set(s) != {"kind", "proof_status", "parent_components", "summary", "report_home", "memo"}:
                return ("public supplement contains private review fields",)
            if (s["kind"] not in {"finite_bound", "broader_domain", "alternative_conclusion", "conjecture"}
                    or s["proof_status"] not in {"proved", "unproved"}
                    or (s["kind"] == "conjecture" and s["proof_status"] != "unproved")
                    or s["report_home"] != 9):
                return ("invalid public supplement kind, proof status or report home",)
            errors = public_note_errors(s, payload)
            if errors: return errors
        for a in payload["annotations"].values():
            if set(a) != {"parent_components", "summary", "report_home", "memo"}:
                return ("public annotation contains private review fields",)
            if a["report_home"] not in {7, 8}: return ("invalid public annotation report home",)
            errors = public_note_errors(a, payload)
            if errors: return errors
        scoped = {"evidence_items": payload["evidence_items"], "components": {cid: {
            "evidence_ref": c["source_item_id"], "source_claim_atom_ids": c["source_claim_atom_ids"],
            "scope": c["scope"]} for cid, c in payload["components"].items()}}
        errors = scope_errors(scoped) + list(version_row_errors(payload))
        if errors: return tuple(errors)
        for c in payload['components'].values():
            item = payload['evidence_items'][c['source_item_id']]
            if 'incorrect' in c['labels'] and item['proof_status'] == 'proved':
                return ('public Incorrect cannot conceal a verified replacement',)
            if item['proof_status'] != 'proved' and not set(c['labels']) & {'formalization_gap', 'incorrect'}:
                return ('public comparison hides its incomplete proof coverage',)
            # Semantic basis records the matched target, not the independently judged source relationship.
            # Corrected-target Exact is projected only from a whole, proved archival implication.
            if c['label'] == 'exact' and (item['proof_status'] != 'proved' or (
                    item['semantic_basis'] == 'approved_corrected_target_match'
                    and c['scope'] != {'kind': 'whole', 'target_selector': 'whole'}) or (
                    item['semantic_basis'] == 'source_status' and item['source_status'] != 'matches')):
                return ('public Exact contradicts its semantic/proof basis',)
            if c['label'] == 'exact' and (c['public_explanation'] or c['memo_ref']):
                return ('Exact explanation is unnecessary',)
        rendered = display_rows(payload)
        ids = [cid for row in payload['report_rows'] for cid in row['component_ids']]
        if len(ids) != len(set(ids)) or set(ids) != set(payload["components"]) or rendered != payload["display_rows"]:
            return ("public display/component coverage is inconsistent",)
        return ()
    except (KeyError, TypeError, ValueError, AttributeError) as exc:
        return (str(exc),)


def public_note_errors(item, payload):
    parents = item["parent_components"]
    if (not isinstance(parents, list) or not parents or len(set(parents)) != len(parents)
            or not set(parents) <= set(payload["components"])
            or not isinstance(item["summary"], str) or not item["summary"].strip()
            or public_memo_errors(item["memo"])):
        return ("invalid public note parents, summary or memo",)
    return ()


def public_display(payload):
    errors = public_record_errors(payload)
    if errors:
        return {"state": "needs_review", "acceptance_credential": False, "rows": [], "error": "; ".join(errors)}
    return {"state": "recorded_reporting", "acceptance_credential": False,
        "policy_version": payload["policy_version"], "rows": payload["display_rows"],
        "supplements": payload["supplements"]}


SOURCE_ERROR_REVIEW_PATH = Path("audit/result_source_error_review.json")
SOURCE_ERROR_CATEGORIES = ("typos", "corrected_result_needed")


def _source_error_ref(root, path, file_bytes_override):
    checked = _source_error_path(root, path.relative_to(root).as_posix())
    return {"path": checked.relative_to(root).as_posix(),
            "sha256": hashlib.sha256(_source_error_bytes(checked, file_bytes_override)).hexdigest()}


def _source_error_retention_refs(root, folder, source_map, map_ref, file_bytes_override,
                                 *, include_declared_pdf=False, include_source_region_inputs=True):
    """Transport existing source declarations, including validator dependencies."""
    from scripts.source_artifact_companion import resolve_paper_source_artifact_path
    from scripts.source_archive_surface import source_archive_surface_declared_paths

    declared = [{"path": source_map["source_artifact_path"], "sha256": source_map["source_artifact_sha256"]}]
    if include_declared_pdf and "source_pdf_artifact" in source_map:
        reference = source_map["source_pdf_artifact"]
        if not isinstance(reference, Mapping) or not all(key in reference for key in ("path", "sha256")):
            raise rc.ClassificationError("declared source PDF needs its path and byte digest")
        declared.append(reference)
    companion = source_map.get("source_text_companion", {})
    declared.extend(companion[role] for role in (
        "canonical_text", "visual_primary_scan", "transcript_input_scan", "semantic_review_transcription")
        if role in companion)
    if source_archive_surface_declared_paths(source_map):
        declared.append(source_map["source_archive_surface"]["archive"])
    retained = {map_ref["path"]: map_ref}
    for reference in declared:
        path, error = resolve_paper_source_artifact_path(folder, reference["path"], repository_root=root)
        if error:
            raise rc.ClassificationError("source-only retention input: " + error)
        relative = Path(reference["path"].strip())
        lexical = (root if relative.parts[:1] == ("papers",) else folder) / relative
        if lexical.is_symlink() or any(parent.is_symlink() for parent in lexical.parents if parent.is_relative_to(root)):
            raise rc.ClassificationError("source-only retention input must not traverse symlinks")
        pin = _source_error_ref(root, path, file_bytes_override)
        if pin["sha256"] != reference["sha256"]:
            raise rc.ClassificationError("source-only retention input differs from its declared source bytes")
        retained[pin["path"]] = pin
    if include_source_region_inputs:
        # Whole-inventory validators need their complete owner roster even when
        # a dependency is not part of the selected mathematical source input.
        # Only frozen v1 comparison replay retains the earlier transport roster.
        from scripts.source_review_scope import SourceReviewScopeError, source_region_input_paths
        try:
            paths = source_region_input_paths(folder, source_map, repository_root=root)
        except SourceReviewScopeError as exc:
            raise rc.ClassificationError("source-only retention input: " + str(exc)) from exc
        for path in paths:
            pin = _source_error_ref(root, path, file_bytes_override)
            retained[pin["path"]] = pin
    return retained


def _write_new_source_error_outputs(outputs):
    """Reserve new outputs first; clean up this call's files on caught failure."""
    serialized = [(path, (json.dumps(value, indent=2) + "\n").encode()) for path, value in outputs]
    created = []
    try:
        with ExitStack() as stack:
            streams = []
            for path, data in serialized:
                stream = stack.enter_context(path.open("xb"))
                identity = os.fstat(stream.fileno())
                created.append((path, identity.st_dev, identity.st_ino))
                streams.append((stream, data))
            for stream, data in streams:
                stream.write(data)
    except BaseException:
        for path, device, inode in created:
            try:
                current = path.stat(follow_symlinks=False)
            except FileNotFoundError:
                continue
            if (current.st_dev, current.st_ino) == (device, inode):
                path.unlink()
        raise


def source_error_review_basis(folder, source_item_ids, *, repository_root=None,
                             file_bytes_override=None):
    """Authenticate atom-scoped source-error inputs; every item needs atoms."""
    return _source_review_basis(folder, source_item_ids, repository_root=repository_root,
                                file_bytes_override=file_bytes_override)


def _source_review_basis(folder, source_item_ids, *, repository_root=None,
                         file_bytes_override=None, comparison_subject_id=None,
                         include_declared_pdf=False, include_source_region_inputs=True):
    """Authenticate source/domain bytes through source owners, without Lean.

    Corrected-target approvals and existing map assertions remain context. This
    authenticates neither a mathematical argument nor a report classification.
    """
    from scripts import source_manifest_validation as manifest
    from scripts import source_review_input as source_input
    from scripts.corrected_target_identity import corrected_target_approval_artifact_error
    from scripts.source_claim_atom_schema import obligation_source_component_sha256
    from scripts.source_claim_atom_schema import source_claim_atoms_validation_errors
    from scripts.obligation_routes import EvidenceRoute, RouteKind, SOURCE_SEMANTIC_DECLARATION_KINDS
    from scripts.source_coverage_scope import source_item_effective_route_policy

    root = (repository_root or folder.resolve().parents[1]).resolve()
    folder = folder.resolve()
    if folder.parent != root / "papers" or not source_item_ids:
        raise rc.ClassificationError("source-error basis needs one paper and selected source items")
    if len(source_item_ids) != len(set(source_item_ids)):
        raise rc.ClassificationError("duplicate source-error source item")
    if comparison_subject_id is not None and (
            not isinstance(comparison_subject_id, str) or not comparison_subject_id.strip()
            or comparison_subject_id not in source_item_ids):
        raise rc.ClassificationError("comparison subject must name one requested source item")
    map_path = _source_error_path(root, (folder / "audit/paper_statement_map.json").relative_to(root).as_posix())
    payload = rc._object_from_bytes(_source_error_bytes(map_path, file_bytes_override), map_path)
    items = payload.get("items", {})
    if not isinstance(items, dict) or not set(source_item_ids) <= set(items):
        raise rc.ClassificationError("source-error item is absent from the source map")
    for sid in source_item_ids:
        if not isinstance(items[sid], Mapping):
            raise rc.ClassificationError(f"{sid}: source-error item must be an object")
        target = items[sid].get("corrected_target")
        if "corrected_target" in items[sid] and not isinstance(target, Mapping):
            raise rc.ClassificationError(f"{sid}: declared corrected_target must be an object")
    inventory_errors = manifest.source_named_result_inventory_findings(
        folder, "PARTIAL", map_path, payload, require_source_bytes=True,
        file_bytes_override=file_bytes_override)
    if inventory_errors:
        raise rc.ClassificationError("source-error inventory: " + "; ".join(f.message for f in inventory_errors))
    map_ref = _source_error_ref(root, map_path, file_bytes_override)
    retained = _source_error_retention_refs(root, folder, payload, map_ref, file_bytes_override,
                                           include_declared_pdf=include_declared_pdf,
                                           include_source_region_inputs=include_source_region_inputs)
    result = {"paper": folder.name, "source_map_ref": map_ref, "items": {}}
    for sid in sorted(source_item_ids):
        item = items[sid]
        text, bundle_sha, error = source_input.source_semantic_input_bundle(
            item, require_context_roles=True)
        if error:
            raise rc.ClassificationError(f"{sid}: {error}")
        contexts, error = source_input.validated_approved_review_contexts(item)
        if error:
            raise rc.ClassificationError(f"{sid}: {error}")
        records = [item, *(item.get("semantic_context_requirements") or [])]
        source_refs = {map_ref["path"]: map_ref}
        for record in records:
            error = source_input.source_anchor_file_error(folder, record,
                repository_root=root, file_bytes_override=file_bytes_override)
            if error:
                raise rc.ClassificationError(f"{sid}: {error}")
            for anchor in record["source_anchor_evidence"]:
                raw_path = anchor["path"]
                candidates = [folder / raw_path, root / raw_path]
                path = next((candidate.resolve() for candidate in candidates
                    if candidate.resolve().is_relative_to(folder)
                    and (candidate.resolve() in {p.resolve() for p in file_bytes_override}
                         if file_bytes_override is not None else candidate.is_file())), candidates[0].resolve())
                pin = _source_error_ref(root, path, file_bytes_override)
                source_refs[pin["path"]] = pin
        approval = item.get("corrected_target", {}).get("approval")
        if approval is not None:
            if not isinstance(approval, Mapping) or not isinstance(approval.get("artifact_path"), str):
                raise rc.ClassificationError(f"{sid}: correction approval needs a retained artifact locator")
            path = folder / approval["artifact_path"]
            pin = _source_error_ref(root, path, file_bytes_override)
            error = corrected_target_approval_artifact_error(
                approval, _source_error_bytes(path.resolve(), file_bytes_override).decode("utf-8"))
            if error:
                raise rc.ClassificationError(f"{sid}: correction approval context: {error}")
            source_refs[pin["path"]] = pin
        atoms = item.get("source_claim_atoms")
        atomless_context = False
        if comparison_subject_id is not None:
            route = EvidenceRoute.from_source_item(sid, item)
            policy = source_item_effective_route_policy(item)
            atomless_context = (
                sid != comparison_subject_id and "source_claim_atoms" not in item
                and route.route_kind is RouteKind.SOURCE_SEMANTIC_DECLARATION
                and route.source_kind in SOURCE_SEMANTIC_DECLARATION_KINDS
                and bool(route.semantic_declarations)
                and not policy["allows_defect_or_remark_support_route"])
            if atomless_context:
                atoms = []
            else:
                problems = source_claim_atoms_validation_errors(atoms, require_source_quote=True)
                components = [obligation_source_component_sha256(a) for a in atoms] if not problems else []
                if problems or any(not c for c in components) or len(set(components)) != len(components):
                    raise rc.ClassificationError(f"{sid}: invalid source atoms: " + "; ".join(
                        problems or ["missing or duplicate source component identities"]))
        if (not isinstance(atoms, list) or not atoms or any(
                not isinstance(atom, dict) or not isinstance(atom.get("id"), str)
                or not atom["id"] for atom in atoms)
                or len({atom["id"] for atom in atoms}) != len(atoms)) and not atomless_context:
            raise rc.ClassificationError(f"{sid}: missing or duplicate source atom identities")
        result["items"][sid] = {
            "source_map_ref": map_ref, "source_item_id": sid,
            "source_claim_atom_ids": sorted(atom["id"] for atom in atoms),
            "source_component_sha256s": {atom["id"]: obligation_source_component_sha256(atom)
                                         for atom in atoms},
            "source_bundle_sha256": bundle_sha,
            "governing_context_sha256": rc.digest(contexts),
            "source_material_refs": [source_refs[path] for path in sorted(source_refs)],
        }
        # Packet content is available to the preparer but is not duplicated in
        # the compact canonical record or mistaken for a reviewed finding.
        result.setdefault("packet_inputs", {})[sid] = {
            "verbatim_source_bundle": text, "approved_contexts": contexts}
        retained.update(source_refs)
    # This transport roster is outside native unit/material/review identities.
    # Existing inputs and issued mathematical decisions keep their exact hashes.
    result["retained_input_refs"] = [retained[path] for path in sorted(retained)]
    return result


def source_error_material_identity(unit):
    """Pre-prediction source/domain/category/candidate-material identity."""
    return rc.digest({key: unit[key] for key in (
        "source_input", "difference_scope", "assessed_categories", "material_refs")})


def source_error_review_identity(unit):
    # Documentary location annotations have their own actor and exact finding
    # binding. They do not change or impersonate the issued mathematical review.
    return rc.digest({"material_identity_sha256": source_error_material_identity(unit),
        **{key: unit[key] for key in ("findings", "domain_checks", "full_source_domain_checked")},
        "uncertainty": unit["review"]["uncertainty"]})


def source_error_review_outcome(unit):
    state = unit["review"]["state"]
    return {"review_state": state, "category_outcomes": {
        category: (any(f["category"] == category for f in unit["findings"])
                   if state == "accepted" else None)
        for category in unit["assessed_categories"]}}


def write_pending_source_error_review(basis, *, assessed_categories=SOURCE_ERROR_CATEGORIES,
                                      material_refs=()):
    """Prepare source-only review inputs; do not prefill a mathematical verdict."""
    if (not assessed_categories or len(set(assessed_categories)) != len(assessed_categories)
            or set(assessed_categories) - set(SOURCE_ERROR_CATEGORIES)):
        raise rc.ClassificationError("unsupported or duplicate source-error category scope")
    units = {}
    for sid, source in basis["items"].items():
        unit = {"source_input": copy.deepcopy(source), "difference_scope": "statement",
                "assessed_categories": sorted(assessed_categories),
                "material_refs": copy.deepcopy(list(material_refs)),
                "findings": [], "domain_checks": [], "full_source_domain_checked": False,
                "review": {"state": "pending", "decision": None,
                    "uncertainty": {"state": "not_assessed", "kind": "missing_evidence",
                        "candidate_label_sets": [["typos"], ["corrected_result"], ["exact"]],
                        "reason": "A source-domain statement-error review has not been issued.",
                        "resolution_needed": ["Review the archival claim, all source hypotheses and candidate evidence."]}}}
        unit["review"]["review_identity_sha256"] = source_error_review_identity(unit)
        units[sid] = unit
    return {"schema": 1, "artifact_kind": "source_only_statement_error_review",
            "acceptance_credential": False, "paper": basis["paper"], "state": "pending",
            "units": units, "history": []}


def source_error_finding_location_errors(folder, unit, *, repository_root,
                                         file_bytes_override=None):
    """Bind documentary roles to findings and canonical source bytes, not verdicts."""
    from scripts.source_coverage_scope import current_canonical_text_source
    from scripts.source_artifact_companion import resolve_paper_source_artifact_path

    locations = unit.get("finding_locations")
    if locations is None:
        return ()
    errors = []
    if locations["review_identity_sha256"] != source_error_review_identity(unit):
        errors.append("finding locations refer to a different mathematical review")
    findings = {finding["id"]: finding for finding in unit["findings"]}
    expected = {(finding["id"], atom) for finding in unit["findings"]
                for atom in finding["source_error_evidence"]["source_claim_atom_ids"]}
    covered, occupied = set(), set()
    annotations = locations["annotations"]
    if locations["coverage"] == "unassessed" and annotations:
        errors.append("unassessed finding locations cannot contain annotations")
    canonical = None
    if annotations:
        try:
            pin = unit["source_input"]["source_map_ref"]
            map_path = _source_error_path(repository_root, pin["path"])
            source_map = rc._object_from_bytes(_source_error_bytes(map_path, file_bytes_override), map_path)
            canonical = current_canonical_text_source(folder, source_map,
                repository_root=repository_root, file_bytes_override=file_bytes_override)
            if canonical is None:
                raise rc.ClassificationError("canonical text source is unavailable or stale")
            source_path, error = resolve_paper_source_artifact_path(folder, canonical[1],
                repository_root=repository_root)
            if error:
                raise rc.ClassificationError(error)
            canonical_ref = _source_error_ref(repository_root, source_path, file_bytes_override)
            item = source_map["items"][unit["source_input"]["source_item_id"]]
            anchors = [anchor for record in [item, *(item.get("semantic_context_requirements") or [])]
                       for anchor in record["source_anchor_evidence"]]
            visible_ranges = []
            for anchor in anchors:
                anchor_path, error = resolve_paper_source_artifact_path(folder, anchor["path"],
                    repository_root=repository_root)
                if not error and anchor_path == source_path:
                    visible_ranges.append((anchor["line_start"], anchor["line_end"]))
            lines = canonical[0].split("\n")
            if canonical[0].endswith("\n"):
                lines.pop()
        except (OSError, ValueError, TypeError, KeyError) as exc:
            errors.append(f"finding location source: {exc}")
            canonical = None
    for annotation in annotations:
        finding = findings.get(annotation["finding_id"])
        if finding is None or annotation["finding_sha256"] != rc.digest(finding):
            errors.append("finding location has a missing or changed finding")
        atoms = annotation["source_claim_atom_ids"]
        if finding is None or not set(atoms) <= set(finding["source_error_evidence"]["source_claim_atom_ids"]):
            errors.append("finding location atom is outside the finding scope")
        covered.update((annotation["finding_id"], atom) for atom in atoms)
        span = annotation["source_span"]
        for atom in atoms:
            edge = (annotation["finding_id"], atom, annotation["location_role"],
                    span["artifact_ref"]["path"], span["line_start"], span["line_end"])
            if edge in occupied:
                errors.append("duplicate finding location edge")
            occupied.add(edge)
        if canonical is not None:
            if span["artifact_ref"] != canonical_ref:
                errors.append("finding location is not the exact canonical source artifact")
            start, end = span["line_start"], span["line_end"]
            if not 1 <= start <= end <= len(lines):
                errors.append("finding location line range is outside the canonical source")
            elif hashlib.sha256("\n".join(lines[start - 1:end]).encode("utf-8")).hexdigest() != span["slice_sha256"]:
                errors.append("finding location canonical source slice is stale")
            if not any(first <= start <= end <= last for first, last in visible_ranges):
                errors.append("finding location is outside the reviewed source bundle")
    if locations["coverage"] == "complete" and covered != expected:
        errors.append("complete finding locations must cover every finding/atom edge")
    return tuple(dict.fromkeys(errors))


def source_error_review_errors(folder, payload, *, require_complete=True,
                              repository_root=None, file_bytes_override=None,
                              require_production=True):
    """Check a source-only companion; never assign proof or report acceptance."""
    import jsonschema
    from scripts.judge_issuance import validate_issuance_ref

    root = (repository_root or folder.resolve().parents[1]).resolve()
    schema_path = rc.ROOT / "config/result_source_error_review.schema.json"
    schema = rc.read_object(schema_path)
    companion_path = rc.ROOT / "config/result_classification_v2.schema.json"

    class LocalResolver(jsonschema.RefResolver):
        def resolve_remote(self, uri):
            if uri != companion_path.as_uri():
                raise rc.ClassificationError("source-error schema uses an unretained reference")
            return rc.read_object(companion_path)

    jsonschema.Draft7Validator.check_schema(schema)
    shape = list(jsonschema.Draft7Validator(schema,
        resolver=LocalResolver(base_uri=schema_path.as_uri(), referrer=schema)).iter_errors(payload))
    if shape:
        return tuple("source-error/" + "/".join(map(str, e.absolute_path)) + ": " + e.message for e in shape)
    errors = []
    if payload["paper"] != folder.name:
        errors.append("source-error review belongs to a different paper")
    try:
        basis = source_error_review_basis(folder,
            sorted({unit["source_input"]["source_item_id"] for unit in payload["units"].values()}),
            repository_root=root, file_bytes_override=file_bytes_override)
    except (OSError, ValueError, TypeError, KeyError) as exc:
        return (*errors, f"source-error current source basis: {exc}")
    occupied = set()
    proof_basis = None
    standalone_proofs = None
    for uid, unit in payload["units"].items():
        source = unit["source_input"]
        sid = source["source_item_id"]
        current = copy.deepcopy(basis["items"][sid])
        atoms = source["source_claim_atom_ids"]
        if not set(atoms) <= set(current["source_claim_atom_ids"]):
            errors.append(f"{uid}: source-error atom is outside its source item")
        current["source_claim_atom_ids"] = atoms
        current["source_component_sha256s"] = {
            atom: current["source_component_sha256s"].get(atom) for atom in atoms}
        if source != current:
            errors.append(f"{uid}: source-error source/domain identities are stale or incomplete")
        for atom in atoms:
            for category in unit["assessed_categories"]:
                key = (sid, atom, category)
                if key in occupied:
                    errors.append(f"{uid}: overlapping active source-error review scope")
                occupied.add(key)
        material = {ref["path"]: ref for ref in [*source["source_material_refs"], *unit["material_refs"]]}
        if len(material) != len(source["source_material_refs"]) + len(unit["material_refs"]):
            errors.append(f"{uid}: duplicate source-error material path")
        try:
            for pin in material.values():
                path = _source_error_path(root, pin["path"])
                if _source_error_ref(root, path, file_bytes_override) != pin:
                    errors.append(f"{uid}: source-error material bytes are stale")
            for entry in [*unit["findings"], *unit["domain_checks"]]:
                for support in entry["evidence"]:
                    if material.get(support["artifact_ref"]["path"]) != support["artifact_ref"]:
                        errors.append(f"{uid}: evidence is not bound to visible retained material")
        except (OSError, ValueError, TypeError, KeyError) as exc:
            errors.append(f"{uid}: source-error material: {exc}")
        review = unit["review"]
        accepted = review["state"] == "accepted"
        errors.extend(f"{uid}: {e}" for e in uncertainty_errors(review["uncertainty"], accepted=accepted))
        if review["review_identity_sha256"] != source_error_review_identity(unit):
            errors.append(f"{uid}: source-error review does not bind all current findings/domain checks")
        if accepted and (not unit["full_source_domain_checked"] or not unit["domain_checks"]
                or any(check["outcome"] == "pending" for check in unit["domain_checks"])):
            errors.append(f"{uid}: accepted source-error review needs complete source-domain checks")
        for entries in (unit["findings"], unit["domain_checks"]):
            if len({entry["id"] for entry in entries}) != len(entries):
                errors.append(f"{uid}: duplicate source-error finding/domain-check identity")
        for finding in unit["findings"]:
            if finding["category"] not in unit["assessed_categories"]:
                errors.append(f"{uid}: finding category is outside the assessed category scope")
            errors.extend(f"{uid}: {e}" for e in uncertainty_errors(finding["uncertainty"], accepted=accepted))
            evidence = finding["source_error_evidence"]
            if accepted and evidence["state"] != "demonstrated":
                errors.append(f"{uid}: accepted source-error finding is not demonstrated")
            try:
                proofs = evidence["lean_proof_refs"]
                if any("declaration" in proof for proof in proofs) and standalone_proofs is None:
                    candidates, contexts = rc._with_additional_lean_proofs(folder, {},
                        file_bytes_override=file_bytes_override)
                    standalone_proofs = {**candidates, **contexts}
                if any("declaration" not in proof for proof in proofs) and proof_basis is None:
                    proof_basis = rc.current_basis(folder)
                inputs = dict(proof_basis.items) if proof_basis is not None else {}
                inputs["source-only-input"] = source
                comparison = {"evidence_ref": "source-only-input", "source_claim_atom_ids": atoms,
                    "review": review, "additional_findings": [], "facts": {
                        "relationship": "local_typo" if finding["category"] == "typos" else "changed_conclusion",
                        "material_differences": [{"scope": "statement", "source_refuted": True,
                                                  "source_error_evidence": evidence}],
                        "premise_findings": []}}
                errors.extend(f"{uid}: {e}" for e in source_error_evidence_errors(
                    {"evidence_items": inputs}, comparison, basis=proof_basis,
                    supplied_lean_proofs=standalone_proofs,
                    require_corrected_target_disclosure=False))
            except (OSError, ValueError, TypeError, KeyError) as exc:
                errors.append(f"{uid}: source-error evidence/proof: {exc}")
        errors.extend(f"{uid}: {e}" for e in source_error_finding_location_errors(folder, unit,
            repository_root=root, file_bytes_override=file_bytes_override))
        value = review["decision"]
        if value is None:
            if review["state"] != "pending":
                errors.append(f"{uid}: accepted/disputed source-error review needs an issued decision")
        else:
            outcome = source_error_review_outcome(unit)
            errors.extend(f"{uid}: {e}" for e in decision_errors(value, kind="source_error_review",
                input_sha256=source_error_review_identity(unit), outcome=outcome))
            if value["actor_kind"] == "llm":
                try:
                    resolved = validate_issuance_ref(root, value.get("issuance_ref"),
                        expected_lane="result_relationship", expected_judgment_kind="source_error_review",
                        expected_subject_scope_sha256=decision_scope_identity(payload["paper"], "source_error_review", uid),
                        expected_material_identity_sha256=source_error_material_identity(unit),
                        expected_visible_input_sha256=value.get("visible_input_sha256"),
                        expected_comparison_identity_sha256=source_error_review_identity(unit), expected_outcome=outcome)
                    manifest = resolved["bundle"]["run_manifest"]
                    independent_case = resolved.get("independent_case_review") is not None
                    if require_production and not independent_case and (manifest["mode"] != "production"
                            or manifest["judge_version_status"] != "released"):
                        errors.append(f"{uid}: source-error credit needs a production issuance from a released judge version")
                    elif require_production and not independent_case and manifest.get("version_judgment_kind") != "source_error_review":
                        errors.append(f"{uid}: source-error credit needs a version released for its exact judgment kind")
                except (OSError, ValueError, TypeError, KeyError) as exc:
                    errors.append(f"{uid}: managed source-error issuance: {exc}")
        if require_complete and not accepted:
            errors.append(f"{uid}: source-error review remains pending or disputed")
    aggregate = ("disputed" if any(u["review"]["state"] == "disputed" for u in payload["units"].values())
                 else "accepted" if all(u["review"]["state"] == "accepted" for u in payload["units"].values())
                 else "pending")
    if payload["state"] != aggregate:
        errors.append("source-error record state disagrees with its active units")
    for entry in payload["history"]:
        try:
            pin = entry["predecessor_record_ref"]
            path = _source_error_path(root, pin["path"])
            if _source_error_ref(root, path, file_bytes_override) != pin:
                errors.append("source-error predecessor bytes are stale")
            prior = rc._object_from_bytes(_source_error_bytes(path, file_bytes_override), path)
            if prior.get("artifact_kind") != payload["artifact_kind"] or prior.get("paper") != payload["paper"]:
                errors.append("source-error predecessor has a different owner/paper")
        except (OSError, ValueError, TypeError, KeyError) as exc:
            errors.append(f"source-error predecessor: {exc}")
    return tuple(dict.fromkeys(errors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", required=True)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--source-error", action="store_true")
    parser.add_argument("--prepare", action="store_true")
    parser.add_argument("--prepare-current-pending-owner", action="store_true",
                        help="Create a current nonaccepting candidate owner under audit/native.")
    parser.add_argument("--source-item", action="append")
    parser.add_argument("--record", type=Path)
    parser.add_argument("--allow-pending", action="store_true")
    parser.add_argument("--retained-inputs-output", type=Path,
                        help="Write the existing source owner's byte-pinned input roster during source-error preparation")
    args = parser.parse_args()
    if args.retained_inputs_output and not (args.source_error and args.prepare):
        parser.error("retained inputs require --source-error --prepare")
    folder = rc.ROOT / "papers" / args.paper
    if folder.parent != rc.ROOT / "papers" or not folder.is_dir(): parser.error("unknown paper")
    if args.source_error:
        if args.prepare_current_pending_owner:
            parser.error("current pending-owner preparation is distinct from source-error review")
        if args.prepare:
            if not args.source_item or not args.output:
                parser.error("source-error preparation needs --source-item and a new --output")
            if args.retained_inputs_output and (args.retained_inputs_output.exists()
                    or args.output.resolve() == args.retained_inputs_output.resolve()):
                parser.error("retained inputs need a distinct new output path")
            basis = source_error_review_basis(folder, args.source_item)
            candidate = write_pending_source_error_review(basis)
            errors = source_error_review_errors(folder, candidate, require_complete=False)
            if errors:
                parser.error("; ".join(errors))
            outputs = [(args.output, candidate)]
            if args.retained_inputs_output:
                outputs.append((args.retained_inputs_output, {"schema": 1, "input_refs": basis["retained_input_refs"]}))
            _write_new_source_error_outputs(outputs)
            print("Pending source-only review written; no mathematical verdict issued.")
            return 0
        candidate = rc.read_object(args.record or folder / SOURCE_ERROR_REVIEW_PATH)
        errors = source_error_review_errors(folder, candidate, require_complete=not args.allow_pending)
        print("\n".join(errors) if errors else "Source-only review contract: OK")
        return bool(errors)
    if args.prepare_current_pending_owner:
        if args.output or args.prepare or args.source_item or args.record or args.allow_pending:
            parser.error("current pending-owner preparation cannot be mixed with other result-classification actions")
        prepared = prepare_current_pending_result_owner(folder)
        print("Current nonaccepting result owner written; no review or acceptance was issued.")
        print(prepared["owner_ref"]["path"])
        return 0
    if args.output or args.prepare or args.source_item or args.record or args.allow_pending:
        parser.error("source-error options require --source-error")
    payload = rc.read_object(folder / rc.CLASSIFICATION_PATH)
    basis = rc.current_basis(folder)
    errors = consistency_errors(payload, basis=basis)
    print("\n".join(errors) if errors else "Shared-reference reporting contract: OK")
    return bool(errors)


if __name__ == "__main__": raise SystemExit(main())

"""Reviewed result comparisons: a document product, never proof acceptance.

The resolver is pure. Production validation additionally authenticates the
current accepted graph, including source/target/context/dependency and proof
identities. Legacy or stale surfaces remain pending; no Lean recovery is run.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import re
import sys
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from dataclasses import field as data_field
from pathlib import Path
from urllib.parse import unquote, urlsplit

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts.classification_rules import (
    CLASSIFICATION_PATH, CURRENT_POLICY_VERSION, POLICY_PATH, SHA, ClassificationError, _choice,
    _object_from_bytes, _refs, _text, digest,
    finding_locator, policy, policy_path, proof_change, qualification_evidence,
    read_object, resolve_facts, shape_errors, retained_material_bytes, retained_material_path,
)

ROOT = Path(__file__).resolve().parents[1]
BEGIN = "<!-- BEGIN RESULT CLASSIFICATION -->"
END = "<!-- END RESULT CLASSIFICATION -->"


def private_reference_errors(payload):
    def strings(value):
        if isinstance(value, str):
            yield value
        elif isinstance(value, dict):
            for key, item in value.items():
                yield from strings(key)
                yield from strings(item)
        elif isinstance(value, list):
            for item in value:
                yield from strings(item)

    local_path = re.compile(
        r"(?i)(?:/(?:home|tmp|mnt|media|Users|var|opt|etc|root)/|"
        r"(?<![a-z0-9:/.])/(?!/)[a-z0-9_.-]+/|"
        r"\b[a-z]:[/\\]|\\\\|\bfile:|~[/\\]|\.review_traces|"
        r"/(?:PRIVATE|HANDOFF|APPROVAL)[_.-]|"
        r"/[^\"/]*(?:transcript|session[_-]id)[^\"/]*|eyJhbGci)"
    )
    if any(local_path.search(unquote(value)) for value in strings(payload)):
        return ("public classification contains private reference/provenance",)
    return ()


def public_memo_errors(value):
    """A memo points to a public relative document or an HTTP(S) location."""
    if not isinstance(value, str):
        return ("invalid public memo reference",)
    if not value:
        return ()
    if value.strip() != value or any(char.isspace() for char in value):
        return ("invalid public memo reference",)
    decoded = unquote(value)
    if private_reference_errors(decoded) or "\\" in decoded:
        return ("public memo contains a local/private path",)
    try:
        parsed = urlsplit(decoded)
        if parsed.scheme:
            if parsed.scheme.lower() not in {"http", "https"} or not parsed.hostname or parsed.username or parsed.password:
                return ("public memo must use HTTP(S) without credentials",)
        elif (parsed.netloc or parsed.path.startswith(("/", "~"))
              or ".." in parsed.path.split("/") or not (parsed.path or parsed.fragment)):
            return ("public memo must be a relative public document",)
    except ValueError:
        return ("invalid public memo reference",)
    return ()


def policy_for_record(record: Mapping) -> dict:
    """Authenticate the complete version/digest pair at every consuming owner."""
    p = policy(record["policy_version"])
    if record["policy_version"] != p["version"] or record["policy_sha256"] != digest(p):
        raise ClassificationError("classification policy is stale or unsupported")
    return p




@dataclass(frozen=True)
class ClassificationBasis:
    paper: str
    graph_sha256: str
    items: Mapping[str, Mapping]
    # Owner-authenticated evidence, not itself an acceptance credential.
    # An empty graph_sha256 denotes current native material without a claim
    # to reproduce the selected historical realization.
    authenticated: bool = False
    supplementary_proofs: Mapping[str, Mapping] = data_field(default_factory=dict)
    # An empty retained inventory and an unavailable inventory are different.
    # Native graph construction supplies the complete retained candidate set.
    supplementary_inventory_available: bool = True
    argument_materials: Mapping[str, tuple[Mapping, ...]] = data_field(default_factory=dict)
    source_claim_versions: Mapping = data_field(default_factory=dict)
    source_error_proofs: Mapping[str, Mapping] = data_field(default_factory=dict)
    # Inventory-native bases authenticate a complete direct-status ledger and
    # exact proof routes, but deliberately have no affirmative result items.
    # They may only be consumed by the supplement-inventory owner.
    inventory_native_only: bool = False
    inventory_source_status_ledger: Mapping[str, Mapping] = data_field(default_factory=dict)
    inventory_route_bindings: Mapping[str, Mapping] = data_field(default_factory=dict)
    # Preserve the exact snapshot that authenticated an inventory-native
    # basis, so its visible projection never reacquires a racing snapshot.
    inventory_context: object | None = None
    # Authenticated comparison inputs, never affirmative source acceptance.
    reporting_only: bool = False


def _claim_version_basis(folder, source_map, *, file_bytes_override=None):
    from scripts import source_edition_metadata as editions
    if not editions.has_claim_versions(source_map):
        return {}
    editions.validate(folder, source_map, file_bytes_override=file_bytes_override)
    path = (folder / 'audit/paper_statement_map.json').resolve()
    raw = path.read_bytes() if file_bytes_override is None else file_bytes_override[path]
    if _object_from_bytes(raw, path) != source_map:
        raise ClassificationError('source claim version map differs from the authenticated input')
    return {'source_map_sha256': hashlib.sha256(raw).hexdigest(),
            'edges': copy.deepcopy(source_map[editions.CLAIM_VERSIONS_FIELD]['edges'])}


def _semantic_reporting_fields(source, row, *, source_status_ledger_ref=None):
    from scripts.source_claim_atom_schema import obligation_source_component_sha256

    if source_status_ledger_ref is None and row["judgment"] not in {
            "matches", "matches_approved_corrected_target"}:
        raise ClassificationError("adverse source status cannot create a positive source-match reference")
    fields = {
        "source_claim_atom_ids": sorted(a["id"] for a in source["source_claim_atoms"]),
        "source_bundle_sha256": row["source_input_bundle_sha256"],
        "expanded_target_sha256": row["lean_expanded_statement_sha256"],
        "governing_context_sha256": digest(source.get("approved_review_contexts", [])),
        "semantic_judgment": row["judgment"], "source_kind": source.get("source_kind", ""),
        "source_component_sha256s": {
            atom["id"]: obligation_source_component_sha256(atom) for atom in source["source_claim_atoms"]},
        "semantic_review_ref": {
            "decision_sha256": digest({k: row.get(k) for k in (
                "judgment", "source_input_bundle_sha256", "lean_expanded_statement_sha256",
                "corrected_target_review_sha256")}),
            "basis": "approved_corrected_target_match" if row["judgment"] == "matches_approved_corrected_target" else "source_match",
            "approved_contexts_sha256": digest(source.get("approved_review_contexts", [])),
            "approved_context_refs": [{k: c[k] for k in ("id", "kind", "record_sha256")}
                for c in source.get("approved_review_contexts", [])],
        },
        "target_projections": {"whole": {
            "kind": "whole", "expanded_target_sha256": row["lean_expanded_statement_sha256"]}},
    }
    # Affirmative rows retain their established comparison identity even when
    # a different result needs nonaccepting status evidence in the same paper.
    if source_status_ledger_ref is not None and row["judgment"] not in {
            "matches", "matches_approved_corrected_target"}:
        fields["semantic_review_ref"].update(
            basis="source_status", judgment=row["judgment"],
            source_status_ledger_ref=dict(source_status_ledger_ref),
            source_status_row_sha256=digest(row))
    return fields


def _current_original_audit_basis(folder: Path, reference: Mapping) -> ClassificationBasis:
    """Use one full no-recovery current transaction, never recorded fallback."""
    from scripts.obligation_closure_credential import (
        authenticated_current_accepted_graph_semantic_review_inputs,
    )
    from scripts.obligation_routes import EvidenceRouteSet

    inputs = authenticated_current_accepted_graph_semantic_review_inputs(
        folder.parent.parent, folder.name, original_audit_surface_ref=reference)
    routes = tuple(EvidenceRouteSet.from_source_map(inputs.source_map).result_routes())
    proofs = inputs.original_audit_proof_references_by_source_item
    if set(proofs) != {route.source_item_id for route in routes}:
        raise ClassificationError("original audit does not expose every selected proof contract; reporting remains pending")
    items = {}
    for route in routes:
        source_id = route.source_item_id
        source = inputs.source_map["items"][source_id]
        row = inputs.direct_review_ledger["items"][route.spec_declaration]
        items[source_id] = _original_audit_reporting_item(source, row, proofs[source_id],
            inputs.result_authority_references_by_source_item[source_id])
    supplementary, available = _retained_historical_supplementary_proofs(folder)
    supplementary, source_error_proofs = _with_additional_lean_proofs(
        folder,
        supplementary,
        protected_result_declarations={route.evidence_declaration for route in routes},
    )
    return ClassificationBasis(folder.name, inputs.graph_sha256, items, True,
                               supplementary_proofs=supplementary,
                               supplementary_inventory_available=available,
                               argument_materials=inputs.argument_materials_by_source_item,
                               source_claim_versions=_claim_version_basis(folder, inputs.source_map),
                               source_error_proofs=source_error_proofs)


def _supplementary_proofs_from_inventory(
    inventory: Mapping,
    *,
    fallback_environment_sha256: str,
    selected_environments: Mapping[str, str] | None = None,
) -> dict[str, dict]:
    """Project the reporting-only theorem denominator from Lean-owned rows."""

    from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS

    result = {}
    selected_environments = selected_environments or {}
    for declaration in inventory["declarations"]:
        if (declaration.get("declaration_kind") == "theorem"
                and declaration.get("axiom_closure_checked") is True
                and declaration.get("value_has_sorry") is False
                and declaration.get("is_unsafe") is False
                and declaration.get("is_axiom") is False
                and not set(declaration["axiom_closure"]) - APPROVED_LEAN_AXIOMS):
            result[declaration["declaration"]] = {
                "declaration": declaration["declaration"],
                "declaration_sha256": digest(declaration),
                "closure_environment_sha256": selected_environments.get(
                    declaration["declaration"], fallback_environment_sha256,
                ),
                "axiom_closure": sorted(declaration["axiom_closure"]),
            }
    return result


def _with_additional_lean_proofs(folder: Path, selected: Mapping[str, dict], *,
        protected_result_declarations: Iterable[str] = (),
        file_bytes_override: Mapping[Path, bytes | None] | None = None,
        retained_producer: bool = False) -> tuple[dict, dict]:
    """Keep result candidates and zero-credit source-error evidence disjoint.

    ``selected`` can begin with the ordinary all-theorem projection of a Lean
    review surface.  That projection is useful as a candidate denominator, but
    it is not itself a source-result selection.  An explicit supplemental
    inventory may therefore reclassify one of those generic candidates as
    source-error evidence.  Only actual selected source-result proof endpoints
    are protected from that reclassification.
    """
    from scripts.lean_signature_manifest import (
        read_retained_supplementary_lean_inventory_record,
        read_supplementary_lean_inventory_record, supplementary_declaration_roles,
    )
    protected = frozenset(protected_result_declarations)
    if any(not isinstance(name, str) or not name for name in protected):
        raise ClassificationError("protected result declarations must be nonempty names")
    try:
        retained = read_supplementary_lean_inventory_record(folder,
            file_bytes_override=file_bytes_override)
    except (OSError, TypeError, KeyError, ValueError) as exc:
        if (retained_producer and file_bytes_override is None
                and str(exc) == "supplementary inventory native producer differs from its recorded provenance"):
            try:
                retained = read_retained_supplementary_lean_inventory_record(folder)
                if retained is not None and any(
                        role != "supplementary_candidate"
                        for role in supplementary_declaration_roles(retained).values()):
                    raise ValueError("retained producer cannot supply source-error proof evidence")
            except (OSError, TypeError, KeyError, ValueError) as retained_exc:
                raise ClassificationError("supplementary Lean reporting inventory is unavailable or stale: " + str(retained_exc)) from retained_exc
        else:
            raise ClassificationError("supplementary Lean reporting inventory is unavailable or stale: " + str(exc)) from exc
    result = dict(selected)
    source_error_proofs = {}
    if retained is not None:
        roles = supplementary_declaration_roles(retained)
        additional = _supplementary_proofs_from_inventory(retained["inventory"],
            fallback_environment_sha256=retained["input_sha256"])
        for row in retained["inventory"]["declarations"]:
            name = row["declaration"]
            if name in protected and roles[name] == "source_error_evidence_context":
                raise ClassificationError(
                    "evidence-only declaration conflicts with a selected result candidate"
                )
            if name in result:
                if roles[name] == "source_error_evidence_context" and name not in additional:
                    raise ClassificationError(
                        "source-error declaration lacks eligible checked Lean evidence"
                    )
                if result[name]["declaration_sha256"] != digest(row):
                    raise ClassificationError("supplementary inventory conflicts with a selected declaration")
                if roles[name] == "source_error_evidence_context":
                    del result[name]
        for name, proof in additional.items():
            if name in result:
                continue
            elif roles[name] == "source_error_evidence_context":
                source_error_proofs[name] = proof
            else:
                result[name] = proof
    return result, source_error_proofs


def _with_additional_supplementary_proofs(folder: Path, selected: Mapping[str, dict], *,
        protected_result_declarations: Iterable[str] = ()) -> dict[str, dict]:
    return _with_additional_lean_proofs(
        folder,
        selected,
        protected_result_declarations=protected_result_declarations,
    )[0]


def source_error_lean_evidence_context(folder: Path, declarations: Iterable[str], *,
        file_bytes_override: Mapping[Path, bytes | None] | None = None,
        definition_declarations: Iterable[str] = ()) -> list[dict]:
    """Supply exact checked propositions as evidence, outside result counts.

    This projection grants no source-error judgment. A reviewer must relate each
    proposition to the archival claim and verify its full source domain.
    Optional transparent definitions are readable support from the same native
    inventory; they supply neither proof references nor source-error judgments.
    """
    from scripts.lean_signature_manifest import (
        SUPPLEMENTARY_LEAN_INVENTORY_PATH, read_supplementary_lean_inventory_record,
        supplementary_declaration_roles, lean_inventory_source_declaration_records,
    )
    from scripts.lean_import_closure import validated_lean_import_closure_receipt_payload

    names = tuple(declarations)
    if (not names or any(not isinstance(name, str) or not name for name in names)
            or names != tuple(sorted(set(names)))):
        raise ClassificationError("Lean evidence context needs a sorted unique declaration roster")
    definition_names = tuple(definition_declarations)
    if (any(not isinstance(name, str) or not name for name in definition_names)
            or definition_names != tuple(sorted(set(definition_names)))
            or set(definition_names) & set(names)):
        raise ClassificationError("Lean definition context needs a separate sorted unique roster")
    root = folder.parent.parent.resolve()
    def read(path):
        if file_bytes_override is None:
            return path.read_bytes()
        if not isinstance(file_bytes_override.get(path), bytes):
            raise ClassificationError("Lean evidence snapshot input is missing or not bytes: " + str(path))
        return file_bytes_override[path]
    path = folder / SUPPLEMENTARY_LEAN_INVENTORY_PATH
    raw = read(path)
    record = read_supplementary_lean_inventory_record(folder, file_bytes_override=file_bytes_override)
    if record is None:
        raise ClassificationError("Lean evidence context lacks its retained inventory")
    roles = supplementary_declaration_roles(record)
    proofs = _supplementary_proofs_from_inventory(record["inventory"],
        fallback_environment_sha256=record["input_sha256"])
    if any(roles.get(name) != "source_error_evidence_context" or name not in proofs for name in names):
        raise ClassificationError("Lean evidence context needs evidence-only checked theorems")
    rows = {row["declaration"]: row for row in record["inventory"]["declarations"]}
    from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS
    for name in definition_names:
        row = rows.get(name)
        if (roles.get(name) != "source_error_evidence_context" or row is None
                or row.get("declaration_kind") != "definition"
                or row.get("is_transparent_definition") is not True
                or row.get("is_opaque") is not False
                or row.get("axiom_closure_checked") is not True
                or row.get("value_has_sorry") is not False
                or row.get("is_unsafe") is not False or row.get("is_axiom") is not False
                or set(row["axiom_closure"]) - APPROVED_LEAN_AXIOMS):
            raise ClassificationError("Lean definition context needs acquired safe transparent definitions")
    definition_contexts = {}
    for name in names:
        reached = set()
        pending = [edge for edge in rows[name]["direct_dependencies"]
                   if edge["role"] == "type_uses_constant"]
        while pending:
            edge = pending.pop()
            dependency = edge["declaration"]
            if dependency not in definition_names or dependency in reached:
                continue
            row = rows[dependency]
            if (edge["paper_owned"] is not True or edge["module"] != row["module"]
                    or edge["review_owner_declaration"] != dependency):
                raise ClassificationError("Lean definition context has conflicting native ownership")
            reached.add(dependency)
            pending.extend(edge for edge in row["direct_dependencies"]
                           if edge["role"] in {"type_uses_constant", "value_uses_constant"})
        definition_contexts[name] = sorted(reached)
    if set(definition_names) != set().union(*map(set, definition_contexts.values())):
        raise ClassificationError("Lean definition context is outside the supplied theorem types")
    closure_path = root / record["lean_import_closure_ref"]["path"]
    closure_raw = read(closure_path)
    if hashlib.sha256(closure_raw).hexdigest() != record["lean_import_closure_ref"]["sha256"]:
        raise ClassificationError("Lean evidence context import closure changed")
    closure = validated_lean_import_closure_receipt_payload(
        json.loads(closure_raw), paper=folder.name)["lean_import_closure"]
    modules = {rows[name]["module"] for name in (*names, *definition_names)}
    sources = {}
    for source in closure["sources"]:
        if source["module"] in modules:
            source_path = root / source["path"]
            if source_path.resolve() != source_path.absolute():
                raise ClassificationError("Lean evidence source must be a literal repository file")
            content = read(source_path)
            if (len(content) != source["byte_length"]
                    or hashlib.sha256(content).hexdigest() != source["sha256"]):
                raise ClassificationError("Lean evidence source differs from its acquired closure")
            sources[source["module"]] = (source_path, content)
    declarations = lean_inventory_source_declaration_records(record["inventory"], sources,
        declaration_names=(*names, *definition_names))
    signatures = {row["declaration"]: row["elaborated_signature_sha256"]
                  for row in record["inventory"]["semantic_signatures"]["items"]}
    inventory_ref = {"path": path.relative_to(root).as_posix(), "sha256": hashlib.sha256(raw).hexdigest()}
    result = []
    for name in names:
        source = declarations[name]
        source_path, content = sources[source["source_module"]]
        card = {**source, "source_path": source_path.relative_to(root).as_posix(),
            "type_display": rows[name]["type_display"],
            "module_source_sha256": hashlib.sha256(content).hexdigest(),
            "role": "source_error_evidence_context", "acceptance_credential": False,
            "result_credit": False, "proof_basis_ref": proofs[name],
            **{key: rows[name][key] for key in ("axiom_closure_checked", "value_has_sorry", "is_unsafe", "is_axiom")},
            "elaborated_signature_sha256": signatures[name],
            "inventory_ref": inventory_ref, "inventory_input_sha256": record["input_sha256"],
            "transport_provenance": {"sha256": record["transport_source_sha256"], "assurance": "recorded_only"},
            **{key: record[key] for key in ("lean_import_closure_ref", "build_input_sha256",
                "foundation_registry_sha256", "native_producer")}}
        if definition_contexts[name]:
            card["definition_context"] = []
            for definition in definition_contexts[name]:
                body = declarations[definition]
                definition_path, definition_bytes = sources[body["source_module"]]
                card["definition_context"].append({**body,
                    "source_path": definition_path.relative_to(root).as_posix(),
                    "module_source_sha256": hashlib.sha256(definition_bytes).hexdigest(),
                    "declaration_identity_sha256": digest(rows[definition]),
                    "elaborated_signature_sha256": signatures[definition],
                    "role": "definition_context", "acceptance_credential": False,
                    "result_credit": False})
        result.append(card)
    if (read(path) != raw or read(closure_path) != closure_raw
            or any(read(p) != content for p, content in sources.values())
            or read_supplementary_lean_inventory_record(folder, file_bytes_override=file_bytes_override) != record):
        raise ClassificationError("Lean evidence inputs changed during projection")
    return result


def _retained_historical_supplementary_proofs(folder: Path) -> tuple[dict[str, dict], bool]:
    """Recover only a retained reporting denominator, never a proof basis.

    The accepted graph/original audit continues to authenticate every selected
    source result.  A retained old graph can supply this separate denominator
    only after its complete inventory projects against the current typed
    request and source bytes; absent evidence remains explicitly unavailable.
    """

    from scripts.closeout_content_store import retained_closeout_reference
    from scripts.current_closeout.evidence_transaction import CurrentV11EvidenceSnapshotRoot
    from scripts.current_closeout.lean_review_graph import (
        retained_historical_reporting_inventory,
    )

    root = folder.parent.parent
    reference = retained_closeout_reference(
        root, folder.name, kind="v11_lean_review_graph",
    )
    if reference is None:
        return {}, False
    context = CurrentV11EvidenceSnapshotRoot.acquire(
        folder, repository_root=root,
    ).build_v11(None)
    try:
        historical = retained_historical_reporting_inventory(
            root, folder, context, reference,
        )
    except (OSError, RuntimeError, TypeError, ValueError) as exc:
        raise ClassificationError(
            "retained historical reporting inventory is unavailable or stale: "
            + str(exc)
        ) from exc
    return _supplementary_proofs_from_inventory(
        historical.inventory,
        fallback_environment_sha256=historical.carrier_context_input_sha256,
    ), True


def _original_audit_reporting_item(source, row, proof_reference, graph_reference):
    """Pure projection; the caller owns authentication and currentness."""
    from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS
    from scripts.result_classification_v2 import (
        ORIGINAL_AUDIT_KIND,
        original_audit_dependency_reference,
        original_audit_proof_evidence,
    )
    return {**_semantic_reporting_fields(source, row),
        "evidence_basis_kind": ORIGINAL_AUDIT_KIND,
        "dependency_evidence": original_audit_dependency_reference(graph_reference),
        "proof_evidence": original_audit_proof_evidence(
            proof_reference, standard_axioms=APPROVED_LEAN_AXIOMS)}


def _accepted_native_realization_receipt(source, native, retained):
    """Check a retained issuance preimage against current typed Lean material.

    The caller must still reconstruct its exact selected accepted-graph leaf.
    A producer version can change the environment identity while leaving the
    mathematical input unchanged; every other receipt field must match.
    """
    from scripts.source_claim_atom_schema import graph_native_source_spec_realization_identity_sha256

    if (not isinstance(retained, Mapping) or set(retained) != set(native)
            or not isinstance(retained.get("closure_environment_sha256"), str)
            or not SHA.fullmatch(retained["closure_environment_sha256"])):
        raise ClassificationError("accepted native realization preimage is missing or malformed")
    result = dict(native)
    result["closure_environment_sha256"] = retained["closure_environment_sha256"]
    result["item_identity_sha256"] = graph_native_source_spec_realization_identity_sha256(
        source["semantic_contract"], source_atoms_sha256=native["source_atoms_sha256"],
        spec_closure_sha256=native["spec_closure_sha256"], spec_surface_sha256=native["spec_surface_sha256"],
        closure_environment_sha256=result["closure_environment_sha256"])
    if result != retained:
        raise ClassificationError("accepted native realization preimage differs from current typed material")
    return result


def _native_realization_leaf_sha256(receipt, authority):
    from scripts.obligation_evidence_contracts import PROOF_REALIZATION_CONTRACT
    from scripts.obligation_evidence_graph import proof_realization_leaf
    from scripts.portable_evidence_identity import portable_evidence_sha256

    relation = authority["relation"]
    if receipt["evidence_mode"] != relation:
        raise ClassificationError("native proof relation differs from its selected route")
    identity = portable_evidence_sha256({"schema": 1, "authority": "v11_graph_native_realization",
        "item_identity_sha256": receipt["item_identity_sha256"],
        "spec_leaf_sha256": authority["spec_leaf_sha256"],
        "endpoint_leaf_sha256": authority["proof_endpoint_leaf_sha256"], "relation": relation})
    return proof_realization_leaf(contract_sha256=PROOF_REALIZATION_CONTRACT.contract_sha256,
        spec_declaration_sha256=authority["spec_leaf_sha256"],
        proof_endpoint_sha256=authority["proof_endpoint_leaf_sha256"], relation=relation,
        lean_relation_sha256=identity).leaf_sha256


def _retained_selected_native_realization(folder, source, native_receipts, authority, *, snapshots=None):
    """Join a selected accepted proof leaf to an exact retained native preimage.

    An attestation locates bytes; the selected accepted graph is the authority.
    Every receipt field other than its producer context must reconstruct from
    the current Lean inventory, and the receipt must reproduce the selected
    proof leaf. No review or proof acceptance is issued here.
    """
    from scripts.obligation_evidence_store import load_obligation_evidence_issuance

    root = folder.parent.parent
    leaf = authority["proof_realization_leaf_sha256"]
    if not isinstance(leaf, str) or not SHA.fullmatch(leaf):
        raise ClassificationError("selected proof realization identity is malformed")
    attestations = folder / "audit/obligation_evidence/attestations/by_leaf" / leaf[:2] / leaf
    preimages = folder / "audit/obligation_evidence/realization_preimages/sha256"
    matches = {}
    for path in sorted(attestations.glob("*.json")):
        try:
            if path.resolve() != path.absolute() or not SHA.fullmatch(path.stem):
                continue
            attestation_raw = path.read_bytes()
            issuance = load_obligation_evidence_issuance(root, folder.name, leaf, path.stem)
            if path.read_bytes() != attestation_raw:
                continue
            preimage = preimages / (issuance.evidence_record_sha256 + ".json")
            if preimage.resolve() != preimage.absolute():
                continue
            raw = preimage.read_bytes()
            if hashlib.sha256(raw).hexdigest() != issuance.evidence_record_sha256:
                continue
            retained = _object_from_bytes(raw, preimage)
            if not any(_native_receipt_matches(source, native, retained) for native in native_receipts):
                continue
            if _native_realization_leaf_sha256(retained, authority) == leaf:
                matches[issuance.evidence_record_sha256] = (retained, {path: attestation_raw, preimage: raw})
        except (OSError, ValueError, KeyError, TypeError):
            continue
    if len(matches) != 1:
        raise ClassificationError("selected proof realization lacks one matching retained native preimage")
    retained, captured = next(iter(matches.values()))
    if any(path.read_bytes() != raw for path, raw in captured.items()):
        raise ClassificationError("selected proof realization inputs changed during authentication")
    if snapshots is not None:
        snapshots.update(captured)
    return retained


def _native_receipt_matches(source, native, retained):
    try:
        return _accepted_native_realization_receipt(source, native, retained) == retained
    except ClassificationError:
        return False


def current_basis(folder: Path, *, context=None,
                  original_audit_surface_ref: Mapping | None = None,
                  include_argument_materials: bool = False) -> ClassificationBasis:
    """Use the existing frozen Lean graph. Never acquire or rebuild one."""
    return _current_basis(folder, context=context,
        original_audit_surface_ref=original_audit_surface_ref,
        include_argument_materials=include_argument_materials)


def current_reporting_basis(folder: Path, *, context=None) -> ClassificationBasis:
    """Authenticate comparison inputs without asserting affirmative source matching.

    Every selected source-status opinion must be current. Proof, axiom, route
    and input-stability checks still apply. Accepting source/closeout callers
    continue to use current_basis.
    """
    return _current_basis(folder, context=context, reporting_only=True)


def _current_basis(folder: Path, *, context=None,
                   original_audit_surface_ref: Mapping | None = None,
                   include_argument_materials: bool = False,
                   reporting_only: bool = False) -> ClassificationBasis:
    supplied_context = context is not None
    if not reporting_only and context is None and original_audit_surface_ref is None:
        from scripts.closeout_content_store import retained_closeout_reference
        original_audit_surface_ref = retained_closeout_reference(
            folder.parent.parent, folder.name, kind="final_holistic_audit_surface"
        )
    if original_audit_surface_ref is not None:
        if context is not None:
            raise ClassificationError("choose one reporting evidence source; native context and original audit cannot be mixed")
        return _current_original_audit_basis(folder, original_audit_surface_ref)
    from scripts.current_closeout.evidence_transaction import (
        build_current_v11_context_with_graph_checkpoint,
    )
    from scripts.current_closeout.lean_review_graph import graph_context_input_sha256, realization_context_sha256
    from scripts.current_closeout.primary_gate import evaluate_current_v11_primary_gate
    from scripts.current_closeout.realization import (
        graph_native_realization_receipts_from_inventory,
    )
    from scripts.current_closeout.semantic_review import (
        current_v11_semantic_review_result,
    )
    from scripts.lean_signature_manifest import (
        semantic_signature_sha256s_from_inventory,
    )
    from scripts.obligation_evidence_contracts import (
        LEAN_IDENTITY_BOUND_REVIEWED_SEMANTIC_TARGET_CONTRACT,
        LEAN_PROOF_ENDPOINT_CONTRACT,
        PROOF_REALIZATION_CONTRACT,
    )
    from scripts.obligation_evidence_graph import (
        lean_proof_endpoint_leaf,
        lean_reviewed_semantic_target_leaf,
        proof_realization_leaf,
    )
    from scripts.obligation_routes import EvidenceRouteSet
    from scripts.portable_evidence_identity import portable_evidence_sha256
    root = folder.parent.parent
    context = context or build_current_v11_context_with_graph_checkpoint(folder, repository_root=root)
    if context.v11_lean_review_graph_payload is None and context.retained_v11_review_surface() is None:
        raise ClassificationError("frozen typed proof/axiom detail unavailable; preserve accepted graph and leave classification pending")
    sem = current_v11_semantic_review_result(root, folder, context=context, require_graph_checkpoint=True)
    status_ref = None
    if reporting_only:
        if (sem.surface is None or sem.selection_error
                or sem.paper_prerequisite_findings or sem.library_prerequisite_findings):
            raise ClassificationError("reporting native surface or prerequisite comparisons are not current")
        from scripts.source_manifest_validation import corrected_source_statement_map_findings
        correction_errors = corrected_source_statement_map_findings(
            folder, "formalized", context.statement_map, context=context,
            file_bytes_override=context.file_bytes_override())
        if correction_errors:
            raise ClassificationError("reporting corrected-target authority is not current: "
                + "; ".join(f.message for f in correction_errors))
        from scripts.direct_semantic_review_binding import inventory_direct_status_ledger
        screening_path = folder / "audit/v11_raw_source_spec_screening.json"
        try:
            screening = context.json_payload(screening_path)
            if not isinstance(screening, Mapping):
                raise ValueError("direct source-status ledger is missing or malformed")
            direct = inventory_direct_status_ledger(
                paper_dir=folder, source_map=context.statement_map,
                screening=screening,
                route_set=EvidenceRouteSet.from_source_map(context.statement_map),
                semantic_targets=sem.surface.semantic_targets, repository_root=root,
                file_bytes_override=context.file_bytes_override())["items"]
        except (TypeError, ValueError) as exc:
            raise ClassificationError("reporting direct source-status ledger is not current: " + str(exc)) from exc
        snapshot = context.json_snapshot(screening_path)
        if snapshot is None or snapshot.raw_bytes is None:
            raise ClassificationError("reporting source-status ledger has no exact snapshot")
        status_ref = {"path": screening_path.relative_to(root).as_posix(),
            "sha256": hashlib.sha256(snapshot.raw_bytes).hexdigest(),
            "byte_length": len(snapshot.raw_bytes)}
    else:
        if not sem.semantic_review_current or sem.surface is None:
            raise ClassificationError("frozen semantic comparison is not current")
        direct = sem.normalized_direct_items
    surface = sem.surface
    from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS
    standard_axioms = APPROVED_LEAN_AXIOMS
    primary = evaluate_current_v11_primary_gate(repository_root=root, paper_id=folder.name, folder=folder,
        status_payload=context.status_payload, source_map=context.statement_map, surface=surface,
        semantic_review_current=not reporting_only, approved_axioms=standard_axioms)
    native_errors = (primary.configuration_errors + primary.proof_errors
        + primary.axiom_errors + primary.structure_errors) if reporting_only else ()
    if native_errors or (not reporting_only and not primary.accepted):
        raise ClassificationError("frozen proof/axiom gate is not current")
    signatures = semantic_signature_sha256s_from_inventory(surface.declaration_inventory)
    producer_sha256 = graph_context_input_sha256(context, repository_root=root)
    native_context_sha256 = realization_context_sha256(context, surface, repository_root=root)
    receipts, errors = graph_native_realization_receipts_from_inventory(
        source_map=context.statement_map, inventory=surface.declaration_inventory,
        context_input_sha256=native_context_sha256,
        expected_paper_declarations=surface.paper_semantic_targets,
        expected_library_declarations=surface.library_semantic_targets)
    if errors:
        raise ClassificationError("; ".join(errors))
    selected = None
    retained_classification_bytes = None
    retained_classification = None
    from scripts.obligation_evidence_store import current_accepted_graph_path
    if not reporting_only and (include_argument_materials or (not supplied_context and current_accepted_graph_path(root, folder.name).is_file())):
        from scripts.obligation_closure_credential import authenticated_current_accepted_graph_semantic_review_inputs
        selected = authenticated_current_accepted_graph_semantic_review_inputs(root, folder.name)
        if selected.source_map != context.statement_map or set(selected.result_authority_references_by_source_item) != set(receipts):
            raise ClassificationError("selected accepted graph differs from the complete native evidence context")
    items = {}
    selected_proof_environments = {}
    routes = EvidenceRouteSet.from_source_map(context.statement_map)
    for route in routes.result_routes():
        source_id = route.source_item_id
        source = context.statement_map["items"][source_id]
        row = direct[route.spec_declaration]
        receipt = receipts[source_id]
        spec = lean_reviewed_semantic_target_leaf(
            contract_sha256=LEAN_IDENTITY_BOUND_REVIEWED_SEMANTIC_TARGET_CONTRACT.contract_sha256,
            semantic_target_kind=route.semantic_review_target_kind.value,
            reviewed_semantic_target_sha256=row["lean_expanded_statement_sha256"],
            elaborated_signature_sha256=signatures[route.semantic_review_declaration])
        endpoint = lean_proof_endpoint_leaf(contract_sha256=LEAN_PROOF_ENDPOINT_CONTRACT.contract_sha256,
            spec_declaration_sha256=spec.leaf_sha256, relation=route.evidence_mode)
        relation_identity = portable_evidence_sha256({"schema": 1, "authority": "v11_graph_native_realization",
            "item_identity_sha256": receipt["item_identity_sha256"], "spec_leaf_sha256": spec.leaf_sha256,
            "endpoint_leaf_sha256": endpoint.leaf_sha256, "relation": route.evidence_mode})
        realization = proof_realization_leaf(contract_sha256=PROOF_REALIZATION_CONTRACT.contract_sha256,
            spec_declaration_sha256=spec.leaf_sha256, proof_endpoint_sha256=endpoint.leaf_sha256,
            relation=route.evidence_mode, lean_relation_sha256=relation_identity)
        if selected is not None:
            reference = selected.result_authority_references_by_source_item[source_id]
            if (reference["spec_leaf_sha256"] != spec.leaf_sha256
                    or reference["proof_endpoint_leaf_sha256"] != endpoint.leaf_sha256
                    or reference["relation"] != route.evidence_mode):
                raise ClassificationError("selected accepted route differs from the current native proof")
            if realization.leaf_sha256 != reference["proof_realization_leaf_sha256"]:
                path = folder / CLASSIFICATION_PATH
                if retained_classification is None:
                    if path.resolve() != path.absolute():
                        raise ClassificationError("accepted native realization preimage needs a literal retained record")
                    retained_classification_bytes = path.read_bytes()
                    retained_classification = _object_from_bytes(retained_classification_bytes, path)
                    if shape_errors(retained_classification) or retained_classification.get("paper") != folder.name:
                        raise ClassificationError("accepted native realization preimage record is malformed")
                retained = retained_classification.get("evidence_items", {}).get(source_id, {}).get("proof_evidence", {}).get("realization_record")
                receipt = _accepted_native_realization_receipt(source, receipt, retained)
                relation_identity = portable_evidence_sha256({"schema": 1, "authority": "v11_graph_native_realization",
                    "item_identity_sha256": receipt["item_identity_sha256"], "spec_leaf_sha256": spec.leaf_sha256,
                    "endpoint_leaf_sha256": endpoint.leaf_sha256, "relation": route.evidence_mode})
                realization = proof_realization_leaf(contract_sha256=PROOF_REALIZATION_CONTRACT.contract_sha256,
                    spec_declaration_sha256=spec.leaf_sha256, proof_endpoint_sha256=endpoint.leaf_sha256,
                    relation=route.evidence_mode, lean_relation_sha256=relation_identity)
                if realization.leaf_sha256 != reference["proof_realization_leaf_sha256"]:
                    raise ClassificationError("native realization preimage does not authenticate the selected accepted proof")
            environment = receipt["closure_environment_sha256"]
            if selected_proof_environments.get(route.evidence_declaration, environment) != environment:
                raise ClassificationError("selected proof routes have inconsistent issuance environments")
            selected_proof_environments[route.evidence_declaration] = environment
        contract = surface.semantic_contracts[(route.spec_declaration, route.evidence_declaration, route.evidence_mode)]
        axioms = sorted(contract["evidence_axiom_closure"])
        coverage = "assumed_external" if set(axioms) - standard_axioms else "proved"
        if route.evidence_mode == "refutes":
            coverage = "partial"
        items[source_id] = {
            **(_semantic_reporting_fields(source, row, source_status_ledger_ref=status_ref)
               if reporting_only else _semantic_reporting_fields(source, row)),
            "material_dependencies_sha256": receipt["spec_closure_sha256"],
            "proof_evidence": {"proof_endpoint_sha256": endpoint.leaf_sha256,
                "proof_realization_sha256": realization.leaf_sha256, "relation": route.evidence_mode,
                "coverage": coverage, "axiom_closure": axioms, "realization_record": dict(receipt)},
        }
        # Frozen exports currently authenticate the whole target. A split
        # logical direction needs a future authenticated projection receipt;
        # reviewer-written selectors cannot manufacture one.
        items[source_id]["target_projections"] = {"whole": {
            "kind": "whole", "expanded_target_sha256": row["lean_expanded_statement_sha256"]}}
    supplementary_proofs = _supplementary_proofs_from_inventory(
        surface.declaration_inventory,
        fallback_environment_sha256=native_context_sha256,
        selected_environments=selected_proof_environments,
    )
    supplementary_proofs, source_error_proofs = _with_additional_lean_proofs(
        folder,
        supplementary_proofs,
        protected_result_declarations={route.evidence_declaration for route in routes.result_routes()},
    )
    graph_sha256, argument_materials = "", {}
    if selected is not None:
        from scripts.obligation_closure_credential import authenticated_current_accepted_graph_semantic_review_inputs
        for source_id, rows in selected.argument_materials_by_source_item.items():
            item = items.get(source_id)
            if item is None or any(
                row["proof_endpoint_leaf_sha256"] != item["proof_evidence"]["proof_endpoint_sha256"]
                or row["proof_realization_leaf_sha256"] != item["proof_evidence"]["proof_realization_sha256"]
                for row in rows):
                raise ClassificationError("selected argument does not join the native proof evidence")
        graph_sha256 = selected.graph_sha256
        argument_materials = selected.argument_materials_by_source_item
        if authenticated_current_accepted_graph_semantic_review_inputs(root, folder.name).graph_sha256 != graph_sha256:
            raise ClassificationError("selected accepted graph changed during classification")
        if (retained_classification_bytes is not None
                and ((folder / CLASSIFICATION_PATH).resolve() != (folder / CLASSIFICATION_PATH).absolute()
                     or (folder / CLASSIFICATION_PATH).read_bytes() != retained_classification_bytes)):
            raise ClassificationError("accepted native realization preimage changed during classification")
    if (context.changed_input_paths()
            or graph_context_input_sha256(context, repository_root=root) != producer_sha256
            or realization_context_sha256(context, surface, repository_root=root) != native_context_sha256):
        raise ClassificationError("native proof inventory or producer changed during classification")
    return ClassificationBasis(folder.name, graph_sha256, items, True, supplementary_proofs,
                               argument_materials=argument_materials,
                               source_claim_versions=_claim_version_basis(folder, context.statement_map,
                                   file_bytes_override=context.file_bytes_override()),
                               source_error_proofs=source_error_proofs,
                               reporting_only=reporting_only)


def inventory_native_basis(folder: Path, *, context=None) -> ClassificationBasis:
    """Authenticate current inventory inputs without asserting a source match.

    The ordinary result basis is intentionally all-positive: it cannot be used
    when the current direct ledger truthfully contains a mismatch or
    uncertainty.  Inventory review needs the same graph, proof and route
    checks, plus the *complete* current status ledger.  This narrow basis has
    no ``items`` and cannot therefore supply result/closeout evidence.
    """

    from scripts.current_closeout.evidence_transaction import (
        build_current_v11_context_with_graph_checkpoint,
    )
    from scripts.current_closeout.lean_review_graph import graph_context_input_sha256, realization_context_sha256
    from scripts.current_closeout.primary_gate import evaluate_current_v11_primary_gate
    from scripts.current_closeout.realization import (
        graph_native_realization_receipts_from_inventory,
    )
    from scripts.current_closeout.review_surface import read_diagnostic_v11_review_surface
    from scripts.direct_semantic_review_binding import inventory_direct_status_ledger
    from scripts.lean_signature_manifest import semantic_signature_sha256s_from_inventory
    from scripts.obligation_evidence_contracts import (
        LEAN_IDENTITY_BOUND_REVIEWED_SEMANTIC_TARGET_CONTRACT,
        LEAN_PROOF_ENDPOINT_CONTRACT,
        PROOF_REALIZATION_CONTRACT,
    )
    from scripts.obligation_evidence_graph import (
        lean_proof_endpoint_leaf,
        lean_reviewed_semantic_target_leaf,
        proof_realization_leaf,
    )
    from scripts.obligation_routes import EvidenceRouteSet
    from scripts.portable_evidence_identity import portable_evidence_sha256
    from scripts.source_claim_atom_schema import obligation_source_component_sha256

    root = folder.parent.parent
    context = context or build_current_v11_context_with_graph_checkpoint(
        folder, repository_root=root)
    if context.v11_lean_review_graph_payload is None and context.retained_v11_review_surface() is None:
        raise ClassificationError(
            "frozen typed proof/axiom detail unavailable; inventory remains pending"
        )
    try:
        routes = EvidenceRouteSet.from_source_map(context.statement_map)
    except (TypeError, ValueError) as exc:
        raise ClassificationError("inventory typed source routes are unavailable: " + str(exc)) from exc
    try:
        surface = read_diagnostic_v11_review_surface(
            root, folder, routes.result_specifications(), context=context)
    except (OSError, RuntimeError, TypeError, ValueError) as exc:
        raise ClassificationError(
            "inventory native proof surface is unavailable: " + str(exc)
        ) from exc
    screening_path = folder / "audit" / "v11_raw_source_spec_screening.json"
    try:
        status_ledger = inventory_direct_status_ledger(
            paper_dir=folder,
            source_map=context.statement_map,
            screening=context.json_payload(screening_path),
            route_set=routes,
            semantic_targets=surface.semantic_targets,
            repository_root=root,
            file_bytes_override=context.file_bytes_override(),
        )
    except (TypeError, ValueError) as exc:
        raise ClassificationError(
            "inventory direct source-status ledger is not current: " + str(exc)
        ) from exc

    from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS

    primary = evaluate_current_v11_primary_gate(
        repository_root=root,
        paper_id=folder.name,
        folder=folder,
        status_payload=context.status_payload,
        source_map=context.statement_map,
        surface=surface,
        semantic_review_current=False,
        semantic_review_error="inventory retains source status without promoting it to a match",
        approved_axioms=APPROVED_LEAN_AXIOMS,
    )
    native_gate_errors = (
        primary.configuration_errors
        + primary.proof_errors
        + primary.axiom_errors
        + primary.structure_errors
    )
    if native_gate_errors:
        raise ClassificationError("inventory native proof/axiom gate is not current: "
                                  + "; ".join(native_gate_errors))
    signatures = semantic_signature_sha256s_from_inventory(surface.declaration_inventory)
    producer_sha256 = graph_context_input_sha256(context, repository_root=root)
    native_context_sha256 = realization_context_sha256(context, surface, repository_root=root)
    receipts, receipt_errors = graph_native_realization_receipts_from_inventory(
        source_map=context.statement_map,
        inventory=surface.declaration_inventory,
        context_input_sha256=native_context_sha256,
        expected_paper_declarations=surface.paper_semantic_targets,
        expected_library_declarations=surface.library_semantic_targets,
    )
    if receipt_errors:
        raise ClassificationError("; ".join(receipt_errors))

    selected_environments = {}
    for route in routes.result_routes():
        receipt = receipts.get(route.source_item_id)
        if receipt is None:
            raise ClassificationError(
                f"inventory source route lacks its native proof receipt: {route.source_item_id}"
            )
        environment = receipt["closure_environment_sha256"]
        if selected_environments.get(route.evidence_declaration, environment) != environment:
            raise ClassificationError("inventory source routes have inconsistent proof environments")
        selected_environments[route.evidence_declaration] = environment
    supplementary_proofs = _supplementary_proofs_from_inventory(
        surface.declaration_inventory,
        fallback_environment_sha256=native_context_sha256,
        selected_environments=selected_environments,
    )
    supplementary_proofs, source_error_proofs = _with_additional_lean_proofs(
        folder,
        supplementary_proofs,
        protected_result_declarations=selected_environments,
    )

    status_items = status_ledger.get("items")
    source_items = context.statement_map.get("items")
    if not isinstance(status_items, Mapping) or not isinstance(source_items, Mapping):
        raise ClassificationError("inventory source-status ledger is incomplete")
    route_bindings = {}
    for route in routes.result_routes():
        source_id = route.source_item_id
        source = source_items.get(source_id)
        status = status_items.get(route.spec_declaration)
        receipt = receipts[source_id]
        if (not isinstance(source, Mapping) or not isinstance(status, Mapping)
                or status.get("source_item") != source_id):
            raise ClassificationError(
                f"inventory source-status route is incomplete: {source_id}"
            )
        proof_reference = supplementary_proofs.get(route.evidence_declaration)
        if proof_reference is None:
            raise ClassificationError(
                f"inventory source route lacks a checked theorem candidate: {source_id}"
            )
        contract = surface.semantic_contracts.get(
            (route.spec_declaration, route.evidence_declaration, route.evidence_mode))
        if not isinstance(contract, Mapping):
            raise ClassificationError(
                f"inventory source route lacks its Lean semantic contract: {source_id}"
            )
        spec = lean_reviewed_semantic_target_leaf(
            contract_sha256=LEAN_IDENTITY_BOUND_REVIEWED_SEMANTIC_TARGET_CONTRACT.contract_sha256,
            semantic_target_kind=route.semantic_review_target_kind.value,
            reviewed_semantic_target_sha256=status["lean_expanded_statement_sha256"],
            elaborated_signature_sha256=signatures[route.semantic_review_declaration],
        )
        endpoint = lean_proof_endpoint_leaf(
            contract_sha256=LEAN_PROOF_ENDPOINT_CONTRACT.contract_sha256,
            spec_declaration_sha256=spec.leaf_sha256,
            relation=route.evidence_mode,
        )
        relation_identity = portable_evidence_sha256({
            "schema": 1,
            "authority": "v11_graph_native_realization",
            "item_identity_sha256": receipt["item_identity_sha256"],
            "spec_leaf_sha256": spec.leaf_sha256,
            "endpoint_leaf_sha256": endpoint.leaf_sha256,
            "relation": route.evidence_mode,
        })
        realization = proof_realization_leaf(
            contract_sha256=PROOF_REALIZATION_CONTRACT.contract_sha256,
            spec_declaration_sha256=spec.leaf_sha256,
            proof_endpoint_sha256=endpoint.leaf_sha256,
            relation=route.evidence_mode,
            lean_relation_sha256=relation_identity,
        )
        axioms = sorted(contract["evidence_axiom_closure"])
        coverage = "assumed_external" if set(axioms) - APPROVED_LEAN_AXIOMS else "proved"
        if route.evidence_mode == "refutes":
            coverage = "partial"
        atoms = source.get("source_claim_atoms")
        if not isinstance(atoms, list):
            raise ClassificationError(f"inventory source claim atoms are unavailable: {source_id}")
        route_bindings[source_id] = {
            "source_item_id": source_id,
            "source_claim_atom_ids": sorted(atom["id"] for atom in atoms),
            "source_component_sha256s": {
                atom["id"]: obligation_source_component_sha256(atom) for atom in atoms
            },
            "source_bundle_sha256": status["source_input_bundle_sha256"],
            "expanded_target_sha256": status["lean_expanded_statement_sha256"],
            "governing_context_sha256": digest(source.get("approved_review_contexts", [])),
            "material_dependencies_sha256": receipt["spec_closure_sha256"],
            "semantic_target_declaration": route.spec_declaration,
            "evidence_declaration": route.evidence_declaration,
            "proof_reference": copy.deepcopy(proof_reference),
            "proof_evidence": {
                "proof_endpoint_sha256": endpoint.leaf_sha256,
                "proof_realization_sha256": realization.leaf_sha256,
                "relation": route.evidence_mode,
                "coverage": coverage,
                "axiom_closure": axioms,
                "realization_record": dict(receipt),
            },
            "source_status": copy.deepcopy(dict(status)),
        }
    if (context.changed_input_paths()
            or graph_context_input_sha256(context, repository_root=root) != producer_sha256
            or realization_context_sha256(context, surface, repository_root=root) != native_context_sha256):
        raise ClassificationError("native proof inventory or producer changed during inventory qualification")
    return ClassificationBasis(
        folder.name,
        "",
        {},
        True,
        supplementary_proofs,
        source_claim_versions=_claim_version_basis(
            folder, context.statement_map, file_bytes_override=context.file_bytes_override()),
        source_error_proofs=source_error_proofs,
        inventory_native_only=True,
        inventory_source_status_ledger=copy.deepcopy(dict(status_ledger)),
        inventory_route_bindings=route_bindings,
        inventory_context=context,
    )


def inventory_basis_for_record(folder: Path, payload: Mapping) -> ClassificationBasis:
    """Resolve one pending supplement inventory through its status-preserving basis."""

    errors = shape_errors(payload)
    if errors or payload.get("schema") not in (2, 3):
        raise ClassificationError("; ".join(errors) or "inventory basis needs a v2/v3 classification record")
    basis = inventory_native_basis(folder)
    from scripts.result_classification_v2 import inventory_native_basis_errors

    errors = inventory_native_basis_errors(payload, basis=basis)
    if errors:
        raise ClassificationError("; ".join(errors))
    return basis


def component_basis(basis: ClassificationBasis, source_id: str) -> dict:
    from scripts.result_classification_v2 import comparison_basis
    return comparison_basis(basis.items[source_id])


def _accepted_retained_basis(folder: Path, payload: Mapping, context, *, _skip_recorded_binding=False) -> ClassificationBasis:
    """Read an already accepted native result record from its retained graph.

    Producer changes may invalidate an operational checkpoint even when its
    typed request and source bytes are unchanged. This reader grants no new
    Lean or review acceptance: it reconstructs the existing record and joins
    every proof route to the independently authenticated accepted graph.
    """
    from scripts.closeout_content_store import retained_closeout_reference
    from scripts.current_closeout.lean_review_graph import retained_historical_reporting_inventory
    from scripts.current_closeout.realization import graph_native_realization_receipts_from_inventory
    from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS
    from scripts.obligation_closure_credential import authenticated_current_accepted_graph_semantic_review_inputs
    from scripts.obligation_routes import EvidenceRouteSet
    from scripts.result_classification_v2 import evidence_item
    from scripts.result_proof_relationship import is_result_only_record

    if payload.get("schema") not in (2, 3) or (payload["schema"] == 3 and not is_result_only_record(payload)):
        raise ClassificationError("retained graph reader requires a result-only native record")
    path = folder / CLASSIFICATION_PATH
    if path.resolve() != path.absolute():
        raise ClassificationError("accepted classification must be a literal retained record")
    raw = path.read_bytes()
    accepted_record = _object_from_bytes(raw, path)
    if (shape_errors(accepted_record) or accepted_record.get("state") != "accepted"
            or accepted_record.get("paper") != folder.name
            or payload.get("evidence_items") != accepted_record.get("evidence_items")):
        raise ClassificationError("retained evidence must match the accepted classification owner")
    root = folder.parent.parent
    reference = retained_closeout_reference(root, folder.name, kind="v11_lean_review_graph")
    if reference is None:
        raise ClassificationError("accepted classification lacks its retained Lean graph")
    historical = retained_historical_reporting_inventory(root, folder, context, reference)
    selected = authenticated_current_accepted_graph_semantic_review_inputs(root, folder.name)
    if selected.source_map != context.statement_map:
        raise ClassificationError("accepted graph and retained inventory have different source maps")
    routes = tuple(EvidenceRouteSet.from_source_map(context.statement_map).result_routes())
    receipts, errors = graph_native_realization_receipts_from_inventory(
        source_map=context.statement_map, inventory=historical.inventory,
        context_input_sha256=historical.carrier_context_input_sha256,
        expected_paper_declarations=historical.projection.paper_semantic_targets,
        expected_library_declarations=historical.projection.library_semantic_targets)
    if errors:
        raise ClassificationError("; ".join(errors))
    if (set(receipts) != {route.source_item_id for route in routes}
            or set(receipts) != set(selected.result_authority_references_by_source_item)):
        raise ClassificationError("retained inventory and accepted graph have different result routes")
    items, environments, recovered_snapshots = {}, {}, {}
    historical_receipts = None
    for route in routes:
        sid = route.source_item_id
        source = context.statement_map["items"][sid]
        row = selected.direct_review_ledger["items"][route.spec_declaration]
        proof = accepted_record["evidence_items"][sid]["proof_evidence"]
        try:
            receipt = _accepted_native_realization_receipt(source, receipts[sid], proof["realization_record"])
        except ClassificationError as exc:
            if str(exc) != "accepted native realization preimage differs from current typed material":
                raise
            if historical_receipts is None:
                historical_receipts, errors = graph_native_realization_receipts_from_inventory(
                    source_map=context.statement_map, inventory=historical.inventory,
                    context_input_sha256=historical.carrier_context_input_sha256,
                    expected_paper_declarations=historical.projection.paper_semantic_targets,
                    expected_library_declarations=historical.projection.library_semantic_targets,
                    include_historical_source_positions=True)
                if errors or set(historical_receipts) != set(receipts):
                    raise ClassificationError("historical realization preimages are unavailable: " + "; ".join(errors))
            receipt = _accepted_native_realization_receipt(source, historical_receipts[sid], proof["realization_record"])
        authority = selected.result_authority_references_by_source_item[sid]
        if (proof["proof_endpoint_sha256"] != authority["proof_endpoint_leaf_sha256"]
                or proof["relation"] != route.evidence_mode):
            raise ClassificationError(f"{sid}: retained proof does not join the accepted graph")
        if proof["proof_realization_sha256"] != authority["proof_realization_leaf_sha256"]:
            if historical_receipts is None:
                historical_receipts, errors = graph_native_realization_receipts_from_inventory(
                    source_map=context.statement_map, inventory=historical.inventory,
                    context_input_sha256=historical.carrier_context_input_sha256,
                    expected_paper_declarations=historical.projection.paper_semantic_targets,
                    expected_library_declarations=historical.projection.library_semantic_targets,
                    include_historical_source_positions=True)
                if errors or set(historical_receipts) != set(receipts):
                    raise ClassificationError("historical realization preimages are unavailable: " + "; ".join(errors))
            _retained_selected_native_realization(folder, source,
                (receipts[sid], historical_receipts[sid]), authority, snapshots=recovered_snapshots)
            if _native_realization_leaf_sha256(receipt, authority) != proof["proof_realization_sha256"]:
                raise ClassificationError(f"{sid}: historical native proof leaf is not authenticated")
        contract = historical.projection.semantic_contracts[
            (route.spec_declaration, route.evidence_declaration, route.evidence_mode)]
        axioms = sorted(contract["evidence_axiom_closure"])
        coverage = "assumed_external" if set(axioms) - APPROVED_LEAN_AXIOMS else "proved"
        if route.evidence_mode == "refutes":
            coverage = "partial"
        items[sid] = {**_semantic_reporting_fields(source, row),
            "material_dependencies_sha256": receipt["spec_closure_sha256"],
            "proof_evidence": {"proof_endpoint_sha256": authority["proof_endpoint_leaf_sha256"],
                "proof_realization_sha256": proof["proof_realization_sha256"],
                "relation": route.evidence_mode, "coverage": coverage,
                "axiom_closure": axioms, "realization_record": receipt}}
        if evidence_item(items[sid]) != accepted_record["evidence_items"][sid]:
            raise ClassificationError(f"{sid}: retained classification differs from authenticated inputs")
        environment = receipt["closure_environment_sha256"]
        if environments.get(route.evidence_declaration, environment) != environment:
            raise ClassificationError("retained proof routes have inconsistent environments")
        environments[route.evidence_declaration] = environment
    supplementary = _supplementary_proofs_from_inventory(
        historical.inventory, fallback_environment_sha256=historical.carrier_context_input_sha256,
        selected_environments=environments)
    supplementary, source_errors = _with_additional_lean_proofs(
        folder, supplementary, protected_result_declarations={route.evidence_declaration for route in routes},
        retained_producer=True)
    basis = ClassificationBasis(folder.name, selected.graph_sha256, items, True,
        supplementary_proofs=supplementary, argument_materials=selected.argument_materials_by_source_item,
        source_claim_versions=_claim_version_basis(folder, selected.source_map,
            file_bytes_override=context.file_bytes_override()), source_error_proofs=source_errors)
    from scripts.result_classification_v2 import candidate_universe
    if candidate_universe(basis) != accepted_record["supplement_inventory_review"]["candidate_universe"]:
        raise ClassificationError("retained theorem inventory differs from the accepted classification owner")
    if not _skip_recorded_binding:
        errors = recorded_binding_errors(folder, accepted_record, basis=basis)
        if errors:
            raise ClassificationError("; ".join(errors))
    if (context.changed_input_paths() or path.read_bytes() != raw
            or any(p.read_bytes() != captured for p, captured in recovered_snapshots.items())
            or retained_closeout_reference(root, folder.name, kind="v11_lean_review_graph") != reference
            or authenticated_current_accepted_graph_semantic_review_inputs(root, folder.name).graph_sha256 != selected.graph_sha256):
        raise ClassificationError("retained classification inputs changed during authentication")
    return basis


def basis_for_record(folder: Path, payload: Mapping, *, context=None) -> ClassificationBasis:
    """Resolve embedded addresses through the current owner; they are not authority."""
    from scripts.result_classification_v2 import ORIGINAL_AUDIT_KIND
    items = payload.get("evidence_items", {})
    reporting = isinstance(items, Mapping) and any(
        isinstance(item, Mapping) and isinstance(item.get("semantic_review_ref"), Mapping)
        and item["semantic_review_ref"].get("basis") == "source_status"
        for item in items.values())
    if context is not None and not reporting:
        native = current_basis(folder, context=context)
        if payload.get("schema") not in (2, 3):
            return native
        from scripts.result_classification_v2 import evidence_item
        if payload.get("evidence_items") == {sid: evidence_item(item) for sid, item in native.items.items()}:
            return native
        # An explicit current transaction can also transport the exact accepted
        # predecessor. The retained owner authenticates every proof and source
        # binding against that transaction; a failed native read is never masked.
        return _accepted_retained_basis(folder, payload, context)
    if payload.get("schema") not in (2, 3):
        return current_basis(folder)
    errors = shape_errors(payload)
    if errors:
        raise ClassificationError("; ".join(errors))
    if reporting:
        return current_reporting_basis(folder, context=context)
    kinds = {item.get("evidence_basis_kind", "native") for item in payload["evidence_items"].values()}
    if ORIGINAL_AUDIT_KIND not in kinds:
        from scripts.current_closeout.evidence_transaction import build_current_v11_context_with_graph_checkpoint
        context = build_current_v11_context_with_graph_checkpoint(folder, repository_root=folder.parent.parent)
        if context.v11_lean_review_graph_payload is None and context.retained_v11_review_surface() is None:
            return _accepted_retained_basis(folder, payload, context)
        # An unavailable, empty proof roster adds no argument-material claim.
        # Requiring its accepted graph here would make fresh result-only
        # reporting depend on the closeout that reporting must precede.
        if payload.get("schema") == 3:
            from scripts.result_proof_relationship import is_result_only_record
            if not is_result_only_record(payload):
                return current_basis(folder, context=context, include_argument_materials=True)
        from scripts.result_classification_v2 import evidence_item
        native = current_basis(folder, context=context)
        if payload["evidence_items"] == {sid: evidence_item(item) for sid, item in native.items.items()}:
            return native
        # Existing records may claim the selected older realization. That
        # stronger claim still requires its exact preimage and current inputs;
        # a failed native owner read never falls back to historical evidence.
        try:
            selected = current_basis(folder)
        except ClassificationError as exc:
            if str(exc) != "accepted native realization preimage differs from current typed material":
                raise
            return _accepted_retained_basis(folder, payload, context)
        if payload["evidence_items"] == {sid: evidence_item(item) for sid, item in selected.items.items()}:
            return selected
        return _accepted_retained_basis(folder, payload, context)
    if kinds != {ORIGINAL_AUDIT_KIND}:
        raise ClassificationError("mixed reporting evidence sources require an authenticated combined producer")
    references = {digest(item["proof_evidence"]["original_audit_reference"]["surface_object_ref"]):
        item["proof_evidence"]["original_audit_reference"]["surface_object_ref"]
        for item in payload["evidence_items"].values()}
    if len(references) != 1:
        raise ClassificationError("reporting record has ambiguous original audit addresses")
    return current_basis(folder, original_audit_surface_ref=next(iter(references.values())))


def facts_identity(component: Mapping) -> str:
    if "evidence_ref" in component:
        from scripts.result_classification_v2 import comparison_identity
        return comparison_identity(component)
    return digest({k: component[k] for k in ("source_item_id", "source_claim_atom_ids", "basis", "facts")})


def recorded_binding_errors(folder: Path, payload: Mapping, *, basis=None) -> tuple[str, ...]:
    """Authenticate the selected statement and the claimed proof evidence.

    A supplied current-native schema-2 or result-only schema-3 basis authenticates
    documentary proof metadata separately from the selected historical realization.
    Other modes still require that exact realization. This issues no acceptance credential.
    Private export must first pass basis_for_record/classification_errors.
    """
    v2_payload = payload if payload.get("schema") in (2, 3) else None
    native_result_record = v2_payload is not None and v2_payload["schema"] == 2
    if v2_payload is not None:
        from scripts.result_classification_v2 import ORIGINAL_AUDIT_KIND, legacy_view
        errors = shape_errors(payload)
        if not errors:
            kinds = {item.get("evidence_basis_kind", "native") for item in payload["evidence_items"].values()}
            if ORIGINAL_AUDIT_KIND in kinds and kinds != {ORIGINAL_AUDIT_KIND}:
                return ("mixed reporting evidence sources require an authenticated combined producer",)
        if not errors and payload.get("schema") == 3:
            from scripts.result_proof_relationship import is_result_only_record, material_errors
            native_result_record = is_result_only_record(payload)
            if basis is None and any(unit["review"]["state"] == "accepted"
                                     for unit in payload["proof_relationship_units"].values()):
                try:
                    basis = basis_for_record(folder, payload)
                except (OSError, ValueError, KeyError, TypeError) as exc:
                    return (f"proof relationship basis: {exc}",)
            errors += material_errors(payload, repository_root=folder.parent.parent, basis=basis)
        if errors:
            return errors
        payload = legacy_view(payload)
    try:
        from scripts.final_closure_receipt import load_final_closure_receipt
        from scripts.obligation_closure_credential import (
            _accepted_graph_direct_target_identities,
            _accepted_graph_original_audit_proof_references,
            _accepted_graph_result_authority_references,
            _current_preflight,
            _recorded_engine_authorities,
            _recorded_issued_review_metadata,
            _selected_accepted_graph_from_receipt,
            validate_nonaccepting_recorded_graph_projection,
        )
        from scripts.obligation_evidence_contracts import PROOF_REALIZATION_CONTRACT
        from scripts.obligation_evidence_graph import proof_realization_leaf
        from scripts.portable_evidence_identity import portable_evidence_sha256
        from scripts.source_claim_atom_schema import (
            graph_native_source_spec_realization_identity_sha256,
            source_claim_atoms_semantic_sha256,
        )
        root = folder.parent.parent
        receipt = load_final_closure_receipt(root, folder.name).payload
        display = validate_nonaccepting_recorded_graph_projection(root, folder.name, receipt)
        preflight, _, source_map = _current_preflight(root, folder.name)
        accepted = _selected_accepted_graph_from_receipt(root, folder.name, receipt,
            preflight=preflight, authority_sha256s=_recorded_engine_authorities())
        routes = {r.source_item_id: r for r in preflight.route_set.result_routes()}
        owner_resolved_basis = False
        if (basis is None and native_result_record
                and any(item.get("evidence_basis_kind", "native") == "native"
                    and item["proof_evidence"]["proof_realization_sha256"] not in
                    accepted.paper_index.route_leaf_sha256s_by_source_item[sid]["proof_realization"]
                    for sid, item in v2_payload["evidence_items"].items())):
            # An old snapshot remains readable without a new native surface.
            # A different proof address must authenticate through its current
            # owner; the address itself grants no reporting authority.
            basis = basis_for_record(folder, v2_payload)
            owner_resolved_basis = True
        current_native = (native_result_record
            and basis is not None and basis.authenticated and basis.graph_sha256 == "")
        if current_native:
            from scripts.result_classification_v2 import evidence_item
            from scripts.source_claim_atom_schema import obligation_source_component_sha256
            owned = basis if owner_resolved_basis else basis_for_record(folder, v2_payload)
            if (not owned.authenticated or owned.graph_sha256 != "" or owned.paper != folder.name
                    or {item.get("evidence_basis_kind", "native") for item in v2_payload["evidence_items"].values()} != {"native"}
                    or basis.items != owned.items
                    or v2_payload["evidence_items"] != {sid: evidence_item(item) for sid, item in owned.items.items()}):
                raise ClassificationError("current native evidence differs from its authenticated owner")
            basis = owned
            references = _accepted_graph_result_authority_references(accepted, preflight)
            if (display.graph_sha256 != accepted.graph_sha256
                    or set(basis.items) != set(routes) or set(references) != set(routes)):
                raise ClassificationError("current native evidence differs from the selected semantic surface")
            for sid, route in routes.items():
                source = source_map["items"][sid]
                item = basis.items[sid]
                proof = item["proof_evidence"]
                reference = references[sid]
                contexts = source.get("approved_review_contexts", [])
                context_refs = [{key: context[key] for key in ("id", "kind", "record_sha256")}
                    for context in contexts]
                semantic_ref = item["semantic_review_ref"]
                judgment = item["semantic_judgment"]
                projected_judgment = ({"matches": "matches",
                    "matches_approved_corrected_target": "matches",
                    "mismatch": "does_not_match"}.get(judgment, judgment))
                expected_basis = ("approved_corrected_target_match"
                    if judgment == "matches_approved_corrected_target" else "source_match")
                expected_target = display.claim_semantic_target_sha256s_by_specification[route.spec_declaration]
                expected_components = {atom["id"]: obligation_source_component_sha256(atom)
                    for atom in source["source_claim_atoms"]}
                if (item["source_claim_atom_ids"] != sorted(expected_components)
                        or item["source_component_sha256s"] != expected_components
                        or item["source_kind"] != source.get("source_kind", "")
                        or item["source_bundle_sha256"] != display.source_input_bundle_sha256s_by_source_item[sid]
                        or item["expanded_target_sha256"] != expected_target
                        or item["governing_context_sha256"] != digest(contexts)
                        or semantic_ref["basis"] != expected_basis
                        or semantic_ref["approved_contexts_sha256"] != digest(contexts)
                        or semantic_ref["approved_context_refs"] != context_refs
                        or item["target_projections"] != {"whole": {
                            "kind": "whole", "expanded_target_sha256": expected_target}}
                        or projected_judgment != display.source_lean_verdicts_by_source_item[sid]
                        or proof["proof_endpoint_sha256"] != reference["proof_endpoint_leaf_sha256"]
                        or proof["relation"] != reference["relation"]):
                    raise ClassificationError(f"{sid}: current native evidence does not join the selected source/target/context/judgment/route")
        original_proofs = {}
        direct = None
        if v2_payload and any(item.get("evidence_basis_kind") == "accepted_graph_original_audit"
                              for item in v2_payload["evidence_items"].values()):
            direct = read_object(folder / "audit/v11_raw_source_spec_screening.json")
            issued, _, _ = _recorded_issued_review_metadata(root, folder.name, accepted, preflight)
            if set(direct["items"]) != set(issued) or any(
                portable_evidence_sha256(row) != issued[name].get("_evidence_record_sha256")
                for name, row in direct["items"].items()
            ):
                raise ClassificationError("recorded original-audit binding needs the exact graph-issued direct rows")
        covered = {}
        rebound_basis = None
        for cid, c in payload["components"].items():
            source_id = c["source_item_id"]
            route = routes[source_id]
            source = source_map["items"][source_id]
            b = c["basis"]; proof = b["proof_evidence"]
            roles = accepted.paper_index.route_leaf_sha256s_by_source_item[source_id]
            if (b["source_bundle_sha256"] != display.source_input_bundle_sha256s_by_source_item[source_id]
                    or b["expanded_target_sha256"] != display.claim_semantic_target_sha256s_by_specification[route.spec_declaration]
                    or proof["proof_endpoint_sha256"] not in roles["proof_endpoint"]):
                raise ClassificationError(f"{cid}: classification belongs to a different recorded mathematical snapshot")
            if not current_native and proof["proof_realization_sha256"] not in roles["proof_realization"]:
                if not native_result_record or basis is None:
                    raise ClassificationError(f"{cid}: classification belongs to a different recorded mathematical snapshot")
                if rebound_basis is None:
                    from scripts.current_closeout.evidence_transaction import build_current_v11_context_with_graph_checkpoint
                    from scripts.result_classification_v2 import evidence_item
                    try:
                        rebound_context = build_current_v11_context_with_graph_checkpoint(folder, repository_root=root)
                        rebound_basis = _accepted_retained_basis(folder, v2_payload, rebound_context,
                            _skip_recorded_binding=True)
                    except (OSError, ValueError, RuntimeError, TypeError, KeyError, AttributeError) as exc:
                        raise ClassificationError(
                            f"{cid}: classification belongs to a different recorded mathematical snapshot: {exc}"
                        ) from exc
                    if (not rebound_basis.authenticated or rebound_basis.paper != folder.name
                            or rebound_basis.graph_sha256 != accepted.graph_sha256
                            or rebound_basis.items != basis.items
                            or v2_payload["evidence_items"] != {
                                sid: evidence_item(item) for sid, item in rebound_basis.items.items()}):
                        raise ClassificationError("retained proof rebind differs from its authenticated owner")
            if b.get("evidence_basis_kind") == "accepted_graph_original_audit":
                from scripts.result_classification_v2 import evidence_item
                reference = proof["original_audit_reference"]["surface_object_ref"]
                key = digest(reference)
                if key not in original_proofs:
                    original_proofs[key] = _accepted_graph_original_audit_proof_references(
                        root, folder.name, accepted, preflight, source_map, direct,
                        _accepted_graph_direct_target_identities(accepted, preflight), reference)
                expected = _original_audit_reporting_item(source, direct["items"][route.spec_declaration],
                    original_proofs[key][source_id],
                    _accepted_graph_result_authority_references(accepted, preflight)[source_id])
                if v2_payload["evidence_items"][source_id] != evidence_item(expected):
                    raise ClassificationError(f"{cid}: original proof/source/target/context reference is not graph-authenticated")
                if not set(c["source_claim_atom_ids"]) <= set(expected["source_claim_atom_ids"]):
                    raise ClassificationError(f"{cid}: unknown original-audit source atom")
                covered.setdefault(source_id, set()).update(c["source_claim_atom_ids"])
                continue
            native = proof["realization_record"]
            item_identity = graph_native_source_spec_realization_identity_sha256(source["semantic_contract"],
                source_atoms_sha256=source_claim_atoms_semantic_sha256(source["source_claim_atoms"]),
                spec_closure_sha256=b["material_dependencies_sha256"],
                spec_surface_sha256=b["expanded_target_sha256"],
                closure_environment_sha256=native["closure_environment_sha256"])
            if item_identity != native["item_identity_sha256"] or native["spec_closure_sha256"] != b["material_dependencies_sha256"]:
                raise ClassificationError(f"{cid}: material dependency identity is not authenticated")
            relation_identity = portable_evidence_sha256({"schema": 1, "authority": "v11_graph_native_realization",
                "item_identity_sha256": item_identity, "spec_leaf_sha256": roles["spec"][0],
                "endpoint_leaf_sha256": proof["proof_endpoint_sha256"], "relation": route.evidence_mode})
            realized = proof_realization_leaf(contract_sha256=PROOF_REALIZATION_CONTRACT.contract_sha256,
                spec_declaration_sha256=roles["spec"][0], proof_endpoint_sha256=proof["proof_endpoint_sha256"],
                relation=route.evidence_mode, lean_relation_sha256=relation_identity)
            if realized.leaf_sha256 != proof["proof_realization_sha256"]:
                raise ClassificationError(f"{cid}: native realization identity is not authenticated")
            if not set(c["source_claim_atom_ids"]) <= {a["id"] for a in source["source_claim_atoms"]}:
                raise ClassificationError(f"{cid}: unknown source atom")
            covered.setdefault(source_id, set()).update(c["source_claim_atom_ids"])
        for source_id in routes:
            if covered.get(source_id, set()) != {a["id"] for a in source_map["items"][source_id]["source_claim_atoms"]}:
                raise ClassificationError(f"{source_id}: recorded source atom coverage is incomplete")
        return ()
    except (OSError, ValueError, RuntimeError, TypeError, KeyError) as exc:
        return (f"recorded classification binding: {exc}",)


def classification_errors(payload: Mapping, *, basis: ClassificationBasis,
                          require_complete: bool = True, repository_root: Path | None = None) -> tuple[str, ...]:
    """Validate reviewed facts against an authenticated, already checked graph."""
    if not basis.authenticated:
        return ("classification basis was not authenticated by the accepted graph reader",)
    if basis.inventory_native_only:
        return ("positive result classification cannot consume an inventory-only native basis",)
    errors = _record_consistency_errors(payload, basis=basis, require_complete=require_complete,
                                        repository_root=repository_root or ROOT)
    if not errors and payload.get("schema") == 3:
        from scripts.result_proof_relationship import material_errors
        errors += material_errors(payload, repository_root=repository_root or ROOT, basis=basis)
    if not errors and payload.get("schema") in (2, 3):
        from scripts.result_classification_v2 import issuance_errors
        errors += issuance_errors(payload, repository_root=repository_root or ROOT)
    return errors


def _record_consistency_errors(payload: Mapping, *, basis: ClassificationBasis | None = None,
                               require_complete: bool = True,
                               repository_root: Path | None = None,
                               _allow_unavailable_supplement_inventory: bool = False,
                               _v2_compatibility_projection: bool = False) -> tuple[str, ...]:
    """Check document consistency; without a basis this authenticates no proof."""
    if payload.get("schema") in (2, 3):
        from scripts.result_classification_v2 import consistency_errors
        return consistency_errors(payload, basis=basis, require_complete=require_complete,
                                  repository_root=repository_root)
    errors = []
    # A v2 caller has already checked its exact tagged schema. Its internal
    # projection carries references unavailable in the archival v1 wire schema.
    malformed = () if _v2_compatibility_projection else shape_errors(payload)
    if malformed:
        return malformed
    required = {"schema", "paper", "policy_version", "policy_sha256", "state", "components",
                "report_rows", "supplements", "supplement_inventory_review", "presentation_review", "history"}
    if not isinstance(payload, Mapping) or set(payload) != required:
        return ("classification record has missing or unknown fields",)
    try:
        p = policy_for_record(payload)
    except (ClassificationError, KeyError) as exc:
        return (str(exc),)
    if "incorrect" in p["labels"] and not _v2_compatibility_projection:
        return ("successor comparison policy requires native schema 2 or 3",)
    if type(payload["schema"]) is not int or payload["schema"] != 1 or (basis and payload["paper"] != basis.paper):
        errors.append("classification schema/paper mismatch")
    if payload["policy_version"] != p["version"] or payload["policy_sha256"] != digest(p):
        errors.append("classification policy is stale")
    if payload["state"] not in {"pending", "accepted"}:
        errors.append("invalid classification state")
    if require_complete and payload["state"] != "accepted":
        errors.append("classification review is pending")
    if (require_complete and basis and not basis.supplementary_inventory_available
            and not _allow_unavailable_supplement_inventory):
        errors.append("supplement candidate inventory is unavailable; reporting remains pending")
    components = payload["components"]
    if not isinstance(components, dict):
        return tuple(errors + ["components must be an object"])
    covered: dict[str, set[str]] = {}
    for component_id, c in components.items():
        try:
            if not isinstance(c, Mapping) or set(c) != {"source_item_id", "source_claim_atom_ids", "basis", "facts", "review"}:
                raise ClassificationError("component has missing or unknown fields")
            source_id = c["source_item_id"]
            if basis and source_id not in basis.items:
                raise ClassificationError("unknown source item")
            expected = basis.items[source_id] if basis else c["basis"]
            atoms = c["source_claim_atom_ids"]
            if not isinstance(atoms, list) or not atoms or len(set(atoms)) != len(atoms) or (basis and not set(atoms) <= set(expected["source_claim_atom_ids"])):
                raise ClassificationError("unknown, empty, or duplicate source claim atoms")
            if basis and c["basis"] != component_basis(basis, source_id):
                raise ClassificationError("stale source/target/context/dependency/proof binding")
            label = resolve_facts(c["facts"], comparison_policy=p)
            proof = expected["proof_evidence"]
            from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS
            if proof["coverage"] == "proved" and (proof["relation"] not in {"proves", "definitionally_realizes"} or set(proof["axiom_closure"]) - APPROVED_LEAN_AXIOMS):
                raise ClassificationError("proof coverage contradicts the recorded relation or axiom boundary")
            if c["facts"]["proof_coverage"] == "proved" and proof.get("coverage") != "proved":
                raise ClassificationError("assumed/partial proof evidence cannot count as proved")
            if (basis and label == "exact" and expected["semantic_judgment"] != "matches"
                    and not _v2_compatibility_projection):
                raise ClassificationError("a corrected/uncertain semantic target cannot be promoted to Exact by reporting")
            review = c["review"]
            if not isinstance(review, Mapping) or set(review) != {"state", "reviewer", "rationale", "evidence_refs", "facts_sha256", "proposed_label", "public_attribution"}:
                raise ClassificationError("review has missing or unknown fields")
            _choice(review["state"], p["review_states"], "review state")
            if require_complete and review["state"] != "accepted":
                raise ClassificationError("component review is pending or disputed")
            _text(review["reviewer"], "reviewer")
            _text(review["rationale"], "rationale")
            _refs(review["evidence_refs"], "review")
            if review["facts_sha256"] != facts_identity(c):
                raise ClassificationError("review does not bind the current mathematical facts")
            if review["proposed_label"] != label:
                raise ClassificationError("proposed label disagrees with facts and policy")
            if type(review["public_attribution"]) is not bool:
                raise ClassificationError("public_attribution must be boolean")
            # A source atom may have separately reviewed clauses, but no clause
            # receives source-count credit beyond its existing parent item.
            covered.setdefault(source_id, set()).update(atoms)
        except (ClassificationError, KeyError, TypeError) as exc:
            errors.append(f"{component_id}: {exc}")
    if require_complete and basis:
        for source_id, item in basis.items.items():
            missing = set(item["source_claim_atom_ids"]) - covered.get(source_id, set())
            if missing:
                errors.append(f"unclassified selected atoms in {source_id}: {', '.join(sorted(missing))}")
    rows = payload["report_rows"]
    row_components = []
    if not isinstance(rows, list):
        errors.append("report_rows must be a list")
    else:
        for row in rows:
            if not isinstance(row, Mapping) or set(row) != {"result", "component_ids"} or not isinstance(row["component_ids"], list) or not row["component_ids"]:
                errors.append("invalid report row")
                continue
            try:
                _text(row["result"], "printed result")
                labels = {resolve_facts(components[k]["facts"], comparison_policy=p) for k in row["component_ids"]}
                if len(labels) != 1:
                    errors.append(f"{row['result']}: split clauses with different labels into named subrows")
            except (KeyError, ClassificationError, TypeError) as exc:
                errors.append(f"invalid row components: {exc}")
            row_components.extend(row["component_ids"])
    if set(row_components) != set(components) or len(row_components) != len(set(row_components)):
        errors.append("every selected component needs exactly one visible result row")
    supplements = payload["supplements"]
    if not isinstance(supplements, dict):
        errors.append("supplements must be an object")
        supplements = {}
    for sid, supplement in supplements.items():
        try:
            if not isinstance(supplement, Mapping) or set(supplement) != {"kind", "proof_status", "proof_basis", "parent_components", "summary", "evidence_refs", "report_home", "memo"}:
                raise ClassificationError("supplement has missing or unknown fields")
            _choice(supplement["kind"], {"finite_bound", "broader_domain", "alternative_conclusion", "conjecture", "proof_deviation"}, "supplement kind")
            _choice(supplement["proof_status"], {"proved", "unproved"}, "supplement proof status")
            if supplement["kind"] == "conjecture" and supplement["proof_status"] != "unproved":
                raise ClassificationError("a conjecture cannot be counted as proved")
            if supplement["proof_status"] == "proved" and not supplement["proof_basis"]:
                raise ClassificationError("proved supplement needs authenticated proof endpoints")
            for proof in supplement["proof_basis"]:
                if "declaration" in proof:
                    from scripts.lean_axiom_closure import APPROVED_LEAN_AXIOMS
                    if set(proof["axiom_closure"]) - APPROVED_LEAN_AXIOMS:
                        raise ClassificationError("supplement relies on a nonstandard axiom")
                    if basis and proof != basis.supplementary_proofs.get(proof["declaration"]):
                        raise ClassificationError("supplement needs a current retained typed proof; leave unsupported endpoints pending")
                    continue
                item = basis.items.get(proof["source_item_id"], {}) if basis else next(
                    (c["basis"] for c in components.values() if c["source_item_id"] == proof["source_item_id"]), {})
                evidence = item.get("proof_evidence", {})
                if evidence.get("coverage") != "proved" or any(
                    proof[key] != evidence.get(key)
                    for key in ("proof_endpoint_sha256", "proof_realization_sha256")
                ):
                    raise ClassificationError("supplement proof endpoint is missing or stale")
            if not supplement["parent_components"] or not set(supplement["parent_components"]) <= set(components):
                raise ClassificationError("supplement needs known parent components")
            _refs(supplement["evidence_refs"], "supplement")
            _text(supplement["summary"], "supplement summary")
            if supplement["report_home"] != (7 if supplement["kind"] == "proof_deviation" else 9):
                raise ClassificationError("supplement must have its designated report home")
            if supplement["memo"]:
                _text(supplement["memo"], "supplement explanation link")
        except (ClassificationError, TypeError, KeyError) as exc:
            errors.append(f"{sid}: {exc}")
    inventory = payload["supplement_inventory_review"]
    if not isinstance(inventory, Mapping) or set(inventory) != {"complete", "reviewer", "evidence_refs", "supplements_sha256", "reason"}:
        errors.append("supplement inventory requires an explicit reader review")
    else:
        if require_complete and inventory["complete"] is not True:
            errors.append("material supplementary conclusions have not been inventoried")
        if inventory["supplements_sha256"] != digest(supplements):
            errors.append("supplement inventory review is stale")
        not_issued = (payload["state"] == "pending" and not inventory["complete"]
                      and not inventory["reviewer"] and not inventory["evidence_refs"])
        if ((require_complete or not not_issued)
                and (not inventory["reviewer"] or not inventory["reason"] or not inventory["evidence_refs"])):
            errors.append("supplement inventory lacks reviewer, reason, or evidence")
    if not isinstance(payload["history"], list):
        errors.append("private adjudication history must be a list")
    return tuple(errors)


def _summaries(folder: Path) -> dict:
    path = folder / "docs/REPORT_CONTEXT_SUMMARIES.json"
    return read_object(path).get("result_summaries", {}) if path.exists() else {}


def display_rows(payload: Mapping, summaries: Mapping) -> list[dict]:
    """The sole row resolver used by Markdown, website and dashboard."""
    if payload.get("schema") in (2, 3):
        from scripts.result_classification_v2 import display_rows as v2_rows
        return v2_rows(payload)
    rows = []
    p = policy_for_record(payload) if payload["report_rows"] else None
    for row in payload["report_rows"]:
        ids = row["component_ids"]
        labels = {resolve_facts(payload["components"][c]["facts"], comparison_policy=p) for c in ids}
        if len(labels) != 1:
            raise ClassificationError("mixed comparisons need separate named rows")
        label = labels.pop()
        text = "**" + p["labels"][label] + ".**"
        if label != "exact":
            explanations = list(dict.fromkeys(_text(summaries.get(c), f"result summary {c}") for c in ids))
            if len(explanations) != 1:
                raise ClassificationError("grouped result components must share one concise reviewed summary")
            text += " " + explanations[0]
        rows.append({"result": row["result"], "comparison": text,
                     "label": label, "component_ids": list(ids)})
    return rows


def markdown_table(rows: list[dict]) -> str:
    def escape(text):
        return re.sub(r"(?<!\\)\|", r"\\|", text).replace("\n", " ")
    return "\n".join(["| Result | Comparison with the paper |", "| --- | --- |", *[
        f"| {escape(row['result'])} | {escape(row['comparison'])} |" for row in rows
    ]])


def replace_owned_table(report: str, table: str, *, initialize: bool = False) -> str:
    """Touch only the owned block; first adoption requires explicit initialization."""
    if report.count(BEGIN) == 1 and report.count(END) == 1:
        start, end = report.index(BEGIN), report.index(END)
        if start > end:
            raise ClassificationError("reversed result table markers")
        return report[:start] + BEGIN + "\n" + table + "\n" + report[end:]
    if BEGIN in report or END in report or not initialize:
        raise ClassificationError("result table needs explicit first-time adoption")
    from scripts.final_validation_report_sections import section_four_result_table
    _, errors = section_four_result_table(report)
    if errors:
        raise ClassificationError("; ".join(errors))
    section = re.search(r"(?ms)^## 4\. .*?(?=^## 5\.)", report)
    if not section:
        raise ClassificationError("missing Section 4")
    match = re.search(r"(?m)^\|.*\n\|[ :|\-]+\n(?:\|.*(?:\n|$))+", section[0])
    if not match:
        raise ClassificationError("could not locate unique Section 4 table")
    start, end = section.start() + match.start(), section.start() + match.end()
    return report[:start] + BEGIN + "\n" + table + "\n" + END + "\n" + report[end:]


def presentation_errors(folder: Path, payload: Mapping) -> tuple[str, ...]:
    errors = []
    try:
        report = (folder / "FINAL_VALIDATION_REPORT.md").read_text()
        rows = display_rows(payload, _summaries(folder))
        table_rows = rows
        if payload.get("schema") in (2, 3):
            from scripts import report_json_projection as report_owner
            if (folder / report_owner.SECTION_RECORD_PATH).is_file():
                table_record = read_object(folder / report_owner.SECTION_RECORD_PATH)
                table_rows = report_owner.result_table_rows(table_record, payload)
        table = markdown_table(table_rows)
        if replace_owned_table(report, table) != report:
            errors.append("generated result table is stale")
        from scripts.final_validation_report_sections import section_four_result_table
        visible_rows, row_errors = section_four_result_table(report)
        expected_rows, _ = section_four_result_table("## 4. Results\n\n" + table + "\n\n## 5. Gaps\n")
        if row_errors or visible_rows != expected_rows:
            errors.append("visible Section 4 must contain exactly the generated result rows")
        review = payload["presentation_review"]
        _text(review["reviewer"], "presentation reviewer")
        if review["state"] != "accepted" or review["display_sha256"] != digest(rows):
            errors.append("LLM reader review is missing or stale for the displayed comparison wording")
        if payload.get("schema") in (2, 3):
            from scripts.result_classification_v2 import component_label
            expected = {cid for row in rows for cid in row["component_ids"]
                        if component_label(payload, payload["components"][cid]) != "exact"}
        else:
            expected = {cid for row in rows if row["label"] != "exact" for cid in row["component_ids"]}
        assessments = review["non_exact_assessments"]
        if set(assessments) != expected:
            errors.append("each non-Exact explanation needs one LLM reader assessment")
        for cid, assessment in assessments.items():
            _text(assessment["rationale"], "reader assessment rationale")
            if not all(assessment[k] is True for k in ("concise", "understandable", "necessary", "detail_sufficient")):
                errors.append(f"{cid}: explanation needs a reader edit")
        if review["exact_cells_have_no_unnecessary_description"] is not True:
            errors.append("Exact cells still have unnecessary descriptions")
        if payload.get("schema") == 1 and set(_summaries(folder)) - expected:
            errors.append("unused/Exact result explanations must be removed from the presentation JSON")
        from scripts.final_validation_report_sections import _visible_lines
        from scripts.report_json_projection import _heading_anchor
        visible = "\n".join(_visible_lines(report))
        for sid, supplement in {**payload["supplements"], **payload.get("annotations", {})}.items():
            section = re.search(rf"(?ms)^## {supplement['report_home']}\. .*?(?=^## |\Z)", visible)
            if not section or supplement["memo"] not in section[0] or supplement["summary"] not in section[0]:
                errors.append(f"{sid}: material supplementary conclusion/summary missing from report home")
            link = urlsplit(supplement["memo"])
            if not link.scheme:
                target = (folder / unquote(link.path)).resolve() if link.path else folder / "FINAL_VALIDATION_REPORT.md"
                if not target.is_relative_to(folder.resolve()) or not target.is_file():
                    errors.append(f"{sid}: missing or escaping memo path")
                elif link.fragment:
                    headings = re.findall(r"(?m)^#{1,6}\s+(.+)$", "\n".join(_visible_lines(target.read_text())))
                    if unquote(link.fragment) not in {_heading_anchor(h) for h in headings}:
                        errors.append(f"{sid}: missing memo fragment")
        # Existing report/memo coverage owns fragment and explanation checks.
    except (OSError, ValueError, TypeError, KeyError) as exc:
        errors.append(str(exc))
    return tuple(errors)


def document_errors(folder: Path, *, required: bool = False, context=None) -> tuple[str, ...]:
    path = folder / CLASSIFICATION_PATH
    if not path.exists():
        from scripts.result_classification_intake import (
            document_errors as intake_errors,
        )
        return intake_errors(folder, required=required)
    try:
        payload = read_object(path)
        basis = (basis_for_record(folder, payload) if context is None
                 else current_basis(folder, context=context))
        errors = classification_errors(payload, basis=basis, repository_root=folder.parent.parent)
        if errors:
            return errors
        errors = presentation_errors(folder, payload)
        if payload.get("schema") in (2, 3):
            from scripts.report_json_projection import document_errors as section_errors
            errors += section_errors(folder, payload)
        return errors
    except (OSError, ValueError, RuntimeError, TypeError) as exc:
        return (f"classification needs a current reviewed basis: {exc}",)


def coverage_binding(payload: Mapping, summaries: Mapping) -> dict:
    from scripts.final_validation_report_sections import _result_row_sha256
    rows = display_rows(payload, summaries)
    result = {"schema": 1, "component_rows": {
        cid: {"row_sha256": _result_row_sha256(row["result"], row["comparison"]), "report_home": 4}
        for row in rows for cid in row["component_ids"]
    }, "supplement_homes": {sid: {"report_home": s["report_home"], "memo": s["memo"]}
                              for sid, s in payload["supplements"].items()},
            "mathematical_facts_sha256": digest({cid: facts_identity(c)
                                                for cid, c in payload["components"].items()})}
    if payload.get("schema") in (2, 3):
        result["annotation_homes"] = {sid: {"report_home": a["report_home"], "memo": a["memo"]}
            for sid, a in payload["annotations"].items()}
    return result


def coverage_binding_errors(folder: Path, recorded: Mapping) -> tuple[str, ...]:
    try:
        payload = read_object(folder / CLASSIFICATION_PATH)
        expected = coverage_binding(payload, _summaries(folder))
        if recorded != expected:
            return ("result classification component/extension report coverage is stale or incomplete",)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return (f"result classification coverage: {exc}",)
    return ()


def presentation_projection(folder: Path) -> dict:
    """Shared display rows, explicitly separate from current proof acceptance."""
    path = folder / CLASSIFICATION_PATH
    if not path.is_file():
        return {"state": "not_migrated", "acceptance_credential": False, "rows": []}
    try:
        payload = read_object(path)
        if payload.get("projection") == "public_result_classification_v2":
            from scripts.result_classification_v2 import public_display
            return public_display(payload)
        if payload.get("state") != "accepted":
            return {"state": "pending", "acceptance_credential": False, "rows": []}
        needs_basis = (
            payload.get("schema") in (2, 3) and any(
                "presentation" in row for row in payload["report_rows"])) or (
            payload.get("schema") == 3 and any(
                unit["review"]["state"] == "accepted" for unit in payload["proof_relationship_units"].values()))
        basis = basis_for_record(folder, payload) if needs_basis else None
        consistency = _record_consistency_errors(payload, basis=basis)
        if consistency:
            raise ClassificationError("; ".join(consistency))
        policy_for_record(payload)
        for cid, c in payload["components"].items():
            decision = c.get("review", c.get("classification", {}))
            if decision.get("state", decision.get("review_state")) != "accepted":
                raise ClassificationError(f"{cid}: classification review is pending")
            if decision.get("facts_sha256") != facts_identity(c):
                raise ClassificationError(f"{cid}: reviewed facts are stale")
            if payload.get("schema") in (2, 3):
                from scripts.result_classification_v2 import component_label
                label = component_label(payload, c)
            else:
                label = resolve_facts(c["facts"], comparison_policy=policy_for_record(payload))
            if decision.get("proposed_label", decision.get("label")) != label:
                raise ClassificationError(f"{cid}: label disagrees with facts")
        rows = display_rows(payload, _summaries(folder))
        errors = recorded_binding_errors(folder, payload, basis=basis) + presentation_errors(folder, payload)
        if errors:
            raise ClassificationError("; ".join(errors))
        return {"state": "recorded_reporting", "acceptance_credential": False,
                "policy_version": payload["policy_version"], "rows": rows,
                "supplements": payload["supplements"]}
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return {"state": "needs_review", "acceptance_credential": False, "rows": [], "error": str(exc)}


def public_projection(payload: Mapping) -> dict:
    """Project current records; retain older records only as review predecessors."""
    if payload.get("schema") not in (2, 3):
        raise ClassificationError("upgrade legacy classifications before public projection")
    from scripts.result_classification_v2 import public_projection as v2_public
    return v2_public(payload)


def checked_public_projection(payload: Mapping, paper: str) -> dict:
    """Release path: verify the exact current private record before projecting.

    Generic blob projection is not sufficient to authenticate proof boundaries.
    Historical or moving private snapshots must be refreshed before release;
    this check never acquires Lean evidence.
    """
    if payload.get("schema") not in (2, 3):
        raise ClassificationError("upgrade legacy classifications before public projection")
    folder = ROOT / "papers" / paper
    if folder.parent != ROOT / "papers" or read_object(folder / CLASSIFICATION_PATH) != payload:
        raise ClassificationError("release classification is not the current private record")
    basis = basis_for_record(folder, payload)
    errors = classification_errors(payload, basis=basis)
    errors += presentation_errors(folder, payload) + recorded_binding_errors(folder, payload, basis=basis)
    if not errors and payload.get("schema") in (2, 3):
        from scripts.result_classification_v2 import reader_errors
        errors += reader_errors(payload)
    if errors:
        raise ClassificationError("; ".join(errors))
    if read_object(folder / CLASSIFICATION_PATH) != payload:
        raise ClassificationError("private classification changed during release validation")
    if payload["state"] != "accepted" or payload["presentation_review"]["state"] != "accepted":
        raise ClassificationError("pending reporting review")
    from scripts.result_classification_v2 import _public_projection_validated
    return _public_projection_validated(payload)


def checked_public_projection_bytes(relative_path: str, private_bytes: bytes) -> bytes:
    """Authenticate exact current private bytes, then project through this owner.

    All existing source/proof/report/review checks remain required. Presentation
    hygiene and canonical encoding are pure data operations, never evidence.
    The before/after checks bind this record; they do not lock all paper files.
    """
    from pathlib import PurePosixPath
    from scripts.public_release_projection import (
        canonical_json_bytes, project_public_json_data,
    )

    if not isinstance(relative_path, str) or "\\" in relative_path:
        raise ClassificationError("expected canonical classification path")
    path = PurePosixPath(relative_path)
    if (str(path) != relative_path or len(path.parts) != 4
            or path.parts[0] != "papers"
            or path.parts[2:] != ("audit", "result_classification.json")
            or path.parts[1] in {".", ".."}):
        raise ClassificationError("expected canonical classification path")
    current = ROOT / relative_path
    if current.read_bytes() != private_bytes:
        raise ClassificationError("release classification bytes are not the current private record")
    payload = _object_from_bytes(private_bytes, current)
    projected = checked_public_projection(payload, path.parts[1])
    projected = project_public_json_data(projected, relative_path=relative_path)
    errors = public_record_errors(projected)
    if errors:
        raise ClassificationError("; ".join(errors))
    output = canonical_json_bytes(projected)
    if current.read_bytes() != private_bytes:
        raise ClassificationError("private classification bytes changed during release validation")
    return output


def public_record_errors(payload: Mapping) -> tuple[str, ...]:
    """Public content must use the current redacted format."""
    if not isinstance(payload, Mapping) or payload.get("projection") != "public_result_classification_v2":
        return ("private reporting judgments/history cannot be published directly",)
    from scripts.result_classification_v2 import public_record_errors as v2_errors
    return v2_errors(payload)


def write_template(folder: Path, basis: ClassificationBasis, *, policy_version=None) -> dict:
    if basis.inventory_native_only:
        raise ClassificationError(
            "inventory-only native basis cannot create a positive result classification record"
        )
    from scripts.result_classification_v2 import write_pending_record
    return write_pending_record(basis, policy_version=CURRENT_POLICY_VERSION if policy_version is None else policy_version)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", required=True)
    parser.add_argument("--write-template", action="store_true")
    parser.add_argument("--policy-version", help="Explicit policy binding for a new pending template")
    parser.add_argument("--render", action="store_true")
    parser.add_argument("--initialize-owned-table", action="store_true")
    parser.add_argument("--export-public", type=Path)
    args = parser.parse_args()
    folder = ROOT / "papers" / args.paper
    if folder.parent != ROOT / "papers" or not folder.is_dir():
        parser.error("unknown paper")
    try:
        if args.write_template:
            basis = current_basis(folder)
            candidate = write_template(folder, basis, policy_version=args.policy_version)
            path = folder / CLASSIFICATION_PATH
            with path.open("x") as handle:
                json.dump(candidate, handle, indent=2); handle.write("\n")
            print("Pending template written; no classifications accepted.")
            return 0
        payload = read_object(folder / CLASSIFICATION_PATH)
        basis = basis_for_record(folder, payload)
        errors = classification_errors(payload, basis=basis)
        if args.render and not errors:
            report = folder / "FINAL_VALIDATION_REPORT.md"
            rows = display_rows(payload, _summaries(folder))
            if payload.get("schema") in (2, 3):
                from scripts import report_json_projection as report_owner
                if (folder / report_owner.SECTION_RECORD_PATH).is_file():
                    rows = report_owner.result_table_rows(read_object(folder / report_owner.SECTION_RECORD_PATH), payload)
            result = replace_owned_table(report.read_text(), markdown_table(rows),
                                         initialize=args.initialize_owned_table)
            report.write_text(result)
        errors += presentation_errors(folder, payload) if not errors else ()
        if args.export_public and not errors:
            errors += recorded_binding_errors(folder, payload, basis=basis)
        if errors:
            print("\n".join(errors)); return 1
        if args.export_public:
            projected_bytes = checked_public_projection_bytes(
                f"papers/{args.paper}/{CLASSIFICATION_PATH.as_posix()}",
                (folder / CLASSIFICATION_PATH).read_bytes(),
            )
            with args.export_public.open("xb") as handle:
                handle.write(projected_bytes)
        print("Result classification and presentation: OK (document-only)")
        return 0
    except (OSError, ValueError, RuntimeError) as exc:
        print(exc); return 1


if __name__ == "__main__":
    raise SystemExit(main())

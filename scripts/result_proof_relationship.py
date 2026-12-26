"""Proof-comparison helpers for schema 3 of the existing classification owner.

This is not a separate assessment format. Statement classifications retain
their previous identities. A complete proof roster is a distinct reviewed
claim, never inferred from an Exact statement or an empty change inventory.
"""
from __future__ import annotations

import copy
import hashlib
import json
import re
from pathlib import Path

from scripts import classification_rules as rc

FIELDS = ("source_proof_presentations", "proof_relationship_units", "proof_relationship_inventory_review")
RELATIONSHIPS = ("substantively_similar", "repaired_source_argument", "completed_source_argument",
                 "alternative_argument", "mixed", "unknown", "not_applicable")
CHANGE_KINDS = ("repair", "completion", "alternative_argument", "mixed")
MATERIAL_FIELDS = ("source_map_ref", "source_scope", "source_proof_id", "proof_scope",
                   "target_selection_state", "selected_targets")
FACT_FIELDS = ("classification_state", "relationship", "relationship_basis",
               "substantive_change_dispositions", "mixed_components", "evidence_refs", "uncertainty")
PROTOCOL = "proof-comparison-v1"
UNISSUED_REVIEW = {"state": "not_issued", "reviewer": "", "decision": None}
PENDING_PATH = Path("audit/result_classification_proof_relationships.json")
MANAGED_PROMPT = "templates/PROOF_RELATIONSHIP_PROMPT.md"
MANAGED_INPUT_FIELDS = {"paper", "unit_id", "owner_ref", "material",
    "source_proof_presentation", "target_inputs", "argument_materials", "material_refs",
    "unit_material_identity_sha256", "prompt_ref", "response_schema_ref", "observation_schema_ref"}


def is_result_only_record(payload):
    """An empty, unissued proof lane makes no argument-material claim."""
    if payload.get("schema") != 3:
        return False
    inventory = payload["proof_relationship_inventory_review"]
    return (inventory["candidate_universe_state"] == "unavailable"
        and inventory["candidate_universe"] is None
        and inventory["review_state"] == "not_issued"
        and not any((payload["source_proof_presentations"], payload["proof_relationship_units"],
                     inventory["candidate_dispositions"], inventory["complete"],
                     inventory["reviewer"], inventory["decision"], inventory["evidence_refs"],
                     inventory["selection_rule_ref"])))


def upgrade_v2(payload):
    """Preserve recorded v2 assertions; add an unavailable, unissued proof roster.

    Local identities are checked without authenticating a new live proof basis.
    Historical accepted markers confer no new currentness or adoption authority.
    """
    from scripts import result_classification_v2 as v2

    problems = v2.consistency_errors(payload, require_complete=False,
                                     _documentary_v2_upgrade=True)
    if problems or payload.get("schema") != 2:
        raise rc.ClassificationError("upgrade requires a valid v2 record: " + "; ".join(problems))
    return _with_empty_proof_roster(payload)


def _with_empty_proof_roster(payload):
    result = copy.deepcopy(payload)
    result.update(schema=3, source_proof_presentations={}, proof_relationship_units={})
    result["proof_relationship_inventory_review"] = {
        "candidate_universe_state": "unavailable", "candidate_universe": None,
        "candidate_dispositions": {}, "complete": False, "review_state": "not_issued",
        "reviewer": "", "evidence_refs": [], "selection_rule_ref": None, "decision": None,
        "candidate_universe_sha256": rc.digest(None), "review_input_sha256": ""}
    result["proof_relationship_inventory_review"]["review_input_sha256"] = inventory_identity(result)
    return result


def pending_documentary_record(paper):
    """An empty private statement lane supplies no semantic/proof authority."""
    from scripts import result_classification_v2 as v2

    policy = rc.policy(rc.CURRENT_POLICY_VERSION)
    result = {"schema": 3, "paper": paper, "policy_version": policy["version"],
        "policy_sha256": rc.digest(policy), "state": "pending", "components": {},
        "evidence_items": {}, "evidence_binding_sha256": rc.digest({}), "legacy_source_sha256": None,
        "report_rows": [], "supplements": {}, "annotations": {}, "history": [],
        "presentation_review": {"state": "pending", "reviewer": "", "display_sha256": rc.digest([]),
            "exact_cells_have_no_unnecessary_description": False, "non_exact_assessments": {}, "origin": "not_issued"},
        "supplement_inventory_review": {"complete": False, "reviewer": "", "evidence_refs": [],
            "reason": "No statement or supplement comparison is issued by this documentary proof capture.",
            "supplements_sha256": rc.digest({"supplements": {}, "annotations": {}}),
            "candidate_universe": None, "candidate_universe_state": "unavailable", "candidate_dispositions": {},
            "candidate_universe_sha256": rc.digest(None), "decision": None}}
    result["supplement_inventory_review"]["review_input_sha256"] = v2.inventory_identity(result)
    return _with_empty_proof_roster(result)


def material_identity(payload, unit):
    material = {k: unit[k] for k in MATERIAL_FIELDS}
    material["source_proof_presentation"] = payload["source_proof_presentations"].get(unit["source_proof_id"])
    material["target_evidence"] = {t["evidence_ref"]: payload["evidence_items"].get(t["evidence_ref"])
                                   for t in unit["selected_targets"] or []}
    return rc.digest(material)


def review_identity(payload, unit):
    return rc.digest({"material_identity_sha256": material_identity(payload, unit),
                      **{k: unit[k] for k in FACT_FIELDS},
                      "documentary_assertion_ref": unit["documentary_assertion_ref"]})


def inventory_identity(payload):
    inventory = payload["proof_relationship_inventory_review"]
    return rc.digest({k: inventory[k] for k in ("candidate_universe_state", "candidate_universe",
        "candidate_dispositions", "complete", "selection_rule_ref", "evidence_refs")} | {
        "unit_reviews": {uid: review_identity(payload, unit) for uid, unit in payload["proof_relationship_units"].items()},
        "candidate_material_identities": {cid: material_identity(payload, material)
            for cid, material in (inventory["candidate_universe"] or {}).items()}})


def managed_subject_identity(visible):
    return rc.digest({k: visible[k] for k in ("paper", "unit_id", "owner_ref")})


def _proof_bytes(root, ref):
    """Read a content-pinned durable input, including a retained preimage."""
    from scripts import judge_issuance as issuance
    from scripts.retained_artifact_bytes import read_historical_artifact
    try:
        return read_historical_artifact(Path(root), ref, durable=True)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise issuance.JudgeIssuanceError("proof material is not retained at its exact digest") from exc


def _selected_proof_graph(root, visible, *, recorded=False):
    """Bind the selected graph to the frozen selector, never a fresh guess."""
    from scripts import judge_issuance as issuance
    selector_path = f"papers/{visible['paper']}/audit/obligation_evidence/current_accepted_graph.json"
    if 'input_commit' in visible:
        # Historical tasks did not pin the selector. Retain the exact selector
        # recovered from that task's original input tree, with its actual
        # immutable bundle and receipt, under the task's visible-input digest.
        identity = rc.digest(visible)
        path = Path(root) / f"papers/{visible['paper']}/audit/proof_review_preimages/{identity}__selected_graph.json"
        if any((Path(root) / Path(*path.relative_to(root).parts[:i])).is_symlink()
               for i in range(1, len(path.relative_to(root).parts) + 1)):
            raise issuance.JudgeIssuanceError("proof selection provenance must be literal")
        try:
            prior = json.loads(path.read_bytes())
            bundle = json.loads(_proof_bytes(root, prior['bundle_ref']))
            receipt = json.loads(_proof_bytes(root, prior['receipt_ref']))
            if (prior['schema'] != 1 or prior['artifact_kind'] != 'retained_proof_graph_selection'
                    or prior['paper'] != visible['paper'] or prior['visible_input_sha256'] != identity
                    or prior['original_input_commit'] != visible['input_commit']
                    or bundle['judge_visible_input'] != visible or bundle['visible_input_sha256'] != identity
                    or receipt['bundle_id'] != bundle['bundle_id']
                    or receipt['bundle_sha256'] != rc.digest(bundle)
                    or receipt['visible_input_sha256'] != identity or receipt['acceptance_credential'] is not False):
                raise issuance.JudgeIssuanceError("historical proof selection is not bound to its issued task")
            ref = prior['selector_ref']
        except (OSError, ValueError, KeyError, TypeError) as exc:
            raise issuance.JudgeIssuanceError("historical proof selection provenance is unavailable") from exc
    else:
        ref = visible['selection_ref']
    if ref['path'] != selector_path:
        raise issuance.JudgeIssuanceError("proof graph selector belongs to another paper")
    if 'input_commit' in visible:
        selector_raw = _proof_bytes(root, ref)
    else:
        selector_raw = visible['selection_bytes_utf8'].encode('utf-8')
        if hashlib.sha256(selector_raw).hexdigest() != ref['sha256']:
            raise issuance.JudgeIssuanceError("proof selector bytes differ from their pinned content")
        if not recorded and _proof_bytes(root, ref) != selector_raw:
            raise issuance.JudgeIssuanceError("proof selector differs from the current retained selection")
    selector = json.loads(selector_raw)
    digest = selector.get('graph_sha256')
    if selector.get('schema') != 2 or not isinstance(digest, str) or not re.fullmatch(r'[0-9a-f]{64}', digest):
        raise issuance.JudgeIssuanceError("proof graph selector is malformed")
    if 'input_commit' not in visible and not recorded:
        from scripts.result_classification import current_basis
        basis = current_basis(Path(root) / 'papers' / visible['paper'], include_argument_materials=True)
        if not basis.authenticated or basis.graph_sha256 != digest:
            raise issuance.JudgeIssuanceError("proof graph is not the current authenticated selection")
        problems = _argument_binding_errors(visible['material'], basis)
        if problems:
            raise issuance.JudgeIssuanceError("proof graph selection: " + '; '.join(problems))
    return digest


def _recorded_argument_preimage(root, visible, target, argument):
    """Authenticate the pinned graph's attachment content, granting no acceptance."""
    from scripts import judge_issuance as issuance
    from scripts.obligation_evidence_graph import validate_obligation_graph
    from scripts.portable_evidence_identity import portable_evidence_sha256
    from scripts.accepted_obligation_graph import _semantic_subgraph, validate_closure_paper_index
    from scripts.obligation_paper_index import validate_paper_obligation_index
    from scripts.obligation_paper_bundle import paper_obligation_terminal_verification_sha256
    from scripts.obligation_evidence_contracts import TERMINAL_ARGUMENT_ATTACHMENT_TRANSITION_CONTRACT
    from scripts.strict_closeout_authority import recorded_strict_closeout_authority
    from scripts.check_formalization_engine_revision import validated_recorded_engine_revision_ledger
    digest = argument["accepted_graph_sha256"]
    if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise issuance.JudgeIssuanceError("invalid proof graph identity")
    relative = f"papers/{visible['paper']}/audit/obligation_evidence/accepted_graphs/sha256/{digest[:2]}/{digest}.json"
    refs = visible.get("graph_refs")
    if refs is None:
        # Existing issued tasks bind the semantic graph identity in each
        # argument. Its content-addressed packed graph supplies the preimage.
        from scripts.retained_artifact_bytes import durable_artifact_path
        path = Path(root) / durable_artifact_path(relative)
        if any((Path(root) / Path(*Path(relative).parts[:i])).is_symlink()
               for i in range(1, len(Path(relative).parts) + 1)):
            raise issuance.JudgeIssuanceError("proof graph must use a literal retained path")
        packed = json.loads(path.read_bytes())
    else:
        matches = [ref for ref in refs if ref["path"] == relative]
        if len(matches) != 1:
            raise issuance.JudgeIssuanceError("proof graph needs one exact retained reference")
        packed = json.loads(_proof_bytes(root, matches[0]))
    graph = validate_obligation_graph(packed["accepted_graph"], leaves=packed["leaves"])
    if graph.graph_sha256 != digest or packed["paper"] != visible["paper"]:
        raise issuance.JudgeIssuanceError("proof argument graph differs from its pinned identity")
    semantic, closure = _semantic_subgraph(graph)
    index = validate_paper_obligation_index(packed['paper_index'], graph=semantic, require_complete=False)
    validate_closure_paper_index(closure, index)
    terminal = closure.semantic_payload
    if not packed['paper_index'].get('complete_paper_surface') or 'argument_attachments' not in terminal:
        raise issuance.JudgeIssuanceError("proof graph lacks its complete argument terminal")
    strict = recorded_strict_closeout_authority(terminal['strict_closeout_authority'])
    authority = terminal['argument_transition_authority']
    fields = {'schema', 'acceptance_credential', 'authority_kind', 'paper', 'engine_tree_sha256',
              'transition_contract_sha256', 'predecessor_accepted_graph_sha256', 'graph_request_sha256',
              'new_attachment_sha256s', 'authority_sha256'}
    ledger = validated_recorded_engine_revision_ledger(Path(root))
    engines = {row['engine_tree_sha256'] for row in ledger['revisions']}
    if (strict.paper != visible['paper'] or strict.engine_tree_sha256 not in engines
            or not isinstance(authority, dict) or set(authority) != fields
            or authority['schema'] != 1 or authority['acceptance_credential'] is not False
            or authority['authority_kind'] != 'fresh_native_argument_terminal_transition'
            or authority['paper'] != visible['paper'] or authority['engine_tree_sha256'] not in engines
            or authority['transition_contract_sha256'] != TERMINAL_ARGUMENT_ATTACHMENT_TRANSITION_CONTRACT.contract_sha256
            or authority['predecessor_accepted_graph_sha256'] != terminal['predecessor_accepted_graph_sha256']
            or not isinstance(authority['new_attachment_sha256s'], list)
            or not authority['new_attachment_sha256s']
            or len(authority['new_attachment_sha256s']) != len(set(authority['new_attachment_sha256s']))
            or not set(authority['new_attachment_sha256s']) <= set(terminal['argument_attachments'])
            or portable_evidence_sha256({k: v for k, v in authority.items() if k != 'authority_sha256'}) != authority['authority_sha256']
            or terminal['terminal_authority_sha256'] != authority['authority_sha256']):
        raise issuance.JudgeIssuanceError("proof graph terminal authority is not a registered bound transition")
    actual_terminal = paper_obligation_terminal_verification_sha256(index, semantic,
        final_holistic_audit_surface_sha256=terminal['final_holistic_audit_surface_sha256'],
        source_assurance_sha256=terminal['source_assurance_sha256'],
        predecessor_accepted_graph_sha256=terminal['predecessor_accepted_graph_sha256'],
        argument_attachment_sha256s=terminal['argument_attachments'],
        argument_transition_authority_sha256=terminal['argument_transition_authority']['authority_sha256'])
    if terminal['terminal_verification_sha256'] != actual_terminal:
        raise issuance.JudgeIssuanceError("proof graph terminal verification differs")
    attachments = [leaf.semantic_payload["argument_attachments"][target["argument_attachment_sha256"]]
                   for leaf in graph.leaves.values() if target["argument_attachment_sha256"]
                   in leaf.semantic_payload.get("argument_attachments", {})]
    if len(attachments) != 1 or portable_evidence_sha256(attachments[0]) != target["argument_attachment_sha256"]:
        raise issuance.JudgeIssuanceError("proof argument has no unique retained attachment preimage")
    return digest, attachments[0]


def _target_input_projection(payload, unit):
    result = {}
    for target in unit["selected_targets"] or []:
        item = payload["evidence_items"][target["evidence_ref"]]
        projection = item["target_projections"][target["target_selector"]]
        result[target["evidence_ref"]] = {
            "source_claim_atom_ids": copy.deepcopy(item["source_claim_atom_ids"]),
            "target_projections": {target["target_selector"]: {k: projection[k] for k in ("kind", "expanded_target_sha256")}},
            "proof_evidence": {k: item["proof_evidence"][k] for k in ("proof_endpoint_sha256", "proof_realization_sha256")}}
    return result


def validate_managed_input(visible, binding, *, repository_root=None, _recorded=False):
    """An exact material projection excludes the current proof answer."""
    from scripts import judge_issuance as issuance
    root = Path(repository_root or rc.ROOT).resolve()
    # Old issued tasks preserve their original opaque commit locator. New
    # tasks pin the graph and edition inputs directly and need no locator.
    fields = set(visible)
    if (fields not in (MANAGED_INPUT_FIELDS | {"input_commit"},
                       MANAGED_INPUT_FIELDS | {"graph_refs", "source_owner_refs", "selection_ref", "selection_bytes_utf8"})
            or set(visible["material"]) != set(MATERIAL_FIELDS)):
        raise issuance.JudgeIssuanceError("proof task requires an exact material-only projection")
    if 'graph_refs' in visible and (not isinstance(visible['selection_ref'], dict)
            or set(visible['selection_ref']) != {'path', 'sha256'}
            or not isinstance(visible['selection_bytes_utf8'], str)
            or not isinstance(visible['graph_refs'], list)
            or not isinstance(visible['source_owner_refs'], list)
            or any(not isinstance(ref, dict) or set(ref) != {'path', 'sha256'}
                   for ref in visible['graph_refs'] + visible['source_owner_refs'])):
        raise issuance.JudgeIssuanceError("proof owner inputs need exact content references")
    forbidden = set(FACT_FIELDS) | {"review", "decision", "documentary_assertion_ref", "review_input_sha256"}
    def walk(value):
        if isinstance(value, dict):
            if set(value) & forbidden:
                raise issuance.JudgeIssuanceError("proof task contains prior facts or review state")
            for child in value.values():
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)
    walk(visible)
    owner = visible["owner_ref"]
    pointer = "/proof_relationship_units/" + visible["unit_id"].replace("~", "~0").replace("/", "~1")
    if (set(owner) != {"artifact_ref", "origin_pointer"} or owner["origin_pointer"] != pointer
            or owner["artifact_ref"]["path"] != f"papers/{visible['paper']}/{PENDING_PATH.as_posix()}"
            or binding != {"subject_scope_sha256": managed_subject_identity(visible),
                "material_identity_sha256": visible["unit_material_identity_sha256"]}):
        raise issuance.JudgeIssuanceError("proof task differs from its exact subject or material binding")
    material = visible["material"]
    if (material["proof_scope"] != "partial_proof" or material["target_selection_state"] != "selected"
            or material["source_proof_id"] is None):
        raise issuance.JudgeIssuanceError("managed proof tasks currently require selected partial-proof material")
    payload = rc._object_from_bytes(_proof_bytes(root, owner["artifact_ref"]), root / owner["artifact_ref"]["path"])
    unit = payload["proof_relationship_units"][visible["unit_id"]]
    if unit["review"] != UNISSUED_REVIEW:
        raise issuance.JudgeIssuanceError("proof dispatch needs an unissued predecessor; preserve existing review history")
    if (payload["paper"] != visible["paper"] or material != {k: unit[k] for k in MATERIAL_FIELDS}
            or visible["unit_material_identity_sha256"] != material_identity(payload, unit)
            or visible["source_proof_presentation"] != payload["source_proof_presentations"][unit["source_proof_id"]]
            or visible["target_inputs"] != _target_input_projection(payload, unit)
            or unit["documentary_assertion_ref"] is not None):
        raise issuance.JudgeIssuanceError("proof projection differs from its retained owner preimage")
    problems = _material_record_errors(payload, unit)
    if problems:
        raise issuance.JudgeIssuanceError("proof material pairing: " + "; ".join(problems))
    expected = {}
    def expect(ref):
        expected[(ref["path"], ref["sha256"])] = {"path": ref["path"], "sha256": ref["sha256"]}
        return _proof_bytes(root, ref)
    source = visible["source_proof_presentation"]
    # The map and edition owners can contain earlier audit state. Their exact
    # content references are private inputs, not earlier mathematical facts.
    from scripts import source_edition_metadata as editions
    folder = root / 'papers' / visible['paper']
    source_map = json.loads(_proof_bytes(root, source['source_map_ref']))
    try:
        paths = editions.input_paths(folder, source_map)
        refs = visible.get('source_owner_refs', [])
        if (not isinstance(refs, list) or len(refs) != len(paths)
                or {ref['path'] for ref in refs} != {path.relative_to(root).as_posix() for path in paths}):
            raise issuance.JudgeIssuanceError('proof edition inputs require exact retained references')
        snapshot = {(root / ref['path']).resolve(): _proof_bytes(root, ref) for ref in refs}
        problems = _source_scope_errors(folder, source_map, source, snapshot)
    except (OSError, KeyError, TypeError, ValueError) as exc:
        raise issuance.JudgeIssuanceError('proof source owner: ' + str(exc)) from exc
    if problems:
        raise issuance.JudgeIssuanceError('proof source owner: ' + '; '.join(problems))
    if _span_errors(expect(source["artifact_ref"]), source["selector"]):
        raise issuance.JudgeIssuanceError("proof source span differs from its retained bytes")
    expect(visible["prompt_ref"])
    expect(visible["response_schema_ref"])
    expect(visible["observation_schema_ref"])
    if (visible["prompt_ref"]["path"] != MANAGED_PROMPT
            or visible["response_schema_ref"]["path"] != "config/result_classification_v3.schema.json"
            or visible["observation_schema_ref"]["path"] != "config/audit_learning_observation.schema.json"
            or len(visible["argument_materials"]) != len(unit["selected_targets"])):
        raise issuance.JudgeIssuanceError("proof projection has another protocol or attachment roster")
    selected_graph = _selected_proof_graph(root, visible, recorded=_recorded)
    for target, argument in zip(unit["selected_targets"], visible["argument_materials"]):
        keys = {"native_root", "argument_attachment_sha256", "accepted_graph_sha256", "source_atom_ids",
            "proof_endpoint_leaf_sha256", "proof_realization_leaf_sha256", "proof_material_ref",
            "argument_inputs_ref", "native_material_ref", "declaration_sources"}
        if (set(argument) != keys or argument["accepted_graph_sha256"] != selected_graph
                or argument["argument_attachment_sha256"] != target["argument_attachment_sha256"]
                or argument["proof_endpoint_leaf_sha256"] != target["proof_endpoint_sha256"]
                or argument["proof_realization_leaf_sha256"] != target["proof_realization_sha256"]
                or argument["proof_material_ref"] != target["proof_material_ref"]):
            raise issuance.JudgeIssuanceError("proof argument differs from its selected attachment")
        graph_sha, attachment = _recorded_argument_preimage(root, visible, target, argument)
        if (argument["accepted_graph_sha256"] != graph_sha
                or argument["source_atom_ids"] != payload["evidence_items"][target["evidence_ref"]]["source_claim_atom_ids"]
                or any(argument[k] != attachment[k] for k in ("native_root", "argument_inputs_ref", "native_material_ref",
                    "proof_endpoint_leaf_sha256", "proof_realization_leaf_sha256"))
                or attachment["source_item_id"] != target["evidence_ref"]):
            raise issuance.JudgeIssuanceError("proof argument differs from its retained graph owner")
        expect(target["proof_material_ref"]["artifact_ref"])
        # This owner preimage contains earlier semantic checks; expose only its
        # declaration-source projection, never the whole argument-input record.
        inputs = json.loads(_proof_bytes(root, argument["argument_inputs_ref"]))["argument_material_inputs"]
        if argument["native_root"] != inputs["native_root"] or argument["declaration_sources"] != inputs["declaration_sources"]:
            raise issuance.JudgeIssuanceError("proof dependencies differ from their retained native inputs")
        native = json.loads(expect(argument["native_material_ref"]))
        metadata = native["native_material_metadata"]
        if (metadata["root"] != attachment["native_root"]
                or metadata["closure_sha256"] != attachment["native_material_closure_sha256"]
                or inputs["native_material_closure_sha256"] != attachment["native_material_closure_sha256"]):
            raise issuance.JudgeIssuanceError("proof native closure differs from its attachment owner")
        for ref in native["node_references"]:
            expect(ref)
        for declaration in inputs["declaration_sources"]:
            expect(declaration["source_artifact_ref"])
    actual = [(r["path"], r["sha256"]) for r in visible["material_refs"]]
    if len(actual) != len(set(actual)) or set(actual) != set(expected):
        raise issuance.JudgeIssuanceError("proof artifacts must exactly cover the supplied material")
    if 'graph_refs' in visible:
        graph_paths = {f"papers/{visible['paper']}/audit/obligation_evidence/accepted_graphs/sha256/{a['accepted_graph_sha256'][:2]}/{a['accepted_graph_sha256']}.json"
                       for a in visible['argument_materials']}
        if len(visible['graph_refs']) != len(graph_paths) or {r['path'] for r in visible['graph_refs']} != graph_paths:
            raise issuance.JudgeIssuanceError("proof graph references must exactly cover selected arguments")


def managed_review_material(root, paper, unit_id):
    """Freeze a content-pinned, authenticated argument projection; issue no review."""
    from scripts import judge_issuance as issuance
    from scripts import source_edition_metadata as editions
    from scripts.result_classification import current_basis
    root = Path(root).resolve()
    path = root / "papers" / paper / PENDING_PATH
    raw = path.read_bytes()
    payload = rc._object_from_bytes(raw, path)
    unit = payload["proof_relationship_units"][unit_id]
    if unit["review"] != UNISSUED_REVIEW:
        raise issuance.JudgeIssuanceError("proof dispatch needs an unissued predecessor; preserve existing review history")
    basis = current_basis(root / "papers" / paper, include_argument_materials=True)
    errors = material_errors(payload, repository_root=root, basis=basis) + tuple(_argument_binding_errors(unit, basis))
    if errors or unit["documentary_assertion_ref"] is not None:
        raise issuance.JudgeIssuanceError("proof dispatch needs authenticated native material: " + "; ".join(errors))
    refs = {}
    def pin(ref, *, expose=True):
        relative = ref["path"]
        bounded = issuance._bounded_file(root, relative, label="proof dispatch artifact")
        if any((root / Path(*Path(relative).parts[:i])).is_symlink() for i in range(1, len(Path(relative).parts) + 1)):
            raise issuance.JudgeIssuanceError("proof dispatch requires literal artifacts")
        blob = bounded.read_bytes()
        if hashlib.sha256(blob).hexdigest() != ref["sha256"]:
            raise issuance.JudgeIssuanceError("proof dispatch artifact changed")
        if expose:
            refs[relative] = {"path": relative, "sha256": ref["sha256"]}
        return blob
    source = copy.deepcopy(payload["source_proof_presentations"][unit["source_proof_id"]])
    pin(source["artifact_ref"])
    source_map = json.loads(pin(source["source_map_ref"], expose=False))
    source_owner_refs = []
    for path in editions.input_paths(root / "papers" / paper, source_map):
        relative = path.relative_to(root).as_posix()
        blob = path.read_bytes()
        ref = {"path": relative, "sha256": hashlib.sha256(blob).hexdigest()}
        pin(ref, expose=False)
        source_owner_refs.append(ref)
    arguments, targets = [], {}
    graph_refs = {}
    selector_path = root / f'papers/{paper}/audit/obligation_evidence/current_accepted_graph.json'
    selector_raw = selector_path.read_bytes()
    selection_ref = {'path': selector_path.relative_to(root).as_posix(),
                     'sha256': hashlib.sha256(selector_raw).hexdigest()}
    pin(selection_ref, expose=False)
    for target in unit["selected_targets"] or []:
        row = next(row for row in basis.argument_materials[target["evidence_ref"]]
                   if row["argument_attachment_sha256"] == target["argument_attachment_sha256"])
        argument = {k: copy.deepcopy(row[k]) for k in ("native_root", "argument_attachment_sha256",
            "accepted_graph_sha256", "source_atom_ids", "proof_endpoint_leaf_sha256",
            "proof_realization_leaf_sha256", "proof_material_ref", "argument_inputs_ref", "native_material_ref")}
        pin(target["proof_material_ref"]["artifact_ref"])
        inputs = json.loads(pin(row["argument_inputs_ref"], expose=False))["argument_material_inputs"]
        argument["declaration_sources"] = copy.deepcopy(inputs["declaration_sources"])
        arguments.append(argument)
        digest = argument["accepted_graph_sha256"]
        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise issuance.JudgeIssuanceError("invalid proof graph identity")
        graph_path = root / f"papers/{paper}/audit/obligation_evidence/accepted_graphs/sha256/{digest[:2]}/{digest}.json"
        relative = graph_path.relative_to(root)
        if any((root / Path(*relative.parts[:i])).is_symlink() for i in range(1, len(relative.parts) + 1)):
            raise issuance.JudgeIssuanceError("proof graph must use a literal retained path")
        graph_raw = graph_path.read_bytes()
        graph_ref = {"path": graph_path.relative_to(root).as_posix(), "sha256": hashlib.sha256(graph_raw).hexdigest()}
        pin(graph_ref, expose=False)
        graph_refs[graph_ref["path"]] = graph_ref
        native = json.loads(pin(row["native_material_ref"]))
        for ref in native["node_references"]:
            pin(ref)
        for declaration in inputs["declaration_sources"]:
            pin(declaration["source_artifact_ref"])
        targets = _target_input_projection(payload, unit)
    # The task pins the prompt and schemas too.
    asset_refs = [{"path": relative, "sha256": hashlib.sha256((root / relative).read_bytes()).hexdigest()}
                  for relative in (MANAGED_PROMPT, "config/result_classification_v3.schema.json", "config/audit_learning_observation.schema.json")]
    for ref in asset_refs:
        pin(ref)
    visible = {"paper": paper, "unit_id": unit_id,
        "owner_ref": {"artifact_ref": {"path": path.relative_to(root).as_posix(), "sha256": hashlib.sha256(raw).hexdigest()},
                      "origin_pointer": "/proof_relationship_units/" + unit_id.replace("~", "~0").replace("/", "~1")},
        "material": {k: copy.deepcopy(unit[k]) for k in MATERIAL_FIELDS},
        "source_proof_presentation": source, "target_inputs": targets, "argument_materials": arguments,
        "material_refs": list(refs.values()), "unit_material_identity_sha256": material_identity(payload, unit),
        "prompt_ref": asset_refs[0], "response_schema_ref": asset_refs[1], "observation_schema_ref": asset_refs[2],
        "graph_refs": list(graph_refs.values()), "source_owner_refs": source_owner_refs,
        "selection_ref": selection_ref, "selection_bytes_utf8": selector_raw.decode('utf-8')}
    binding = {"subject_scope_sha256": managed_subject_identity(visible),
               "material_identity_sha256": visible["unit_material_identity_sha256"]}
    validate_managed_input(visible, binding, repository_root=root)
    if path.read_bytes() != raw or current_basis(root / "papers" / paper).graph_sha256 != basis.graph_sha256:
        raise issuance.JudgeIssuanceError("proof dispatch subject or accepted graph changed during capture")
    return visible


def validate_assessment_shape(value):
    import jsonschema
    from scripts import judge_issuance as issuance
    path = rc.ROOT / "config/result_classification_v3.schema.json"
    schema = json.loads(path.read_bytes())
    resolver = jsonschema.RefResolver(base_uri=path.as_uri(), referrer=schema)
    assessment = {"$ref": "#/definitions/proof_relationship_assessment", "definitions": schema["definitions"]}
    errors = list(jsonschema.Draft7Validator(assessment, resolver=resolver).iter_errors(value))
    if errors:
        raise issuance.JudgeIssuanceError("proof assessment: " + errors[0].message)


def managed_comparison_identity(bundle, assessment):
    """Facts-only identity matches the native review; observations bind via output SHA."""
    return rc.digest({"material_identity_sha256": bundle["assessment_binding"]["material_identity_sha256"],
        **{k: assessment[k] for k in FACT_FIELDS}, "documentary_assertion_ref": None})


def validate_managed_assessment(bundle, output, *, repository_root=None, _recorded=False):
    from scripts import judge_issuance as issuance
    from scripts.audit_learning_observations import ObservationError, validate_finding, validate_request, validate_scope_clauses
    root = Path(repository_root or rc.ROOT).resolve()
    assessment = output["proof_relationship_assessment"]
    validate_assessment_shape(assessment)
    visible = bundle["judge_visible_input"]
    validate_managed_input(visible, bundle["assessment_binding"], repository_root=root, _recorded=_recorded)
    if assessment["material_identity_sha256"] != bundle["assessment_binding"]["material_identity_sha256"]:
        raise issuance.JudgeIssuanceError("proof assessment binds another material")
    # Reuse all native cross-field and mixed-component rules on a non-accepting
    # projection. No earlier facts or canonical review state are read here.
    payload = pending_documentary_record(visible["paper"])
    unit = {**copy.deepcopy(visible["material"]), **{k: copy.deepcopy(assessment[k]) for k in FACT_FIELDS},
        "documentary_assertion_ref": None, "review": {"state": "pending", "reviewer": "", "decision": None}}
    payload["source_proof_presentations"] = {unit["source_proof_id"]: visible["source_proof_presentation"]}
    payload["evidence_items"] = visible["target_inputs"]
    payload["proof_relationship_units"] = {visible["unit_id"]: unit}
    unit["material_identity_sha256"] = material_identity(payload, unit)
    unit["review_input_sha256"] = review_identity(payload, unit)
    payload["proof_relationship_inventory_review"]["review_input_sha256"] = inventory_identity(payload)
    problems = list(record_errors(payload))
    uncertain = output["decision"] == "uncertain"
    if uncertain:
        if assessment["classification_state"] != "unclassified" or assessment["uncertainty"]["state"] != "uncertain" or not assessment["uncertainty"]["reason"].strip():
            problems.append("unknown proof comparison needs explicit unclassified uncertainty")
    elif (assessment["classification_state"] != "classified" or assessment["relationship_basis"] != "explicit_comparison"
            or assessment["uncertainty"]["state"] != "resolved" or assessment["uncertainty"]["missing_material"]
            or "unknown" in assessment["substantive_change_dispositions"].values()):
        problems.append("classified partial proof needs an explicit resolved comparison")
    refs = {(r["path"], r["sha256"]) for r in visible["material_refs"]}
    for evidence in assessment["evidence_refs"]:
        ref = evidence["artifact_ref"]
        if (ref["path"], ref["sha256"]) not in refs:
            problems.append("proof evidence is outside the supplied material")
        elif evidence["selector"]["kind"] == "byte_span":
            problems.extend(_span_errors(_proof_bytes(root, ref), evidence["selector"]))
        else:
            try:
                node = json.loads(_proof_bytes(root, ref))
                for part in evidence["selector"]["origin_pointer"].split("/")[1:]:
                    part = part.replace("~1", "/").replace("~0", "~")
                    node = node[int(part)] if isinstance(node, list) else node[part]
            except (ValueError, KeyError, IndexError, TypeError):
                problems.append("proof evidence JSON selector is absent")
    source_raw = _proof_bytes(root, visible["source_proof_presentation"]["artifact_ref"])
    for component in assessment["mixed_components"]:
        problems.extend(_span_errors(source_raw, component["selector"]))
    scopes = visible["material"]["source_scope"]
    scope = {"paper": visible["paper"], "source_item_ids": [s["source_item_id"] for s in scopes],
             "clause_ids": sorted({c for s in scopes for c in s["clause_ids"]})}
    findings = {f["id"]: f for f in assessment["findings"]}
    requests = {r["id"]: r for r in assessment["context_requests"]}
    declarations = {d["declaration"] for a in visible["argument_materials"] for d in a["declaration_sources"]}
    roots = {a["native_root"]: t["expanded_target_sha256"]
             for a, t in zip(visible["argument_materials"], visible["material"]["selected_targets"])}
    declarations.update(roots)
    if len(findings) != len(assessment["findings"]) or len(requests) != len(assessment["context_requests"]):
        problems.append("proof finding and request IDs must be unique")
    declared = {}
    for selected in scopes:
        declared.setdefault(selected["source_item_id"], set()).update(selected["clause_ids"])
    try:
        for finding in findings.values():
            validate_finding(finding, [scope])
            if finding["stage"] != "proof" or finding["capture_mode"] != "contemporaneous" or "native_finding_refs" in finding:
                problems.append("proof observations must stay within the current comparison role")
            for target in finding["lean_targets"]:
                if (target["declaration"] not in declarations
                        or target["target_sha256"] is not None and roots.get(target["declaration"]) != target["target_sha256"]):
                    problems.append("proof finding targets an unsupplied declaration or target identity")
            for affected in finding["affected_scopes"]:
                if not affected["source_item_ids"]:
                    problems.append("proof finding exceeds its exact source-item/atom pairing")
                validate_scope_clauses(affected, declared)
            for evidence in finding["evidence"]:
                ref = evidence["artifact_ref"]
                if (ref["path"], ref["sha256"]) not in refs:
                    problems.append("proof finding cites unsupplied material")
        for request in requests.values():
            if request["finding_id"] not in findings:
                problems.append("proof context request needs its exact finding")
            else:
                validate_request(request, findings[request["finding_id"]])
                validate_scope_clauses(request["selector"], declared)
    except ObservationError as exc:
        problems.append(str(exc))
    if problems:
        raise issuance.JudgeIssuanceError("proof assessment: " + "; ".join(problems))
    return assessment


def decision(kind, actor, input_sha256, outcome, upstream_decision_ref, *, actor_kind="human",
             issuance_ref=None, visible_input_sha256=None):
    value = {"kind": kind, "actor_kind": actor_kind, "actor": actor, "protocol": PROTOCOL,
        "input_sha256": input_sha256, "outcome": outcome, "upstream_decision_ref": upstream_decision_ref}
    if issuance_ref is not None:
        value.update(issuance_ref=copy.deepcopy(issuance_ref), visible_input_sha256=visible_input_sha256)
    return value


def _decision_errors(value, *, kind, identity, outcome, reviewer, accepted=True):
    if value is None:
        return ["proof review decision has not been issued"]
    errors = []
    if (value["kind"] != kind or value["protocol"] != PROTOCOL or value["input_sha256"] != identity
            or value["outcome"] != outcome or value["actor"] != reviewer or not reviewer.strip()):
        errors.append("proof review decision does not bind its kind, material, outcome and reviewer")
    managed = {"issuance_ref", "visible_input_sha256"}
    if value["actor_kind"] == "llm":
        if (kind != "proof_relationship" or not isinstance(value.get("issuance_ref"), dict)
                or not isinstance(value.get("visible_input_sha256"), str)
                or not re.fullmatch(r"[0-9a-f]{64}", value["visible_input_sha256"])):
            errors.append("managed proof observation needs its exact issuance and visible-input binding")
    elif value["actor_kind"] != "human" or set(value) & managed:
        errors.append("human proof decisions must not claim managed LLM issuance")
    # Structural eligibility only; material_errors resolves the complete pinned
    # commission/terminal return and all existing proof bindings before adoption.
    independent_case = (kind == "proof_relationship" and value["actor_kind"] == "llm"
        and isinstance(value.get("issuance_ref"), dict)
        and isinstance(value["issuance_ref"].get("independent_case_review"), dict))
    if accepted and value["actor_kind"] != "human" and not independent_case:
        errors.append("accepted proof review requires an explicit human decision or commissioned independent case review; managed production adoption remains pending")
    return errors


def _managed_review_resolution(payload, unit_id, root):
    """Validate a successor against its immutable predecessor and actual output."""
    from scripts import judge_issuance as issuance
    unit = payload["proof_relationship_units"][unit_id]
    decision_ref = unit["review"]["decision"]
    resolved = issuance.resolve_issuance_ref(root, decision_ref["issuance_ref"])
    bundle, receipt = resolved["bundle"], resolved["output_receipt"]
    visible = bundle["judge_visible_input"]
    if unit["review"]["state"] == "accepted" and resolved.get("independent_case_review") is None:
        raise issuance.JudgeIssuanceError("accepted LLM proof review needs commissioned independent case provenance")
    if (bundle["judgment_kind"] != "proof_relationship" or visible["paper"] != payload["paper"]
            or visible["unit_id"] != unit_id or unit["documentary_assertion_ref"] is not None
            or visible["material"] != {k: unit[k] for k in MATERIAL_FIELDS}
            or visible["source_proof_presentation"] != payload["source_proof_presentations"].get(unit["source_proof_id"])
            or visible["target_inputs"] != _target_input_projection(payload, unit)):
        raise issuance.JudgeIssuanceError("managed proof successor differs from its predecessor scope or material")
    predecessor = json.loads(_proof_bytes(root, visible["owner_ref"]["artifact_ref"]))
    prior_review = predecessor["proof_relationship_units"][unit_id]["review"]
    if prior_review != UNISSUED_REVIEW:
        raise issuance.JudgeIssuanceError("managed proof successor requires a fresh unissued predecessor transition")
    if (decision_ref["upstream_decision_ref"] != rc.digest(prior_review)
            or decision_ref["actor"] != receipt["model_runtime_identity"]
            or {k: unit[k] for k in FACT_FIELDS} != {k: receipt["output"]["proof_relationship_assessment"][k] for k in FACT_FIELDS}):
        raise issuance.JudgeIssuanceError("managed proof successor differs from its exact predecessor or receipt facts")
    issuance.validate_issuance_ref(root, decision_ref["issuance_ref"],
        expected_lane="result_relationship", expected_judgment_kind="proof_relationship",
        expected_subject_scope_sha256=managed_subject_identity(visible),
        expected_material_identity_sha256=material_identity(payload, unit),
        expected_visible_input_sha256=decision_ref["visible_input_sha256"],
        expected_comparison_identity_sha256=review_identity(payload, unit), expected_outcome=unit["relationship"])
    return resolved


def prepare_managed_successor(root, paper, unit_id, issuance_ref, *, basis):
    """Return one native pending observation; never grant production acceptance."""
    from scripts import judge_issuance as issuance
    root = Path(root)
    resolved = issuance.resolve_issuance_ref(root, issuance_ref)
    bundle, receipt = resolved["bundle"], resolved["output_receipt"]
    visible = bundle["judge_visible_input"]
    if bundle["judgment_kind"] != "proof_relationship" or (visible["paper"], visible["unit_id"]) != (paper, unit_id):
        raise issuance.JudgeIssuanceError("managed proof output belongs to another paper or unit")
    path = issuance._bounded_file(root, f"papers/{paper}/{PENDING_PATH.as_posix()}", label="proof predecessor")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != visible["owner_ref"]["artifact_ref"]["sha256"]:
        raise issuance.JudgeIssuanceError("proof predecessor changed after dispatch; retain the observation separately")
    payload = rc._object_from_bytes(raw, path)
    unit = payload["proof_relationship_units"][unit_id]
    if (unit["review"] != UNISSUED_REVIEW
            or payload["proof_relationship_inventory_review"]["complete"]
            or unit["proof_scope"] != "partial_proof"):
        raise issuance.JudgeIssuanceError("managed proof successor needs one unaccepted partial unit and an incomplete roster")
    problems = _argument_binding_errors(unit, basis)
    if problems:
        raise issuance.JudgeIssuanceError("managed proof successor: " + "; ".join(problems))
    result = copy.deepcopy(payload)
    successor = result["proof_relationship_units"][unit_id]
    successor.update({k: copy.deepcopy(receipt["output"]["proof_relationship_assessment"][k]) for k in FACT_FIELDS})
    successor["review_input_sha256"] = review_identity(result, successor)
    successor["review"] = {"state": "pending", "reviewer": receipt["model_runtime_identity"],
        "decision": decision("proof_relationship", receipt["model_runtime_identity"], successor["review_input_sha256"],
            successor["relationship"], rc.digest(unit["review"]), actor_kind="llm", issuance_ref=issuance_ref,
            visible_input_sha256=bundle["visible_input_sha256"])}
    # The existing inventory identity binds unit facts, so rehash only that
    # dependent identity. No roster candidates, dispositions or decisions change.
    result["proof_relationship_inventory_review"]["review_input_sha256"] = inventory_identity(result)
    problems = material_errors(result, repository_root=root, basis=basis)
    if problems:
        raise issuance.JudgeIssuanceError("managed proof successor: " + "; ".join(problems))
    return result


def _scopes_within(scopes, parent_scopes):
    """Require a component's declared scope to fit its owning proof unit."""
    parents = {scope["source_item_id"]: scope for scope in parent_scopes}
    if len({scope["source_item_id"] for scope in scopes}) != len(scopes):
        return False
    for scope in scopes:
        parent = parents.get(scope["source_item_id"])
        if parent is None:
            return False
        kind, parent_kind = scope["clause_scope"], parent["clause_scope"]
        if kind == "unspecified":
            if parent_kind == "selected_clauses":
                return False
        elif parent_kind == "unspecified":
            return False
        elif (kind == "whole_item" and parent_kind == "selected_clauses"
              and not scope["clause_ids"]):
            return False
        elif not set(scope["clause_ids"]) <= set(parent["clause_ids"]):
            return False
    return True


def _span_errors(raw, selector):
    a, b = selector["start_byte"], selector["end_byte_exclusive"]
    if (type(a) is not int or type(b) is not int or not 0 <= a < b <= len(raw)
            or hashlib.sha256(raw[a:b]).hexdigest() != selector["span_sha256"]):
        return ["proof material differs from its exact nonempty byte span"]
    return []


def _material_record_errors(payload, material):
    """Apply the same exact pairing checks to units and excluded candidates."""
    errors = []
    scopes = material["source_scope"]
    if len({s["source_item_id"] for s in scopes}) != len(scopes):
        errors.append("repeated proof source-item scope")
    source = payload["source_proof_presentations"].get(material["source_proof_id"])
    if material["source_proof_id"] is not None and source is None:
        errors.append("selected source-proof presentation is absent")
    if source and any(source[k] != material[k] for k in ("source_map_ref", "source_scope")):
        errors.append("source-proof presentation belongs to different map or clause scope")
    selected = material["target_selection_state"] == "selected"
    targets = material["selected_targets"]
    if selected != isinstance(targets, list):
        errors.append("target selection availability contradicts its endpoints")
    if selected and (len(targets or []) != len(scopes) or
            {t["evidence_ref"] for t in targets or []} != {s["source_item_id"] for s in scopes}):
        errors.append("selected comparison needs exactly one target per scoped source item; alternatives need separate candidates")
    for target in targets or []:
        item = payload["evidence_items"].get(target["evidence_ref"])
        projection = item["target_projections"].get(target["target_selector"]) if item else None
        proof = item["proof_evidence"] if item else {}
        if (not projection or projection["expanded_target_sha256"] != target["expanded_target_sha256"]
                or any(proof.get(k) != target[k] for k in ("proof_endpoint_sha256", "proof_realization_sha256"))):
            errors.append("selected target/proof differs from existing evidence owner")
        if target["evidence_ref"] not in {s["source_item_id"] for s in scopes}:
            errors.append("selected target belongs to a source outside the comparison scope")
        atoms = {a for s in scopes if s["source_item_id"] == target["evidence_ref"] for a in s["clause_ids"]}
        if item and not atoms <= set(item["source_claim_atom_ids"]):
            errors.append("selected Lean evidence does not cover the comparison's source clauses")
        if material["proof_scope"] == "whole_proof" and projection and projection["kind"] != "whole":
            errors.append("partial Lean target cannot receive whole-proof scope")
    if material["proof_scope"] == "whole_proof" and (not source or source["proof_scope"] != "whole_proof"
            or any(s["clause_scope"] != "whole_item" for s in scopes)):
        errors.append("partial or unavailable source proof cannot receive whole-proof scope")
    return errors


def _argument_binding_errors(material, basis):
    if not basis or not basis.authenticated or not basis.graph_sha256:
        return ["authoritative Lean endpoint-to-argument-material binding requires the current accepted graph reader; keep proof review pending"]
    errors = []
    for target in material["selected_targets"] or []:
        selected = [row for row in basis.argument_materials.get(target["evidence_ref"], ())
                    if row["argument_attachment_sha256"] == target.get("argument_attachment_sha256")]
        if len(selected) != 1:
            errors.append("selected proof attachment is absent or ambiguous in the current accepted graph")
            continue
        row = selected[0]
        atoms = {atom for scope in material["source_scope"]
                 if scope["source_item_id"] == target["evidence_ref"] for atom in scope["clause_ids"]}
        if (row["accepted_graph_sha256"] != basis.graph_sha256
                or row["proof_endpoint_leaf_sha256"] != target["proof_endpoint_sha256"]
                or row["proof_realization_leaf_sha256"] != target["proof_realization_sha256"]
                or row["proof_material_ref"] != target["proof_material_ref"]
                or not atoms <= set(row["source_atom_ids"])):
            errors.append("selected proof span, endpoint, realization or clauses differ from the authenticated argument attachment")
    return errors


def record_errors(payload, *, require_complete=False, basis=None):
    """Check internal identities; this alone authenticates no external bytes."""
    if payload.get("schema") != 3:
        return ()
    errors = []
    units, presentations = payload["proof_relationship_units"], payload["source_proof_presentations"]
    for uid, unit in units.items():
        review, relationship = unit["review"], unit["relationship"]
        accepted = review["state"] == "accepted"
        errors.extend(f"{uid}: {e}" for e in _material_record_errors(payload, unit))
        missing = unit["uncertainty"]["missing_material"]
        if unit["source_proof_id"] is None and "source_proof_passage" not in missing:
            errors.append(f"{uid}: unavailable source proof must be recorded in missing material")
        if unit["target_selection_state"] == "unavailable" and "selected_lean_proof" not in missing:
            errors.append(f"{uid}: unavailable selected Lean proof must be recorded in missing material")
        if unit["classification_state"] == "unclassified" and (
                not unit["uncertainty"]["reason"].strip() or
                (review["state"] == "not_issued" and "independent_proof_relationship_review" not in missing)):
            errors.append(f"{uid}: unclassified proof needs a reason and its missing independent review")
        if unit["material_identity_sha256"] != material_identity(payload, unit):
            errors.append(f"{uid}: proof-comparison material binding is stale")
        if unit["review_input_sha256"] != review_identity(payload, unit):
            errors.append(f"{uid}: proof-comparison findings binding is stale")
        source = presentations.get(unit["source_proof_id"])
        if accepted:
            errors.extend(f"{uid}: {error}" for error in _argument_binding_errors(unit, basis))
            if unit["relationship_basis"] == "not_assessed":
                errors.append(f"{uid}: accepted proof comparison requires an explicit comparison or supported residual basis")
            if unit["proof_scope"] == "whole_proof":
                errors.append(f"{uid}: authoritative whole-proof boundary and endpoint-material binding are not implemented; keep whole-proof review pending")
            if (unit["classification_state"] == "unclassified" or not source
                    or unit["target_selection_state"] != "selected" or unit["proof_scope"] == "unknown"):
                errors.append(f"{uid}: accepted proof comparison requires exact source and selected Lean proof material")
            if unit["uncertainty"]["state"] != "resolved" or unit["uncertainty"]["missing_material"]:
                errors.append(f"{uid}: unresolved proof comparison stays pending")
            if unit["classification_state"] == "classified" and "unknown" in unit["substantive_change_dispositions"].values():
                errors.append(f"{uid}: accepted classified proof needs resolved substantive change dispositions")
            if {t["evidence_ref"] for t in unit["selected_targets"] or []} != {
                    s["source_item_id"] for s in unit["source_scope"]}:
                errors.append(f"{uid}: accepted grouped comparison needs a selected target for every source item")
            errors.extend(f"{uid}: {e}" for e in _decision_errors(review["decision"], kind="proof_relationship",
                identity=review_identity(payload, unit), outcome=relationship, reviewer=review["reviewer"]))
        elif review["state"] == "not_issued" and (review["decision"] is not None or review["reviewer"]):
            errors.append(f"{uid}: unissued proof review cannot name a decision or reviewer")
        elif review["decision"] is not None and review["decision"]["actor_kind"] == "llm":
            errors.extend(f"{uid}: {e}" for e in _decision_errors(review["decision"], kind="proof_relationship",
                identity=review_identity(payload, unit), outcome=relationship, reviewer=review["reviewer"], accepted=False))
        if relationship == "substantively_similar" and any(
                x != "absent" for x in unit["substantive_change_dispositions"].values()):
            errors.append(f"{uid}: similarity requires explicit absence of substantive repair, completion, alternative and mixed changes")
        expected = {"repaired_source_argument": "repair", "completed_source_argument": "completion",
                    "alternative_argument": "alternative_argument", "mixed": "mixed"}.get(relationship)
        if expected and unit["substantive_change_dispositions"][expected] != "present":
            errors.append(f"{uid}: proof relationship lacks its typed substantive finding")
        if relationship in {"repaired_source_argument", "completed_source_argument", "alternative_argument"} and any(
                value == "present" for kind, value in unit["substantive_change_dispositions"].items() if kind != expected):
            errors.append(f"{uid}: multiple substantive change kinds require a mixed relationship")
        if unit["relationship_basis"] == "complete_classification_residual":
            inv = payload["proof_relationship_inventory_review"]
            if (relationship != "substantively_similar" or not accepted or unit["proof_scope"] != "whole_proof"
                    or not inv["complete"] or inv["review_state"] != "accepted"):
                errors.append(f"{uid}: similarity residual requires a complete reviewed whole-proof roster")
        components = unit["mixed_components"]
        if relationship == "mixed" and len(components) < 2:
            errors.append(f"{uid}: mixed relationship needs disjoint typed proof components")
        if relationship != "mixed" and components:
            errors.append(f"{uid}: typed mixed components belong only to a mixed relationship")
        ranges = sorted((c["selector"]["start_byte"], c["selector"]["end_byte_exclusive"]) for c in components)
        if any(a < previous_b for (_, previous_b), (a, _) in zip(ranges, ranges[1:])):
            errors.append(f"{uid}: mixed proof component scopes overlap")
        if source and components:
            a, b = source["selector"]["start_byte"], source["selector"]["end_byte_exclusive"]
            if any(not a <= x < y <= b for x, y in ranges):
                errors.append(f"{uid}: mixed proof component exceeds selected source proof")
            if unit["proof_scope"] == "whole_proof" and (ranges[0][0] != a or ranges[-1][1] != b
                    or any(x != previous_b for (_, previous_b), (x, _) in zip(ranges, ranges[1:]))):
                errors.append(f"{uid}: partial mixed components cannot receive whole-proof coverage")
        for component in components:
            if not _scopes_within(component["source_scope"], unit["source_scope"]):
                errors.append(f"{uid}: mixed proof component exceeds its source-item/atom scope")
    inv = payload["proof_relationship_inventory_review"]
    universe = inv["candidate_universe"]
    if (inv["candidate_universe_state"] == "available") != isinstance(universe, dict):
        errors.append("proof roster availability contradicts the retained candidate universe")
    if inv["candidate_universe_sha256"] != rc.digest(universe) or inv["review_input_sha256"] != inventory_identity(payload):
        errors.append("proof roster identity is stale")
    if universe is None and (inv["complete"] or inv["candidate_dispositions"]):
        errors.append("unavailable proof roster cannot be complete or have candidate dispositions")
    known = universe or {}
    for cid, material in known.items():
        errors.extend(f"{cid}: {e}" for e in _material_record_errors(payload, material))
    if set(inv["candidate_dispositions"]) - set(known):
        errors.append("proof roster disposition has an unknown candidate")
    if inv["review_state"] == "not_issued" and (inv["decision"] is not None or inv["reviewer"]):
        errors.append("unissued proof roster cannot claim a decision or reviewer")
    if inv["complete"]:
        if known or units or presentations or inv["candidate_dispositions"]:
            errors.append("nonempty whole-proof roster acceptance awaits authoritative proof-boundary and endpoint-material binding")
        if (inv["review_state"] != "accepted" or universe is None or inv["selection_rule_ref"] is None
                or set(inv["candidate_dispositions"]) != set(known)):
            errors.append("complete proof roster requires reviewed availability, explicit selection and every candidate disposition")
        if {m["source_proof_id"] for m in known.values() if m["source_proof_id"] is not None} != set(presentations):
            errors.append("complete proof roster must explicitly dispose every retained source-proof presentation")
        errors.extend(_decision_errors(inv["decision"], kind="proof_relationship_inventory",
            identity=inventory_identity(payload), outcome="complete", reviewer=inv["reviewer"]))
        covered = []
        selected_materials = []
        for cid, disposition in inv["candidate_dispositions"].items():
            if cid not in known:
                # Already reported above; malformed unavailable rosters still
                # return errors instead of crashing while checking coverage.
                continue
            uid = disposition["unit_id"]
            if disposition["disposition"] == "unclassified":
                errors.append("complete proof roster cannot contain an unclassified candidate")
            if disposition["disposition"] in {"classified", "not_applicable"}:
                unit = units.get(uid)
                if (unit is None or unit["review"]["state"] != "accepted" or unit["proof_scope"] != "whole_proof"
                        or material_identity(payload, known[cid]) != material_identity(payload, unit)
                        or (unit["classification_state"] == "not_applicable") != (disposition["disposition"] == "not_applicable")):
                    errors.append("classified roster candidate needs exactly one reviewed whole-scope unit at its exact material")
                covered.append(uid)
                selected_materials.append(material_identity(payload, known[cid]))
            elif uid is not None and (uid not in units
                    or material_identity(payload, known[cid]) != material_identity(payload, units[uid])):
                errors.append("excluded roster observation must bind its exact candidate material")
        if len(covered) != len(set(covered)):
            errors.append("proof roster cannot count one unit as multiple candidates")
        if len(selected_materials) != len(set(selected_materials)):
            errors.append("proof roster cannot count duplicate selected comparison material")
        disposed = {d["unit_id"] for d in inv["candidate_dispositions"].values() if d["unit_id"] is not None}
        if disposed != set(units):
            errors.append("complete proof roster must explicitly dispose every proof unit")
    elif inv["review_state"] == "accepted":
        errors.append("accepted complete-roster decision cannot describe an incomplete roster")
    if require_complete and not inv["complete"]:
        errors.append("proof relationship roster remains incomplete")
    return tuple(dict.fromkeys(errors))


def retained_refs(payload):
    """List material pins for a frozen read, without interpreting Lean syntax."""
    refs = []
    for source in payload["source_proof_presentations"].values():
        refs.extend([source["artifact_ref"], source["source_map_ref"]])
    materials = list(payload["proof_relationship_units"].values())
    materials += list((payload["proof_relationship_inventory_review"]["candidate_universe"] or {}).values())
    for unit in materials:
        refs.append(unit["source_map_ref"])
        refs.extend(t["proof_material_ref"]["artifact_ref"] for t in unit["selected_targets"] or [])
        refs.extend(e["artifact_ref"] for e in unit.get("evidence_refs", []))
        if unit.get("documentary_assertion_ref"):
            refs.append(unit["documentary_assertion_ref"]["artifact_ref"])
        review = unit.get("review")
        if review and review["decision"] and review["decision"]["actor_kind"] == "llm":
            issuance_ref = review["decision"]["issuance_ref"]
            refs.extend(issuance_ref[k] for k in ("bundle", "output_receipt"))
            case_refs = issuance_ref.get("independent_case_review", {})
            refs.extend(case_refs.values())

    inv = payload["proof_relationship_inventory_review"]
    refs.extend(e["artifact_ref"] for e in inv["evidence_refs"])
    if inv["selection_rule_ref"]:
        refs.append(inv["selection_rule_ref"]["artifact_ref"])
    return list({(r["path"], r["sha256"]): r for r in refs}.values())


def _source_clause_scope_errors(source_map, scopes):
    errors = []
    for scope in scopes:
        item = source_map["items"].get(scope["source_item_id"])
        atoms = {a["id"] for a in item.get("source_claim_atoms", [])} if item else set()
        if not item or not set(scope["clause_ids"]) <= atoms:
            errors.append("proof source scope has an unknown source item or atom")
        if scope["clause_scope"] == "whole_item" and set(scope["clause_ids"]) != atoms:
            errors.append("whole-item proof scope must include every declared source atom")
    return errors


def _source_scope_errors(folder, source_map, source, snapshot):
    """Resolve one exact proof scope through its existing source-edition owner."""
    from scripts import source_edition_metadata as editions
    from scripts.source_artifact_companion import resolve_paper_source_artifact_path

    errors = []
    if source['source_map_ref']['path'] != f'papers/{folder.name}/audit/paper_statement_map.json':
        errors.append('proof source scope requires its existing statement-map owner')
    if source_map.get('paper') != folder.name:
        errors.append('proof source map belongs to a different paper')
    errors.extend(_source_clause_scope_errors(source_map, source['source_scope']))
    metadata = editions.validate(folder, source_map, file_bytes_override=snapshot)
    if metadata is None:
        repository_root = folder.parent.parent
        canonical_path, path_error = resolve_paper_source_artifact_path(
            folder, source_map.get('source_artifact_path'), repository_root=repository_root)
        if path_error:
            errors.append(f"proof source scope has an invalid canonical source artifact path: {path_error}")
        else:
            raw_path = source_map['source_artifact_path']
            relative = raw_path if Path(raw_path).parts[:1] == ('papers',) else f'papers/{folder.name}/{raw_path}'
            try:
                literal_path = editions.retained_path(repository_root, relative)
            except ValueError as exc:
                errors.append(f"proof source scope needs a literal canonical source artifact: {exc}")
            else:
                if literal_path != canonical_path or (source['artifact_ref'] is not None and source['artifact_ref'] != {
                        'path': canonical_path.relative_to(repository_root).as_posix(),
                        'sha256': source_map['source_artifact_sha256']}):
                    errors.append("source-proof presentation must belong to the map's exact canonical source artifact")
    elif not errors and source['artifact_ref'] is not None:
        scoped_editions = {editions.claim_binding(source_map, scope['source_item_id'])['edition_id']
                          for scope in source['source_scope']}
        if len(scoped_editions) != 1:
            errors.append('source-proof presentation mixes source editions; use separate edition-scoped presentations')
        else:
            edition = next(e for e in metadata['editions'] if e['id'] in scoped_editions)
            if source['artifact_ref'] not in edition['artifact_refs']:
                errors.append('source-proof presentation artifact must belong to its exact scoped source edition')
    return errors


def material_errors(payload, *, repository_root=None, file_bytes_override=None, require_complete=False, basis=None):
    """Check exact retained source/map/proof bytes; issue no mathematical review."""
    from scripts import source_edition_metadata as editions

    errors = list(rc.shape_errors(payload))
    if errors or payload.get("schema") != 3:
        return tuple(errors)
    errors.extend(record_errors(payload, require_complete=require_complete, basis=basis))
    root = Path(repository_root or rc.ROOT).resolve()
    folder = root / "papers" / payload["paper"]
    captured = {}
    def raw_ref(ref, allowed_shared=()):
        relative = Path(ref["path"])
        if any((root / Path(*relative.parts[:i])).is_symlink() for i in range(1, len(relative.parts) + 1)):
            raise rc.ClassificationError("proof material needs literal retained artifacts, not symlinks")
        path = rc.retained_material_path(root, ref["path"])
        if (not path.is_relative_to(folder.resolve())
                and (ref["path"], ref["sha256"]) not in allowed_shared):
            raise rc.ClassificationError("proof material belongs to a different paper")
        if path not in captured:
            captured[path] = rc.retained_material_bytes(path, file_bytes_override)
        raw = captured[path]
        if hashlib.sha256(raw).hexdigest() != ref["sha256"]:
            raise rc.ClassificationError("proof material artifact changed")
        return raw
    def evidence(ref, allowed_shared=()):
        raw = raw_ref(ref["artifact_ref"], allowed_shared)
        selector = ref["selector"]
        if selector["kind"] == "byte_span":
            return _span_errors(raw, selector)
        node = json.loads(raw)
        for part in selector["origin_pointer"].split("/")[1:]:
            part = part.replace("~1", "/").replace("~0", "~")
            node = node[int(part)] if isinstance(node, list) else node[part]
        return []
    try:
        materials = list(payload["proof_relationship_units"].values())
        materials += list((payload["proof_relationship_inventory_review"]["candidate_universe"] or {}).values())
        # Retained historical presentations also authenticate their own bytes;
        # an unused presentation must not bypass the scoped-edition check.
        materials += [{"source_map_ref": source["source_map_ref"], "source_scope": source["source_scope"],
                       "source_proof_id": sid, "selected_targets": []}
                      for sid, source in payload["source_proof_presentations"].items()]
        for unit in materials:
            allowed_shared = set()
            review = unit.get("review")
            if review and review["decision"] and review["decision"]["actor_kind"] == "llm":
                uid = next(uid for uid, row in payload["proof_relationship_units"].items() if row is unit)
                resolved = _managed_review_resolution(payload, uid, root)
                # Only declaration-source artifacts reached by the selected
                # native attachment can supply shared-library proof evidence.
                allowed_shared = {(d["source_artifact_ref"]["path"], d["source_artifact_ref"]["sha256"])
                    for argument in resolved["bundle"]["judge_visible_input"]["argument_materials"]
                    for d in argument["declaration_sources"]}
            source_map = json.loads(raw_ref(unit["source_map_ref"]))
            for path in editions.input_paths(folder, source_map):
                if path not in captured:
                    captured[path] = rc.retained_material_bytes(path, file_bytes_override)
            source = payload["source_proof_presentations"].get(unit["source_proof_id"])
            errors.extend(_source_scope_errors(folder, source_map,
                {**unit, 'artifact_ref': source['artifact_ref'] if source else None}, captured))
            if source:
                raw = raw_ref(source["artifact_ref"])
                errors.extend(_span_errors(raw, source["selector"]))
                for component in unit.get("mixed_components", []):
                    errors.extend(_span_errors(raw, component["selector"]))
            for component in unit.get("mixed_components", []):
                errors.extend(_source_clause_scope_errors(source_map, component["source_scope"]))
            for target in unit["selected_targets"] or []:
                errors.extend(evidence(target["proof_material_ref"]))
            for ref in unit.get("evidence_refs", []):
                errors.extend(evidence(ref, allowed_shared))
            pin = unit.get("documentary_assertion_ref")
            if pin is not None:
                from scripts import report_json_projection as report
                record = rc._object_from_bytes(raw_ref(pin["artifact_ref"]), root / pin["artifact_ref"]["path"])
                problems = report.pending_snapshot_errors(folder, record, captured=file_bytes_override)
                errors.extend("documentary proof report: " + problem for problem in problems)
                parts = pin["selector"]["origin_pointer"].split("/")
                if (pin["artifact_ref"]["path"] != f"papers/{payload['paper']}/{report.PENDING_SECTION_RECORD_PATH}"
                        or len(parts) != 6 or parts[1] != "sections" or parts[3] != "references"
                        or parts[5] != "reported_proof_relationship"):
                    errors.append("documentary proof link must identify the existing report relationship owner")
                else:
                    assertion = record["sections"][int(parts[2])]["references"][int(parts[4])][parts[5]]
                    if (record["paper"] != payload["paper"] or record["navigation"]["source_map_ref"]["sha256"] != unit["source_map_ref"]["sha256"]
                            or assertion["source_scope"] != unit["source_scope"]):
                        errors.append("documentary proof link belongs to different source scope")
        inv = payload["proof_relationship_inventory_review"]
        for ref in inv["evidence_refs"] + ([inv["selection_rule_ref"]] if inv["selection_rule_ref"] is not None else []):
            errors.extend(evidence(ref))
        for path, raw in captured.items():
            if raw != rc.retained_material_bytes(path, file_bytes_override):
                errors.append("proof material changed during validation")
    except (OSError, KeyError, IndexError, TypeError, ValueError) as exc:
        errors.append("proof relationship material: " + str(exc))
    return tuple(dict.fromkeys(errors))

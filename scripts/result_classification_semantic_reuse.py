"""Candidate ordinary classification-owner additions, not an alternate release.

The complete retained predecessor remains an immutable input. Fresh reader and
inventory records come from write_pending_record. A mechanically composed
decision has its own typed origin and references the original unchanged opinion;
it never repins or impersonates an original LLM receipt.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path

from scripts import result_classification as rc
from scripts import result_classification_v2 as v2
from scripts import judge_issuance as issuance
from scripts import result_proof_relationship as proof_owner
from scripts.closeout_content_store import validate_retained_manifest
from scripts.current_closeout.realization import _contract_index
from scripts.lean_import_closure import (
    lean_import_closure_payload_sha256, validated_lean_import_closure_receipt_payload,
)
from scripts.lean_signature_manifest import semantic_signature_sha256s_from_inventory

from scripts.source_record_semantic_reuse import read_native_comparison_semantic_pair as read_pair, require

ENGINE_ROOT = Path(__file__).resolve().parents[1]
RULE = "verified-native-comparison-composition-v1"
MIXED_RULE = "verified-native-comparison-composition-v2"
# Exact mandatory semantic controls: arbitrary nonempty ref lists are insufficient.
CONTROL_PATHS = (
    "config/result_classification_policy.json", "config/result_classification_v2.schema.json",
    "config/result_classification_v3.schema.json", "scripts/result_classification.py",
    "scripts/classification_rules.py",
    "scripts/result_classification_v2.py", "scripts/source_record_semantic_reuse.py",
    "scripts/result_classification_semantic_reuse.py",
    "scripts/current_closeout/realization.py", "scripts/current_closeout/lean_review_graph.py",
    "scripts/lean_signature_manifest.py", "scripts/lean_import_closure.py",
    "scripts/foundation_registry.py", "scripts/closeout_content_store.py",
    "scripts/authenticated_manifest_store.py", "scripts/retained_artifact_bytes.py", "scripts/semantic_reuse_authority.py",
    "scripts/portable_evidence_identity.py", "scripts/lean_declaration_graph_producer.py",
    "scripts/lean_review_surface.py", "scripts/lean_process_diagnostics.py", "scripts/tomllib_compat.py",
    "scripts/lean_signature_manifest_helper.lean", "AppliedModelingLib/Audit/DeclarationGraph.lean",
    "AppliedModelingLib/Audit/SignatureManifest.lean", "lean-toolchain", "lake-manifest.json")


def control_source_path(relative):
    """Resolve actual imported engine code, independently of a paper checkout."""
    if relative.startswith("scripts/") and relative.endswith(".py"):
        from importlib.util import find_spec
        spec = find_spec(relative[:-3].replace("/", "."))
        require(spec is not None and spec.origin is not None, "semantic control source unavailable")
        return Path(spec.origin)
    return ENGINE_ROOT / relative


def validate_controls(root, control_refs):
    require(len(control_refs) == len(CONTROL_PATHS)
        and {ref["path"] for ref in control_refs} == set(CONTROL_PATHS),
        "mandatory comparison semantic controls missing or duplicated")
    for ref in control_refs:
        path = control_source_path(ref["path"])
        require(hashlib.sha256(path.read_bytes()).hexdigest() == ref["sha256"],
            "retained artifact changed: " + ref["path"])


def control_manifest_relative_path(control_refs):
    return "audit/retained-engine-control-manifests/" + rc.digest(control_refs) + ".json"


def validate_recorded_controls(root, control_refs):
    """Corroborate recorded code membership, never old execution or mathematics.

    Policy/schema/build controls remain live-byte exact. Changed implementation
    controls need one whole normal engine manifest anchored in registered history.
    Fresh emission always uses validate_controls, never this replay route.
    """
    from scripts import check_formalization_engine_revision as engine
    paths = {r["path"] for r in control_refs}
    # Existing recorded compositions predate the shared rules module. Their
    # retained engine manifest still authenticates the earlier control set.
    recorded_sets = (set(CONTROL_PATHS), set(CONTROL_PATHS) - {"scripts/classification_rules.py"})
    previous_controls = paths == recorded_sets[1]
    require(paths in recorded_sets and len(control_refs) == len(paths)
        and all(set(r) == {"path", "sha256"} and rc.SHA.fullmatch(r["sha256"]) for r in control_refs),
        "mandatory recorded comparison controls missing, duplicated or malformed")
    code = [r for r in control_refs if engine.is_engine_source_path(r["path"])]
    for ref in control_refs:
        if ref not in code:
            path = control_source_path(ref["path"])
            if (ref["path"] in {"config/result_classification_v2.schema.json",
                                "config/result_classification_v3.schema.json"}
                    and hashlib.sha256(path.read_bytes()).hexdigest() != ref["sha256"]):
                from scripts.retained_artifact_bytes import read_historical_artifact
                read_historical_artifact(root, ref)
            else:
                require(hashlib.sha256(path.read_bytes()).hexdigest() == ref["sha256"],
                    "recorded non-engine control changed: " + ref["path"])
    if not previous_controls and all(hashlib.sha256(control_source_path(r["path"]).read_bytes()).hexdigest() == r["sha256"] for r in code):
        return
    relative = Path(control_manifest_relative_path(control_refs))
    require(not any(root.joinpath(*relative.parts[:i]).is_symlink() for i in range(1, len(relative.parts) + 1)),
        "recorded engine control manifest must be a literal file")
    path = root / relative
    manifest = rc._object_from_bytes(path.read_bytes(), path)
    require(set(manifest) == {"schema", "boundary", "files"}
        and type(manifest["schema"]) is int and manifest["schema"] == engine.ENGINE_DIGEST_SCHEMA
        and manifest["boundary"] == engine.BOUNDARY_ID and isinstance(manifest["files"], list)
        and bool(manifest["files"]), "invalid normal engine digest material")
    rows = manifest["files"]
    require(all(set(row) == {"path", "mode", "sha256", "size"}
        and engine.is_engine_source_path(row["path"]) and row["mode"] in {"100644", "100755"}
        and rc.SHA.fullmatch(row["sha256"]) and type(row["size"]) is int and row["size"] >= 0 for row in rows)
        and [r["path"] for r in rows] == sorted({r["path"] for r in rows}),
        "normal engine manifest rows are malformed, duplicated or unordered")
    # Same material and same digest implementation as engine_tree_digest.
    digest = engine._canonical_digest(manifest)
    ledger = engine.validated_runtime_engine_revision_ledger(ENGINE_ROOT)
    require(any(r["engine_tree_sha256"] == digest for r in ledger["revisions"]),
        "recorded engine manifest is not a registered engine")
    index = {row["path"]: row for row in rows}
    require(not previous_controls or "scripts/classification_rules.py" not in index,
        "recorded controls omit the shared classification rules used by their engine")
    require(all(r["path"] in index and index[r["path"]]["sha256"] == r["sha256"] for r in code),
        "recorded control is not in the registered engine manifest")


def composition_record(root, predecessor_ref, basis, pairs, *, current_context, control_refs):
    """Fresh v1 emission retains the exact live-control requirement."""
    return _composition_record_v1(root, predecessor_ref, basis, pairs,
        current_context=current_context, control_refs=control_refs)


def mixed_composition_record(root, predecessor_ref, basis, pairs, *, current_context, control_refs):
    """Compose reviewed results; a null pair requests exact-evidence reuse."""
    return _mixed_composition_record(root, predecessor_ref, basis, pairs,
        current_context=current_context, control_refs=control_refs)


def retained_native_closure(root, paper, manifest, graph, locator_refs=()):
    from scripts.retained_artifact_bytes import durable_artifact_path

    for ref in locator_refs:
        durable_artifact_path(ref["path"])
    retained = validate_retained_manifest(root, paper, manifest)
    refs = (list(locator_refs) if locator_refs else
            [r for r in retained["objects"] if r["kind"] == "lean_import_closure_projection"])
    canonical = f"papers/{paper}/audit/LEAN_IMPORT_CLOSURE_RECEIPT.json"
    for index, ref in enumerate(refs):
        if ref["path"] == canonical:
            digest = ref["sha256"]
            durable = f"papers/{paper}/audit/obligation_evidence/lean_import_closure_receipts/sha256/{digest[:2]}/{digest}.json"
            replacement = {"path": durable, "sha256": digest}
            validated_lean_import_closure_receipt_payload(read_ref(root, replacement), paper=paper)
            refs[index] = replacement
    refs = list({r["sha256"]: r for r in refs}.values())
    matches = [r for r in refs if lean_import_closure_payload_sha256(
        read_ref(root, {k: r[k] for k in ("path", "sha256")})["lean_import_closure"])
        == graph["graph_request"]["lean_import_closure_sha256"]]
    if not matches and not locator_refs:
        path = Path("papers") / paper / "audit/LEAN_IMPORT_CLOSURE_RECEIPT.json"
        require(not path.is_absolute() and ".." not in path.parts and not any(
            root.joinpath(*path.parts[:i]).is_symlink() for i in range(1, len(path.parts) + 1)),
            "closure receipt is not a literal repository path")
        receipt_path = root / path
        if receipt_path.is_file():
            raw = receipt_path.read_bytes()
            receipt = validated_lean_import_closure_receipt_payload(
                rc._object_from_bytes(raw, receipt_path), paper=paper)
            if receipt["lean_import_closure_sha256"] == graph["graph_request"]["lean_import_closure_sha256"]:
                digest = hashlib.sha256(raw).hexdigest()
                durable = Path("papers") / paper / "audit/obligation_evidence/lean_import_closure_receipts/sha256" / digest[:2] / (digest + ".json")
                ref = {"path": durable.as_posix(), "sha256": digest}
                if (root / durable).is_file():
                    require(read_ref(root, ref, json_value=False) == raw, "retained closure receipt bytes changed")
                    matches.append(ref)
    require(len(matches) == 1, "exact request-bound native closure is unavailable")
    return {k: matches[0][k] for k in ("path", "sha256")}



def read_ref(root, ref, *, json_value=True, historical=False):
    require(set(ref) in ({"path", "sha256"}, {"path", "sha256", "byte_length"}) and rc.SHA.fullmatch(ref["sha256"]), "invalid literal artifact ref")
    rel = Path(ref["path"])
    require(not rel.is_absolute() and ".." not in rel.parts and not any(
        (root.joinpath(*rel.parts[:i])).is_symlink() for i in range(1, len(rel.parts) + 1)),
        "artifact is not a literal repository path")
    path = root / rel
    if historical:
        from scripts.retained_artifact_bytes import read_historical_artifact
        raw = read_historical_artifact(root, ref)
    else:
        raw = path.read_bytes()
    require(("byte_length" not in ref or len(raw) == ref["byte_length"])
        and hashlib.sha256(raw).hexdigest() == ref["sha256"], "retained artifact changed: " + str(rel))
    return rc._object_from_bytes(raw, path) if json_value else raw


def proof_scoped(component):
    return any(d["scope"] == "proof" or d["kind"] == "proof" or "proof_change" in d
        for facts in [component["facts"], *[f["facts"] for f in component["additional_findings"]]]
        for d in facts["material_differences"])


def unchanged_source_context(old, new):
    # Exclude only compact transitive and realization identities. No assumption,
    # premise, source clause, target projection or opinion is inferred or erased.
    return {k: value for k, value in old.items() if k not in {"material_dependencies_sha256", "proof_evidence"}} == {
        k: value for k, value in new.items() if k not in {"material_dependencies_sha256", "proof_evidence"}}


def require_supported_evidence_context(visible):
    require(not visible.get("lean_evidence_context"),
        "selected material evidence endpoints need their own full native capture; carry unavailable")


def native_bindings_for_components(root, predecessor_ref, basis, *, current_context, component_ids, control_refs, pair_refs):
    """Independently recover bindings from original issuance and current owner.

The first bounded route supports original managed whole-result opinions. Human
and explicit legacy origins retain their own contracts and are refused here;
they are never upgraded by assigning invented managed provenance.
"""
    old = read_ref(root, predecessor_ref)
    current = (rc.current_reporting_basis(root / "papers" / basis.paper, context=current_context)
               if basis.reporting_only else rc.current_basis(root / "papers" / basis.paper, context=current_context))
    require(current.authenticated and current.items == basis.items, "current native basis/context differs")
    snapshot = current_context.v11_lean_review_graph_snapshot
    require(snapshot is not None and snapshot.raw_bytes is not None, "current native graph bytes unavailable")
    current_graph_ref = {"path": snapshot.path.relative_to(root).as_posix(),
        "sha256": hashlib.sha256(snapshot.raw_bytes).hexdigest()}
    current_graph = json.loads(snapshot.raw_bytes)
    manifest_path = root / "papers" / basis.paper / "audit/retained_closeout_evidence.json"
    current_manifest = rc._object_from_bytes(manifest_path.read_bytes(), manifest_path)
    current_signatures = semantic_signature_sha256s_from_inventory(current_graph["inventory"])
    result = {}
    for cid in component_ids:
        component = old["components"][cid]
        decision = component["review"]["decision"]
        require(decision["actor_kind"] == "llm", "mechanical composition requires an original managed comparison")
        run = issuance.validate_issuance_ref(root, decision["issuance_ref"],
            expected_lane="result_relationship", expected_judgment_kind="result_relationship",
            expected_subject_scope_sha256=v2.decision_scope_identity(old["paper"], "result_relationship", cid),
            expected_material_identity_sha256=v2.component_material_identity(component),
            expected_visible_input_sha256=decision["visible_input_sha256"],
            expected_comparison_identity_sha256=v2.comparison_identity(component),
            expected_outcome=v2.component_labels(old, component))
        bundle = run["bundle"]
        visible = bundle["judge_visible_input"]
        require_supported_evidence_context(visible)
        v2.validate_managed_comparison_input(visible, bundle["assessment_binding"], repository_root=root)
        sid = component["evidence_ref"]
        previous, new = old["evidence_items"][sid], v2.evidence_item(basis.items[sid])
        require(visible["comparison_subject"]["comparison_input_sha256"] == component["comparison_input_sha256"],
                "original managed material differs from accepted component")
        # Original policy is material, and current policy bytes must be exact.
        read_ref(root, visible["policy_ref"], json_value=False)
        require(visible["policy_ref"]["sha256"] == hashlib.sha256(rc.policy_path(old["policy_version"]).read_bytes()).hexdigest(),
                "comparison semantic policy changed")
        _, graph_bytes = v2._comparison_artifact_bytes(root, visible["predecessor_ref"].get("commit_oid"), visible["native_graph_ref"])
        old_graph = json.loads(graph_bytes)
        old_signatures = semantic_signature_sha256s_from_inventory(old_graph["inventory"])
        _, manifest_bytes = v2._comparison_artifact_bytes(root, visible["predecessor_ref"].get("commit_oid"), visible["retention_manifest_ref"])
        pair = read_ref(root, pair_refs[cid])
        current_side = pair["current"]
        current_links = read_ref(root, current_side["profile_links_ref"])
        current_profiles = [p for p in current_links["profiles"]
            if p["profile_label"] == current_side["profile_label"]]
        require(len(current_profiles) == 1, "generation source locator is ambiguous")
        current_locator = current_profiles[0]["original_request_bound_closure_wrapper_ref"]
        current_closure_ref = retained_native_closure(root, basis.paper, current_manifest, current_graph,
            (current_locator,))
        side = pair["old"]
        links = read_ref(root, side["profile_links_ref"])
        profile = [p for p in links["profiles"] if p["profile_label"] == side["profile_label"]]
        require(len(profile) == 1, "generation source locator is ambiguous")
        locator = profile[0]["original_request_bound_closure_wrapper_ref"]
        old_closure_ref = retained_native_closure(root, basis.paper, json.loads(manifest_bytes), old_graph, (locator,))
        bindings = {}
        for role, item, graph_ref, signatures in (
                ("old", previous, visible["native_graph_ref"], old_signatures),
                ("current", new, current_graph_ref, current_signatures)):
            native = item["proof_evidence"]["realization_record"]
            declaration = native["spec_declaration"]
            graph = old_graph if role == "old" else current_graph
            contracts, errors = _contract_index(graph["inventory"]["semantic_contracts"])
            require(not errors, "native proof/assumption contracts are invalid")
            contract = contracts.get((declaration, native["evidence_declaration"], native["evidence_mode"]))
            require(contract is not None and contract["evidence_axiom_closure"] == item["proof_evidence"]["axiom_closure"],
                "native checked proof assumption boundary differs from result evidence")
            bindings[role] = {"paper": old["paper"], "source_item_id": sid,
                "evidence_item_sha256": rc.digest(item), "declaration": declaration,
                "compact_signature_sha256": signatures[declaration],
                "native_graph_ref": graph_ref,
                "native_closure_ref": old_closure_ref if role == "old" else current_closure_ref,
                "semantic_dependency_modules": graph["graph_request"]["semantic_manifest_modules"],
                "proof_contract": dict(contract),
                "evidence_declaration": native["evidence_declaration"],
                "evidence_signature_sha256": signatures.get(native["evidence_declaration"]),
                "native_closure_environment_sha256": native["closure_environment_sha256"],
                "source_bundle_sha256": item["source_bundle_sha256"],
                "governing_context_sha256": item["governing_context_sha256"],
                "comparison_policy_sha256": old["policy_sha256"],
                "comparison_protocol": decision["protocol"], "controls_sha256": rc.digest(control_refs)}
        result[cid] = bindings
    return result


def _validated_carries(root, old, predecessor_ref, basis, pairs, *, current_context, control_refs):
    """The shared unchanged-source/full-native-pair carry boundary, with original issuance."""
    # A wholly pending successor transports no opinion and therefore has no
    # native pair to bind.  Do not require a closure merely because a prior
    # record existed: closures authenticate a carried comparison, not its
    # retained historical context.
    paired = {cid: ref for cid, ref in pairs.items() if ref is not None}
    exact_protocol = None
    if len(paired) != len(pairs):
        protocol = rc._object_from_bytes(
            (ENGINE_ROOT / "config/formalization_audit_protocol.json").read_bytes(),
            ENGINE_ROOT / "config/formalization_audit_protocol.json")
        exact_protocol = protocol.get("result_comparison_exact_reuse")
        require(exact_protocol == {"version": "exact-statement-evidence-v1", "requires": [
            "authenticated_current_evidence_item_exact_match", "original_managed_issuance_and_policy",
            "no_proof_scoped_findings", "no_separately_selected_lean_evidence"],
            "grants": "unchanged_result_opinion_only"}, "exact comparison reuse protocol differs")
        folder = root / "papers" / basis.paper
        current_basis = (rc.current_reporting_basis(folder, context=current_context)
                         if basis.reporting_only else rc.current_basis(folder, context=current_context))
        require(current_basis.authenticated and current_basis.paper == basis.paper
            and current_basis.items == basis.items,
            "current native basis/context differs")
    native_bindings = ({} if not paired else native_bindings_for_components(
        root, predecessor_ref, basis, current_context=current_context,
        component_ids=sorted(paired), control_refs=control_refs, pair_refs=paired))
    new_evidence = {sid: v2.evidence_item(item) for sid, item in basis.items.items()}
    carried = {}
    for cid, pair_ref in sorted(pairs.items()):
        component = old["components"][cid]
        sid = component["evidence_ref"]
        previous, current = old["evidence_items"][sid], new_evidence[sid]
        require(component["review"]["state"] == "accepted" and component["source_item_id"] == sid
            and component["scope"] == {"kind": "whole", "target_selector": "whole"}
            and component["source_claim_atom_ids"] == previous["source_claim_atom_ids"],
            "composition needs an accepted whole-result opinion")
        require(unchanged_source_context(previous, current), "source, target, premise/scope/context/opinion changed")
        require(all(previous["proof_evidence"][key] == current["proof_evidence"][key]
            for key in ("relation", "coverage", "axiom_closure")), "proof boundary changed")
        scoped = proof_scoped(component)
        if pair_ref is None:
            # Complete evidence equality is stronger than a reconstructed
            # semantic pair for statement-only findings.  The original
            # issuance is still authenticated below; proof-specific judgments
            # and extra selected Lean evidence require their ordinary route.
            require(previous == current, "exact carry needs identical complete evidence")
            require(not scoped, "proof-scoped findings need a full native pair")
            decision = component["review"]["decision"]
            require(decision["actor_kind"] == "llm", "exact carry needs an original managed comparison")
            bundle = read_ref(root, decision["issuance_ref"]["bundle"])
            visible = bundle["judge_visible_input"]
            require_supported_evidence_context(visible)
            read_ref(root, visible["policy_ref"], json_value=False)
            require(visible["policy_ref"]["sha256"] == hashlib.sha256(rc.policy_path(old["policy_version"]).read_bytes()).hexdigest(),
                "comparison semantic policy changed")
            carried[cid] = {"pair_ref": None, "native_bindings": None,
                "old_comparison_identity_sha256": v2.comparison_identity(component),
                "original_decision_sha256": rc.digest(decision),
                "full_identity": {"kind": "exact_evidence_item", "sha256": rc.digest(current),
                    "protocol_sha256": rc.digest(exact_protocol)}}
            continue
        bindings = native_bindings[cid]
        require(bindings["old"]["proof_contract"] == bindings["current"]["proof_contract"],
            "native proof premise/assumption boundary changed")
        require(bindings["old"]["evidence_item_sha256"] == rc.digest(previous)
            and bindings["current"]["evidence_item_sha256"] == rc.digest(current)
            and bindings["old"]["paper"] == bindings["current"]["paper"] == old["paper"]
            and bindings["old"]["source_item_id"] == bindings["current"]["source_item_id"] == sid,
            "independently reconstructed native pair binding differs")
        require(bindings["old"]["controls_sha256"] == bindings["current"]["controls_sha256"]
            == rc.digest(control_refs), "comparison validator/protocol controls changed")
        full = read_pair(root, pair_ref, expected_old_binding=bindings["old"],
            expected_current_binding=bindings["current"], proof_scoped=scoped,
            read_ref=lambda ref, **kwargs: read_ref(root, ref, **kwargs))
        carried[cid] = {"pair_ref": copy.deepcopy(pair_ref), "native_bindings": copy.deepcopy(bindings),
            "old_comparison_identity_sha256": v2.comparison_identity(component),
            "original_decision_sha256": rc.digest(component["review"]["decision"]),
            "full_identity": full}
    # Revalidate exactly the opinions being transported.  With no transport,
    # the predecessor's old composition is documentary history only; asking
    # its issuer to reauthenticate that composition against today's basis
    # would turn an otherwise wholly pending successor into a hidden carry.
    # Historical reader and inventory likewise receive no new credit here.
    if pairs:
        issuance_problems = v2.issuance_errors(
            old, repository_root=root, _retained_component_ids=tuple(sorted(pairs)))
        require(not issuance_problems,
                "original transported issuance is invalid: " + "; ".join(issuance_problems))
    return new_evidence, carried


def _composition_record_v1(root, predecessor_ref, basis, pairs, *, current_context, control_refs, _recorded_controls=False):
    """Issue the bounded record only after every requested full pair validates.

    Native bindings are independently reconstructed by the ordinary native-input
    owner, not copied out of a pair. They bind complete evidence items, graph and
closure refs, original/current native compact pins, root declaration and review
protocol/context controls. The reader below reconstructs them again.
"""
    old = read_ref(root, predecessor_ref, historical=_recorded_controls)
    require(old.get("schema") in (2, 3) and old["state"] in {"accepted", "pending"},
        "accepted or pending retained predecessor required")
    require(not v2.consistency_errors(old, require_complete=old["state"] == "accepted",
        _retained_predecessor=True), "retained predecessor is internally invalid")
    require(basis.authenticated and basis.paper == old["paper"], "current native basis unavailable")
    require(old["schema"] == 2 or proof_owner.is_result_only_record(old),
        "populated proof-lane successor needs its own normal owner")
    require(set(old["evidence_items"]) == set(basis.items), "source roster changed")
    require(set(pairs) <= set(old["components"]), "unknown component in full pair roster")
    require(all(set(event["component_ids"]) <= set(pairs) for event in old["history"]),
        "history scopes outside the carried roster need an owning successor")
    (validate_recorded_controls if _recorded_controls else validate_controls)(root, control_refs)
    new_evidence, carried = _validated_carries(root, old, predecessor_ref, basis, pairs,
        current_context=current_context, control_refs=control_refs)
    return {"schema": 1, "artifact_kind": "native_classification_composition", "producer_rule": RULE,
        "acceptance_credential": False, "paper": old["paper"], "predecessor_ref": copy.deepcopy(predecessor_ref),
        "current_evidence_sha256": rc.digest(new_evidence), "control_refs": copy.deepcopy(control_refs),
        "carried_components": carried,
        "pending_source_items": sorted(set(new_evidence) - {old["components"][cid]["evidence_ref"] for cid in carried})}


def _prepare_successor_v1(root, composition_ref, basis, *, current_context):
    """Return a genuine new pending record; preserve complete predecessor bytes.

No mathematical adoption. Validated transport preserves existing component
authority; absent/changed items have no active component and remain pending.
Issued readers/inventories/supplement judgments remain in the whole predecessor.
"""
    record = read_ref(root, composition_ref)
    require(set(record) == {"schema", "artifact_kind", "producer_rule", "acceptance_credential", "paper",
        "predecessor_ref", "current_evidence_sha256", "control_refs", "carried_components", "pending_source_items"},
        "composition record has missing or unknown fields")
    rebuilt = _composition_record_v1(root, record["predecessor_ref"], basis,
        {cid: row["pair_ref"] for cid, row in record["carried_components"].items()},
        current_context=current_context, control_refs=record["control_refs"], _recorded_controls=True)
    require(record == rebuilt, "composition record does not replay through its owner")
    old = read_ref(root, record["predecessor_ref"], historical=True)
    result = v2.write_pending_record(basis, policy_version=old["policy_version"])
    if old["schema"] == 3:
        result = proof_owner.upgrade_v2(result)
        # The existing ordinary empty/unissued proof lane remains exactly empty.
        for key in proof_owner.FIELDS:
            require(result[key] == old[key], "empty proof-lane contract changed")
    result["history"] = copy.deepcopy(old["history"])
    require(result["policy_sha256"] == old["policy_sha256"], "comparison decision policy changed")
    result["semantic_reuse_composition_ref"] = copy.deepcopy(composition_ref)
    for cid in record["carried_components"]:
        component = copy.deepcopy(old["components"][cid])
        component["comparison_input_sha256"] = rc.digest(v2.semantic_input(result["evidence_items"][component["evidence_ref"]]))
        identity = v2.comparison_identity(component)
        labels = v2.component_labels(result, component)
        require(labels == v2.component_labels(old, old["components"][cid]), "composition changed comparison outcome")
        component["review"].update(reviewer=RULE, facts_sha256=identity,
            decision=v2.decision("result_relationship", "mechanical", RULE, identity, labels,
                rc.digest(old["components"][cid]["review"]["decision"])))
        # Facts, public prose, grades, uncertainty and original decisions in the
        # retained predecessor remain exact; no fresh LLM issuance is claimed.
        result["components"][cid] = component
    for row in old["report_rows"]:
        ids = [cid for cid in row["component_ids"] if cid in result["components"]]
        if ids:
            require("presentation" not in row, "edition replacement row needs its owning presentation successor")
            result["report_rows"].append({"result": row["result"], "component_ids": ids})
    result["presentation_review"]["display_sha256"] = rc.digest(v2.display_rows(result))
    require(result["state"] == result["presentation_review"]["state"] == "pending"
        and result["presentation_review"]["origin"] == "not_issued"
        and result["supplement_inventory_review"]["decision"] is None,
        "new reader/inventory must be genuinely unissued")
    return result


def _composition_errors_v1(payload, *, root, basis, current_context):
    """Mandatory normal validation hook for mechanical comparison decisions.

Reconstruct expected transport and compare every active mechanical component.
Other new actual comparisons may subsequently fill pending slots, but cannot
change a carried component without its ordinary independent successor review.
"""
    mechanical = {cid for cid, component in payload["components"].items()
        if component["review"]["decision"]["actor_kind"] == "mechanical"}
    ref = payload.get("semantic_reuse_composition_ref")
    if not ref:
        return ("mechanical comparison needs its owning composition record",) if mechanical else ()
    try:
        expected = prepare_successor(root, ref, basis, current_context=current_context)
        require(mechanical == set(expected["components"]), "mechanical comparison roster differs from composition")
        require(payload["evidence_items"] == expected["evidence_items"], "composition current native evidence changed")
        for cid in mechanical:
            require(payload["components"][cid] == expected["components"][cid], "mechanically carried comparison changed")
        return ()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return ("classification semantic composition: " + str(exc),)


def _mixed_composition_record(root, predecessor_ref, basis, pairs, *, current_context, control_refs, _recorded_controls=False):
    """Bind a total unchanged-carry/current-pending partition; issue no new review."""
    old = read_ref(root, predecessor_ref, historical=_recorded_controls)
    require(old.get("schema") in (2, 3) and old["state"] in {"accepted", "pending"},
        "accepted or pending retained predecessor required")
    require(not v2.consistency_errors(old, require_complete=old["state"] == "accepted",
        _retained_predecessor=True), "retained predecessor is internally invalid")
    require(basis.authenticated and basis.paper == old["paper"], "current native basis unavailable")
    require(old["schema"] == 2 or proof_owner.is_result_only_record(old),
        "populated proof-lane successor needs its own normal owner")
    require(not old["supplements"], "supplement claims need their own normal successor")
    require(set(old["evidence_items"]) <= set(basis.items), "source roster removed existing items")
    for sid, item in old["evidence_items"].items():
        require(item["source_claim_atom_ids"] == basis.items[sid]["source_claim_atom_ids"],
            "mixed successor needs unchanged source-item atom scopes")
    require(set(pairs) <= set(old["components"]), "unknown component in full pair roster")
    for component in old["components"].values():
        sid = component["source_item_id"]
        require(component["evidence_ref"] == sid and sid in basis.items
            and component["scope"] == {"kind": "whole", "target_selector": "whole"}
            and component["source_claim_atom_ids"] == old["evidence_items"][sid]["source_claim_atom_ids"]
            == basis.items[sid]["source_claim_atom_ids"],
            "mixed successor needs unchanged whole source-item/atom scope")
    require(all(set(event["component_ids"]) <= set(old["components"]) for event in old["history"]),
        "history scopes outside the total component partition")
    (validate_recorded_controls if _recorded_controls else validate_controls)(root, control_refs)
    evidence, carried = _validated_carries(root, old, predecessor_ref, basis, pairs,
        current_context=current_context, control_refs=control_refs)
    return {"schema": 2, "artifact_kind": "native_classification_composition",
        "producer_rule": MIXED_RULE, "acceptance_credential": False, "paper": old["paper"],
        "predecessor_ref": copy.deepcopy(predecessor_ref), "current_evidence_sha256": rc.digest(evidence),
        "control_refs": copy.deepcopy(control_refs), "carried_components": carried,
        "pending_component_ids": sorted(set(old["components"]) - set(carried)),
        "pending_source_items": sorted(set(evidence) - {old["components"][cid]["evidence_ref"] for cid in carried})}


def prepare_successor(root, composition_ref, basis, *, current_context):
    record = read_ref(root, composition_ref)
    if record.get("producer_rule") != MIXED_RULE:
        return _prepare_successor_v1(root, composition_ref, basis, current_context=current_context)
    require(set(record) == {"schema", "artifact_kind", "producer_rule", "acceptance_credential", "paper",
        "predecessor_ref", "current_evidence_sha256", "control_refs", "carried_components",
        "pending_component_ids", "pending_source_items"}, "mixed composition has missing or unknown fields")
    rebuilt = _mixed_composition_record(root, record["predecessor_ref"], basis,
        {cid: row["pair_ref"] for cid, row in record["carried_components"].items()},
        current_context=current_context, control_refs=record["control_refs"], _recorded_controls=True)
    require(record == rebuilt, "mixed composition does not replay through its owner")
    old = read_ref(root, record["predecessor_ref"], historical=True)
    result = v2.write_pending_record(basis, policy_version=old["policy_version"])
    if old["schema"] == 3:
        result = proof_owner.upgrade_v2(result)
        for key in proof_owner.FIELDS:
            require(result[key] == old[key], "empty proof-lane contract changed")
    require(result["policy_sha256"] == old["policy_sha256"], "comparison decision policy changed")
    result["history"] = copy.deepcopy(old["history"])
    result["annotations"] = copy.deepcopy(old["annotations"])
    result["semantic_reuse_composition_ref"] = copy.deepcopy(composition_ref)
    for cid, original in old["components"].items():
        component = copy.deepcopy(original)
        component["comparison_input_sha256"] = rc.digest(v2.semantic_input(
            result["evidence_items"][original["evidence_ref"]]))
        result["components"][cid] = component
        identity = v2.comparison_identity(component)
        labels = v2.component_labels(result, component)
        if cid in record["carried_components"]:
            component["review"].update(reviewer=RULE, facts_sha256=identity,
                decision=v2.decision("result_relationship", "mechanical", RULE, identity, labels,
                    rc.digest(original["review"]["decision"])))
        else:
            actor = MIXED_RULE
            component["review"] = {"state": "pending", "reviewer": actor,
                "rationale": "Original findings are unreviewed proposals for current material.",
                "evidence_refs": [record["predecessor_ref"]["path"]], "facts_sha256": identity,
                "proposed_label": labels[0], "public_attribution": False,
                "uncertainty": {"state": "not_assessed", "kind": "missing_evidence",
                    "candidate_label_sets": [labels],
                    "reason": "Current comparison material has no independent reporting judgment.",
                    "resolution_needed": ["Issue a fresh result-relationship review of the current material."]},
                "decision": v2.decision("result_relationship", "legacy_import", actor,
                    identity, labels, rc.digest(original["review"]))}
    for row in old["report_rows"]:
        require("presentation" not in row, "edition replacement row needs its owning presentation successor")
        result["report_rows"].append(copy.deepcopy(row))
    result["supplement_inventory_review"]["supplements_sha256"] = rc.digest({
        "supplements": result["supplements"], "annotations": result["annotations"]})
    result["supplement_inventory_review"]["review_input_sha256"] = v2.inventory_identity(result)
    result["presentation_review"]["display_sha256"] = rc.digest(v2.display_rows(result))
    errors = v2.consistency_errors(result, basis=basis, require_complete=False)
    require(not errors, "mixed pending proposal cannot represent historical findings: " + "; ".join(errors))
    return result


def _fresh_pending_capture(root, payload, expected, cid, *, original=None, current_context=None):
    """Authenticate one pending comparison against its original predecessor.

    ``original`` is present when replacing a pending component transported by a
    mixed composition.  For a new whole-source item it is absent, and the item
    identifier is the canonical component slot. A separately owned V7 receipt
    may use the same selected evidence from another pending predecessor.
    """
    component = payload["components"][cid]
    decision = component["review"]["decision"]
    require(decision["actor_kind"] == "llm", "pending proposal changed without a current managed comparison")
    if original is None:
        item = expected["evidence_items"].get(cid)
        require(item is not None and component["source_item_id"] == component["evidence_ref"] == cid
            and component["source_claim_atom_ids"] == item["source_claim_atom_ids"]
            and component["scope"] == {"kind": "whole", "target_selector": "whole"}
            and component["comparison_input_sha256"] == rc.digest(v2.semantic_input(item)),
            "fresh addition changed its canonical whole-result subject")
    else:
        require(v2.component_material_identity(component) == v2.component_material_identity(original)
            and component["comparison_input_sha256"] == original["comparison_input_sha256"],
            "fresh pending replacement changed its current subject")
    resolved = issuance.resolve_issuance_ref(root, decision["issuance_ref"],
        _include_native_predecessor=True, _native_repository_root=root,
        _native_current_context=current_context)
    prior = resolved.get("_native_predecessor")
    run = issuance.validate_resolved_issuance(resolved,
        expected_lane="result_relationship", expected_judgment_kind="result_relationship",
        expected_subject_scope_sha256=v2.decision_scope_identity(payload["paper"], "result_relationship", cid),
        expected_material_identity_sha256=v2.component_material_identity(component),
        expected_visible_input_sha256=decision["visible_input_sha256"],
        expected_comparison_identity_sha256=v2.comparison_identity(component),
        expected_outcome=v2.component_labels(payload, component))
    bundle, receipt = run["bundle"], run["output_receipt"]
    independent_case = run.get("independent_case_review") is not None
    require(independent_case or (bundle["run_manifest"]["mode"] == "production"
        and bundle["run_manifest"]["judge_version_status"] == "released"),
        "fresh pending replacement needs a released production comparison or a native-verified commissioned independent case review")
    visible = bundle["judge_visible_input"]
    v2.validate_fresh_comparison_protocol_prompt(visible, bundle["run_manifest"])
    v2.validate_current_comparison_evidence_context(root, visible)
    if prior is None:
        prior = v2.validate_managed_comparison_input(visible, bundle["assessment_binding"],
            repository_root=root, _native_current_context=current_context)
    separate_owner = (visible.get("comparison_input_protocol") == v2.COMPARISON_INPUT_PROTOCOL_V7
        and "pending_owner_ref" in visible
        and prior.get("semantic_reuse_composition_ref") != payload["semantic_reuse_composition_ref"])
    if separate_owner:
        # The receipt still authenticates its own V7 predecessor. Other
        # decisions in the mixed record cannot alter its selected material.
        require(prior.get("state") == "pending"
            and v2.same_pending_comparison_evidence(prior, expected, component),
            "fresh comparison changed its selected frozen evidence")
        issuance._validate_fresh_comparison_inputs(root, visible)
    elif original is None:
        require(prior == expected,
            "fresh addition belongs to another predecessor or proposal")
    else:
        require(prior.get("semantic_reuse_composition_ref") == payload["semantic_reuse_composition_ref"]
            and prior["evidence_items"] == expected["evidence_items"]
            and prior["history"][:len(expected["history"])] == expected["history"]
            and prior["components"].get(cid) == original,
            "fresh pending replacement belongs to another predecessor or proposal")
    if not separate_owner:
        for carried in expected["components"]:
            if expected["components"][carried]["review"]["decision"]["actor_kind"] == "mechanical":
                require(prior["components"].get(carried) == expected["components"][carried],
                    "fresh predecessor changed a carried component")
    require(decision["upstream_decision_ref"] == rc.digest(prior), "fresh decision predecessor differs")
    assessment = receipt["output"].get("result_relationship_assessment")
    require(assessment is not None and receipt["output"]["decision"] != "uncertain",
        "uncertainty cannot replace a pending proposal")
    require(all(component[k] == assessment[k] for k in v2.COMPARISON_ASSESSMENT_FIELDS if k != "uncertainty")
        and component["review"]["uncertainty"] == assessment["uncertainty"]
        and component["review"]["rationale"] == receipt["output"]["rationale"],
        "fresh component differs from its ordinary captured assessment")
    if original is not None:
        event = {"kind": "classification_adjudication", "component_ids": [cid],
            "old_decision": original["review"]["decision"], "new_decision": decision,
            "reason": "Fresh whole-result review replaces the pending proposal for unchanged material.",
            "basis_sha256": rc.digest(prior), "reviewer": receipt["model_runtime_identity"]}
        require(event in payload["history"][len(expected["history"]):], "fresh replacement lacks its capture history")


def noncomparison_metadata_successor_errors(predecessor, payload, *, basis):
    """Validate the narrow metadata successor shared by current-capture paths.

    This transition does not carry, retire, or reissue a comparison.  It keeps
    every source, component, decision, history, and composition pin literal.
    The only permitted changes are reader-facing row labels and their derived
    display digest, plus the deterministic selected-source inventory projection.
    This is expressly a *pre-reader* transition: both readers must remain
    genuinely unissued, so this helper grants no approval of label text.  The
    ordinary presentation owner later binds the complete rendered rows into a
    fresh task and rejects that task if any row label or rendered report drifts.
    It is deliberately useful both for an empty schema-2 first capture and for
    a zero-carry schema-1 record whose independently commissioned receipts
    still pin the otherwise-current predecessor.  Once that projection has
    landed, a row-only successor may retain it literally only when its semantic
    inventory identity is unchanged and the projection revalidates locally.
    This does not reuse a discretionary inventory judgment.
    """
    try:
        require(isinstance(predecessor, dict) and isinstance(payload, dict)
            and set(predecessor) == set(payload),
            "metadata successor changed its record shape")
        allowed = {"report_rows", "presentation_review", "supplement_inventory_review"}
        require(all(predecessor[key] == payload[key] for key in predecessor if key not in allowed),
            "metadata successor changed a source, comparison, history, or composition pin")

        old_rows, new_rows = predecessor["report_rows"], payload["report_rows"]
        require(isinstance(old_rows, list) and isinstance(new_rows, list)
            and len(old_rows) == len(new_rows), "metadata successor changed its report-row roster")
        for old_row, new_row in zip(old_rows, new_rows):
            require(isinstance(old_row, dict) and isinstance(new_row, dict)
                and set(old_row) == set(new_row) and isinstance(old_row.get("result"), str)
                and old_row["result"].strip() and isinstance(new_row.get("result"), str)
                and new_row["result"].strip()
                and {key: value for key, value in old_row.items() if key != "result"}
                    == {key: value for key, value in new_row.items() if key != "result"},
                "metadata successor changed report-row membership or content")

        old_reader, new_reader = predecessor["presentation_review"], payload["presentation_review"]
        for reader, record, which in ((old_reader, predecessor, "predecessor"),
                                      (new_reader, payload, "successor")):
            require(isinstance(reader, dict) and reader.get("state") == "pending"
                and reader.get("origin") == "not_issued" and reader.get("reviewer") == ""
                and reader.get("exact_cells_have_no_unnecessary_description") is False
                and reader.get("non_exact_assessments") == {}
                and not any(key in reader for key in ("issuance_ref", "visible_input_sha256", "task_ref"))
                and reader.get("display_sha256") == rc.digest(v2.display_rows(record)),
                f"metadata successor needs a genuinely unissued {which} reader")
        require({key: value for key, value in old_reader.items() if key != "display_sha256"}
                == {key: value for key, value in new_reader.items() if key != "display_sha256"},
            "metadata successor changed reader ownership rather than its derived display")

        old_inventory, new_inventory = (
            predecessor["supplement_inventory_review"], payload["supplement_inventory_review"])
        old_unissued = (isinstance(old_inventory, dict) and old_inventory.get("complete") is False
            and old_inventory.get("decision") is None and old_inventory.get("reviewer") == ""
            and old_inventory.get("evidence_refs") == []
            and old_inventory.get("candidate_dispositions") == {}
            and old_inventory.get("supplements_sha256") == rc.digest({
                "supplements": predecessor["supplements"], "annotations": predecessor["annotations"]})
            and old_inventory.get("review_input_sha256") == v2.inventory_identity(predecessor))
        old_mechanical = (isinstance(old_inventory, dict)
            and isinstance(old_inventory.get("decision"), dict)
            and old_inventory["decision"].get("actor_kind") == "mechanical"
            and not v2.mechanical_inventory_errors(predecessor, basis=basis)
            and old_inventory.get("review_input_sha256") == v2.inventory_identity(predecessor))
        require(old_unissued or old_mechanical,
            "metadata successor needs an unissued or deterministic mechanically selected inventory")
        if old_mechanical:
            require(new_inventory == old_inventory
                and v2.inventory_identity(payload) == v2.inventory_identity(predecessor),
                "metadata successor cannot alter a retained deterministic inventory")
        elif new_inventory != old_inventory:
            expected = v2.complete_mechanically_selected_source_inventory(payload, basis)
            require(new_inventory == expected["supplement_inventory_review"],
                "metadata successor inventory is not the deterministic selected-source projection")
        return ()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return ("non-comparison metadata successor: " + str(exc),)


def _post_metadata_reader_errors(predecessor, payload, *, basis):
    """Keep a valid later reader outside the earlier pre-reader bridge.

    ``noncomparison_metadata_successor_errors`` intentionally recognizes only
    the one transition whose reader is still unissued: that is what prevents a
    row-label refresh from approving its own text.  Once that transition has
    been captured, the ordinary presentation owner may later accept a reader.
    Replaying the composition must retain that ordinary result instead of
    applying the pre-reader guard a second time.  Reconstruct the pending
    bridge for the non-comparison comparison, then require any later reader to
    satisfy the existing reader owner; ``issuance_errors`` subsequently binds
    its task and receipt to the live material.
    """
    pending = copy.deepcopy(payload)
    pending["presentation_review"] = copy.deepcopy(predecessor["presentation_review"])
    pending["presentation_review"]["display_sha256"] = rc.digest(v2.display_rows(pending))
    errors = noncomparison_metadata_successor_errors(predecessor, pending, basis=basis)
    if errors:
        return errors
    if payload["presentation_review"] != pending["presentation_review"]:
        reader_errors = v2.reader_errors(payload)
        if reader_errors:
            return ("post-metadata presentation reader: " + "; ".join(reader_errors),)
    return ()


def _empty_mixed_capture(root, payload, expected, record, *, basis, current_context):
    """Validate a complete first capture from an exact empty mixed successor.

    A mixed composition with no carried or pending component IDs has deliberately
    retained every source item as an unreviewed slot.  A real commissioned
    whole-result receipt may fill every such slot, but only together and only
    when its managed input reconstructs the byte-exact empty successor.  The
    receipt-bound review may subsequently be retained as pending or accepted;
    the ordinary consistency owner separately decides whether that acceptance
    is valid.  This preserves the composition authority; it does not retire or
    replace it.
    """
    require(not expected["components"] and not record["carried_components"]
        and not record["pending_component_ids"]
        and set(record["pending_source_items"]) == set(expected["evidence_items"]),
        "mixed composition has no empty current-capture partition")
    require(set(payload["components"]) == set(record["pending_source_items"]),
        "empty-composition capture must cover every pending source item exactly once")
    baseline = copy.deepcopy(expected)
    # Components are established by their receipt-bound checks below.  Place
    # those exact objects in the metadata predecessor so this transition can
    # only touch presentation labels and a deterministic inventory projection.
    # Ordinary component adoption may have completed by this point; that state
    # is established by the captured component reviews, not by this metadata
    # transition, so hold it equal while comparing the non-comparison surface.
    baseline["state"] = payload["state"]
    baseline["components"] = copy.deepcopy(payload["components"])
    baseline["report_rows"] = [
        {"result": cid, "component_ids": [cid]} for cid in sorted(payload["components"])
    ]
    baseline["presentation_review"]["display_sha256"] = rc.digest(v2.display_rows(baseline))
    metadata_errors = _post_metadata_reader_errors(baseline, payload, basis=basis)
    require(not metadata_errors, metadata_errors[0] if metadata_errors else "metadata successor failed")
    for cid in sorted(payload["components"]):
        component = payload["components"][cid]
        require(component["review"]["state"] in {"pending", "accepted"},
            "empty-composition capture has an invalid result-review state")
        _fresh_pending_capture(root, payload, expected, cid, current_context=current_context)


def composition_errors(payload, *, root, basis, current_context):
    ref = payload.get("semantic_reuse_composition_ref")
    if not ref:
        return _composition_errors_v1(payload, root=root, basis=basis, current_context=current_context)
    try:
        record = read_ref(root, ref)
        if record.get("producer_rule") != MIXED_RULE:
            return _composition_errors_v1(payload, root=root, basis=basis, current_context=current_context)
        expected = prepare_successor(root, ref, basis, current_context=current_context)
        mechanical = {cid for cid, c in payload["components"].items()
            if c["review"]["decision"]["actor_kind"] == "mechanical"}
        require(mechanical == set(record["carried_components"]), "mixed mechanical carried roster differs")
        require(payload["evidence_items"] == expected["evidence_items"], "mixed current native evidence changed")
        require(payload["history"][:len(expected["history"])] == expected["history"],
            "mixed successor omitted or rewrote original history")
        for cid in record["carried_components"]:
            require(payload["components"][cid] == expected["components"][cid], "mechanically carried comparison changed")
        if not expected["components"]:
            _empty_mixed_capture(root, payload, expected, record, basis=basis, current_context=current_context)
        else:
            expected_ids = set(expected["components"])
            actual_ids = set(payload["components"])
            require(expected_ids <= actual_ids, "mixed component partition changed")
            for cid in record["pending_component_ids"]:
                if payload["components"][cid] != expected["components"][cid]:
                    _fresh_pending_capture(root, payload, expected, cid, original=expected["components"][cid],
                        current_context=current_context)
            added = actual_ids - expected_ids
            if added:
                represented = {component["source_item_id"] for component in expected["components"].values()}
                require(added <= set(record["pending_source_items"]) and not added & represented,
                    "mixed additions need previously unrepresented pending source items")
                for cid in sorted(added):
                    _fresh_pending_capture(root, payload, expected, cid, current_context=current_context)

                # Compare row membership to the exact original mixed record and
                # the standard capture's sorted canonical additions. Later
                # presentation and inventory decisions retain their ordinary
                # separate reader and issuance checks.
                baseline = copy.deepcopy(expected)
                baseline["state"] = payload["state"]
                baseline["components"] = copy.deepcopy(payload["components"])
                baseline["history"] = copy.deepcopy(payload["history"])
                baseline["report_rows"].extend(
                    {"result": cid, "component_ids": [cid]} for cid in sorted(added))
                changed = {cid for cid in expected_ids
                           if payload["components"][cid] != expected["components"][cid]}
                v2._prune_exact_row_explanations(baseline, changed)
                baseline["presentation_review"]["display_sha256"] = rc.digest(v2.display_rows(baseline))
                row_candidate = copy.deepcopy(payload)
                row_candidate["supplement_inventory_review"] = copy.deepcopy(
                    baseline["supplement_inventory_review"])
                metadata_errors = _post_metadata_reader_errors(baseline, row_candidate, basis=basis)
                require(not metadata_errors, metadata_errors[0] if metadata_errors else "mixed row metadata failed")
        return ()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return ("classification mixed semantic composition: " + str(exc),)

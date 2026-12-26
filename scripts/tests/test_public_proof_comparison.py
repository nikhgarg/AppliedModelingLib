"""Synthetic proof-comparison boundaries; no paper review is issued."""

import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import result_classification as rc
from scripts import result_classification_v2 as v2
from scripts import result_proof_relationship as proof


def facts(relationship="equivalent", proof="proved"):
    return {"relationship": relationship, "proof_coverage": proof,
            "premise_findings": [], "material_differences": [], "unresolved_obligations": []}

def fixture():
    item = {"source_claim_atom_ids": ["theorem.1"], "source_bundle_sha256": "1" * 64,
            "expanded_target_sha256": "2" * 64, "material_dependencies_sha256": "3" * 64,
            "governing_context_sha256": "4" * 64,
            "proof_evidence": {"proof_endpoint_sha256": "5" * 64, "proof_realization_sha256": "6" * 64,
                               "relation": "proves", "coverage": "proved", "axiom_closure": ["propext"],
                               "realization_record": {k: ("8" * 64 if k.endswith("sha256") else "fixture") for k in
                                ["authority", "source_item_key", "spec_declaration", "evidence_declaration", "evidence_mode", "semantic_shape", "source_atoms_sha256", "item_identity_sha256", "spec_closure_sha256", "spec_surface_sha256", "closure_environment_sha256"]}}, "semantic_judgment": "matches"}
    basis = rc.ClassificationBasis("Demo", "7" * 64, {"thm1": item}, True)
    c = {"source_item_id": "thm1", "source_claim_atom_ids": ["theorem.1"],
         "basis": rc.component_basis(basis, "thm1"), "facts": facts(), "review": {}}
    c["review"] = {"state": "accepted", "reviewer": "fixture-reviewer", "rationale": "Equivalent under source conditions.",
                   "evidence_refs": ["source:theorem-1", "lean:theorem-1"], "facts_sha256": rc.facts_identity(c),
                   "proposed_label": "exact", "public_attribution": False}
    old_policy = rc.policy("result-comparison-2026-09-28")
    payload = {"schema": 1, "paper": "Demo", "policy_version": old_policy["version"],
               "policy_sha256": rc.digest(old_policy), "state": "pending", "components": {},
               "report_rows": [], "supplements": {}, "history": [],
               "presentation_review": {"state": "pending", "reviewer": "", "display_sha256": rc.digest([]),
                   "exact_cells_have_no_unnecessary_description": False, "non_exact_assessments": {}},
               "supplement_inventory_review": {"complete": False, "reviewer": "", "evidence_refs": [],
                   "supplements_sha256": rc.digest({}), "reason": ""}}
    payload.update(state="accepted", components={"thm1": c}, report_rows=[{"result": "Theorem 1", "component_ids": ["thm1"]}])
    payload["supplement_inventory_review"] = {"complete": True, "reviewer": "fixture-reviewer", "evidence_refs": ["lean:full-interface"],
                                             "reason": "No material extension.", "supplements_sha256": rc.digest({})}
    payload["presentation_review"].update(state="accepted", reviewer="fixture-reader", display_sha256=rc.digest(rc.display_rows(payload, {})), exact_cells_have_no_unnecessary_description=True)
    return basis, payload

def reviewed_fixture():
    basis, legacy = fixture()
    for item in basis.items.values():
        item["target_projections"] = {"whole": {"kind": "whole", "expanded_target_sha256": item["expanded_target_sha256"]}}
        item["source_component_sha256s"] = {a: "9" * 64 for a in item["source_claim_atom_ids"]}
        item["semantic_review_ref"] = {"decision_sha256": "a" * 64,
            "basis": "source_match", "approved_contexts_sha256": "4" * 64,
            "approved_context_refs": []}
    payload = v2.write_pending_record(basis, policy_version=legacy["policy_version"])
    old = legacy["components"]["thm1"]
    component = {"source_item_id": "thm1", "source_claim_atom_ids": old["source_claim_atom_ids"],
                 "evidence_ref": "thm1", "scope": {"kind": "whole", "target_selector": "whole"},
                 "comparison_input_sha256": rc.digest(v2.semantic_input(payload["evidence_items"]["thm1"])),
                 "facts": {k: v for k, v in old["facts"].items() if k != "proof_coverage"},
                 "additional_findings": [], "public_explanation": "", "memo_ref": ""}
    identity = v2.comparison_identity(component)
    component["review"] = {**old["review"], "state": "accepted", "facts_sha256": identity,
        "uncertainty": v2.resolved_uncertainty(),
        "decision": v2.decision("result_relationship", "human", "fixture-reviewer", identity,
                                ["exact"], rc.digest(old["review"]))}
    payload.update(state="accepted", components={"thm1": component}, report_rows=legacy["report_rows"])
    payload["presentation_review"] = {**legacy["presentation_review"], "origin": "human"}
    universe = v2.candidate_universe(basis)
    payload["supplement_inventory_review"] = {**legacy["supplement_inventory_review"],
        "candidate_universe": universe, "candidate_dispositions": {},
        "candidate_universe_sha256": rc.digest(universe),
        "supplements_sha256": rc.digest({"supplements": {}, "annotations": {}})}
    accept_inventory(payload)
    return basis, payload

def accept_inventory(payload):
    inventory = payload["supplement_inventory_review"]
    inventory["review_input_sha256"] = v2.inventory_identity(payload)
    inventory["decision"] = v2.decision("supplement_inventory", "human", inventory["reviewer"],
        inventory["review_input_sha256"], "accepted", "a" * 64)

def pin(path, raw):
    return {"path": path, "sha256": hashlib.sha256(raw).hexdigest()}

def span(raw, a=0, b=None):
    b = len(raw) if b is None else b
    return {"kind": "byte_span", "start_byte": a, "end_byte_exclusive": b,
            "span_sha256": hashlib.sha256(raw[a:b]).hexdigest()}

def renew(payload):
    for unit in payload["proof_relationship_units"].values():
        unit["material_identity_sha256"] = proof.material_identity(payload, unit)
        unit["review_input_sha256"] = proof.review_identity(payload, unit)
        if unit["review"]["state"] == "accepted":
            unit["review"]["decision"] = proof.decision("proof_relationship", "synthetic-human",
                unit["review_input_sha256"], unit["relationship"], "a" * 64)
    inv = payload["proof_relationship_inventory_review"]
    inv["candidate_universe_sha256"] = rc.digest(inv["candidate_universe"])
    inv["review_input_sha256"] = proof.inventory_identity(payload)
    if inv["review_state"] == "accepted":
        inv["decision"] = proof.decision("proof_relationship_inventory", "synthetic-human",
            inv["review_input_sha256"], "complete", "a" * 64)


class PublicProofComparisonTests(unittest.TestCase):

    def test_source_evidence_uses_the_recorded_policy(self):
        _, payload = reviewed_fixture()
        with patch.object(rc, "policy_for_record", wraps=rc.policy_for_record) as selected:
            self.assertEqual(v2.source_error_evidence_errors(payload, payload["components"]["thm1"]), ())
        selected.assert_called_with(payload)

    def test_public_projection_preserves_reviewed_relationship_without_relabeling(self):
        basis, payload = reviewed_fixture()
        equivalent = v2._public_projection_validated(payload)
        self.assertEqual(equivalent["components"]["thm1"]["relationship"], "equivalent")
        public_target = equivalent["evidence_items"]["thm1"]
        native_target = payload["evidence_items"]["thm1"]["proof_evidence"]
        self.assertEqual(public_target["target_id"], native_target["realization_record"]["spec_declaration"])
        self.assertEqual(public_target["lean_declaration"], native_target["realization_record"]["evidence_declaration"])
        self.assertEqual(public_target["proof_relation"], native_target["relation"])
        component = payload["components"]["thm1"]
        component["facts"]["relationship"] = "strengthening"
        component["facts"]["logical_specialization"] = {
            "argument": "The proved conjunction implies the source claim.",
            "evidence_refs": ["synthetic-implication"], "verified": True}
        identity = v2.comparison_identity(component)
        component["review"]["facts_sha256"] = identity
        component["review"]["decision"]["input_sha256"] = identity
        self.assertEqual(v2.consistency_errors(payload, basis=basis), ())
        stronger = v2._public_projection_validated(payload)
        self.assertEqual(stronger["components"]["thm1"]["relationship"], "strengthening")
        self.assertEqual(stronger["components"]["thm1"]["labels"], ["exact"])
        self.assertEqual(v2.public_record_errors(stronger), ())
        import jsonschema
        schema_path = rc.ROOT / "config/public_result_classification_v2.schema.json"
        schema = json.loads(schema_path.read_text())
        resolver = jsonschema.RefResolver(base_uri=schema_path.as_uri(), referrer=schema)
        validator = jsonschema.Draft7Validator(schema, resolver=resolver)
        self.assertFalse(list(validator.iter_errors(stronger)))
        # Older public records carry no relationship; their label is not a replacement.
        existing = json.loads((rc.ROOT / "scripts/tests/fixtures/accepted_public_component.json").read_text())
        self.assertEqual(v2.public_record_errors(existing), ())
        self.assertTrue(all("relationship" not in c for c in existing["components"].values()))
        self.assertFalse(list(validator.iter_errors(existing)))
        legacy = copy.deepcopy(stronger)
        for field in ("target_id", "lean_declaration", "proof_relation"):
            legacy["evidence_items"]["thm1"].pop(field)
        legacy["public_content_sha256"] = rc.digest({k: v for k, v in legacy.items() if k != "public_content_sha256"})
        self.assertEqual(v2.public_record_errors(legacy), ())
        self.assertFalse(list(validator.iter_errors(legacy)))
        invalid = copy.deepcopy(stronger)
        del invalid["evidence_items"]["thm1"]["lean_declaration"]
        invalid["public_content_sha256"] = rc.digest({k: v for k, v in invalid.items() if k != "public_content_sha256"})
        self.assertIn("incomplete public target identity", v2.public_record_errors(invalid))
        self.assertTrue(list(validator.iter_errors(invalid)))
        invalid = copy.deepcopy(stronger)
        other = copy.deepcopy(invalid["evidence_items"]["thm1"])
        other["expanded_target_sha256"] = "a" * 64
        other["target_projections"]["whole"]["expanded_target_sha256"] = "a" * 64
        invalid["evidence_items"]["other"] = other
        invalid["public_content_sha256"] = rc.digest({k: v for k, v in invalid.items() if k != "public_content_sha256"})
        self.assertIn("conflicting public target identity", v2.public_record_errors(invalid))
        invalid = copy.deepcopy(stronger)
        invalid["components"]["thm1"]["relationship"] = "guessed"
        invalid["public_content_sha256"] = rc.digest({k: v for k, v in invalid.items() if k != "public_content_sha256"})
        self.assertIn("invalid public comparison relationship", v2.public_record_errors(invalid))
        self.assertTrue(list(validator.iter_errors(invalid)))
        invalid["components"]["thm1"]["relationship"] = "changed_conclusion"
        invalid["public_content_sha256"] = rc.digest({k: v for k, v in invalid.items() if k != "public_content_sha256"})
        self.assertIn("public Exact contradicts its comparison relationship", v2.public_record_errors(invalid))

    def test_case_review_definitions_share_thread_identity_contract(self):
        import jsonschema

        path = rc.ROOT / "config/result_classification_v3.schema.json"
        schema = json.loads(path.read_text())
        ref = {"path": "example", "sha256": "a" * 64}
        principal = {"agent_path": "agent", "session_id": "session", "thread_id": "thread"}
        commission = {"schema": 1, "acceptance_credential": False,
            "artifact_kind": "independent_case_review_commission", "issued_at": "date",
            "authorization_ref": "human", "bundle": ref,
            "known_authors": [{**principal, "model_version": None}],
            "historical_author_roster_state": "known", "creation_observed_by": principal,
            "context_isolation": "fresh_without_authoring_context", "creation_evidence_utf8": "observed",
            "requested_model": None, "assigned_reviewer": principal}
        terminal = {"schema": 1, "acceptance_credential": False,
            "artifact_kind": "independent_case_review_terminal_return", "commission": ref,
            "output_receipt": ref, "completed_at": "date", "status": "completed",
            "observed_by": principal, "reviewer": {**principal, "model_version": None,
                "deployment_id": None, "deployment_identity_basis": "unexposed"},
            "independence_declaration": "not_an_author_of_the_reviewed_material",
            "identity_basis": "commissioner_observed_runtime_and_terminal_return",
            "runtime_identity_evidence_utf8": "observed", "raw_response_utf8": "result"}
        for name, record, principal_field in (
                ("independent_case_commission", commission, "assigned_reviewer"),
                ("independent_case_terminal_return", terminal, "reviewer")):
            resolver = jsonschema.RefResolver(base_uri=path.as_uri(), referrer=schema)
            validator = jsonschema.Draft7Validator({"$ref": "#/definitions/" + name,
                "definitions": schema["definitions"]}, resolver=resolver)
            self.assertTrue(validator.is_valid(record))
            invalid = copy.deepcopy(record)
            invalid[principal_field]["thread_id"] = ""
            self.assertFalse(validator.is_valid(invalid))

    def test_comparison_inputs_prefer_exact_retained_bytes_without_git(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "inputs/source.txt"
            path.parent.mkdir()
            original = b"reviewed source"
            path.write_bytes(original)
            ref = {"path": "inputs/source.txt", "sha256": hashlib.sha256(original).hexdigest()}
            with patch.object(v2.subprocess, "check_output", side_effect=AssertionError("unexpected Git lookup")):
                self.assertEqual(v2._comparison_artifact_bytes(root, "f" * 40, ref)[1], original)
                self.assertEqual(v2._comparison_artifact_bytes(root, None, ref)[1], original)
                path.write_bytes(b"successor")
                retained = root / "audit/retained/source.txt"
                retained.parent.mkdir(parents=True)
                retained.write_bytes(original)
                (root / "audit/retained-review-inputs.json").write_text(json.dumps({
                    "schema": 1, "objects": {ref["sha256"]: "audit/retained/source.txt"}}))
                self.assertEqual(v2._comparison_artifact_bytes(root, "f" * 40, ref)[1], original)
                self.assertEqual(v2._comparison_artifact_bytes(root, None, ref)[1], original)
            retained.unlink()
            with patch.object(v2.subprocess, "check_output", side_effect=AssertionError("unexpected Git lookup")):
                with self.assertRaisesRegex(ValueError, "unavailable by content"):
                    v2._comparison_artifact_bytes(root, None, ref)
            with patch.object(v2.subprocess, "check_output", return_value=original):
                self.assertEqual(v2._comparison_artifact_bytes(root, "f" * 40, ref)[1], original)
            with patch.object(v2.subprocess, "check_output", return_value=b"wrong"):
                with self.assertRaises(ValueError):
                    v2._comparison_artifact_bytes(root, "f" * 40, ref)
            for invalid in ("bad\x00name", "bad\nname", "../outside"):
                with self.subTest(path=invalid), patch.object(v2.subprocess, "check_output", side_effect=AssertionError):
                    with self.assertRaisesRegex(ValueError, "canonical repository paths"):
                        v2._comparison_artifact_bytes(root, "f" * 40, {**ref, "path": invalid})

    def test_new_templates_use_current_policy_but_historical_policy_remains_explicit(self):
        basis, _ = reviewed_fixture()
        _, historical = fixture()
        current = rc.write_template(Path("Demo"), basis)
        direct = v2.write_pending_record(basis)
        previous_policy = rc.write_template(Path("Demo"), basis, policy_version="result-comparison-2026-09-28")
        self.assertEqual(previous_policy["schema"], 2)
        self.assertNotIn("incorrect", rc.policy_for_record(previous_policy)["labels"])
        for payload in (current, direct):
            self.assertEqual(payload["schema"], 2)
            self.assertEqual(payload["policy_version"], rc.CURRENT_POLICY_VERSION)
            self.assertIn("incorrect", rc.policy_for_record(payload)["labels"])
            self.assertEqual(rc.shape_errors(payload), ())
        proof_only = proof.pending_documentary_record("Demo")
        self.assertEqual(proof_only["schema"], 3)
        self.assertEqual(proof_only["policy_version"], rc.CURRENT_POLICY_VERSION)
        self.assertEqual(rc.shape_errors(proof_only), ())
        self.assertEqual(historical["schema"], 1)
        self.assertNotIn("incorrect", rc.policy_for_record(historical)["labels"])

    def test_incorrect_requires_confirmed_full_domain_refutation_and_no_replacement(self):
        evidence = {"state": "demonstrated", "kind": "mathematical_argument",
                    "source_claim_atom_ids": ["theorem.1"],
                    "source_component_sha256s": {"theorem.1": "1" * 64},
                    "source_bundle_sha256": "2" * 64, "governing_context_sha256": "3" * 64,
                    "argument": "A counterexample satisfies the source assumptions.",
                    "full_source_domain_checked": True, "lean_proof_refs": [],
                    "evidence_refs": ["argument:counterexample"]}
        grade = {"certainty": "confirmed", "evidence_level": "mathematical_argument",
                 "explanation": "The argument refutes the statement.",
                 "evidence_refs": ["argument:counterexample"]}
        change = {"kind": "conclusion", "scope": "statement", "source": "P",
                  "formalized": "No replacement proved.", "evidence_refs": ["argument:counterexample"],
                  "source_refuted": True, "source_error_evidence": evidence,
                  "qualification_evidence": grade}
        candidate = facts("changed_conclusion", "not_started")
        candidate["material_differences"] = [change]
        policy = rc.policy(rc.CURRENT_POLICY_VERSION)
        self.assertEqual(rc.resolve_facts(candidate, comparison_policy=policy), "incorrect")
        self.assertEqual(rc.resolve_facts(candidate), "incorrect")
        self.assertEqual(v2.label_text(["incorrect"]), "Incorrect")
        self.assertEqual(rc.resolve_facts(candidate, comparison_policy=rc.policy("result-comparison-2026-09-28")),
                         "formalization_gap")
        suspected = copy.deepcopy(candidate)
        suspected["material_differences"][0]["qualification_evidence"]["certainty"] = "suspected"
        with self.assertRaises(rc.ClassificationError):
            rc.resolve_facts(suspected, comparison_policy=policy)
        suspected["material_differences"][0]["source_refuted"] = False
        self.assertEqual(rc.resolve_facts(suspected, comparison_policy=policy), "formalization_gap")
        proof_defect = copy.deepcopy(candidate)
        proof_defect["material_differences"][0]["qualification_evidence"]["evidence_level"] = "source_proof_defect"
        with self.assertRaises(rc.ClassificationError):
            rc.resolve_facts(proof_defect, comparison_policy=policy)
        repaired = copy.deepcopy(candidate)
        repaired["proof_coverage"] = "proved"
        self.assertEqual(rc.resolve_facts(repaired, comparison_policy=policy), "corrected_result")

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.basis, legacy = reviewed_fixture()
        self.legacy = copy.deepcopy(legacy)
        self.payload = proof.upgrade_v2(legacy)
        paper = self.payload["paper"]
        self.prefix = f"papers/{paper}/"
        source = b"A source proof with two complete argument steps."
        lean = b"theorem synthetic : True := by trivial\n"
        self.source_ref = self.write("source.txt", source)
        self.lean_ref = self.write("Synthetic.lean", lean)
        source_map = {"paper": paper, "source_artifact_path": "source.txt",
            "source_artifact_sha256": self.source_ref["sha256"], "items": {
                "thm1": {"source_claim_atoms": [{"id": "theorem.1"}]}}}
        self.map_ref = self.write("audit/paper_statement_map.json", json.dumps(source_map).encode())
        selection = self.write("audit/selection.json", b'{"selection": "explicit synthetic main proof"}')
        self.selection_ref = {"artifact_ref": selection,
                              "selector": {"kind": "json_pointer", "origin_pointer": "/selection"}}
        scopes = [{"source_item_id": "thm1", "clause_scope": "whole_item", "clause_ids": ["theorem.1"]}]
        self.payload["source_proof_presentations"]["source"] = {
            "artifact_ref": self.source_ref, "selector": span(source), "source_map_ref": self.map_ref,
            "source_scope": scopes, "proof_scope": "partial_proof"}
        item = self.payload["evidence_items"]["thm1"]
        target = {"evidence_ref": "thm1", "target_selector": "whole",
            "expanded_target_sha256": item["target_projections"]["whole"]["expanded_target_sha256"],
            **{k: item["proof_evidence"][k] for k in ("proof_endpoint_sha256", "proof_realization_sha256")},
            "proof_material_ref": {"artifact_ref": self.lean_ref, "selector": span(lean)}}
        unit = {"source_map_ref": self.map_ref, "source_scope": scopes, "source_proof_id": "source",
            "proof_scope": "partial_proof", "target_selection_state": "selected", "selected_targets": [target],
            "classification_state": "classified", "relationship": "substantively_similar",
            "relationship_basis": "explicit_comparison",
            "substantive_change_dispositions": dict.fromkeys(proof.CHANGE_KINDS, "absent"),
            "mixed_components": [], "evidence_refs": [self.selection_ref],
            "uncertainty": {"state": "resolved", "missing_material": [], "reason": "Synthetic control only."},
            "documentary_assertion_ref": None, "material_identity_sha256": "", "review_input_sha256": "",
            "review": {"state": "pending", "reviewer": "synthetic-human", "decision": None}}
        self.payload["proof_relationship_units"] = {"main": unit}
        inv = self.payload["proof_relationship_inventory_review"]
        inv.update(candidate_universe_state="available",
            candidate_universe={"chosen": {k: copy.deepcopy(unit[k]) for k in proof.MATERIAL_FIELDS}},
            candidate_dispositions={"chosen": {"disposition": "classified", "unit_id": "main", "reason": "Explicit main proof."}},
            complete=False, review_state="not_issued", reviewer="",
            evidence_refs=[self.selection_ref], selection_rule_ref=self.selection_ref)
        renew(self.payload)


    def write(self, name, raw):
        path = self.root / self.prefix / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return pin(self.prefix + name, raw)


    @property
    def unit(self):
        return self.payload["proof_relationship_units"]["main"]


    @property
    def inventory(self):
        return self.payload["proof_relationship_inventory_review"]


    def errors(self):
        return proof.material_errors(self.payload, repository_root=self.root)

    def test_mixed_component_scope_is_checked_against_unit_and_source_map(self):
        source_map = json.loads((self.root / self.map_ref["path"]).read_bytes())
        source_map["items"]["thm1"]["source_claim_atoms"].append({"id": "theorem.2"})
        map_ref = self.write("audit/paper_statement_map.json", json.dumps(source_map).encode())
        scope = [{"source_item_id": "thm1", "clause_scope": "selected_clauses", "clause_ids": ["theorem.1"]}]
        self.unit.update(source_map_ref=map_ref, source_scope=copy.deepcopy(scope), relationship="mixed")
        self.unit["substantive_change_dispositions"]["mixed"] = "present"
        presentation = self.payload["source_proof_presentations"]["source"]
        presentation.update(source_map_ref=map_ref, source_scope=copy.deepcopy(scope))
        candidate = self.inventory["candidate_universe"]["chosen"]
        candidate.update(source_map_ref=map_ref, source_scope=copy.deepcopy(scope))
        raw = (self.root / self.source_ref["path"]).read_bytes()
        self.unit["mixed_components"] = [
            {"relationship": "substantively_similar", "selector": span(raw, 0, 10), "source_scope": copy.deepcopy(scope)},
            {"relationship": "repaired_source_argument", "selector": span(raw, 10, 20), "source_scope": copy.deepcopy(scope)},
        ]
        def errors():
            renew(self.payload)
            return proof.material_errors(self.payload, repository_root=self.root)
        self.assertEqual(errors(), ())
        unspecified = [{"source_item_id": "thm1", "clause_scope": "unspecified", "clause_ids": []}]
        whole_item = [{"source_item_id": "thm1", "clause_scope": "whole_item", "clause_ids": ["theorem.1", "theorem.2"]}]
        self.assertTrue(proof._scopes_within(unspecified, unspecified))
        self.assertTrue(proof._scopes_within(unspecified, whole_item))
        self.assertFalse(proof._scopes_within(scope, unspecified))
        first = self.unit["mixed_components"][0]
        first["source_scope"][0].update(clause_scope="whole_item", clause_ids=[])
        self.assertTrue(any("mixed proof component exceeds" in error for error in errors()))
        first["source_scope"][0].update(clause_scope="unspecified", clause_ids=[])
        self.assertTrue(any("mixed proof component exceeds" in error for error in errors()))
        first["source_scope"][0].update(clause_scope="selected_clauses", clause_ids=["theorem.2"])
        self.assertTrue(any("mixed proof component exceeds" in error for error in errors()))
        whole = [{"source_item_id": "thm1", "clause_scope": "whole_item", "clause_ids": ["theorem.1", "theorem.2"]}]
        self.unit["source_scope"] = copy.deepcopy(whole)
        presentation["source_scope"] = copy.deepcopy(whole)
        candidate["source_scope"] = copy.deepcopy(whole)
        self.payload["evidence_items"]["thm1"]["source_claim_atom_ids"].append("theorem.2")
        first["source_scope"][0].update(clause_scope="whole_item", clause_ids=["theorem.1"])
        self.assertTrue(any("whole-item proof scope must include every declared source atom" in error for error in errors()))
        first["source_scope"][0]["clause_ids"].append("theorem.2")
        self.assertEqual(errors(), ())


    def test_pending_partial_comparison_is_retained_without_acceptance(self):
        self.assertEqual(rc.shape_errors(self.payload), ())
        self.assertEqual(v2.consistency_errors(self.payload), ())
        self.assertEqual(self.errors(), ())
        self.assertTrue(proof.record_errors(self.payload, require_complete=True))


    def test_argument_attachment_pin_changes_review_material_but_grants_no_authority(self):
        target = self.unit["selected_targets"][0]
        original = proof.material_identity(self.payload, self.unit)
        target["argument_attachment_sha256"] = "b" * 64
        self.assertEqual(rc.shape_errors(self.payload), ())
        self.assertNotEqual(proof.material_identity(self.payload, self.unit), original)
        self.assertTrue(any("material binding is stale" in error for error in proof.record_errors(self.payload)))
        renew(self.payload)
        self.assertEqual(self.errors(), ())
        self.unit["review"]["state"] = "accepted"
        renew(self.payload)
        self.assertTrue(any("endpoint-to-argument-material binding" in error for error in self.errors()))
        target["argument_attachment_sha256"] = True
        self.assertTrue(rc.shape_errors(self.payload))


    def test_v2_upgrade_preserves_every_statement_field_and_identity(self):
        upgraded = proof.upgrade_v2(self.legacy)
        for key, value in self.legacy.items():
            if key != "schema": self.assertEqual(upgraded[key], value)
        self.assertEqual(v2.legacy_view(upgraded), v2.legacy_view(self.legacy))
        self.assertFalse(upgraded["proof_relationship_inventory_review"]["complete"])
        self.assertEqual(upgraded["proof_relationship_units"], {})
        self.assertEqual(v2.public_projection(upgraded), v2.public_projection(self.legacy))
        # An actual unissued proof unit must never disappear from a result-only
        # public projection, even though an empty unissued lane can be omitted.
        self.assertEqual(proof.record_errors(self.payload, require_complete=False), ())
        with self.assertRaisesRegex(rc.ClassificationError, "public proof projection"):
            v2.public_projection(self.payload)


    def test_legacy_predecessor_is_readable_but_not_a_public_format(self):
        _basis, predecessor = fixture()
        self.assertEqual(rc.shape_errors(predecessor), ())
        with self.assertRaisesRegex(rc.ClassificationError, "upgrade legacy"):
            rc.public_projection(predecessor)
        self.assertTrue(rc.public_record_errors({"projection": "public_result_classification_v1"}))

    def test_exact_statement_does_not_infer_a_proof_classification(self):
        pending = proof.upgrade_v2(self.legacy)
        self.assertEqual(proof.record_errors(pending), ())
        self.assertTrue(proof.record_errors(pending, require_complete=True))
        self.assertIsNone(pending["proof_relationship_inventory_review"]["candidate_universe"])



class NativeMixedGapTests(unittest.TestCase):
    def setUp(self):
        policy = rc.policy()
        self.payload = {'policy_version': policy['version'], 'policy_sha256': rc.digest(policy),
                        'evidence_items': {'source': {'proof_evidence': {'coverage': 'partial'}}}}
        self.component = {'evidence_ref': 'source', 'source_claim_atom_ids': ['s1'],
            'facts': {'relationship': 'additional_assumptions',
                'premise_findings': [{'condition':'Finite second moment', 'provenance':'additional',
                    'necessity':'unknown', 'evidence_refs':['source:fixture'], 'reason':'Explicit in target.'}],
                'material_differences': [], 'unresolved_obligations': []}, 'additional_findings': []}

    def test_proof_gap_does_not_erase_checked_additional_assumption(self):
        self.assertEqual(v2.component_labels(self.payload,self.component),
                         ['formalization_gap','additional_assumptions'])

    def test_proof_gap_does_not_erase_supported_source_clarification(self):
        fact = self.component['facts']
        fact['relationship'] = 'clarified_interpretation'
        fact['premise_findings'][0]['provenance'] = 'supported_interpretation'
        self.assertEqual(v2.component_labels(self.payload,self.component),
                         ['formalization_gap','source_clarification'])

    def reviewed_gap_fixture(self, outcome):
        basis, payload = reviewed_fixture()
        item = basis.items['thm1']
        item['proof_evidence']['coverage'] = 'partial'
        item['semantic_review_ref']['approved_context_refs'] = [{
            'id':'fixture-extra-premise','kind':'maintainer_approved_additional_assumptions',
            'record_sha256':'b' * 64}]
        payload['evidence_items']['thm1'] = v2.evidence_item(item)
        payload['evidence_binding_sha256'] = rc.digest(payload['evidence_items'])
        component = payload['components']['thm1']
        component['comparison_input_sha256'] = rc.digest(v2.semantic_input(payload['evidence_items']['thm1']))
        component['facts'].update(copy.deepcopy(self.component['facts']))
        component['public_explanation'] = 'The proof is incomplete and the target adds a moment condition.'
        identity = v2.comparison_identity(component)
        component['review']['facts_sha256'] = identity
        component['review']['proposed_label'] = 'formalization_gap'
        component['review']['decision'].update(input_sha256=identity, outcome=outcome)
        return basis, payload

    def test_explicitly_reviewed_mixed_result_survives_public_projection(self):
        basis, payload = self.reviewed_gap_fixture(['formalization_gap', 'additional_assumptions'])
        self.assertEqual(v2.consistency_errors(payload, basis=basis), ())
        public = v2._public_projection_validated(payload)
        self.assertEqual(public['components']['thm1']['labels'], ['formalization_gap', 'additional_assumptions'])
        self.assertEqual(v2.public_record_errors(public), ())

    def test_gap_only_historical_review_is_not_silently_rewritten(self):
        basis, payload = self.reviewed_gap_fixture(['formalization_gap'])
        self.assertTrue(any('review decision' in problem
                            for problem in v2.consistency_errors(payload, basis=basis)))
        self.assertEqual(payload['components']['thm1']['review']['decision']['outcome'], ['formalization_gap'])

    def test_unresolved_source_obligation_does_not_become_an_asserted_assumption(self):
        self.component['facts']['unresolved_obligations'] = ['Source implication is not reviewed.']
        self.assertEqual(v2.component_labels(self.payload,self.component), ['formalization_gap'])

    def test_unproved_changed_conclusion_does_not_become_corrected_result(self):
        self.component['facts'].update(relationship='changed_conclusion',premise_findings=[],
            material_differences=[{'kind':'conclusion','scope':'statement','source':'Source result',
                'formalized':'Target result','evidence_refs':['fixture'],'source_refuted':False}])
        self.assertEqual(v2.component_labels(self.payload,self.component), ['formalization_gap'])

    def test_proved_additional_assumption_is_unchanged(self):
        self.payload['evidence_items']['source']['proof_evidence']['coverage']='proved'
        self.assertEqual(v2.component_labels(self.payload,self.component), ['additional_assumptions'])


if __name__ == "__main__":
    unittest.main()

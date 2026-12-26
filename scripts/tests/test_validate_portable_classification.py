"""Adversarial checks for portable source/target linkage."""
import copy
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

import jsonschema

from scripts.validate_portable_classification import parse_json, validate

EXAMPLE = Path(__file__).resolve().parents[2] / "docs/examples/portable-classification"


class PortableClassificationTest(unittest.TestCase):
    def setUp(self):
        self.raw = (EXAMPLE / "source_map.json").read_bytes()
        self.bindings = json.loads((EXAMPLE / "target_bindings.json").read_text())
        self.comparisons = json.loads((EXAMPLE / "comparisons.json").read_text())

    def test_shared_target_multiple_comparisons_and_unmatched_source(self):
        self.assertEqual(validate(self.raw, self.bindings, self.comparisons), [])
        self.assertIn("unformalized", parse_json(self.raw)["items"])
        self.assertNotIn("unformalized", {b["source_item_id"] for b in self.bindings})

    def test_statement_placement_accepts_unknown_and_rejects_invalid_values(self):
        from scripts.source_coverage_scope import (
            NAMED_THEORETICAL_STATEMENTS, source_item_coverage_sha256,
            source_map_cache_semantic_sha256, source_map_structural_errors,
        )

        source = parse_json(self.raw)
        item = source["items"]["theorem_1"]
        item_digest = source_item_coverage_sha256(item, NAMED_THEORETICAL_STATEMENTS)
        map_digest = source_map_cache_semantic_sha256(source)
        for value in ("main_text", "appendix", "supplement", "unknown", None):
            with self.subTest(placement=value):
                item["statement_placement"] = value
                self.assertEqual(validate(json.dumps(source).encode(), [], []), [])
                self.assertEqual(source_map_structural_errors({"result": item}), [])
                self.assertEqual(source_item_coverage_sha256(item, NAMED_THEORETICAL_STATEMENTS), item_digest)
                self.assertEqual(source_map_cache_semantic_sha256(source), map_digest)
        del item["statement_placement"]
        self.assertEqual(validate(json.dumps(source).encode(), [], []), [])
        self.assertEqual(source_map_structural_errors({"result": item}), [])
        self.assertNotEqual(source_item_coverage_sha256({**item, "Statement_Placement": "main_text"},
                                                        NAMED_THEORETICAL_STATEMENTS), item_digest)
        for value in ("main", "garbage", 3):
            with self.subTest(placement=value):
                item["statement_placement"] = value
                self.assertTrue(any("invalid reported statement placement" in problem
                                    for problem in validate(json.dumps(source).encode(), [], [])))
                self.assertTrue(any("invalid reported statement placement" in problem
                                    for problem in source_map_structural_errors({"result": item})))

    def test_impact_grade_confidence_is_separate_and_optional(self):
        config = Path(__file__).resolve().parents[2] / "config"
        for filename, definition in (("audit_learning_observation.schema.json", "source_impact"),
                                     ("classification_impact_annotations.schema.json", "gap_impact")):
            schema = json.loads((config / filename).read_text())
            schema = {**schema, "$ref": "#/definitions/" + definition}
            validator = jsonschema.Draft7Validator(schema)
            for impact in ({"grade": "minor", "rationale": "Example"},
                           {"grade": "minor", "rationale": "Example", "grade_confidence": "tentative"},
                           {"grade": "minor", "rationale": "Example", "grade_confidence": "firm"},
                           {"grade": None, "rationale": "Unassessed", "grade_confidence": None}):
                with self.subTest(schema=filename, impact=impact):
                    self.assertTrue(validator.is_valid(impact))
            self.assertFalse(validator.is_valid({"grade": None, "rationale": "Unassessed",
                                                "grade_confidence": "tentative"}))
            self.assertFalse(validator.is_valid({"grade": "minor", "rationale": "Example",
                                                "grade_confidence": "confirmed"}))

    def test_lean_strengthening_is_structured_and_requires_support(self):
        rows = copy.deepcopy(self.comparisons)
        facts = rows[0]["facts"]
        facts["relationship"] = "strengthening"
        facts["logical_specialization"] = {
            "argument": "The Lean conclusion implies the selected source conclusion.",
            "evidence_refs": ["implication-review"], "verified": True,
        }
        self.assertEqual(validate(self.raw, self.bindings, rows), [])
        facts["logical_specialization"]["verified"] = False
        self.assertTrue(validate(self.raw, self.bindings, rows))
        facts["logical_specialization"]["verified"] = True
        facts["premise_findings"] = [{"condition": "The parameter is positive.",
            "provenance": "additional", "necessity": "unknown",
            "evidence_refs": ["target"], "reason": "The source does not establish it."}]
        self.assertTrue(validate(self.raw, self.bindings, rows))

    def test_gap_still_requires_evidence_for_a_strengthening_relationship(self):
        rows = copy.deepcopy(self.comparisons)
        row = rows[0]
        row["proposed_classification"] = "formalization_gap"
        facts = row["facts"]
        facts["relationship"] = "strengthening"
        self.assertTrue(validate(self.raw, self.bindings, rows))
        facts["logical_specialization"] = {
            "argument": "The target implies the selected source claim.",
            "evidence_refs": ["implication-review"], "verified": True,
        }
        self.assertEqual(validate(self.raw, self.bindings, rows), [])
        facts["premise_findings"] = [{"condition": "The parameter is positive.",
            "provenance": "additional", "necessity": "unknown",
            "evidence_refs": ["target"], "reason": "The source does not establish it."}]
        self.assertTrue(validate(self.raw, self.bindings, rows))
        facts["premise_findings"] = []
        facts["relationship"] = "equivalent"
        self.assertTrue(validate(self.raw, self.bindings, rows))
        facts["relationship"] = "strengthening"
        del facts["logical_specialization"]
        facts["rate_comparison"] = {"source_bound": "2/n", "proved_bound": "1/n",
            "varying_parameters": ["n"], "fixed_parameters": [],
            "specialization_evidence_refs": ["argument:n-positive"], "verified": True}
        self.assertEqual(validate(self.raw, self.bindings, rows), [])

    def test_comparison_role_must_be_explicit(self):
        broken = copy.deepcopy(self.comparisons)
        del broken[0]["observation_role"]
        self.assertTrue(any("observation_role" in issue for issue in
                            validate(self.raw, self.bindings, broken)))

    def test_unresolved_comparison_still_validates_evidence(self):
        rows = copy.deepcopy(self.comparisons)
        row = rows[0]
        row["proposed_classification"] = "unresolved"
        row["facts"]["relationship"] = "unresolved"
        premise = {"condition": "The parameter is positive", "provenance": "additional",
                   "necessity": "unknown", "evidence_refs": ["argument:example"],
                   "reason": "The argument is incomplete",
                   "qualification_evidence": {"certainty": "suspected",
                       "evidence_level": "partial_mathematical_argument",
                       "explanation": "The argument is incomplete", "evidence_refs": ["argument:example"]}}
        row["facts"]["premise_findings"] = [premise]
        self.assertEqual(validate(self.raw, self.bindings, rows), [])
        premise["necessity"] = "necessary"
        self.assertTrue(any("suspected qualification" in error for error in
                            validate(self.raw, self.bindings, rows)))

    def test_documented_commands_work_directly_without_pythonpath(self):
        root = EXAMPLE.parents[2]
        env = {**os.environ, "PYTHONPATH": ""}
        commands = [
            ["scripts/portable_draft_capture.py", "--help"],
            ["scripts/validate_portable_classification.py", str(EXAMPLE / "source_map.json"),
             str(EXAMPLE / "target_bindings.json"), str(EXAMPLE / "comparisons.json")],
            ["scripts/select_human_classification_examples.py",
             "scripts/tests/fixtures/synthetic-calibration.jsonl", "--domain", "result_relationship",
             "--exclude-family", "SyntheticFamily", "--query", "typo notation", "--limit", "1"],
        ]
        for command in commands:
            with self.subTest(command=command[0]):
                result = subprocess.run([sys.executable, *command], cwd=root, env=env,
                                        capture_output=True, text=True, check=False)
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_source_bytes_are_the_authority(self):
        changed = self.raw.replace(b"Zero equals zero", b"Zero equals one", 1)
        self.assertTrue(any("source-map identity differs" in e for e in
                            validate(changed, self.bindings, self.comparisons)))
        self.assertTrue(any("duplicate JSON key" in e for e in
                            validate(b'{"paper":"a","paper":"b"}', [], [])))

    def test_source_and_comparison_identifiers_are_nonblank(self):
        for kind in ("item", "clause"):
            for identifier in ("", "   "):
                with self.subTest(kind=kind, identifier=identifier):
                    source = parse_json(self.raw)
                    if kind == "item":
                        source["items"][identifier] = source["items"].pop("unformalized")
                    else:
                        source["items"]["unformalized"]["source_claim_atoms"][0]["id"] = identifier
                    self.assertTrue(validate(json.dumps(source).encode(), [], []))
        broken = copy.deepcopy(self.comparisons)
        broken[0]["comparison_id"] = "   "
        self.assertTrue(validate(self.raw, self.bindings, broken))

    def test_conflicting_target_or_duplicate_binding_is_rejected(self):
        broken = copy.deepcopy(self.bindings)
        broken[1]["target_sha256"] = "0" * 64
        self.assertTrue(any("conflicting target identity" in e for e in
                            validate(self.raw, broken, self.comparisons)))
        broken = self.bindings + [self.bindings[0]]
        self.assertTrue(any("duplicate source-item binding" in e for e in
                            validate(self.raw, broken, self.comparisons)))

    def test_platform_theorem_identity_is_unique_but_can_bind_multiple_items(self):
        bindings = copy.deepcopy(self.bindings)
        for binding in bindings:
            binding["theorem_id"] = "platform-theorem"
        self.assertEqual(validate(self.raw, bindings, self.comparisons), [])
        conflicting = copy.deepcopy(bindings)
        conflicting[1]["theorem_id"] = "different-theorem"
        self.assertTrue(any("conflicting platform theorem identity" in e for e in
                            validate(self.raw, conflicting, self.comparisons)))
        aliased = copy.deepcopy(bindings)
        aliased[1]["target_id"] = "another-target"
        self.assertTrue(any("platform theorem bound to multiple target IDs" in e for e in
                            validate(self.raw, aliased, self.comparisons)))
        aliased[1]["theorem_id"] = "another-theorem"
        comparisons = copy.deepcopy(self.comparisons)
        for comparison in comparisons:
            if comparison["source_item_id"] == aliased[1]["source_item_id"]:
                comparison["target_id"] = "another-target"
        self.assertEqual(validate(self.raw, aliased, comparisons), [])
        aliased[1]["theorem_id"] = "   "
        self.assertTrue(validate(self.raw, aliased, self.comparisons))

    def test_unknown_or_duplicate_clauses_and_unbound_targets_are_rejected(self):
        for clauses in (["missing"], ["t1.claim", "t1.claim"]):
            broken = copy.deepcopy(self.bindings)
            broken[0]["source_claim_atom_ids"] = clauses
            self.assertTrue(validate(self.raw, broken, self.comparisons))
        broken = copy.deepcopy(self.comparisons)
        broken[0]["target_id"] = "missing"
        self.assertTrue(any("do not resolve" in e for e in
                            validate(self.raw, self.bindings, broken)))

    def test_proposed_label_must_match_facts(self):
        broken = copy.deepcopy(self.comparisons)
        broken[0]["proposed_classification"] = "additional_assumptions"
        self.assertTrue(any("conflicts with recorded facts" in e for e in
                            validate(self.raw, self.bindings, broken)))

    def test_finding_preserves_item_clause_pairs_when_ids_repeat(self):
        import hashlib
        source = parse_json(self.raw)
        for sid in ("theorem_1", "lemma_a"):
            source["items"][sid]["source_claim_atoms"].append({"id": "shared"})
        raw = json.dumps(source).encode()
        digest = hashlib.sha256(raw).hexdigest()
        bindings, comparisons = copy.deepcopy(self.bindings), copy.deepcopy(self.comparisons)
        for row in bindings + comparisons:
            row["source_map_sha256"] = digest
        scopes = [{"paper": "SyntheticPaper", "source_item_ids": [sid], "clause_ids": [clause]}
                  for sid, clause in (("theorem_1", "shared"), ("lemma_a", "la.claim"))]
        finding = {"id": "f1", "kind": "unproved_obligation", "stage": "proof",
                   "affected_scopes": scopes, "clause_scope": "selected_clauses",
                   "lean_targets": [], "evidence": [{"artifact_ref": {"path": "source",
                   "sha256": "0" * 64}, "selector": "theorem", "kind": "source"}],
                   "consequence": "possible_proof_gap",
                   "uncertainty": {"state": "unknown", "reason": "unknown"},
                   "capture_mode": "contemporaneous"}
        intake = {"schema": 2, "artifact_kind": "pending_result_classification_intake",
                  "paper": "SyntheticPaper", "state": "pending", "acceptance_credential": False,
                  "input_files": {"audit/paper_statement_map.json": digest},
                  "source_map_item_ids": sorted(source["items"]), "transport_state": "current_basis_available",
                  "reason": "Pending review", "blocker_codes": ["review_not_started"],
                  "resolution_needed": ["Review"], "assessment": None, "findings": [finding],
                  "context_requests": [{"id": "r1", "finding_id": "f1", "requested_kind": "proof_evidence",
                      "supplier_owner": "reviewer", "selector": {"paper": "SyntheticPaper",
                      "source_item_ids": ["theorem_1"], "clause_ids": ["shared"],
                      "lean_declarations": [], "artifact_path": None, "expected_sha256": None},
                      "reason": "Need proof evidence"}]}
        finding["native_finding_refs"] = [{"paper": "SyntheticPaper",
            "artifact_ref": {"path": "evidence.json", "sha256": "0" * 64},
            "origin_pointer": "/defects/0", "native_id": "native-1",
            "source_item_ids": ["theorem_1", "lemma_a"]}]
        self.assertEqual(validate(raw, bindings, comparisons, intake), [])
        selector = intake["context_requests"][0]["selector"]
        selector["clause_ids"] = ["la.claim"]
        self.assertTrue(any("scope exceeds" in issue for issue in
                            validate(raw, bindings, comparisons, intake)))
        selector["clause_ids"] = ["shared"]
        finding["affected_scopes"] = [{"paper": "SyntheticPaper",
            "source_item_ids": ["theorem_1", "lemma_a"], "clause_ids": ["shared", "la.claim"]}]
        self.assertTrue(any("split ambiguous scopes" in issue for issue in
                            validate(raw, bindings, comparisons, intake)))

    def test_source_error_evidence_must_bind_its_source(self):
        broken = copy.deepcopy(self.comparisons)
        broken[0]["proposed_classification"] = "unresolved"
        broken[0]["facts"]["material_differences"] = [{
            "kind": "formula", "scope": "statement", "source": "source",
            "formalized": "target", "evidence_refs": ["source"], "source_refuted": False,
            "source_error_evidence": {"state": "pending", "kind": "mathematical_argument",
                "source_claim_atom_ids": ["t1.claim"], "source_component_sha256s": {"t1.claim": "0" * 64},
                "source_bundle_sha256": "0" * 64, "governing_context_sha256": "0" * 64,
                "argument": "Candidate argument", "full_source_domain_checked": False,
                "lean_proof_refs": [], "evidence_refs": ["source"]}}]
        self.assertTrue(any("source-error evidence" in e for e in
                            validate(self.raw, self.bindings, broken)))

    def test_incorrect_can_use_portable_confirmed_counterexample_evidence(self):
        import hashlib
        from scripts.result_classification import digest
        from scripts.source_claim_atom_schema import obligation_source_component_sha256
        from scripts.source_review_input import source_semantic_input_bundle, validated_approved_review_contexts

        source = parse_json(self.raw)
        item = source['items']['theorem_1']
        quote = 'Synthetic source claim.'
        quote_sha = hashlib.sha256(quote.encode()).hexdigest()
        item['source_anchor_evidence'] = [{'path': 'source.txt', 'line_start': 1, 'line_end': 1,
                                           'quoted_text': quote, 'quoted_text_sha256': quote_sha}]
        atom = item['source_claim_atoms'][0]
        atom.update(source_quote_sha256=quote_sha, identity_schema=2)
        raw = json.dumps(source).encode()
        bindings, comparisons = copy.deepcopy(self.bindings), copy.deepcopy(self.comparisons)
        for row in bindings + comparisons:
            row['source_map_sha256'] = hashlib.sha256(raw).hexdigest()
        _, bundle_sha, error = source_semantic_input_bundle(item, require_context_roles=True)
        contexts, context_error = validated_approved_review_contexts(item)
        self.assertFalse(error or context_error)
        for kind in ('mathematical_argument', 'lean_refutation'):
            with self.subTest(kind=kind):
                rows = copy.deepcopy(comparisons)
                row = rows[0]
                row['proposed_classification'] = 'incorrect'
                row['facts']['relationship'] = 'unresolved'
                row['facts']['unresolved_obligations'] = ['No replacement provided.']
                proofs = [] if kind == 'mathematical_argument' else [{
                    'source_item_id': 'theorem_1', 'proof_endpoint_sha256': 'a' * 64,
                    'proof_realization_sha256': 'b' * 64}]
                evidence = {'state': 'demonstrated', 'kind': kind, 'source_claim_atom_ids': ['t1.claim'],
                    'source_component_sha256s': {'t1.claim': obligation_source_component_sha256(atom)},
                    'source_bundle_sha256': bundle_sha, 'governing_context_sha256': digest(contexts),
                    'argument': 'Synthetic source-domain counterexample.', 'full_source_domain_checked': True,
                    'lean_proof_refs': proofs, 'evidence_refs': ['host:evidence']}
                row['facts']['material_differences'] = [{'kind': 'conclusion', 'scope': 'statement',
                    'source': 'Synthetic claim.', 'formalized': 'No replacement.',
                    'evidence_refs': ['source_domain_counterexample:host:evidence'], 'source_refuted': True,
                    'source_error_evidence': evidence, 'qualification_evidence': {'certainty': 'confirmed',
                        'evidence_level': kind, 'explanation': 'Synthetic demonstration.', 'evidence_refs': ['host:evidence']}}]
                self.assertEqual(validate(raw, bindings, rows), [])
                if kind == 'lean_refutation':
                    evidence['lean_proof_refs'] = []
                    self.assertTrue(validate(raw, bindings, rows))
                    evidence['lean_proof_refs'] = proofs
                evidence['source_bundle_sha256'] = '0' * 64
                self.assertTrue(any('source-error evidence' in e for e in validate(raw, bindings, rows)))

    def test_finding_scope_and_intake_source_pin_resolve_without_targets(self):
        import hashlib
        scope = {"paper": "SyntheticPaper", "source_item_ids": ["theorem_1"],
                 "clause_ids": ["t1.claim"]}
        finding = {"id": "f1", "kind": "unproved_obligation", "stage": "proof",
                   "affected_scopes": [scope], "clause_scope": "selected_clauses",
                   "lean_targets": [], "evidence": [{"artifact_ref": {"path": "source",
                   "sha256": "0" * 64}, "selector": "theorem", "kind": "source"}],
                   "consequence": "possible_proof_gap",
                   "uncertainty": {"state": "unknown", "reason": "unknown"},
                   "capture_mode": "contemporaneous"}
        intake = {"schema": 2, "artifact_kind": "pending_result_classification_intake",
                  "paper": "SyntheticPaper", "state": "pending", "acceptance_credential": False,
                  "input_files": {"audit/paper_statement_map.json": hashlib.sha256(self.raw).hexdigest()},
                  "source_map_item_ids": ["lemma_a", "theorem_1", "unformalized"], "transport_state": "current_basis_available",
                  "reason": "Pending review", "blocker_codes": ["review_not_started"],
                  "resolution_needed": ["Review"], "assessment": None, "findings": [finding],
                  "context_requests": [{"id": "r1", "finding_id": "f1", "requested_kind": "proof_evidence",
                  "supplier_owner": "reviewer", "selector": {"paper": "SyntheticPaper",
                  "source_item_ids": ["theorem_1"], "clause_ids": ["t1.claim"],
                  "lean_declarations": [], "artifact_path": None, "expected_sha256": None},
                  "reason": "Need proof evidence"}]}
        self.assertEqual(validate(self.raw, self.bindings, self.comparisons, intake), [])
        # A request may narrow a whole-item finding to one declared clause.
        whole = copy.deepcopy(intake)
        whole["findings"][0]["clause_scope"] = "whole_items"
        whole["findings"][0]["affected_scopes"][0]["clause_ids"] = []
        self.assertEqual(validate(self.raw, self.bindings, self.comparisons, whole), [])
        whole["context_requests"][0]["selector"]["clause_ids"] = ["la.claim"]
        self.assertTrue(any("scope does not resolve" in issue for issue in
                            validate(self.raw, self.bindings, self.comparisons, whole)))
        # These host identities and digests are synthetic; neither asserts review.
        supplied = copy.deepcopy(intake)
        supplied["context_supplies"] = [{"id": "s1", "request_id": "r1",
            "supplier_id": "inventory-contributor",
            "artifacts": [{"id": "host:choice-predicate-evidence",
                "sha256": "a" * 64}],
            "successor_reviews": [{"id": "host:review-1",
                "sha256": "b" * 64}]}]
        self.assertEqual(validate(self.raw, self.bindings, self.comparisons, supplied), [])
        pending = copy.deepcopy(supplied["context_supplies"][0])
        pending.update(id="s2", supplier_id=None, successor_reviews=[])
        supplied["context_supplies"].append(pending)
        self.assertEqual(validate(self.raw, self.bindings, self.comparisons, supplied), [])
        for mutation in ("missing_request", "duplicate_id", "no_artifact", "blank_supplier"):
            bad = copy.deepcopy(supplied)
            if mutation == "missing_request":
                bad["context_supplies"][0]["request_id"] = "other-owner-request"
            elif mutation == "duplicate_id":
                bad["context_supplies"][1]["id"] = "s1"
            elif mutation == "no_artifact":
                bad["context_supplies"][0]["artifacts"] = []
            else:
                bad["context_supplies"][0]["supplier_id"] = " "
            with self.subTest(mutation=mutation):
                self.assertTrue(validate(self.raw, self.bindings, self.comparisons, bad))
        ambiguous = copy.deepcopy(intake)
        ambiguous["findings"][0]["clause_scope"] = "whole_items"
        self.assertTrue(any("whole-item finding cannot select clauses" in issue for issue in
                            validate(self.raw, self.bindings, self.comparisons, ambiguous)))
        graded_gap = copy.deepcopy(intake)
        graded_gap["findings"][0]["gap_impact"] = {"grade": "very_minor", "rationale": "Boundary case"}
        self.assertEqual(validate(self.raw, self.bindings, self.comparisons, graded_gap), [])
        graded_gap["findings"][0]["kind"] = "source_error_claim"
        self.assertTrue(validate(self.raw, self.bindings, self.comparisons, graded_gap))
        clarification = copy.deepcopy(intake)
        clarification['findings'][0].update(kind='source_clarification',
            consequence='source_interpretation',
            source_impact={'grade': 'very_minor', 'rationale': 'Intended domain'})
        self.assertEqual(validate(self.raw, self.bindings, self.comparisons, clarification), [])
        inconsistent = copy.deepcopy(clarification)
        inconsistent['findings'][0]['consequence'] = 'possible_source_error'
        self.assertTrue(validate(self.raw, self.bindings, self.comparisons, inconsistent))
        proof_issue = copy.deepcopy(intake)
        proof_issue['findings'][0].update(kind='source_proof_issue', stage='proof',
            consequence='possible_source_proof_issue',
            source_impact={'grade': 'very_minor', 'rationale': 'Local proof step'})
        self.assertEqual(validate(self.raw, self.bindings, self.comparisons, proof_issue), [])
        inconsistent = copy.deepcopy(proof_issue)
        inconsistent['findings'][0]['stage'] = 'result_relationship'
        self.assertTrue(validate(self.raw, self.bindings, self.comparisons, inconsistent))
        broken = copy.deepcopy(self.comparisons)
        broken[0]["candidate_source_error"] = {
            "classification": "possible_source_error", "finding_id": "missing",
            "certainty": "suspected", "evidence_level": "mathematical_argument",
            "argument_status": "pending", "instance": {"x": 1}, "evidence_refs": ["source"]}
        self.assertTrue(any("source-error finding" in e for e in
                            validate(self.raw, self.bindings, broken, intake)))
        self.assertTrue(any("requires an intake" in e for e in
                            validate(self.raw, self.bindings, broken)))
        bad = copy.deepcopy(intake)
        bad["findings"][0]["kind"] = "source_error_claim"
        bad["findings"][0]["clause_scope"] = "whole_items"
        broken[0]["candidate_source_error"]["finding_id"] = "f1"
        self.assertTrue(any("source-error finding" in e for e in
                            validate(self.raw, self.bindings, broken, clarification)))
        self.assertTrue(any("source-error finding" in e for e in
                            validate(self.raw, self.bindings, broken, proof_issue)))
        self.assertTrue(any("source-error finding" in e for e in
                            validate(self.raw, self.bindings, broken, bad)))
        bad["findings"][0]["affected_scopes"][0]["clause_ids"] = []
        bad["context_requests"][0]["selector"]["clause_ids"] = []
        self.assertEqual(validate(self.raw, self.bindings, broken, bad), [])
        proof_defect = copy.deepcopy(broken)
        candidate = proof_defect[0]["candidate_source_error"]
        candidate.pop("instance")
        candidate.update(evidence_level="source_proof_defect",
                         evidence_summary="A proof step appears incorrect; the statement may still hold.")
        self.assertEqual(validate(self.raw, self.bindings, proof_defect, bad), [])
        verification = {"method": "Lean", "state": "passed", "scope": "Encoded example",
                        "lean_checked_example": True}
        broken[0]["candidate_source_error"]["verification"] = verification
        self.assertEqual(validate(self.raw, self.bindings, broken, bad), [])
        for key, value in (("state", "pending"), ("lean_checked_example", False)):
            invalid = copy.deepcopy(broken)
            invalid[0]["candidate_source_error"]["verification"][key] = value
            self.assertTrue(validate(self.raw, self.bindings, invalid, bad))
        bad = copy.deepcopy(intake)
        bad["findings"][0]["affected_scopes"][0]["clause_ids"] = ["la.claim"]
        self.assertTrue(any("finding scope" in e for e in validate(self.raw, self.bindings, self.comparisons, bad)))
        bad = copy.deepcopy(intake)
        bad["input_files"]["audit/paper_statement_map.json"] = "0" * 64
        self.assertTrue(any("source-map identity" in e for e in validate(self.raw, self.bindings, self.comparisons, bad)))
        for mutation in ("missing_map_pin", "missing_finding", "missing_source", "missing_inventory"):
            bad = copy.deepcopy(intake)
            if mutation == "missing_map_pin":
                del bad["input_files"]["audit/paper_statement_map.json"]
            elif mutation == "missing_finding":
                bad["context_requests"][0]["finding_id"] = "not-a-finding"
            elif mutation == "missing_source":
                bad["context_requests"][0]["selector"]["source_item_ids"] = ["not-an-item"]
            else:
                bad["source_map_item_ids"] = []
            with self.subTest(mutation=mutation):
                self.assertTrue(validate(self.raw, self.bindings, self.comparisons, bad))

    def test_present_malformed_intake_fails(self):
        self.assertTrue(validate(self.raw, self.bindings, self.comparisons, {"findings": {}}))
        self.assertTrue(validate(self.raw, self.bindings, self.comparisons, None))


if __name__ == "__main__":
    unittest.main()

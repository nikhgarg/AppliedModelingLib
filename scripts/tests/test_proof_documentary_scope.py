import copy, json
from scripts import result_proof_relationship as proof
from pathlib import Path
from scripts import report_json_projection as report
from scripts import result_classification_intake as intake
from scripts.tests import test_public_proof_comparison as fixtures

class DocumentaryScopeTests(fixtures.PublicProofComparisonTests):
    def setUp(self):
        super().setUp()
        self.whole = copy.deepcopy(self.unit['source_scope'])

    def check_link(self, scopes):
        data = {'paper': self.payload['paper'], 'navigation': {'source_map_ref': self.map_ref},
                'sections': [{'references': [{'reported_proof_relationship': {'source_scope': scopes}}]}]}
        raw = json.dumps(data).encode()
        ref = self.write(str(report.PENDING_SECTION_RECORD_PATH), raw)
        self.unit['documentary_assertion_ref'] = {'artifact_ref': ref, 'selector': {
            'kind': 'json_pointer', 'origin_pointer': '/sections/0/references/0/reported_proof_relationship'}}
        fixtures.renew(self.payload)
        return proof.material_errors(self.payload, repository_root=self.root)

    def test_valid_pending_report_whole_item_links_to_proof_unit(self):
        folder = self.root / "papers" / self.payload["paper"]
        paragraph = "The full source proof follows the same argument."
        table = "| Result | Status |\n| --- | --- |\n| Theorem 1 | Exact. |"
        text = "# Example\n\n" + "".join(
            f"## {n}. Section {n}\n\n"
            f"{paragraph if n == 7 else table if n == 4 else 'Disclosure.'}\n\n"
            for n in range(1, 22))
        (folder / "FINAL_VALIDATION_REPORT.md").write_text(text)
        intake_record = intake.prepare(folder, transport_state="current_basis_available",
                                       reason="Pending review", resolution_needed=["Review"])
        (folder / intake.INTAKE_PATH).write_text(json.dumps(intake_record))
        self.assertEqual(intake.errors(folder, intake_record), ())
        navigation = report.pending_navigation(folder)
        scope = [{"source_item_id": "thm1", "clause_scope": "whole_item", "clause_ids": ["theorem.1"]}]
        fact = report.reported_proof_relationship(folder, relationship="substantively_similar",
            proof_scope="partial_proof", source_scope=scope, report_paragraph=paragraph)
        coordinate = {"source_item_id": "thm1", "clause_scope": "unspecified", "clause_ids": [],
            "lean_scope": "unknown", "lean_declarations": [],
            "provenance": "source_map_declared_coordinate", "expanded_target_sha256": None}
        reference = {"id": "proof-scope", "kind": "explanation", "source_item_ids": ["thm1"],
            "supplement_ids": [], "annotation_ids": [], "visibility": "public",
            "affected_coordinates": [coordinate], "reported_scope": None,
            "form": "existing_section_heading", "target": report.section_target(folder, 7),
            "reported_proof_relationship": fact}
        document = report.extract_pending("Demo", text, navigation=navigation,
                                          references={7: [reference]}, folder=folder)
        self.assertEqual(report.errors(document, require_review=False, folder=folder), ())
        section = next(i for i, value in enumerate(document["sections"]) if value["number"] == 7)
        raw = json.dumps(document).encode()
        ref = self.write(str(report.PENDING_SECTION_RECORD_PATH), raw)
        self.unit["documentary_assertion_ref"] = {"artifact_ref": ref, "selector": {
            "kind": "json_pointer", "origin_pointer":
                f"/sections/{section}/references/0/reported_proof_relationship"}}
        fixtures.renew(self.payload)
        self.assertEqual(proof.material_errors(self.payload, repository_root=self.root), ())
        self.assertEqual(self.unit["review"]["state"], "pending")
        duplicate = raw[:-1] + b', "paper": "Demo"}'
        self.unit["documentary_assertion_ref"]["artifact_ref"] = self.write(str(report.PENDING_SECTION_RECORD_PATH), duplicate)
        fixtures.renew(self.payload)
        self.assertTrue(any("duplicate field paper" in error for error in
            proof.material_errors(self.payload, repository_root=self.root)))
        self.unit["documentary_assertion_ref"]["artifact_ref"] = self.write(str(report.PENDING_SECTION_RECORD_PATH), raw)
        fixtures.renew(self.payload)
        captured = {p.resolve(): p.read_bytes() for p in self.root.rglob("*") if p.is_file()}
        schema = proof.rc.ROOT / "config/report_sections.schema.json"
        for name in ("report_sections.schema.json", "result_classification_intake.schema.json",
                     "audit_learning_observation.schema.json"):
            schema_file = proof.rc.ROOT / "config" / name
            captured[schema_file] = schema_file.read_bytes()
        self.assertEqual(proof.material_errors(self.payload, repository_root=self.root,
                                               file_bytes_override=captured), ())
        wrong = dict(captured); wrong[(folder / "FINAL_VALIDATION_REPORT.md").resolve()] = b"Changed frozen report"
        self.assertTrue(any("documentary proof report:" in error for error in
            proof.material_errors(self.payload, repository_root=self.root, file_bytes_override=wrong)))
        (folder / "FINAL_VALIDATION_REPORT.md").write_text(text + "Changed.\n")
        self.assertEqual(proof.material_errors(self.payload, repository_root=self.root,
                                               file_bytes_override=captured), ())
        self.assertTrue(any("documentary proof report:" in error for error in
            proof.material_errors(self.payload, repository_root=self.root)))
        missing = dict(captured); missing.pop(schema)
        self.assertIn("documentary proof report: captured pending report schema is missing",
            proof.material_errors(self.payload, repository_root=self.root, file_bytes_override=missing))

    def test_matching_whole_item_scope_grants_no_authority(self):
        reported = copy.deepcopy(self.whole)
        self.assertTrue(any('documentary proof report:' in e for e in self.check_link(reported)))
        self.assertEqual(self.unit['review']['state'], 'pending')

    def test_wrong_scope_kind_and_source_are_rejected(self):
        for key,value in [('source_item_id', 'other'), ('clause_scope', 'unspecified')]:
            s = copy.deepcopy(self.whole); s[0]['clause_ids'] = []; s[0][key] = value
            self.assertIn('documentary proof link belongs to different source scope', self.check_link(s))

    def test_unit_whole_item_needs_all_map_atoms(self):
        self.unit['source_scope'][0]['clause_ids'] = []
        self.payload['source_proof_presentations']['source']['source_scope'][0]['clause_ids'] = []
        s = copy.deepcopy(self.unit['source_scope'])
        self.assertIn('whole-item proof scope must include every declared source atom', self.check_link(s))

    def test_selected_clause_must_match(self):
        self.unit['source_scope'][0]['clause_scope'] = 'selected_clauses'
        self.payload['source_proof_presentations']['source']['source_scope'][0]['clause_scope'] = 'selected_clauses'
        self.inventory['candidate_universe']['chosen']['source_scope'][0]['clause_scope'] = 'selected_clauses'
        s=copy.deepcopy(self.unit['source_scope'])
        self.assertTrue(any('documentary proof report:' in e for e in self.check_link(s)))
        s[0]['clause_ids']=['wrong']
        self.assertIn('documentary proof link belongs to different source scope', self.check_link(s))

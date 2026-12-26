"""Report links preserve whole-item and selected-clause finding scopes."""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from scripts import report_json_projection as report
from scripts import result_classification_intake as intake

EXAMPLE = Path(__file__).resolve().parents[2] / 'docs/examples/portable-classification/source_map.json'


class ReportItemScopeFindingsTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name) / 'SyntheticPaper'
        (self.folder / 'audit').mkdir(parents=True)
        raw = EXAMPLE.read_bytes()
        (self.folder / 'audit/paper_statement_map.json').write_bytes(raw)
        self.map_sha = hashlib.sha256(raw).hexdigest()
        source = json.loads(raw)
        self.scope = {'paper': 'SyntheticPaper', 'source_item_ids': ['theorem_1'], 'clause_ids': []}
        finding = {'id': 'finding-1', 'kind': 'unproved_obligation', 'stage': 'proof',
                   'affected_scopes': [self.scope], 'clause_scope': 'whole_items',
                   'lean_targets': [], 'evidence': [{'artifact_ref': {
                       'path': 'papers/SyntheticPaper/audit/paper_statement_map.json',
                       'sha256': self.map_sha}, 'selector': 'theorem_1', 'kind': 'source'}],
                   'consequence': 'possible_proof_gap',
                   'uncertainty': {'state': 'unknown', 'reason': 'unknown'},
                   'capture_mode': 'contemporaneous'}
        self.payload = {'schema': 2, 'artifact_kind': 'pending_result_classification_intake',
                        'paper': 'SyntheticPaper', 'state': 'pending', 'acceptance_credential': False,
                        'input_files': {'audit/paper_statement_map.json': self.map_sha},
                        'source_map_item_ids': sorted(source['items']),
                        'transport_state': 'current_basis_available', 'reason': 'Pending review',
                        'blocker_codes': ['review_not_started'], 'resolution_needed': ['Review'],
                        'assessment': None, 'findings': [finding],
                        'context_requests': [{'id': 'request-1', 'finding_id': 'finding-1',
                            'requested_kind': 'proof_evidence', 'supplier_owner': 'reviewer',
                            'selector': {'paper': 'SyntheticPaper', 'source_item_ids': ['theorem_1'],
                                         'clause_ids': [], 'lean_declarations': [],
                                         'artifact_path': None, 'expected_sha256': None},
                            'reason': 'Need proof evidence'}]}

    def check(self, payload, source_scopes):
        path = self.folder / 'audit/result_classification_intake.json'
        raw = (json.dumps(payload) + '\n').encode()
        path.write_bytes(raw)
        self.assertEqual(intake.errors(self.folder, payload), ())
        sha = hashlib.sha256(raw).hexdigest()
        link = report.reported_finding_link(
            relation='reported_content_attributed_to_finding', finding_path='audit/result_classification_intake.json',
            finding_sha256=sha, finding_pointer='/findings/0', finding_id='finding-1',
            source_item_ids=[x['source_item_id'] for x in source_scopes], source_scopes=source_scopes)
        record = {'paper': 'SyntheticPaper', 'navigation': {'intake_ref': {'sha256': sha}}}
        return report._finding_document_errors(self.folder, record, {'reported_finding_links': [link]}, {})

    def test_whole_item_link_is_allowed_but_not_expanded(self):
        self.assertEqual(self.check(self.payload, [{'source_item_id': 'theorem_1', 'clause_ids': []}]), ())
        self.assertTrue(self.check(self.payload, [{'source_item_id': 'theorem_1', 'clause_ids': ['t1.claim']}]))
        self.assertTrue(self.check(self.payload, [{'source_item_id': 'lemma_a', 'clause_ids': []}]))

    def test_native_intake_checks_context_supply_links(self):
        payload = copy.deepcopy(self.payload)
        payload['context_supplies'] = [{'id': 's1', 'request_id': 'request-1',
            'supplier_id': None, 'artifacts': [{'id': 'host:artifact'}], 'successor_reviews': []}]
        self.assertEqual(intake.errors(self.folder, payload), ())
        payload['context_supplies'][0]['request_id'] = 'another-intake-request'
        self.assertIn('context supply references an unknown request', intake.errors(self.folder, payload))

    def test_selected_clause_link_requires_matching_nonempty_clauses(self):
        payload = copy.deepcopy(self.payload)
        payload['findings'][0]['clause_scope'] = 'selected_clauses'
        payload['findings'][0]['affected_scopes'][0]['clause_ids'] = ['t1.claim']
        payload['context_requests'][0]['selector']['clause_ids'] = ['t1.claim']
        self.assertEqual(self.check(payload, [{'source_item_id': 'theorem_1', 'clause_ids': ['t1.claim']}]), ())
        self.assertTrue(self.check(payload, [{'source_item_id': 'theorem_1', 'clause_ids': []}]))
        self.assertTrue(self.check(payload, [{'source_item_id': 'theorem_1', 'clause_ids': ['la.claim']}]))

    def test_whole_item_link_cannot_masquerade_as_a_clause_coordinate(self):
        finding = report.reported_finding_link(
            relation='reported_statement_change_addresses_finding',
            finding_path='audit/result_classification_intake.json', finding_sha256='1' * 64,
            finding_pointer='/findings/0', finding_id='finding-1',
            source_item_ids=['theorem_1'],
            source_scopes=[{'source_item_id': 'theorem_1', 'clause_ids': []}])
        coordinate = {'source_item_id': 'theorem_1', 'clause_scope': 'unspecified',
                      'clause_ids': [], 'lean_scope': 'unknown', 'lean_declarations': [],
                      'provenance': 'source_map_declared_coordinate', 'expanded_target_sha256': None}
        ref = {'id': 'ref-1', 'kind': 'explanation', 'source_item_ids': ['theorem_1'],
               'supplement_ids': [], 'annotation_ids': [], 'visibility': 'public',
               'affected_coordinates': [coordinate], 'reported_scope': None,
               'form': 'existing_section_heading',
               'target': {'document_ref': {'path': 'FINAL_VALIDATION_REPORT.md', 'sha256': '2' * 64},
                          'selector': {'kind': 'numbered_section', 'number': 4, 'heading': 'Result',
                                       'start_byte': 0, 'end_byte_exclusive': 1, 'section_sha256': '3' * 64}},
               'reported_statement_change': report.reported_statement_change(
                   change_id='change-1', subject='unknown', kind='unknown'),
               'reported_finding_links': [finding]}
        record = {'schema': 3, 'paper': 'SyntheticPaper',
                  'navigation': {'source_item_ids': ['theorem_1'],
                                 'coordinates_by_item': {'theorem_1': {'clause_ids': ['t1.claim'],
                                                                       'lean_declarations': []}}},
                  'sections': [{'number': 4, 'references': [ref]}]}
        self.assertEqual(report.reference_errors(record), ())
        coordinate['clause_scope'] = 'declared'
        coordinate['clause_ids'] = ['t1.claim']
        self.assertIn('whole-item finding link needs an item-level report coordinate',
                      report.reference_errors(record))

    def test_whole_item_link_survives_pending_report_extraction(self):
        text = '# Example\n\n' + ''.join(f'## {n}. Section {n}\n\nDisclosure.\n\n' for n in range(1, 22))
        (self.folder / 'FINAL_VALIDATION_REPORT.md').write_text(text)
        payload = copy.deepcopy(self.payload)
        payload['input_files']['FINAL_VALIDATION_REPORT.md'] = hashlib.sha256(text.encode()).hexdigest()
        raw = (json.dumps(payload) + '\n').encode()
        (self.folder / 'audit/result_classification_intake.json').write_bytes(raw)
        finding = report.reported_finding_link(
            relation='reported_statement_change_addresses_finding',
            finding_path='audit/result_classification_intake.json',
            finding_sha256=hashlib.sha256(raw).hexdigest(), finding_pointer='/findings/0',
            finding_id='finding-1', source_item_ids=['theorem_1'],
            source_scopes=[{'source_item_id': 'theorem_1', 'clause_ids': []}])
        coordinate = {'source_item_id': 'theorem_1', 'clause_scope': 'unspecified',
                      'clause_ids': [], 'lean_scope': 'unknown', 'lean_declarations': [],
                      'provenance': 'source_map_declared_coordinate', 'expanded_target_sha256': None}
        ref = {'id': 'ref-1', 'kind': 'explanation', 'source_item_ids': ['theorem_1'],
               'supplement_ids': [], 'annotation_ids': [], 'visibility': 'public',
               'affected_coordinates': [coordinate], 'reported_scope': None,
               'form': 'existing_section_heading', 'target': report.section_target(self.folder, 4),
               'reported_statement_change': report.reported_statement_change(
                   change_id='change-1', subject='unknown', kind='unknown'),
               'reported_finding_links': [finding]}
        navigation = report.pending_navigation(self.folder)
        record = report.extract_pending('SyntheticPaper', text, navigation=navigation,
                                        references={4: [ref]}, folder=self.folder)
        self.assertEqual(report.render_text(record), text)
        self.assertEqual(report.errors(record, require_review=False, folder=self.folder), ())


if __name__ == '__main__':
    unittest.main()

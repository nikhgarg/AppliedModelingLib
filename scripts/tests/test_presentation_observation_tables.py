"""Presentation tables preserve source-scope identity and specificity."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from scripts import presentation_audit as worker
from scripts.audit_learning_observations import validate_finding, validate_scope_clauses


class PresentationObservationTablesTests(unittest.TestCase):
    def project(self, scopes, clause_scope='selected_clauses', requests=()):
        finding = {'id': 'f', 'kind': 'presentation_issue', 'stage': 'presentation',
            'affected_scopes': scopes, 'clause_scope': clause_scope, 'lean_targets': [],
            'evidence': [], 'consequence': 'reporting_only',
            'uncertainty': {'state': 'resolved', 'reason': ''}, 'capture_mode': 'contemporaneous'}
        allowed = {'paper': 'SyntheticPaper', 'source_item_ids': ['A', 'B'], 'clause_ids': ['a', 'b']}
        validate_finding(finding, [allowed])
        for scope in scopes:
            validate_scope_clauses(scope, {'A': {'a'}, 'B': {'b'}})
        task = {'paper': 'SyntheticPaper', 'material_identity_sha256': 'a' * 64,
                'source_map_ref': {'sha256': 'b' * 64}}
        visible = {'component_scopes': [{'component_id': 'Ac', 'source_item_id': 'A', 'clause_ids': ['a']},
                                       {'component_id': 'Bc', 'source_item_id': 'B', 'clause_ids': ['b']}]}
        material = {'visible_input': visible, 'subject_id': 'result_table', 'material_identity_sha256': 'c' * 64}
        assessment = {'status': 'completed', 'context_sufficient': True, 'exact_assessments': {},
            'non_exact_assessments': {}, 'findings': [finding], 'context_requests': list(requests),
            'finding_targets': [{'finding_id': 'f', 'component_id': cid, 'criterion': 'report_context'}
                                for cid in ('Ac', 'Bc')]}
        receipt = {'output': {'decision': 'revise', 'presentation_assessment': assessment}}
        with tempfile.TemporaryDirectory() as directory:
            task_path, receipt_path = Path(directory) / 'task.json', Path(directory) / 'receipt.json'
            task_path.write_text('{}'); receipt_path.write_text('{}')
            with patch.object(worker, 'verify_task', return_value=(task, material, {})), \
                 patch.object(worker.issuance, '_presentation_response', return_value={}), \
                 patch.object(worker.issuance, 'validate_output_receipt', return_value=receipt):
                return worker.observation_tables(task_path, receipt_path)

    def test_overlapping_scopes_keep_distinct_keys_and_source_pointers(self):
        scopes = [{'paper': 'SyntheticPaper', 'source_item_ids': ['A'], 'clause_ids': ['a']},
                  {'paper': 'SyntheticPaper', 'source_item_ids': ['A', 'B'], 'clause_ids': ['a', 'b']}]
        result = self.project(scopes)
        rows = result['tables']['reader_finding_source_items']
        keys = result['table_primary_keys']['reader_finding_source_items']
        self.assertEqual(len(rows), 3)
        self.assertEqual(len({tuple(row[key] for key in keys) for row in rows}), 3)
        self.assertEqual([row['scope_pointer'].rsplit('/', 1)[-1] for row in rows], ['0', '1', '1'])

    def test_unpaired_selected_item_is_not_mislabeled_as_whole_item(self):
        scopes = [{'paper': 'SyntheticPaper', 'source_item_ids': ['A', 'B'], 'clause_ids': ['a']}]
        rows = self.project(scopes)['tables']['reader_finding_source_items']
        self.assertEqual([(row['source_item_id'], row['clause_id'], row['clause_scope']) for row in rows],
                         [('A', 'a', 'selected_clauses'), ('B', None, 'selected_clauses')])

    def test_request_clause_scope_stays_explicit_for_unpaired_item(self):
        scopes = [{'paper': 'SyntheticPaper', 'source_item_ids': ['A', 'B'], 'clause_ids': ['a']}]
        request = {'id': 'r', 'finding_id': 'f', 'requested_kind': 'report_reference',
                   'supplier_owner': 'reviewer', 'reason': 'Need the reference.',
                   'selector': {'paper': 'SyntheticPaper', 'source_item_ids': ['A', 'B'],
                       'clause_ids': ['a'], 'lean_declarations': [], 'artifact_path': None,
                       'expected_sha256': None}}
        rows = self.project(scopes, requests=[request])['tables']['reader_request_source_items']
        self.assertEqual([(row['source_item_id'], row['clause_id'], row['clause_scope']) for row in rows],
                         [('A', 'a', 'selected_clauses'), ('B', None, 'selected_clauses')])

    def test_whole_item_scope_is_explicit(self):
        scopes = [{'paper': 'SyntheticPaper', 'source_item_ids': ['A'], 'clause_ids': []}]
        rows = self.project(scopes, clause_scope='whole_items')['tables']['reader_finding_source_items']
        self.assertEqual((rows[0]['clause_id'], rows[0]['clause_scope']), (None, 'whole_items'))


if __name__ == '__main__':
    unittest.main()

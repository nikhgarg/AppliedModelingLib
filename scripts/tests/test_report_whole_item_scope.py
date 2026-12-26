"""A reported whole proof cannot exceed its source-item link."""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import audit_learning_observations as observations
from scripts import report_json_projection as report
from scripts import result_classification as classification
from scripts import result_classification_intake as intake


class ReportedProofScopeTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.folder = Path(temporary.name) / 'SyntheticPaper'
        (self.folder / 'audit').mkdir(parents=True)
        path = report.rc.ROOT / 'docs/examples/portable-classification/source_map.json'
        source = json.loads(path.read_text())
        atom = copy.deepcopy(source['items']['theorem_1']['source_claim_atoms'][0])
        atom['id'] = 't1.other'
        source['items']['theorem_1']['source_claim_atoms'].append(atom)
        (self.folder / 'audit/paper_statement_map.json').write_text(json.dumps(source))
        self.paragraph = 'The full source proof follows the same argument.'
        self.row = '| Theorem 1 | Exact. |'
        table = '| Result | Status |\n| --- | --- |\n' + self.row
        self.text = '# Example\n\n' + ''.join(
            f'## {number}. Section {number}\n\n'
            f'{self.paragraph if number == 7 else table if number == 4 else "Disclosure."}\n\n'
            for number in range(1, 22))
        (self.folder / 'FINAL_VALIDATION_REPORT.md').write_text(self.text)
        payload = intake.prepare(self.folder, transport_state='current_basis_available',
                                 reason='Pending review', resolution_needed=['Review'])
        (self.folder / intake.INTAKE_PATH).write_text(json.dumps(payload))
        self.assertEqual(intake.errors(self.folder, payload), ())
        self.navigation = report.pending_navigation(self.folder)

    def capture(self, *, relationship_scope, coordinate_clauses, explicit_clauses=None):
        scope = [{'source_item_id': 'theorem_1', 'clause_scope': relationship_scope,
                  'clause_ids': ['t1.claim'] if relationship_scope == 'selected_clauses' else ['t1.claim', 't1.other']}]
        if explicit_clauses is not None:
            scope[0]['clause_ids'] = explicit_clauses
        fact = report.reported_proof_relationship(
            self.folder, relationship='substantively_similar',
            proof_scope='whole_proof' if relationship_scope == 'whole_item' else 'partial_proof',
            source_scope=scope, report_paragraph=self.paragraph)
        coordinate = {'source_item_id': 'theorem_1',
            'clause_scope': 'declared' if coordinate_clauses else 'unspecified',
            'clause_ids': coordinate_clauses, 'lean_scope': 'unknown', 'lean_declarations': [],
            'provenance': 'source_map_declared_coordinate', 'expanded_target_sha256': None}
        reference = {'id': 'proof-scope', 'kind': 'explanation', 'source_item_ids': ['theorem_1'],
            'supplement_ids': [], 'annotation_ids': [], 'visibility': 'public',
            'affected_coordinates': [coordinate], 'reported_scope': None,
            'form': 'existing_section_heading', 'target': report.section_target(self.folder, 7),
            'reported_proof_relationship': fact}
        return report.extract_pending('SyntheticPaper', self.text, navigation=self.navigation,
                                      references={7: [reference]}, folder=self.folder)

    def capture_result(self, *, source_scope, coordinate_clauses, labels=('exact',)):
        fact = report.reported_result_classification(
            self.folder, labels=labels, source_scope=source_scope, report_row=self.row)
        coordinate = {'source_item_id': 'theorem_1',
            'clause_scope': 'declared' if coordinate_clauses else 'unspecified',
            'clause_ids': coordinate_clauses, 'lean_scope': 'unknown', 'lean_declarations': [],
            'provenance': 'source_map_declared_coordinate', 'expanded_target_sha256': None}
        reference = {'id': 'result-scope', 'kind': 'explanation', 'source_item_ids': ['theorem_1'],
            'supplement_ids': [], 'annotation_ids': [], 'visibility': 'public',
            'affected_coordinates': [coordinate], 'reported_scope': None,
            'form': 'existing_section_heading', 'target': report.section_target(self.folder, 4),
            'reported_result_classification': fact}
        return report.extract_pending('SyntheticPaper', self.text, navigation=self.navigation,
                                      references={4: [reference]}, folder=self.folder)

    def test_whole_result_cannot_hide_under_single_clause_coordinate(self):
        with self.assertRaisesRegex(report.rc.ClassificationError, 'whole-item reported result classification'):
            self.capture_result(source_scope='whole_items', coordinate_clauses=['t1.claim'])

    def test_incorrect_report_reference_round_trips_without_acceptance(self):
        row = '| Theorem 1 | Incorrect. |'
        self.text = self.text.replace(self.row, row)
        self.row = row
        (self.folder / 'FINAL_VALIDATION_REPORT.md').write_text(self.text)
        payload = intake.prepare(self.folder, transport_state='current_basis_available',
                                 reason='Pending review', resolution_needed=['Review'])
        (self.folder / intake.INTAKE_PATH).write_text(json.dumps(payload))
        self.navigation = report.pending_navigation(self.folder)
        result = self.capture_result(source_scope='whole_items', coordinate_clauses=[], labels=['incorrect'])
        fact = result['sections'][3]['references'][0]['reported_result_classification']
        self.assertEqual(fact['labels'], ['incorrect'])
        self.assertEqual(fact['mathematical_review'], 'not_issued')
        self.assertEqual(report.render_text(result), self.text)
        self.assertEqual(report.errors(result, require_review=False, folder=self.folder), ())

    def test_whole_result_all_clauses_and_item_scope_round_trip(self):
        for coordinate in ([], ['t1.claim', 't1.other']):
            with self.subTest(coordinate=coordinate):
                result = self.capture_result(source_scope='whole_items', coordinate_clauses=coordinate)
                self.assertEqual(report.render_text(result), self.text)
                self.assertEqual(report.errors(result, require_review=False, folder=self.folder), ())

    def test_selected_result_under_matching_coordinate_round_trips(self):
        result = self.capture_result(source_scope='selected_clauses', coordinate_clauses=['t1.claim'])
        self.assertEqual(report.render_text(result), self.text)
        self.assertEqual(report.errors(result, require_review=False, folder=self.folder), ())

    def test_unspecified_proof_scope_does_not_fit_a_selected_subset(self):
        with self.assertRaisesRegex(report.rc.ClassificationError, 'unspecified reported proof scope'):
            self.capture(relationship_scope='unspecified', coordinate_clauses=['t1.claim'], explicit_clauses=[])
        for coordinate in ([], ['t1.claim', 't1.other']):
            with self.subTest(coordinate=coordinate):
                result = self.capture(relationship_scope='unspecified', coordinate_clauses=coordinate, explicit_clauses=[])
                self.assertEqual(report.errors(result, require_review=False, folder=self.folder), ())

    def test_whole_proof_requires_every_map_declared_clause(self):
        for clauses in ([], ['t1.claim'], ['t1.claim', 'not-owned']):
            with self.subTest(clauses=clauses):
                with self.assertRaisesRegex(report.rc.ClassificationError,
                        'whole-item reported proof relationship needs all declared source clauses'):
                    self.capture(relationship_scope='whole_item', coordinate_clauses=[],
                                 explicit_clauses=clauses)

    def test_finding_proof_scope_uses_the_same_whole_item_rule(self):
        source = json.loads((self.folder / 'audit/paper_statement_map.json').read_text())
        scope = [{'source_item_id': 'theorem_1', 'clause_scope': 'whole_item',
                  'clause_ids': ['t1.claim', 't1.other']}]
        fact = report.reported_proof_relationship(self.folder, relationship='substantively_similar',
            proof_scope='partial_proof', source_scope=scope, report_paragraph=self.paragraph)
        ref = fact['evidence']['document_ref']
        finding = {'reported_facts': {'reported_proof_relationship': fact}, 'evidence': [
            {'artifact_ref': {'path': f'papers/{self.folder.name}/{ref["path"]}', 'sha256': ref['sha256']}}]}
        observations.validate_reported_fact_bindings(finding, self.folder, source)
        for clauses in ([], ['t1.claim']):
            fact['source_scope'][0]['clause_ids'] = clauses
            with self.subTest(clauses=clauses), self.assertRaisesRegex(observations.ObservationError, 'needs all declared'):
                observations.validate_reported_fact_bindings(finding, self.folder, source)
        fact['source_scope'][0].update(clause_scope='selected_clauses', clause_ids=['t1.claim'])
        observations.validate_reported_fact_bindings(finding, self.folder, source)

    def test_whole_proof_all_declared_clauses_round_trips(self):
        result = self.capture(relationship_scope='whole_item', coordinate_clauses=['t1.claim', 't1.other'])
        self.assertEqual(report.render_text(result), self.text)
        self.assertEqual(report.errors(result, require_review=False, folder=self.folder), ())

    def test_whole_item_cannot_hide_under_single_clause_coordinate(self):
        with self.assertRaisesRegex(report.rc.ClassificationError, 'whole-item reported proof relationship'):
            self.capture(relationship_scope='whole_item', coordinate_clauses=['t1.claim'])

    def test_whole_item_with_item_coordinate_round_trips(self):
        result = self.capture(relationship_scope='whole_item', coordinate_clauses=[])
        self.assertEqual(report.render_text(result), self.text)
        self.assertEqual(report.errors(result, require_review=False, folder=self.folder), ())

    def test_selected_clause_under_matching_coordinate_round_trips(self):
        result = self.capture(relationship_scope='selected_clauses', coordinate_clauses=['t1.claim'])
        self.assertEqual(report.render_text(result), self.text)
        self.assertEqual(report.errors(result, require_review=False, folder=self.folder), ())


class MixedSourceScopeTests(unittest.TestCase):
    def test_unselected_gap_keeps_multiple_reported_qualifications(self):
        row = '| Theorem 2 | **Additional assumptions; formalization gap.** Context. |'
        link = {'id': 'historical-gap', 'source_item_ids': ['unselected'],
                'reported_result_classification': {
                    'labels': ['formalization_gap', 'additional_assumptions'],
                    'source_scope': 'whole_items', 'target_scope': 'not_selected_by_report_capture',
                    'basis': 'report_text_only', 'mathematical_review': 'not_issued',
                    'evidence': {'selector': {'span_sha256': hashlib.sha256(row.encode()).hexdigest()}}}}
        record = {'schema': 4, 'sections': [{'number': 4, 'references': [link],
                  'parts': [{'ref': 'result_table', 'reported_rows': [
                      {'reference_id': 'historical-gap', 'row': row}]}]}]}
        native = {'schema': 2, 'projection': 'public_result_classification_v2',
                  'evidence_items': {'selected': {}}, 'components': {}}
        with patch.object(report.rc, 'display_rows', return_value=[]):
            rows = report.result_table_rows(record, native)
        self.assertEqual(rows[0]['result'], 'Theorem 2')
        self.assertEqual(rows[0]['comparison'], '**Additional assumptions; formalization gap.** Context.')
        self.assertEqual(rows[0]['component_ids'], [])
        negated = row.replace('Additional assumptions; formalization gap.', 'No formalization gap.')
        record['sections'][0]['parts'][0]['reported_rows'][0]['row'] = negated
        link['reported_result_classification']['evidence']['selector']['span_sha256'] = hashlib.sha256(negated.encode()).hexdigest()
        with patch.object(report.rc, 'display_rows', return_value=[]):
            with self.assertRaises(classification.ClassificationError):
                report.result_table_rows(record, native)

    def test_mixed_selected_unselected_whole_gap_needs_explicit_split(self):
        link = {'id': 'historical-gap', 'source_item_ids': ['selected', 'unselected'],
                'reported_result_classification': {'labels': ['formalization_gap'],
                    'source_scope': 'whole_items', 'evidence': {'selector': {}}}}
        record = {'schema': 4, 'sections': [{'number': 4, 'references': [link],
                  'parts': [{'ref': 'result_table', 'reported_rows': []}]}]}
        native = {'schema': 2, 'projection': 'public_result_classification_v2',
                  'evidence_items': {'selected': {}},
                  'components': {'c1': {'source_item_id': 'selected'}}}
        rows = [{'result': 'Selected theorem', 'comparison': '**Exact.**',
                 'component_ids': ['c1']}]
        with patch.object(report.rc, 'display_rows', return_value=rows):
            with self.assertRaisesRegex(classification.ClassificationError,
                                        'mixed selected and unselected source items'):
                report.result_table_rows(record, native)

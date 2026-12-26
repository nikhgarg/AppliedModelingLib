"""The portable report preserves scope and does not accept bad input."""
import hashlib
import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts.render_portable_comparisons import render

EXAMPLE = Path(__file__).resolve().parents[2] / 'docs/examples/portable-classification'


class PortableReportTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.paper = Path(self.temp.name)
        audit = self.paper / 'audit'
        audit.mkdir()
        for source, target in [('source_map.json', 'paper_statement_map.json'),
                               ('target_bindings.json', 'target_bindings.json'),
                               ('comparisons.json', 'comparison_facts_pending.json')]:
            shutil.copyfile(EXAMPLE / source, audit / target)

    def test_preserves_multiplicity_and_unbound_claim_without_intake(self):
        table = render(self.paper)
        self.assertEqual(table.count('**Exact.'), 3)
        self.assertIn('No target is bound', table)
        self.assertIn('[clause t1.claim]', table)

    def test_displays_recorded_lean_implication(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        rows[0]['facts']['relationship'] = 'strengthening'
        rows[0]['facts']['logical_specialization'] = {
            'argument': 'The Lean conclusion implies the source conclusion.',
            'evidence_refs': ['implication-review'], 'verified': True}
        path.write_text(json.dumps(rows))
        table = render(self.paper)
        self.assertIn('**Exact (Lean implies source).**', table)
        self.assertEqual(table.count('**Exact.**'), 2)

    def test_preserves_supplied_review_qualification(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        rows[0]['provenance']['rationale'] = 'The bridge is tentative; independent review remains pending.'
        path.write_text(json.dumps(rows))
        self.assertIn('The bridge is tentative; independent review remains pending.', render(self.paper))

    def test_displays_all_unresolved_obligations(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        rows[0]['proposed_classification'] = 'formalization_gap'
        rows[0]['facts']['unresolved_obligations'] = [
            'The randomized bridge remains open.', 'General distributions remain open.']
        path.write_text(json.dumps(rows))
        table = render(self.paper)
        self.assertIn('**Formalization gap.**', table)
        self.assertIn('The randomized bridge remains open.', table)
        self.assertIn('General distributions remain open.', table)
        self.assertIn('The randomized bridge remains open.', render(self.paper, concise=True))

    def test_gap_keeps_source_reading_uncertainty_separate(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        row = rows[0]
        row['proposed_classification'] = 'formalization_gap'
        row['gap_impact'] = {'grade': 'very_minor', 'rationale': 'A small bridge remains.'}
        row['facts']['relationship'] = 'unresolved'
        row['facts']['premise_findings'] = [{
            'condition': 'An endpoint optimum suffices', 'provenance': 'supported_interpretation',
            'necessity': 'not_applicable', 'reason': 'The source suggests this reading.',
            'evidence_refs': ['source'], 'qualification_evidence': {
                'certainty': 'suspected', 'evidence_level': 'source_context_interpretation',
                'explanation': 'The intended reading remains uncertain.', 'evidence_refs': ['source']}}]
        for certainty in ('suspected', 'unassessed'):
            with self.subTest(certainty=certainty):
                evidence = row['facts']['premise_findings'][0]['qualification_evidence']
                evidence['certainty'] = certainty
                evidence['evidence_level'] = 'source_context_interpretation' if certainty == 'suspected' else None
                path.write_text(json.dumps(rows))
                table = render(self.paper, concise=True)
                self.assertIn('**Very minor formalization gap.**', table)
                self.assertIn('An endpoint optimum suffices (source reading uncertain)', table)
                self.assertNotIn('formalization gap (suspected)', table)
        row['facts']['premise_findings'][0]['provenance'] = 'additional'
        row['facts']['unresolved_obligations'] = ['The general bridge remains open.']
        row['provenance'].pop('rationale', None)
        path.write_text(json.dumps(rows))
        table = render(self.paper, concise=True)
        self.assertIn('Some comparison evidence remains uncertain.', table)
        self.assertIn('The general bridge remains open.', table)
        row['facts']['premise_findings'][0]['provenance'] = 'supported_interpretation'
        evidence['certainty'] = 'suspected'
        evidence['evidence_level'] = 'partial_mathematical_argument'
        path.write_text(json.dumps(rows))
        self.assertIn('An endpoint optimum suffices (comparison evidence uncertain)', render(self.paper, concise=True))

    def test_exact_marks_an_uncertain_source_reading(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        rows[0]['facts']['premise_findings'] = [{
            'condition': 'The displayed expectation is defined', 'provenance': 'equivalent_convention',
            'necessity': 'not_applicable', 'reason': 'This is the proposed reading.',
            'evidence_refs': ['source'], 'qualification_evidence': {
                'certainty': 'suspected', 'evidence_level': 'source_context_interpretation',
                'explanation': 'The source reading is not settled.', 'evidence_refs': ['source']}}]
        rows[0]['provenance']['rationale'] = 'Exact if the displayed expectation is defined.'
        for certainty in ('suspected', 'unassessed'):
            with self.subTest(certainty=certainty):
                evidence = rows[0]['facts']['premise_findings'][0]['qualification_evidence']
                evidence['certainty'] = certainty
                evidence['evidence_level'] = 'source_context_interpretation' if certainty == 'suspected' else None
                path.write_text(json.dumps(rows))
                table = render(self.paper, concise=True)
                self.assertIn('**Exact (source reading uncertain).**', table)
                self.assertIn('Exact if the displayed expectation is defined.', table)
        evidence['certainty'] = 'suspected'
        evidence['evidence_level'] = 'mathematical_argument'
        path.write_text(json.dumps(rows))
        self.assertIn('**Exact (comparison uncertain).**', render(self.paper, concise=True))

    def test_material_difference_keeps_source_and_review_rationale(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        rows[0]['proposed_classification'] = 'corrected_result'
        rows[0]['facts']['relationship'] = 'changed_conclusion'
        rows[0]['facts']['material_differences'] = [{
            'kind': 'formula', 'scope': 'statement', 'source': 'Source uses n.',
            'formalized': 'Lean uses n + 1.', 'evidence_refs': ['synthetic'],
            'source_refuted': False}]
        rows[0]['provenance']['rationale'] = 'The boundary case remains uncertain.'
        path.write_text(json.dumps(rows))
        table = render(self.paper)
        self.assertIn('Source uses n.', table)
        self.assertIn('Lean uses n + 1.', table)
        self.assertIn('The boundary case remains uncertain.', table)
        concise = render(self.paper, concise=True)
        self.assertIn('Lean uses n + 1.', concise)
        self.assertNotIn('The boundary case remains uncertain.', concise)

    def test_rejects_bad_source_identity_before_rendering(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        data = json.loads(path.read_text())
        data[0]['source_map_sha256'] = '0' * 64
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, 'source-map identity differs'):
            render(self.paper)

    def test_rejects_duplicate_comparison_keys(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        text = path.read_text().replace('"comparison_id": "first"',
                                        '"comparison_id": "first", "comparison_id": "other"', 1)
        path.write_text(text)
        with self.assertRaisesRegex(ValueError, 'duplicate JSON key'):
            render(self.paper)

    def test_proof_repair_does_not_look_like_a_statement_change(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        data = json.loads(path.read_text())
        data[0]['facts']['material_differences'] = [{
            'kind': 'proof', 'scope': 'proof', 'source': 'The proof assumes disjoint sets.',
            'formalized': 'The sets may overlap.', 'evidence_refs': ['proof'],
            'source_refuted': False,
            'proof_change': {'subject': 'source_proof', 'kind': 'defect_repair',
                             'origin_record_ref': None, 'origin_pointer': None}}]
        path.write_text(json.dumps(data))
        table = render(self.paper)
        self.assertIn('**Exact.** Source proof (defect repair) comparison', table)
        self.assertIn('source: The proof assumes disjoint sets. Lean: The sets may overlap.', table)
        data[0]['facts']['material_differences'][0]['proof_change']['subject'] = 'lean_proof'
        path.write_text(json.dumps(data))
        self.assertIn('**Exact.** Lean proof (defect repair) comparison', render(self.paper))

    def test_suspected_proof_issue_does_not_change_exact_statement_certainty(self):
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        rows[0]['facts']['material_differences'] = [{
            'kind': 'proof', 'scope': 'proof', 'source': 'A source proof step.',
            'formalized': 'A different Lean proof step.', 'evidence_refs': ['proof'],
            'source_refuted': False,
            'proof_change': {'subject': 'source_proof', 'kind': 'defect_repair',
                             'origin_record_ref': None, 'origin_pointer': None},
            'qualification_evidence': {'certainty': 'suspected',
                'evidence_level': 'source_proof_defect', 'explanation': 'Pending review.',
                'evidence_refs': ['proof']}}]
        path.write_text(json.dumps(rows))
        table = render(self.paper)
        self.assertIn('**Exact.** Source proof (defect repair; suspected) comparison', table)
        self.assertNotIn('**Exact (suspected).**', table)

    def with_source_finding(self, label, comparison_grade, source_grade, *, certainty=None):
        audit = self.paper / 'audit'
        raw = (audit / 'paper_statement_map.json').read_bytes()
        rows = json.loads((audit / 'comparison_facts_pending.json').read_text())
        row = rows[0]
        row['proposed_classification'] = label
        row['facts']['relationship'] = 'local_typo' if label == 'typos' else 'changed_conclusion'
        difference = {'kind': 'formula', 'scope': 'statement', 'source': 'Printed formula',
            'formalized': 'Proposed formula', 'evidence_refs': ['synthetic'], 'source_refuted': False}
        if certainty is not None:
            difference['qualification_evidence'] = {'certainty': certainty,
                'evidence_level': None if certainty == 'unassessed' else 'source_context_interpretation',
                'explanation': 'Recorded interpretation',
                'evidence_refs': ['synthetic']}
        row['facts']['material_differences'] = [difference]
        row['candidate_source_error'] = {'classification': 'possible_source_error', 'finding_id': 'f1',
            'certainty': 'suspected', 'evidence_level': 'mathematical_argument',
            'argument_status': 'pending', 'instance': {'x': 1}, 'evidence_refs': ['synthetic']}
        if comparison_grade is not None:
            row['classification_impact'] = {'grade': comparison_grade, 'rationale': 'Synthetic comparison impact'}
        else:
            row.pop('classification_impact', None)
        (audit / 'comparison_facts_pending.json').write_text(json.dumps(rows))
        scope = {'paper': 'SyntheticPaper', 'source_item_ids': ['theorem_1'], 'clause_ids': ['t1.claim']}
        finding = {'id': 'f1', 'kind': 'source_error_claim', 'stage': 'result_relationship',
            'affected_scopes': [scope], 'clause_scope': 'selected_clauses', 'lean_targets': [],
            'evidence': [{'artifact_ref': {'path': 'source', 'sha256': '0' * 64},
                          'selector': 'theorem', 'kind': 'source'}],
            'consequence': 'possible_source_error', 'uncertainty': {'state': 'unknown', 'reason': 'unknown'},
            'capture_mode': 'contemporaneous'}
        if source_grade is not None:
            finding['source_impact'] = {'grade': None if source_grade == 'explicit_null' else source_grade,
                                        'rationale': 'Synthetic source impact'}
        intake = {'schema': 2, 'artifact_kind': 'pending_result_classification_intake',
            'paper': 'SyntheticPaper', 'state': 'pending', 'acceptance_credential': False,
            'input_files': {'audit/paper_statement_map.json': hashlib.sha256(raw).hexdigest()},
            'source_map_item_ids': ['lemma_a', 'theorem_1', 'unformalized'],
            'transport_state': 'current_basis_available', 'reason': 'Pending review',
            'blocker_codes': ['review_not_started'], 'resolution_needed': ['Review'],
            'assessment': None, 'findings': [finding], 'context_requests': [{
                'id': 'r1', 'finding_id': 'f1', 'requested_kind': 'proof_evidence',
                'supplier_owner': 'reviewer', 'selector': {'paper': 'SyntheticPaper',
                    'source_item_ids': ['theorem_1'], 'clause_ids': ['t1.claim'],
                    'lean_declarations': [], 'artifact_path': None, 'expected_sha256': None},
                'reason': 'Need proof evidence'}]}
        (audit / 'result_classification_intake.json').write_text(json.dumps(intake))

    def test_distinct_source_and_comparison_impacts_are_both_visible(self):
        for label in ('typos', 'corrected_result'):
            for comparison, source in (('very_minor', 'substantive'), ('very_minor', None),
                                       (None, 'minor')):
                with self.subTest(label=label, comparison=comparison, source=source):
                    self.with_source_finding(label, comparison, source)
                    table = render(self.paper)
                    self.assertIn('comparison impact ' + (comparison or 'unassessed').replace('_', ' '), table)
                    self.assertIn('source impact ' + (source or 'unassessed').replace('_', ' ') + '; suspected', table)
                    self.assertNotIn('comparison certainty suspected', table)
                    self.assertIn('comparison certainty unassessed', table)

    def test_exact_source_error_does_not_hide_uncertain_comparison(self):
        self.with_source_finding('exact', None, None)
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        rows[0]['facts']['relationship'] = 'equivalent'
        rows[0]['facts']['material_differences'] = []
        rows[0]['facts']['premise_findings'] = [{
            'condition': 'The intended reading applies', 'provenance': 'equivalent_convention',
            'necessity': 'not_applicable', 'reason': 'Interpretation under review.',
            'evidence_refs': ['source'], 'qualification_evidence': {
                'certainty': 'suspected', 'evidence_level': 'source_context_interpretation',
                'explanation': 'Interpretation under review.', 'evidence_refs': ['source']}}]
        path.write_text(json.dumps(rows))
        table = render(self.paper)
        self.assertIn('Exact (source reading uncertain); possible source error (suspected)', table)

    def test_unresolved_comparison_keeps_separate_source_impact(self):
        for comparison, source in (('very_minor', 'substantive'),
                                   (None, 'minor'), ('minor', 'explicit_null')):
            with self.subTest(comparison=comparison, source=source):
                self.with_source_finding('typos', comparison, source, certainty='confirmed')
                path = self.paper / 'audit/comparison_facts_pending.json'
                rows = json.loads(path.read_text())
                rows[0]['proposed_classification'] = 'unresolved'
                rows[0]['facts']['relationship'] = 'unresolved'
                path.write_text(json.dumps(rows))
                table = render(self.paper)
                expected_comparison = (comparison or 'unassessed').replace('_', ' ')
                expected_source = ('unassessed' if source == 'explicit_null' else source)
                self.assertIn('Unresolved (comparison impact ' + expected_comparison, table)
                self.assertIn('possible source error (source impact ' + expected_source + '; suspected)', table)

    def test_incorrect_and_separate_suspected_finding_keep_their_certainties(self):
        self.with_source_finding('corrected_result', 'minor', 'minor', certainty='confirmed')
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        rows[0]['proposed_classification'] = 'incorrect'
        path.write_text(json.dumps(rows))
        # Isolate rendering; the separate portable-validation tests exercise
        # the full source-refutation evidence required for Incorrect.
        table = render(self.paper, validate=lambda *_: [])
        self.assertIn('Incorrect (minor; comparison certainty confirmed; source error suspected)', table)
        self.assertNotIn('Incorrect (minor; suspected)', table)

    def test_tentative_impact_is_distinct_from_suspected_source_issue(self):
        self.with_source_finding('typos', 'minor', 'minor', certainty='suspected')
        path = self.paper / 'audit/result_classification_intake.json'
        intake = json.loads(path.read_text())
        intake['findings'][0]['source_impact']['grade_confidence'] = 'tentative'
        path.write_text(json.dumps(intake))
        table = render(self.paper)
        self.assertIn('Source impact grade is tentative.', table)
        self.assertIn('suspected', table)

    def test_explicit_unassessed_source_grade_is_not_inferred(self):
        self.with_source_finding('typos', 'very_minor', 'explicit_null')
        self.assertIn('source impact unassessed; suspected', render(self.paper))

    def test_assumption_certainty_is_separate_from_source_error(self):
        self.with_source_finding('corrected_result', 'very_minor', 'very_minor')
        path = self.paper / 'audit/comparison_facts_pending.json'
        rows = json.loads(path.read_text())
        row = rows[0]
        row['proposed_classification'] = 'additional_assumptions'
        row['facts']['relationship'] = 'additional_assumptions'
        row['facts']['material_differences'] = []
        row['facts']['premise_findings'] = [{
            'condition': 'A positive parameter', 'provenance': 'additional',
            'necessity': 'unknown', 'reason': 'The target includes it.',
            'evidence_refs': ['synthetic'],
            'qualification_evidence': {'certainty': 'suspected',
                'evidence_level': 'source_context_interpretation',
                'explanation': 'The source interpretation is uncertain.',
                'evidence_refs': ['synthetic']}}]
        path.write_text(json.dumps(rows))
        table = render(self.paper)
        self.assertIn('comparison certainty suspected', table)
        self.assertIn('possible source error (very minor; suspected)', table)

    def test_comparison_and_source_uncertainties_are_separate(self):
        for certainty in ('suspected', 'unassessed', 'confirmed'):
            with self.subTest(certainty=certainty):
                self.with_source_finding('typos', 'very_minor', 'substantive', certainty=certainty)
                table = render(self.paper)
                self.assertIn('source impact substantive; suspected', table)
                if certainty in ('suspected', 'unassessed'):
                    self.assertIn('comparison certainty ' + certainty, table)
                else:
                    self.assertNotIn('comparison certainty suspected', table)
                    self.assertNotIn('comparison certainty unassessed', table)

    def test_same_impact_does_not_conflate_distinct_certainties(self):
        for certainty in ('unassessed', 'confirmed'):
            with self.subTest(certainty=certainty):
                self.with_source_finding('typos', 'minor', 'minor', certainty=certainty)
                table = render(self.paper)
                self.assertIn('comparison certainty ' + certainty, table)
                self.assertIn('source error suspected', table)

    def test_agreeing_impacts_preserve_the_previous_label(self):
        for label, display in (('typos', 'Typo'), ('corrected_result', 'Corrected result')):
            for grade, suffix in (('minor', '(minor; suspected)'), (None, '(suspected)')):
                with self.subTest(label=label, grade=grade):
                    self.with_source_finding(label, grade, grade, certainty='suspected')
                    self.assertIn('**' + display + ' ' + suffix + '.**', render(self.paper))

    def test_source_item_without_clauses_stays_unassessed(self):
        audit = self.paper / 'audit'
        source = audit / 'paper_statement_map.json'
        mapping = json.loads(source.read_text())
        mapping['items']['unmapped'] = {'statement': 'Selected result'}
        source.write_text(json.dumps(mapping))
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        for filename in ('target_bindings.json', 'comparison_facts_pending.json'):
            path = audit / filename
            rows = json.loads(path.read_text())
            for row in rows:
                row['source_map_sha256'] = digest
            path.write_text(json.dumps(rows))
        self.assertIn('Selected result | **Not assessed.** No claim clauses are recorded.', render(self.paper))


if __name__ == '__main__':
    unittest.main()

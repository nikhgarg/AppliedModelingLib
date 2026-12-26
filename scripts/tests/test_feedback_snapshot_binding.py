"""A feedback snapshot distinguishes bound targets from merely shown context."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from scripts import judge_feedback_learning as learning

EXAMPLE = Path(__file__).resolve().parents[2] / 'docs/examples/portable-classification'


class FeedbackSnapshotBindingTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        base = Path(self.tmp.name)
        self.addCleanup(self.tmp.cleanup)
        self.partner = base / 'partner'
        self.partner.mkdir()
        self.root = base / 'private'
        self.source = EXAMPLE / 'source_map.json'
        self.comparison = EXAMPLE / 'comparisons.json'
        self.bindings = EXAMPLE / 'target_bindings.json'
        self.target = EXAMPLE / 'target.lean'

    def snapshot(self, **overrides):
        return learning.snapshot_portable_feedback(
            self.root, self.partner, overrides.get('comparison', self.comparison),
            overrides.get('source', self.source), overrides.get('target', self.target),
            bindings=overrides.get('bindings', self.bindings))

    def feedback(self, ref, comparison_id='first'):
        return learning.portable_feedback_from_snapshot(
            self.root, Path(ref['path']), ref['sha256'], comparison_id,
            reviewer='synthetic', paper_family='synthetic', reason='Fixture', confirm=True)

    def test_human_can_leave_impact_unassessed(self):
        self.root.mkdir()
        intake_path = self.root / 'intake.json'
        finding = {'id': 'f', 'kind': 'source_error_claim',
                   'affected_scopes': [{'paper': 'P', 'source_item_ids': ['t'], 'clause_ids': ['c']}],
                   'source_impact': {'grade': 'minor', 'rationale': 'Fixture'}}
        intake_path.write_text(json.dumps({'paper': 'P', 'findings': [finding]}))
        digest = hashlib.sha256(intake_path.read_bytes()).hexdigest()
        args = {'expected_sha256': digest, 'reviewer': 'human',
                'reason': 'Impact needs domain review', 'paper_family': 'P'}
        event = learning.finding_impact_feedback(self.root, Path('intake.json'), 'f',
                                                  new_grade='unassessed', **args)
        learning.append_feedback_event(self.root, event, event_kind='feedback', log_path=Path('feedback.jsonl'))
        saved = learning.read_jsonl(self.root / 'feedback.jsonl')[0]
        self.assertEqual(saved['impact_feedback']['prior_grade'], 'minor')
        self.assertIsNone(saved['impact_feedback']['proposed_grade'])
        self.assertFalse(saved['acceptance_credential'])
        with self.assertRaisesRegex(learning.JudgeLearningError, 'cannot have grade confidence'):
            learning.finding_impact_feedback(self.root, Path('intake.json'), 'f',
                                             new_grade='unassessed', grade_confidence='firm', **args)

        finding.pop('source_impact')
        intake_path.write_text(json.dumps({'paper': 'P', 'findings': [finding]}))
        args['expected_sha256'] = hashlib.sha256(intake_path.read_bytes()).hexdigest()
        event = learning.finding_impact_feedback(self.root, Path('intake.json'), 'f',
                                                  new_grade='unassessed', **args)
        learning.append_feedback_event(self.root, event, event_kind='feedback', log_path=Path('feedback.jsonl'))
        self.assertIsNone(learning.read_jsonl(self.root / 'feedback.jsonl')[1]['impact_feedback']['prior_grade'])

        row = {'paper': 'P', 'source_item_id': 't', 'source_claim_atom_ids': ['c'],
               'comparison_id': 'one', 'target_id': 'target', 'proposed_classification': 'typos',
               'classification_impact': {'grade': 'minor', 'rationale': 'Fixture'}}
        path = self.root / 'comparison.json'; path.write_text(json.dumps([row]))
        args['expected_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
        event = learning.portable_comparison_feedback(self.root, Path('comparison.json'), 'one',
                                                       new_grade='unassessed', **args)
        learning.append_feedback_event(self.root, event, event_kind='feedback', log_path=Path('feedback.jsonl'))
        self.assertIsNone(learning.read_jsonl(self.root / 'feedback.jsonl')[2]['impact_feedback']['proposed_grade'])
        subprocess.run([sys.executable, '-m', 'scripts.judge_feedback_learning', '--root', str(self.root),
                        'append-portable-feedback', '--comparison', 'comparison.json', '--comparison-id', 'one',
                        '--reviewed-sha256', args['expected_sha256'], '--reviewer', 'human',
                        '--paper-family', 'P', '--reason', 'Needs review', '--new-grade', 'unassessed',
                        '--log', 'cli.jsonl'], check=True, capture_output=True, text=True)
        self.assertIsNone(learning.read_jsonl(self.root / 'cli.jsonl')[0]['impact_feedback']['proposed_grade'])

    def test_valid_bound_snapshot_records_context_and_binding(self):
        ref = self.snapshot()
        event = self.feedback(ref)
        self.assertIn('match the portable bindings', event['scope']['scope_note'])
        self.assertIn('human exposure', event['scope']['scope_note'])
        self.assertEqual(len(event['evidence_refs']), 5)

    def test_rejects_wrong_source_and_target_before_feedback(self):
        bad = self.partner / 'wrong'
        bad.write_text('unrelated context')
        with self.assertRaises(learning.JudgeLearningError):
            self.snapshot(source=bad)
        with self.assertRaises(learning.JudgeLearningError):
            self.snapshot(target=bad)

    def test_target_must_match_the_selected_comparison(self):
        comparisons = json.loads(self.comparison.read_text())
        bindings = json.loads(self.bindings.read_text())
        comparisons[1]['target_id'] = 'other'
        row = copy.deepcopy(bindings[0])
        row['target_id'] = 'other'
        row['target_sha256'] = hashlib.sha256(b'different target').hexdigest()
        bindings.append(row)
        cp, bp = self.partner / 'comparisons.json', self.partner / 'bindings.json'
        cp.write_text(json.dumps(comparisons)); bp.write_text(json.dumps(bindings))
        ref = self.snapshot(comparison=cp, bindings=bp)
        self.feedback(ref, 'first')
        with self.assertRaisesRegex(learning.JudgeLearningError, 'selected comparison'):
            self.feedback(ref, 'second')

    def test_unbound_context_stays_explicitly_unverified(self):
        ref = learning.snapshot_portable_feedback(
            self.root, self.partner, self.comparison, self.source, self.target)
        event = self.feedback(ref)
        self.assertIn('has not been verified', event['scope']['scope_note'])

    def test_source_error_findings_require_retained_matching_intake(self):
        comparisons = json.loads(self.comparison.read_text())
        comparisons[0]['candidate_source_error'] = {
            'classification': 'possible_source_error', 'finding_id': 'f1',
            'certainty': 'suspected', 'evidence_level': 'mathematical_argument',
            'argument_status': 'pending', 'instance': {'x': 1}, 'evidence_refs': ['source']}
        cp = self.partner / 'comparisons.json'
        cp.write_text(json.dumps(comparisons))
        with self.assertRaisesRegex(learning.JudgeLearningError, 'requires an intake'):
            self.snapshot(comparison=cp)
        scope = {'paper': 'SyntheticPaper', 'source_item_ids': ['theorem_1'],
                 'clause_ids': ['t1.claim']}
        finding = {'id': 'f1', 'kind': 'source_error_claim', 'stage': 'result_relationship',
                   'affected_scopes': [scope], 'clause_scope': 'selected_clauses',
                   'lean_targets': [], 'evidence': [{'artifact_ref': {'path': 'source',
                   'sha256': '0' * 64}, 'selector': 'theorem', 'kind': 'source'}],
                   'consequence': 'possible_source_error',
                   'uncertainty': {'state': 'unknown', 'reason': 'unknown'},
                   'capture_mode': 'contemporaneous'}
        intake = {'schema': 2, 'artifact_kind': 'pending_result_classification_intake',
                  'paper': 'SyntheticPaper', 'state': 'pending', 'acceptance_credential': False,
                  'input_files': {'audit/paper_statement_map.json': hashlib.sha256(self.source.read_bytes()).hexdigest()},
                  'source_map_item_ids': ['lemma_a', 'theorem_1', 'unformalized'],
                  'transport_state': 'current_basis_available', 'reason': 'Pending review',
                  'blocker_codes': ['review_not_started'], 'resolution_needed': ['Review'],
                  'assessment': None, 'findings': [finding], 'context_requests': [{
                      'id': 'request1', 'finding_id': 'f1', 'requested_kind': 'proof_evidence',
                      'supplier_owner': 'reviewer', 'selector': {**scope, 'lean_declarations': [],
                      'artifact_path': None, 'expected_sha256': None}, 'reason': 'Need evidence'}]}
        ip = self.partner / 'intake.json'
        bad = copy.deepcopy(intake)
        bad['findings'][0]['affected_scopes'][0]['source_item_ids'] = ['lemma_a']
        bad['findings'][0]['affected_scopes'][0]['clause_ids'] = ['la.claim']
        ip.write_text(json.dumps(bad))
        with self.assertRaisesRegex(learning.JudgeLearningError, 'source-error finding'):
            learning.snapshot_portable_feedback(self.root, self.partner, cp,
                self.source, self.target, bindings=self.bindings, intake=ip)
        ip.write_text(json.dumps(intake))
        with self.assertRaisesRegex(learning.JudgeLearningError, 'requires target bindings'):
            learning.snapshot_portable_feedback(self.root, self.partner, cp,
                self.source, self.target, intake=ip)
        ref = learning.snapshot_portable_feedback(self.root, self.partner, cp,
            self.source, self.target, bindings=self.bindings, intake=ip)
        event = self.feedback(ref)
        self.assertEqual(len(event['evidence_refs']), 6)
        receipt = json.loads((self.root / ref['path']).read_text())
        (self.root / receipt['intake']['path']).write_text('changed')
        with self.assertRaisesRegex(learning.JudgeLearningError, 'bytes changed'):
            self.feedback(ref)

    def test_changed_binding_snapshot_is_rejected(self):
        ref = self.snapshot()
        receipt = json.loads((self.root / ref['path']).read_text())
        (self.root / receipt['bindings']['path']).write_text('changed')
        with self.assertRaisesRegex(learning.JudgeLearningError, 'bytes changed'):
            self.feedback(ref)

    def test_portable_result_cannot_impersonate_proof_impact(self):
        self.root.mkdir()
        path = self.root / 'comparison.json'
        row = {'paper': 'P', 'source_item_id': 't', 'source_claim_atom_ids': ['c'],
               'comparison_id': 'one', 'target_id': 'target', 'proposed_classification': 'typos',
               'classification_impact': {'grade': 'minor', 'rationale': 'Fixture'}}
        path.write_text(json.dumps([row]))
        event = learning.portable_comparison_feedback(
            self.root, Path('comparison.json'), 'one',
            expected_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
            reviewer='synthetic', reason='Fixture', paper_family='P', new_grade='substantive')
        event['impact_feedback'].update(kind='proof', prior_grade='very_minor')
        event['prior_decision']['impact'].update(kind='proof', grade='very_minor')
        event['proposed_decision']['impact']['kind'] = 'proof'
        with self.assertRaisesRegex(learning.JudgeLearningError, 'proof impact needs'):
            learning.append_feedback_event(self.root, event, event_kind='feedback')
        self.assertFalse((self.root / learning.DEFAULT_FEEDBACK_LOG).exists())

    def test_impact_kind_follows_the_result_or_explicit_label_change(self):
        self.root.mkdir()
        path = self.root / 'comparison.json'
        row = {'paper': 'P', 'source_item_id': 't', 'source_claim_atom_ids': ['c'],
               'comparison_id': 'one', 'target_id': 'target', 'proposed_classification': 'formalization_gap',
               'gap_impact': {'grade': 'minor', 'rationale': 'Fixture'}}
        path.write_text(json.dumps([row]))
        args = {'expected_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                'reviewer': 'synthetic', 'reason': 'Fixture', 'paper_family': 'P'}
        event = learning.portable_comparison_feedback(self.root, Path('comparison.json'), 'one',
                                                       new_grade='substantive', **args)
        event['impact_feedback'].update(kind='statement', prior_grade=None)
        event['prior_decision']['impact'] = {'kind': 'statement', 'grade': None}
        event['proposed_decision']['impact']['kind'] = 'statement'
        with self.assertRaisesRegex(learning.JudgeLearningError, 'impact kind differs'):
            learning.append_feedback_event(self.root, event, event_kind='feedback')
        changed = learning.portable_comparison_feedback(self.root, Path('comparison.json'), 'one',
            new_label='typos', new_grade='very_minor', **args)
        learning.append_feedback_event(self.root, changed, event_kind='feedback')

        row['proposed_classification'] = 'exact'
        del row['gap_impact']
        path.write_text(json.dumps([row]))
        args['expected_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
        changed = learning.portable_comparison_feedback(self.root, Path('comparison.json'), 'one',
            new_label='typos', new_grade='minor', **args)
        invalid = copy.deepcopy(changed)
        del invalid['label_correction']
        with self.assertRaisesRegex(learning.JudgeLearningError, 'unchanged Exact'):
            learning.append_feedback_event(self.root, invalid, event_kind='feedback')
        learning.append_feedback_event(self.root, changed, event_kind='feedback')

        row['proposed_classification'] = 'unresolved'
        path.write_text(json.dumps([row]))
        args['expected_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
        assessed = learning.portable_comparison_feedback(self.root, Path('comparison.json'), 'one',
            new_label='formalization_gap', new_grade='minor', **args)
        learning.append_feedback_event(self.root, assessed, event_kind='feedback')

    def test_clarification_impact_feedback_keeps_finding_identity(self):
        self.root.mkdir()
        path = self.root / 'intake.json'
        finding = {'id': 'f1', 'kind': 'source_clarification',
                   'affected_scopes': [{'paper': 'P', 'source_item_ids': ['t'],
                                        'clause_ids': ['c']}],
                   'source_impact': {'grade': None, 'rationale': 'Unassessed'}}
        path.write_text(json.dumps({'paper': 'P', 'findings': [finding]}))
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        event = learning.finding_impact_feedback(
            self.root, Path('intake.json'), 'f1', expected_sha256=digest,
            reviewer='synthetic', reason='Read in context', paper_family='P',
            new_grade='very_minor')
        learning._check_impact_subject(self.root, event)
        self.assertEqual(event['proposed_decision']['finding_id'], 'f1')
        self.assertNotIn('source-error', event['scope']['scope_note'])
        finding['kind'] = 'source_proof_issue'
        path.write_text(json.dumps({'paper': 'P', 'findings': [finding]}))
        event = learning.finding_impact_feedback(
            self.root, Path('intake.json'), 'f1',
            expected_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
            reviewer='synthetic', reason='Local proof step', paper_family='P',
            new_grade='very_minor')
        self.assertEqual(event['impact_feedback']['kind'], 'proof')
        learning._check_impact_subject(self.root, event)
        learning.append_feedback_event(self.root, event, event_kind='feedback')
        wrong = copy.deepcopy(event)
        wrong['impact_feedback']['kind'] = 'statement'
        with self.assertRaises(learning.JudgeLearningError):
            learning._check_impact_subject(self.root, wrong)
        finding['kind'] = 'packet_omission'
        path.write_text(json.dumps({'paper': 'P', 'findings': [finding]}))
        with self.assertRaises(learning.JudgeLearningError):
            learning.finding_impact_feedback(
                self.root, Path('intake.json'), 'f1',
                expected_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                reviewer='synthetic', reason='Fixture', paper_family='P', new_grade='very_minor')

    def test_finding_impact_feedback_keeps_multiple_item_scopes(self):
        self.root.mkdir(mode=0o700)
        path = self.root / 'intake.json'
        scopes = [{'paper': 'P', 'source_item_ids': ['a'], 'clause_ids': ['shared']},
                  {'paper': 'P', 'source_item_ids': ['b'], 'clause_ids': ['other']}]
        finding = {'id': 'f1', 'kind': 'source_error_claim', 'affected_scopes': scopes,
                   'source_impact': {'grade': None, 'rationale': 'Unassessed'}}
        path.write_text(json.dumps({'paper': 'P', 'findings': [finding]}))
        event = learning.finding_impact_feedback(
            self.root, Path('intake.json'), 'f1',
            expected_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
            reviewer='synthetic', reason='Review', paper_family='P', new_grade='minor')
        learning._check_impact_subject(self.root, event)
        self.assertEqual(event['scope']['source_item_ids'], ['a', 'b'])
        self.assertEqual(event['scope']['source_claim_atom_ids'], ['other', 'shared'])
        self.assertIn('exact item-clause pairs', event['scope']['scope_note'])
        learning.append_feedback_event(self.root, event, event_kind='feedback')
        wrong = copy.deepcopy(event)
        wrong['scope']['source_item_ids'] = ['a']
        with self.assertRaisesRegex(learning.JudgeLearningError, 'finding scope'):
            learning._check_impact_subject(self.root, wrong)
        gap = {'id': 'g1', 'kind': 'unproved_obligation', 'affected_scopes': scopes,
               'gap_impact': {'grade': None, 'rationale': 'Unassessed'}}
        gap_path = self.root / 'gap.json'
        gap_path.write_text(json.dumps({'paper': 'P', 'findings': [gap]}))
        event = learning.finding_impact_feedback(
            self.root, Path('gap.json'), 'g1',
            expected_sha256=hashlib.sha256(gap_path.read_bytes()).hexdigest(),
            reviewer='synthetic', reason='Review', paper_family='P', new_grade='very_minor')
        self.assertEqual(event['impact_feedback']['kind'], 'formalization_gap')
        learning.append_feedback_event(self.root, event, event_kind='feedback',
                                       log_path=Path('gap_feedback.jsonl'))
        ref = learning.snapshot_portable_feedback(self.root, self.partner, gap_path,
                                                  self.source, self.target)
        captured = learning.portable_feedback_from_snapshot(
            self.root, Path(ref['path']), ref['sha256'], None, finding_id='g1',
            reviewer='synthetic', paper_family='P', reason='Review', new_grade='minor')
        self.assertEqual(captured['impact_feedback']['kind'], 'formalization_gap')
        self.assertIn('has not been verified', captured['scope']['scope_note'])

    def test_confidence_only_feedback_is_scoped_for_each_finding_kind(self):
        self.root.mkdir()
        path = self.root / 'intake.json'
        for kind, field, expected_kind in (
            ('source_error_claim', 'source_impact', 'statement'),
            ('source_proof_issue', 'source_impact', 'proof'),
            ('formalization_mismatch', 'gap_impact', 'formalization_gap'),
        ):
            with self.subTest(kind=kind):
                finding = {'id': 'f1', 'kind': kind,
                           'affected_scopes': [{'paper': 'P', 'source_item_ids': ['t'], 'clause_ids': ['c']}],
                           field: {'grade': 'minor', 'rationale': 'Synthetic assessment.'}}
                path.write_text(json.dumps({'paper': 'P', 'findings': [finding]}))
                digest = hashlib.sha256(path.read_bytes()).hexdigest()
                entry = learning.finding_impact_feedback(
                    self.root, Path('intake.json'), 'f1', expected_sha256=digest,
                    reviewer='synthetic', reason='Tentative assessment', paper_family='P',
                    grade_confidence='tentative')
                learning.append_feedback_event(self.root, entry, event_kind='feedback',
                                               log_path=Path(kind + '.jsonl'))
                event = learning.read_jsonl(self.root / (kind + '.jsonl'))[0]
                self.assertEqual(event['impact_feedback']['kind'], expected_kind)
                self.assertEqual(event['impact_feedback']['prior_grade'], 'minor')
                self.assertEqual(event['impact_feedback']['proposed_grade'], 'minor')
                self.assertEqual(event['proposed_decision']['impact']['grade_confidence'], 'tentative')
                self.assertFalse(event['acceptance_credential'])
                bad = copy.deepcopy(entry)
                bad['proposed_decision']['impact']['grade_confidence'] = 'firm'
                with self.assertRaisesRegex(learning.JudgeLearningError, 'differs from'):
                    learning.append_feedback_event(self.root, bad, event_kind='feedback', log_path=Path('bad.jsonl'))

    def test_confidence_only_portable_feedback_needs_a_grade(self):
        self.root.mkdir()
        path = self.root / 'comparison.json'
        row = {'paper': 'P', 'source_item_id': 't', 'source_claim_atom_ids': ['c'],
               'comparison_id': 'one', 'target_id': 'target', 'proposed_classification': 'typos',
               'classification_impact': {'grade': 'very_minor', 'rationale': 'Synthetic.'}}
        path.write_text(json.dumps([row]))
        args = {'expected_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                'reviewer': 'synthetic', 'reason': 'Firm assessment', 'paper_family': 'P'}
        event = learning.portable_comparison_feedback(self.root, Path('comparison.json'), 'one',
                                                       grade_confidence='firm', **args)
        learning.append_feedback_event(self.root, event, event_kind='feedback', log_path=Path('feedback.jsonl'))
        self.assertEqual(learning.read_jsonl(self.root / 'feedback.jsonl')[0]['impact_feedback']['grade_confidence'], 'firm')
        changed = learning.portable_comparison_feedback(self.root, Path('comparison.json'), 'one',
                                                         new_grade='minor', grade_confidence='tentative', **args)
        learning.append_feedback_event(self.root, changed, event_kind='feedback', log_path=Path('changed.jsonl'))
        self.assertEqual(learning.read_jsonl(self.root / 'changed.jsonl')[0]['proposed_decision']['impact'],
                         {'kind': 'statement', 'grade': 'minor', 'grade_confidence': 'tentative'})
        changed['impact_feedback']['grade_confidence'] = None
        changed['proposed_decision']['impact']['grade_confidence'] = None
        learning.append_feedback_event(self.root, changed, event_kind='feedback', log_path=Path('unknown.jsonl'))
        self.assertIsNone(learning.read_jsonl(self.root / 'unknown.jsonl')[0]['impact_feedback']['grade_confidence'])
        del changed['proposed_decision']['impact']['grade_confidence']
        learning.append_feedback_event(self.root, changed, event_kind='feedback', log_path=Path('unknown-absent.jsonl'))
        row.pop('classification_impact')
        path.write_text(json.dumps([row]))
        args['expected_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
        with self.assertRaisesRegex(learning.JudgeLearningError, 'existing or proposed impact grade'):
            learning.portable_comparison_feedback(self.root, Path('comparison.json'), 'one',
                                                  grade_confidence='tentative', **args)

    def test_pinned_preamble_must_be_retained_and_match(self):
        bindings = json.loads(self.bindings.read_text())
        preamble = self.partner / 'preamble.lean'
        preamble.write_text('namespace Synthetic\n')
        for row in bindings:
            row['preamble_sha256'] = hashlib.sha256(preamble.read_bytes()).hexdigest()
        path = self.partner / 'bindings.json'
        path.write_text(json.dumps(bindings))
        with self.assertRaisesRegex(learning.JudgeLearningError, 'preamble'):
            self.snapshot(bindings=path)
        wrong = self.partner / 'wrong-preamble.lean'
        wrong.write_text('namespace Other\n')
        with self.assertRaisesRegex(learning.JudgeLearningError, 'preamble'):
            learning.snapshot_portable_feedback(self.root, self.partner, self.comparison,
                self.source, self.target, bindings=path, preamble=wrong)
        ref = learning.snapshot_portable_feedback(self.root, self.partner, self.comparison,
            self.source, self.target, bindings=path, preamble=preamble)
        event = self.feedback(ref)
        self.assertIn('bound preamble', event['scope']['scope_note'])
        self.assertEqual(len(event['evidence_refs']), 6)
        receipt = json.loads((self.root / ref['path']).read_text())
        (self.root / receipt['preamble']['path']).write_text('changed')
        with self.assertRaisesRegex(learning.JudgeLearningError, 'bytes changed'):
            self.feedback(ref)


if __name__ == '__main__':
    unittest.main()

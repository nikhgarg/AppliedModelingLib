"""Synthetic accepted-component feedback validates identity without issuing review."""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from scripts import judge_feedback_learning as learning

FIXTURE = Path(__file__).parent / 'fixtures' / 'accepted_public_component.json'


class PublicComponentFeedbackTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.raw = FIXTURE.read_bytes()
        self.record = json.loads(self.raw)
        self.path = self.root / 'subject.json'
        self.path.write_bytes(self.raw)
        self.sha = hashlib.sha256(self.raw).hexdigest()
        self.entry = {
            'lane': 'result_relationship', 'feedback_kind': 'judge_adjudication',
            'actor': {'kind': 'unknown', 'identity_assurance': 'unknown'},
            'candidate_lesson_ids': [], 'reviewer': 'synthetic tester',
            'reason': 'Synthetic feedback; no human or mathematical decision.',
            'evidence_refs': ['subject.json#/components/thm1'],
            'scope': {'paper': 'Demo', 'paper_family': 'Demo', 'scope_kind': 'source_component',
                      'source_item_ids': ['thm1'], 'source_claim_atom_ids': ['theorem.1'],
                      'component_ids': ['thm1'], 'evidence_snapshot_sha256': self.sha,
                      'scope_note': 'Synthetic selected clause.'},
            'prior_decision': {'labels': ['source_clarification'],
                               'impact': {'kind': 'statement', 'grade': None}},
            'proposed_decision': {'labels': ['source_clarification'],
                                  'impact': {'kind': 'statement', 'grade': 'very_minor',
                                             'grade_confidence': 'tentative'}},
            'impact_feedback': {'kind': 'statement', 'prior_grade': None,
                                'proposed_grade': 'very_minor', 'grade_confidence': 'tentative',
                                'subject_record_ref': {'path': 'subject.json', 'sha256': self.sha},
                                'unit_origin_pointer': '/components/thm1'},
        }

    def append(self, entry=None, log='feedback.jsonl'):
        return learning.append_feedback_event(self.root, entry or self.entry,
                                              event_kind='feedback', log_path=Path(log))

    def test_accepted_component_subset_is_nonaccepting_and_keeps_unknown_prior(self):
        self.append()
        event = learning.read_jsonl(self.root / 'feedback.jsonl')[0]
        self.assertFalse(event['acceptance_credential'])
        self.assertIsNone(event['impact_feedback']['prior_grade'])
        self.assertEqual(event['impact_feedback']['grade_confidence'], 'tentative')
        self.assertEqual(self.path.read_bytes(), self.raw)
        # An empty clause selection stays item-level; it does not imply all clauses.
        entry = copy.deepcopy(self.entry)
        entry['scope']['source_claim_atom_ids'] = []
        self.append(entry, 'item-level.jsonl')
        # A separately recorded prior assessment is not inferred from the component.
        entry = copy.deepcopy(self.entry)
        entry['impact_feedback']['prior_grade'] = 'minor'
        entry['prior_decision']['impact']['grade'] = 'minor'
        self.append(entry, 'prior-assessment.jsonl')
        # A separately retained context snapshot need not be the subject file.
        entry = copy.deepcopy(self.entry)
        entry['scope']['evidence_snapshot_sha256'] = 'b' * 64
        self.append(entry, 'separate-context.jsonl')

    def test_label_correction_uses_the_same_public_component_binding(self):
        entry = copy.deepcopy(self.entry)
        impact = entry.pop('impact_feedback')
        entry['prior_decision'] = {'labels': ['source_clarification']}
        entry['proposed_decision'] = {'labels': ['typos']}
        entry['label_correction'] = {'prior_labels': ['source_clarification'],
                                     'proposed_labels': ['typos'],
                                     'subject_record_ref': impact['subject_record_ref'],
                                     'unit_origin_pointer': impact['unit_origin_pointer']}
        self.append(entry, 'label-correction.jsonl')
        entry['scope']['source_item_ids'] = ['different-item']
        with self.assertRaisesRegex(learning.JudgeLearningError, 'scope differs'):
            self.append(entry, 'bad-correction.jsonl')

    def test_wrong_component_source_clause_paper_and_prior_label_are_rejected(self):
        for field in ('component', 'source', 'clause', 'paper', 'prior_label', 'classification'):
            with self.subTest(field=field):
                entry = copy.deepcopy(self.entry)
                if field == 'component': entry['scope']['component_ids'] = ['other']
                if field == 'source': entry['scope']['source_item_ids'] = ['other']
                if field == 'clause': entry['scope']['source_claim_atom_ids'] = ['other']
                if field == 'paper': entry['scope']['paper'] = 'Other'
                if field == 'prior_label': entry['prior_decision']['labels'] = ['typos']
                if field == 'classification': entry['prior_decision']['classification'] = 'typos'
                with self.assertRaises(learning.JudgeLearningError):
                    self.append(entry, field + '.jsonl')

    def test_escaped_component_pointer_uses_the_decoded_identity(self):
        from scripts import result_classification, result_classification_v2
        record = copy.deepcopy(self.record)
        record['components']['group/item'] = record['components'].pop('thm1')
        record['report_rows'][0]['component_ids'] = ['group/item']
        record['display_rows'] = result_classification_v2.display_rows(record)
        record['public_content_sha256'] = result_classification.digest(
            {key: value for key, value in record.items() if key != 'public_content_sha256'})
        raw = (json.dumps(record) + '\n').encode()
        self.path.write_bytes(raw)
        entry = copy.deepcopy(self.entry)
        entry['impact_feedback']['subject_record_ref']['sha256'] = hashlib.sha256(raw).hexdigest()
        entry['impact_feedback']['unit_origin_pointer'] = '/components/group~1item'
        entry['scope']['component_ids'] = ['group/item']
        self.append(entry, 'escaped.jsonl')

    def test_stale_and_invalid_projection_are_rejected(self):
        self.path.write_bytes(self.raw + b' ')
        with self.assertRaisesRegex(learning.JudgeLearningError, 'bytes changed'):
            self.append(log='stale.jsonl')
        invalid = copy.deepcopy(self.record)
        invalid['state'] = 'pending'
        raw = (json.dumps(invalid) + '\n').encode()
        self.path.write_bytes(raw)
        entry = copy.deepcopy(self.entry)
        entry['impact_feedback']['subject_record_ref']['sha256'] = hashlib.sha256(raw).hexdigest()
        with self.assertRaisesRegex(learning.JudgeLearningError, 'invalid public component projection'):
            self.append(entry, 'invalid.jsonl')
        self.path.write_bytes(self.raw)
        entry = copy.deepcopy(self.entry)
        entry['impact_feedback']['unit_origin_pointer'] = '/components/thm1/scope'
        with self.assertRaisesRegex(learning.JudgeLearningError, 'one component coordinate'):
            self.append(entry, 'nested.jsonl')

    def test_generic_noncomponent_feedback_still_works(self):
        raw = json.dumps({'paper': 'Demo', 'generic': {'note': 'Other retained material.'}}).encode()
        self.path.write_bytes(raw)
        entry = copy.deepcopy(self.entry)
        entry['impact_feedback']['subject_record_ref']['sha256'] = hashlib.sha256(raw).hexdigest()
        entry['impact_feedback']['unit_origin_pointer'] = '/generic'
        entry['scope']['component_ids'] = ['unrelated']
        entry['scope']['source_item_ids'] = ['different-item']
        self.append(entry, 'generic.jsonl')
        self.assertFalse(learning.read_jsonl(self.root / 'generic.jsonl')[0]['acceptance_credential'])
        # An unrelated projection is not reinterpreted as this public format.
        raw = json.dumps({'paper': 'Demo', 'projection': 'other_format',
                          'components': {'other': {'note': 'Generic subject.'}}}).encode()
        self.path.write_bytes(raw)
        entry['impact_feedback']['subject_record_ref']['sha256'] = hashlib.sha256(raw).hexdigest()
        entry['impact_feedback']['unit_origin_pointer'] = '/components/other'
        self.append(entry, 'other-projection.jsonl')


if __name__ == '__main__':
    unittest.main()

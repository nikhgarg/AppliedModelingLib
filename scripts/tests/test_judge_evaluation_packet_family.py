"""Replay checks example families when authenticated case identity is available."""
import copy
from pathlib import Path
import unittest
from unittest.mock import patch
from scripts import judge_evaluation as evaluation


class ManagedEvaluationFamilyTests(unittest.TestCase):
    def run_prediction(self, example_family):
        case = {'id':'case', 'lane':'result_relationship', 'split':'evaluation',
                'paper_family':'SyntheticFamilyA', 'input':{'text':'subject'},
                'input_sha256':'a'*64, 'task_tags':[], 'case_origin':'synthetic_contract_fixture'}
        reference = {'schema':1, 'kind':'managed_judge_issuance_v2',
                     'acceptance_credential':False,
                     'bundle':{'path':'bundle.json','sha256':'b'*64},
                     'output_receipt':{'path':'receipt.json','sha256':'c'*64}}
        items={'case':{'input_sha256':'a'*64, 'issuance_ref':reference}}
        manifest={'task_split':'evaluation', 'paper_family_sha256':evaluation.digest(case['paper_family']),
                  'structural_tags':[]}
        example={'paper_family':example_family}
        bundle={'run_manifest':manifest,'judge_visible_input':case['input'],
                'lesson_packet':{'lessons':[{'positive_examples':[example], 'negative_examples':[]}]}}
        receipt={'comparison_identity_sha256':'d'*64, 'normalized_outcome':['exact'],
                 'issued_at':'2026-01-01T00:00:00+00:00', 'output':{'decision':'exact'}}
        resolved={'bundle':bundle,'output_receipt':receipt}
        seq={'schema':1,'kind':'prediction_before_gold_attestation','acceptance_credential':False,
             'corpus_id':'corpus','input_set_sha256':'e'*64,
             'prediction_receipt_set_sha256':evaluation.managed_prediction_receipt_set_digest(items),
             'predictions_closed_at':'2026-01-02T00:00:00+00:00',
             'gold_first_accessed_at':'2026-01-03T00:00:00+00:00',
             'method':'external_attestation_v1','attested_by':'test','attestation_ref':'test'}
        payload={'schema':2,'artifact_kind':'judge_evaluation_predictions',
                 'prediction_format_version':evaluation.MANAGED_PREDICTION_FORMAT,
                 'corpus_id':'corpus','prediction_kind':'recorded_blind_run','acceptance_credential':False,
                 'input_set_sha256':'e'*64,'sequencing_provenance':seq,'items':items,
                 'prediction_set_sha256':evaluation.managed_prediction_set_digest(items,seq)}
        derived={'subject_scope_sha256':'f'*64,'material_identity_sha256':'f'*64}
        issuance=evaluation.judge_issuance
        with patch.object(issuance,'derive_development_case_binding',return_value=derived), \
             patch.object(issuance,'resolve_issuance_ref',return_value=resolved), \
             patch.object(issuance,'validate_issuance_ref',return_value=resolved):
            return evaluation.validate_managed_predictions(payload,inputs={'case':case},
                corpus_id='corpus',input_set_sha256='e'*64,root=Path('/tmp'))

    def test_case_variant_is_not_accepted_as_an_independent_example(self):
        with self.assertRaisesRegex(evaluation.JudgeEvaluationError, 'same-family example'):
            self.run_prediction('syntheticfamilya')

    def test_other_family_remains_usable(self):
        items, metadata = self.run_prediction('SyntheticFamilyB')
        self.assertIn('case',items)
        self.assertTrue(metadata['original_predictions_preserved'])

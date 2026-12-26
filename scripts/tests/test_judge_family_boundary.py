"""Family isolation and input enums use the same conservative identity."""
import unittest
from scripts import judge_evaluation as evaluation
from scripts import judge_feedback_learning as learning
from scripts.tests.test_public_judge_evaluation import load, refresh_inputs, refresh_gold


class JudgeFamilyBoundaryTests(unittest.TestCase):
    def test_case_and_space_variants_are_not_disjoint(self):
        for variant in ('synthetic-a ', 'SYNTHETIC-A'):
            with self.subTest(variant=variant):
                inputs, gold = load('regression-inputs.json'), load('regression-gold.json')
                case = inputs['cases'][0]
                case['split'], case['paper_family'] = 'evaluation', variant
                gold['cases'][case['id']]['exposure_state'] = 'untouched'
                refresh_inputs(inputs)
                gold['input_set_sha256'] = inputs['input_set_sha256']
                refresh_gold(gold)
                result = evaluation.evaluate(inputs, gold)
                self.assertFalse(result['family_disjoint'])
                self.assertIn('evaluation families overlap known families', result['gate_failures'])

    def test_padded_enum_cannot_evade_literal_gates(self):
        for field, value in (('split', ' regression '),
                             ('case_origin', ' synthetic_contract_fixture ')):
            with self.subTest(field=field):
                inputs = load('regression-inputs.json')
                inputs['cases'][0][field] = value
                refresh_inputs(inputs)
                with self.assertRaises(evaluation.JudgeEvaluationError):
                    evaluation.validate_inputs(inputs)

    def test_same_family_cannot_be_selected_or_projected_in_other_case(self):
        example = {'id': 'example', 'paper_family': 'Family-A', 'split': 'development',
                   'input': {'statement': 'a statement'}, 'reviewed_decision': 'exact',
                   'reason': 'a reason'}
        lesson = {'lane': 'result_relationship', 'applicability_tags': ['general'],
                  'exclusion_tags': [], 'positive_examples': [example], 'negative_examples': []}
        self.assertEqual(learning.select_lessons(
            {'lesson': lesson}, lesson_refs=['lesson'], lane='result_relationship', task_tags=[],
            paper_family='family-a', max_lessons=1), [])
        with self.assertRaisesRegex(learning.JudgeLearningError, 'current paper family'):
            learning._validate_projected_example(example, lane='result_relationship',
                current_paper_family='family-a', label='example')

    def test_evaluation_family_list_deduplicates_case_variants(self):
        inputs, gold = load('regression-inputs.json'), load('regression-gold.json')
        for case, name in zip(inputs['cases'][:2], ('new-family', 'NEW-FAMILY')):
            case['split'], case['paper_family'] = 'evaluation', name
            gold['cases'][case['id']]['exposure_state'] = 'untouched'
        refresh_inputs(inputs)
        gold['input_set_sha256'] = inputs['input_set_sha256']
        refresh_gold(gold)
        result = evaluation.evaluate(inputs, gold)
        self.assertTrue(result['family_disjoint'])
        self.assertEqual(len(result['eligible_evaluation_families']), 1)

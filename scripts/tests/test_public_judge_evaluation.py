"""Synthetic, non-accepting public judge evaluation boundaries."""

import json
from pathlib import Path
import unittest

from scripts import judge_evaluation as je

FIXTURES = Path(__file__).parent / "fixtures/judge_evaluation"


def load(name: str) -> dict:
    return json.loads((FIXTURES / name).read_text())

def refresh_inputs(payload: dict) -> None:
    cores = []
    for case in sorted(payload["cases"], key=lambda row: row["id"]):
        core = {
            key: case[key]
            for key in (
                "id",
                "lane",
                "split",
                "paper_family",
                "case_origin",
                "task_tags",
                "input_sha256",
            )
        }
        if "paired_case_id" in case:
            core["paired_case_id"] = case["paired_case_id"]
        cores.append(core)
    payload["input_set_sha256"] = je.digest(cores)

def refresh_gold(payload: dict) -> None:
    for case in payload["cases"].values():
        case["gold_sha256"] = je.digest(
            {key: value for key, value in case.items() if key != "gold_sha256"}
        )
    payload["gold_set_sha256"] = je.digest(
        {
            case_id: payload["cases"][case_id]["gold_sha256"]
            for case_id in sorted(payload["cases"])
        }
    )


class PublicJudgeEvaluationTests(unittest.TestCase):

    def test_impact_summary_distinguishes_wrong_category_from_missing_grade(self):
        uncertainty = {"state": "resolved", "kind": "none", "candidate_outcomes": [],
                       "reason": "", "resolution_needed": []}
        def output(label, *, grade=None):
            row = {"decision": label, "rationale": "Synthetic", "uncertainty": uncertainty,
                   "findings": [{"label": label, "rationale": "Synthetic"}]}
            if grade is not None:
                field = "gap_impact" if label == "formalization_gap" else "classification_impact"
                row[field] = {"grade": grade, "rationale": "Synthetic"}
            return row

        for label in ("typos", "formalization_gap"):
            reference = output(label, grade="minor")
            cases = [(output("exact"), {"exact"}, "different_classification"),
                     (output(label), {label}, "unassessed"),
                     (output(label, grade="minor"), {label}, "match"),
                     (None, set(), "unassessed"),
                     ({"decision": "uncertain"}, set(), "unassessed")]
            for prediction, labels, expected in cases:
                with self.subTest(label=label, expected=expected):
                    result = je._impact_grading(reference, prediction,
                        expected_labels=frozenset({label}), observed_labels=frozenset(labels))
                    self.assertEqual(result[0]["state"], expected)
                    self.assertIsNone(result[0]["expected_grade_confidence"])

            field = "gap_impact" if label == "formalization_gap" else "classification_impact"
            reference[field]["grade_confidence"] = "tentative"
            prediction = output(label, grade="minor")
            prediction[field]["grade_confidence"] = "firm"
            grade, = je._impact_grading(reference, prediction,
                expected_labels=frozenset({label}), observed_labels=frozenset({label}))
            self.assertEqual(grade["expected_grade_confidence"], "tentative")
            self.assertEqual(grade["observed_grade_confidence"], "firm")
            row = dict(abstained=False, correct=True, hard_abstain=False, uncertain_abstention=False,
                       expected=label, decision_correct=True, label_set_correct=True, false_match=False,
                       false_exact=False, unnecessary_qualification=False, reader_violations=[],
                       impact_grading=[grade])
            self.assertEqual(je._summary([row])["impact_reference_grade_confidence"],
                             {"firm": 0, "tentative": 1, "unrecorded": 0})

    def test_native_comparisons_require_coordinate_protocol_and_prompt(self):
        from scripts import judge_issuance, result_classification_v2 as classification

        manifest = {"mode": "production", "schema": 3,
                    "prompt_version": classification.COMPARISON_PROMPT_VERSION_COORDINATES,
                    "execution_prompt_ref": {"path": "prompt.md", "sha256": "a" * 64}}
        for protocol in (classification.COMPARISON_INPUT_PROTOCOL_V6,
                         classification.COMPARISON_INPUT_PROTOCOL_V7):
            classification.validate_fresh_comparison_protocol_prompt(
                {"comparison_input_protocol": protocol}, manifest)
        for visible, run in (({"comparison_input_protocol": "obsolete"}, manifest),
                             ({"comparison_input_protocol": classification.COMPARISON_INPUT_PROTOCOL_V6},
                              {**manifest, "prompt_version": "unqualified"}),
                             ({"comparison_input_protocol": classification.COMPARISON_INPUT_PROTOCOL_V6},
                              {key: value for key, value in manifest.items() if key != "execution_prompt_ref"})):
            with self.subTest(visible=visible, manifest=run), self.assertRaises(judge_issuance.JudgeIssuanceError):
                classification.validate_fresh_comparison_protocol_prompt(visible, run)

    def test_input_digest_does_not_include_gold(self):
        inputs, gold = load("regression-inputs.json"), load("regression-gold.json")
        before_input = inputs["input_set_sha256"]
        before_gold = gold["gold_set_sha256"]
        case = gold["cases"]["rel-a-exact"]
        case["expected_output"]["decision"] = "source_clarification"
        refresh_gold(gold)
        self.assertEqual(inputs["input_set_sha256"], before_input)
        self.assertNotEqual(gold["gold_set_sha256"], before_gold)
        je.validate_inputs(inputs)


    def test_answer_or_authoring_history_in_input_is_rejected(self):
        inputs = load("regression-inputs.json")
        inputs["cases"][0]["input"]["expected_label"] = "exact"
        inputs["cases"][0]["input_sha256"] = je.digest(inputs["cases"][0]["input"])
        refresh_inputs(inputs)
        with self.assertRaisesRegex(je.JudgeEvaluationError, "forbidden field"):
            je.validate_inputs(inputs)


    def test_zero_eligible_cases_fail_even_without_disagreement(self):
        inputs, gold = load("regression-inputs.json"), load("regression-gold.json")
        for case in gold["cases"].values():
            case["review_state"] = "pending"
            case["expected_output"] = None
        refresh_gold(gold)
        result = je.evaluate(inputs, gold)
        self.assertEqual(result["eligible_cases"], 0)
        self.assertFalse(result["gate_passed"])
        self.assertIn("zero eligible reviewed cases", result["gate_failures"])


    def test_overall_coverage_does_not_substitute_for_evaluation_split_coverage(self):
        inputs, gold = load("regression-inputs.json"), load("regression-gold.json")
        evaluation_case = inputs["cases"][0]
        evaluation_case["split"] = "evaluation"
        gold["cases"][evaluation_case["id"]]["exposure_state"] = "untouched"
        refresh_inputs(inputs)
        gold["input_set_sha256"] = inputs["input_set_sha256"]
        refresh_gold(gold)
        result = je.evaluate(inputs, gold)
        self.assertFalse(result["missing_required_categories"])
        self.assertTrue(result["missing_required_evaluation_categories"])
        self.assertEqual(result["eligible_evaluation_cases"], 1)
        self.assertEqual(len(result["eligible_evaluation_families"]), 1)
        self.assertIn(
            "required category coverage is incomplete within evaluation split",
            result["gate_failures"],
        )



if __name__ == "__main__":
    unittest.main()

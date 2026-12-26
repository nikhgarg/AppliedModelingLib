"""Calibration selection uses the shared corpus owner and preserves scope."""

import json
from pathlib import Path
import tempfile
import unittest

from scripts.select_human_classification_examples import select_examples


def case(identifier, family, *, related=(), domain="result_relationship"):
    return {
        "example_id": identifier,
        "paper_families": [family],
        "decision_domain": domain,
        "context_completeness": "summary_only",
        "source_context": {"exact_human_shown": None, "retention": "summary",
                           "summary": "positivity boundary"},
        "lean_context": {"exact_human_shown": None, "retention": "summary"},
        "human_answers": [{"text": "Very minor in this case.", "wording_basis": "synthetic"}],
        "shown_questions": [],
        "scoped_recorded_interpretations": [],
        "related_example_ids": list(related),
        "eligible_as_source_lean_training_gold": False,
    }


class HumanExampleSelectionTests(unittest.TestCase):
    def test_search_ignores_metadata_but_keeps_user_and_source_text(self):
        import hashlib
        row = case("a", "family-a")
        answer = row["human_answers"][0]
        answer["origin_token"] = "metadata-only-origin"
        answer["text_sha256"] = hashlib.sha256(answer["text"].encode()).hexdigest()
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "cases.jsonl"
            path.write_text(json.dumps(row) + "\n")

            def select(query):
                return select_examples(
                    path, domain="result_relationship", excluded_families={"other-family"},
                    query=query, limit=5,
                )["examples"]

            self.assertEqual(select("sha256"), [])
            self.assertEqual(select("origin"), [])
            self.assertEqual(len(select("positivity boundary")), 1)
            self.assertEqual(len(select("very minor")), 1)

    def test_excludes_target_and_connected_families_without_inventing_gold(self):
        rows = [case("a", "family-a", related=["b"]), case("b", "family-b"),
                case("c", "family-b"), case("d", "family-d"),
                case("other-domain", "family-e", domain="semantic_match")]
        rows[1]["human_answers"] = []  # Still connects the excluded family to case c.
        unanswered = case("unanswered", "family-f")
        unanswered["human_answers"] = []
        unanswered["human_inquiries"] = [{"text": "Is the positivity boundary intended?",
                                          "wording_basis": "synthetic"}]
        rows.append(unanswered)
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "cases.jsonl"
            path.write_text("".join(json.dumps(row) + "\n" for row in rows))
            result = select_examples(path, domain="result_relationship",
                                     excluded_families={"family-a"},
                                     query="positivity boundary", limit=5)
            self.assertEqual([item["case"]["example_id"] for item in result["examples"]], ["d"])
            selected = result["examples"][0]["case"]
            self.assertFalse(selected["eligible_as_source_lean_training_gold"])
            self.assertIsNone(selected["source_context"]["exact_human_shown"])
            self.assertEqual(result["purpose"], "scoped_calibration_not_gold_or_judgment")
            self.assertEqual(result["unmatched_excluded_paper_families"], [])
            result = select_examples(path, domain="result_relationship",
                                     excluded_families={"FAMILY-A", "unknown-alias"},
                                     query="positivity boundary", limit=5)
            self.assertEqual([item["case"]["example_id"] for item in result["examples"]], ["d"])
            self.assertEqual(result["unmatched_excluded_paper_families"], ["unknown-alias"])
            with self.assertRaisesRegex(ValueError, "domain"):
                select_examples(path, domain="typo", excluded_families={"family-a"},
                                query="positivity", limit=5)
            path.write_text(path.read_text() + json.dumps(rows[0]) + "\n")
            with self.assertRaisesRegex(ValueError, "duplicate example ID"):
                select_examples(path, domain="result_relationship", excluded_families={"family-a"},
                                query="positivity", limit=5)


if __name__ == "__main__":
    unittest.main()

"""Statement headings are controlled data. Explanations and links remain prose."""
from itertools import combinations
import unittest

from scripts import public_release_result_index as index
from scripts import report_statement_labels as owner
from scripts.classification_rules import CURRENT_POLICY_VERSION
from scripts.result_classification_v2 import LABEL_ORDER, label_text


class StatementLabels(unittest.TestCase):
    def test_official_compounds_and_each_grade_round_trip(self):
        allowed = [k for k in LABEL_ORDER if k not in {"incorrect", "exact"}]
        groups = [("incorrect",), ("exact",)]
        for n in range(1, len(allowed) + 1):
            groups.extend(combinations(allowed, n))
        for labels in groups:
            with self.subTest(labels=labels):
                self.assertEqual(owner.format_heading(labels), f"**{label_text(labels)}.**")
                for grade in ("very_minor", "minor", "substantive"):
                    grades = {k: grade for k in labels if k not in {"exact", "source_clarification"}}
                    heading = owner.format_heading(list(labels), grades)
                    detail = "" if labels == ("exact",) else "The formula excludes zero costs."
                    cell = owner.parse_cell((heading + " " + detail).rstrip())
                    self.assertEqual(cell, (labels, grades, detail))

    def test_grades_stay_on_their_own_labels(self):
        labels = ("formalization_gap", "corrected_result", "additional_assumptions",
                  "typos", "source_clarification")
        grades = {"formalization_gap": "minor", "corrected_result": "very_minor",
                  "typos": "substantive"}
        heading = ("**Formalization gap (minor); corrected result (very minor); "
                   "additional assumptions; typos (substantive); source clarification.**")
        self.assertEqual(owner.format_heading(labels, grades), heading)
        prose = "The proof assumes positive mass. Necessity remains uncertain."
        self.assertEqual(owner.parse_cell(heading + " " + prose), (labels, grades, prose))
        self.assertEqual(owner.format_heading(["corrected_result", "source_clarification"],
                                              {"corrected_result": "very_minor"}),
                         "**Corrected result (very minor); source clarification.**")

    def test_incorrect_needs_the_successor_policy(self):
        cell = "**Incorrect (substantive).** The bound fails at zero."
        self.assertEqual(owner.parse_cell(cell, policy_version=CURRENT_POLICY_VERSION).grades,
                         {"incorrect": "substantive"})
        with self.assertRaises(ValueError):
            owner.parse_cell(cell, policy_version="result-comparison-2026-09-28")
        with self.assertRaises(ValueError):
            owner.format_heading(["incorrect"], policy_version="result-comparison-2026-09-28")

    def test_reject_noncanonical_and_note_only_headings(self):
        for caption in ("Alternative proof", "Proof correction", "Mass typo",
                        "Source clarification", "Exact after correcting a typo",
                        "Exact; source clarification", "Corrected result; corrected result",
                        "Corrected result; Exact with typos", "Exact with typos; additional assumptions",
                        "Incorrect; typos", "Formalization gap; exact", "Exact (minor)",
                        "Exact with source clarification (very minor)",
                        "Corrected result; source clarification (minor)",
                        "Corrected result (suspected)", "Correction (necessity suspected)",
                        "Exact with typos (Minor)", "Exact with typos (very_minor)",
                        "Formalization gap (major)", "Formalization gap (minor) (minor)",
                        "Corrected result(minor)", "Corrected result (minor )",
                        "Incorrect (unassessed)", "exact", " Exact", "Exact "):
            with self.subTest(caption=caption), self.assertRaises(ValueError):
                owner.parse_cell(f"**{caption}.** The bound excludes zero.")
        for value in (None, {}, "", "Exact.", " **Exact.**", "**Exact**.", "**Exact:**",
                      "**Exact.**No space.", "**Exact.** (minor) New domain.",
                      "See also **Exact.**", "**Exact.**\n**Exact.**", "**Exact.** "):
            with self.subTest(value=value), self.assertRaises(ValueError):
                owner.parse_cell(value)

    def test_reject_mismatched_typed_grades(self):
        for labels, grades in (([], {}), ("exact", {}), ([[]], {}), (["typos"] * 2, {}),
                               (["typos", "corrected_result"], {}), (["typos"], "minor"),
                               (["exact"], {"exact": "minor"}),
                               (["source_clarification"], {"source_clarification": "minor"}),
                               (["corrected_result"], {"typos": "minor"}),
                               (["typos"], {"typos": "suspected"}),
                               (["typos"], {"typos": "very minor"})):
            with self.subTest(labels=labels, grades=grades), self.assertRaises(ValueError):
                owner.format_heading(labels, grades)

    def test_nonexact_needs_visible_explanation_beyond_a_link(self):
        for text in ("", " See [Details](docs/note.md).", " [Domain note](docs/note.md).",
                     " Proof correction.", " See Section 10.", " More information.",
                     " <!-- The theorem excludes zero. -->.", " The theorem excludes zero"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                owner.parse_cell("**Exact with source clarification.**" + text)
        self.assertEqual(owner.parse_cell("**Exact.**").explanation, "")
        note = "A different proof avoids conditioning on a null event."
        self.assertEqual(owner.parse_cell("**Exact.** " + note).explanation, note)

    def test_both_reader_layouts(self):
        record = dict(paper="Paper", source_files={"audit/paper_statement_map.json": "a"*64},
                      rows=[{}, {}])
        for more in (False, True):
            table = ["## 4. Results", "", "| Result | Comparison |", "| --- | --- |",
                     "| One | **Exact.** |",
                     "| Two | **Formalization gap (minor).** The proof needs $|X| > 0$. |"]
            if more:
                for i, part in enumerate(("More information", "---", "", "[Why](docs/note.md)"), 2):
                    table[i] += f" {part} |"
            text = "\n".join(table) + "\n\n## 5. Discussion\n"
            parsed = owner.validate_report("Paper", text, record)
            self.assertEqual(parsed[1].grades, {"formalization_gap": "minor"})
            for bad in (text.replace("Formalization gap (minor)", "Proof correction"),
                        text.replace("**Exact.**", "**Formalization gap.**"),
                        text + text, "~~~\n" + text + "~~~\n",
                        text.replace("## 4.", "## 6."), text.replace("| Two |", "| Two | Note |")):
                with self.assertRaises(ValueError):
                    owner.validate_report("Paper", bad, record)
            with self.assertRaisesRegex(ValueError, "row count"):
                owner.validate_report("Paper", text, dict(record, rows=[{}]))
            if more:
                with self.assertRaises(ValueError):
                    owner.validate_report("Paper", text.replace("More information", "Other"), record)

    def test_index_identity_is_required_to_skip(self):
        text = ("# Example\n\nAuthor\n\n| Result | Lean |\n| --- | --- |\n"
                "| Theorem 1 | [Statement](Proof.lean#L1) |\n")
        row, = index.table(text)
        record = dict(paper="Paper", source_files={index.INDEX: "b"*64},
                      rows=[dict(row_sha256=row.sha256)])
        self.assertEqual(owner.validate_report("Paper", text, record), ())
        for change in (dict(paper="Other"), dict(source_files={}), dict(rows=[]),
                       dict(source_files={index.INDEX: True}),
                       dict(source_files={index.INDEX: "a"*64, "audit/result_classification.json": "b"*64})):
            with self.assertRaises(ValueError):
                owner.validate_report("Paper", text, dict(record, **change))
        with self.assertRaises(ValueError):
            owner.validate_report("Paper", "## 4. Results\n", record)


if __name__ == "__main__":
    unittest.main()

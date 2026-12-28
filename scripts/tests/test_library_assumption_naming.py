"""Regression tests for the library naming lint, independent of paper evidence."""

from pathlib import Path
import unittest
from unittest import mock

from scripts import audit_repository as audit


class LibraryAssumptionNamingTests(unittest.TestCase):
    def findings(self, text: str) -> list[str]:
        index = audit.lean_declaration_index_from_source_bytes(
            {Path("AppliedModelingLib/Learning/Example.lean"): text.encode()},
            library_modules=True,
        )
        self.assertTrue(index, "the synthetic declarations must be indexed")
        with mock.patch.object(audit, "library_lean_declaration_index", return_value=index):
            return [item.message for item in audit.check_library_source_assumption_standards()]

    def test_data_valued_functions_and_comparisons(self):
        self.assertEqual(self.findings("""
noncomputable def exampleFinalHypothesis {X : Type*} (x : X) : X → ℝ := fun _ => 0
def exampleBinaryHypothesis {X Y : Type*} (f : X → Y) : X → Y := f
theorem bound_of_lt_finalHypothesis {X : Type*} (x : X)
    (h : 0 < exampleFinalHypothesis x x) : 0 < (1 : ℝ) := by norm_num
"""), [])

    def test_premises_and_ambiguous_types_still_warn(self):
        for source in (
            "structure UsefulHypothesis where\n  valid : Prop",
            "def exampleFinalHypothesis : Bool → Prop := fun b => b = true",
            "def exampleFinalHypothesis (f : ℕ → ℕ) : Prop := f 0 = 0",
            "def exampleFinalHypothesis {P : Prop} (f : ℕ → P) : ℕ → P := f",
            "def exampleFinalHypothesis := fun _ : ℕ => 0",
            "def exampleFinalHypothesis : Prop := True -- : ℕ → ℝ",
            "def Hypothesis : ℕ → ℕ := id",
            "def paperFinalHypothesis : ℕ → ℕ := id",
            "def validSourceHypothesis : ℕ → ℕ := id",
            "def exampleAssumption : ℕ → ℕ := id",
            "theorem valid_of_lt_finalHypothesis : 0 < 1 := by decide",
        ):
            with self.subTest(source=source):
                self.assertEqual(len(self.findings(source)), 1)

    def test_comparison_must_refer_to_the_matching_predictor_in_the_header(self):
        predictor = "def sampleFinalHypothesis : ℕ → ℕ := id\n"
        for statement in (
            "theorem foo_of_lt_finalHypothesis : 0 < 1 := by\n  exact show 0 < sampleFinalHypothesis 1 from Nat.zero_lt_one",
            "theorem foo_of_lt_otherHypothesis : 0 < sampleFinalHypothesis 1 := by decide",
            "theorem foo_of_lt_finalHypothesis : 0 < 1 := by decide -- 0 < sampleFinalHypothesis 1",
            "theorem foo_of_lt_finalHypothesis (x : ℕ) : x = x := by rfl",
        ):
            with self.subTest(statement=statement):
                self.assertEqual(len(self.findings(predictor + statement)), 1)

    def test_ambiguous_prediction_name_keeps_warning(self):
        declaration = audit.LeanDeclaration
        reference = "sampleFinalHypothesis"
        duplicate = [
            declaration(Path(path), 1, "def", reference, f"def {reference} : ℕ → ℕ := id")
            for path in ("First.lean", "Second.lean")
        ]
        theorem = declaration(
            Path("Compare.lean"), 1, "theorem", "foo_of_lt_finalHypothesis",
            "theorem foo_of_lt_finalHypothesis : 0 < sampleFinalHypothesis 1 := by decide",
        )
        self.assertFalse(audit._prediction_hypothesis_name(theorem, {reference: duplicate}))

    def test_predictor_does_not_hide_audit_premise(self):
        messages = self.findings("""
def learnedHypothesis : ℕ → ℕ :=
  -- audit-premise: external fact
  id
""")
        self.assertEqual(len(messages), 1)
        self.assertIn("audit-premise", messages[0])

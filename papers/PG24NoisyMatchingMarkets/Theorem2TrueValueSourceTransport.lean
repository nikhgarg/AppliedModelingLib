import PG24NoisyMatchingMarkets.Theorem2EndpointEstimates
import PG24NoisyMatchingMarkets.Theorem2LiteralAppendixClaims
import PG24NoisyMatchingMarkets.SupplementaryCoalitionEconomy
import Mathlib.Tactic

/-!
# PG24 Appendix Proposition 14 true-value-source transport

The archival model describes an economy through student types, strict student
preferences, capacities, noisy college scores, and a selected market-clearing
cutoff vector.  `PG24TrueValueSourceStableData` records precisely a formal
source-style instance of those primitives.  This file composes its existing
adapters into the literal iid stable-data interface used by the Appendix
Proposition `lt-approx-F2` theorem.

This is deliberately a conditional transport.  It does not construct the
formal data from every economy or stable matching described informally in the
paper, and it does not identify the paper's printed `F_2` block with the
rounded formal suffix.  Those are separate source-to-model and finite-index
questions.  In particular, no condition used only to choose a proof witness is
treated here as an amendment to a theorem statement.
-/

open Filter MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v w x

namespace PG24TrueValueSourceStableData

variable {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply : ℝ}
variable {StudentType : Type u} [MeasurableSpace StudentType]
variable {Outcome : Type v} [MeasurableSpace Outcome]
variable {GlobalCollege : Type w} [Fintype GlobalCollege]
variable {Cutoff : Type x}

/--
Compose the true-value, source-student adapter with the literal demand/cutoff
adapter.  The result has the selected clearing cutoff and iid coalition-score
structure needed by the literal Appendix theorem.
-/
noncomputable def toLiteralSourceStableData
    (data : PG24TrueValueSourceStableData C noiseLaw eta totalSupply
      StudentType Outcome GlobalCollege Cutoff) :
    PG24LiteralSourceStableData C noiseLaw eta totalSupply
      StudentType Outcome GlobalCollege Cutoff :=
  data.toStudentTypedSourceStableData.toLiteralSourceStableData

/-- The matching selected by a source-style clearing cutoff. -/
noncomputable def selectedMatching
    (data : PG24TrueValueSourceStableData C noiseLaw eta totalSupply
      StudentType Outcome GlobalCollege Cutoff) :
    Outcome → Option GlobalCollege :=
  data.toLiteralSourceStableData.sourceMarket.demandAt data.selectedCutoff

/-- The selected source-style matching is stable in the constructed literal market. -/
theorem selectedMatching_isStable
    (data : PG24TrueValueSourceStableData C noiseLaw eta totalSupply
      StudentType Outcome GlobalCollege Cutoff) :
    data.toLiteralSourceStableData.sourceMarket.toCutoffMarket.Stable
      data.selectedMatching := by
  refine
    (data.toLiteralSourceStableData.stable_iff_exists_marketClearing_cutoff
      data.selectedMatching).2 ?_
  refine ⟨data.selectedCutoff, ?_, rfl⟩
  exact data.toLiteralSourceStableData.selectedCutoff_clearing

end PG24TrueValueSourceStableData

/--
Appendix Proposition `lt-approx-F2` for a family of formal source-style
true-value economies.  The theorem is the literal-source result after the
explicit transport above; its assumptions remain source primitives plus the
separate sorted-cutoff condition.
-/
theorem theorem2_trueValueSource_approxF2_uniform_eventually_of_longTailed
    {StudentTypeSeq : ℕ → Type u} [∀ C, MeasurableSpace (StudentTypeSeq C)]
    {OutcomeSeq : ℕ → Type v} [∀ C, MeasurableSpace (OutcomeSeq C)]
    {GlobalCollegeSeq : ℕ → Type w} [∀ C, Fintype (GlobalCollegeSeq C)]
    {Admissible : ℕ → Type v} (CutoffSeq : ℕ → Type x)
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {totalSupply epsilon vLow vHigh : ℝ}
    (hepsilon_pos : 0 < epsilon) (hepsilon_lt_one : epsilon < 1)
    (hv : vLow < vHigh) (htotalSupply_lt_one : totalSupply < 1)
    (data : ∀ C : ℕ, Admissible C →
      PG24TrueValueSourceStableData C noiseLaw eta totalSupply
        (StudentTypeSeq C) (OutcomeSeq C) (GlobalCollegeSeq C) (CutoffSeq C))
    (hsorted :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
          ((data C a).toLiteralSourceStableData.toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
            ((data C a).toLiteralSourceStableData.toExtendedCoalitionSourceStableInstance.localCutoff j)) :
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vHigh
            ((data C a).toLiteralSourceStableData.toExtendedCoalitionSourceStableInstance.localCutoff) -
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vLow
            ((data C a).toLiteralSourceStableData.toExtendedCoalitionSourceStableInstance.localCutoff) <
          1 - Real.exp (-(2 * epsilon * sigma)) := by
  exact theorem2_literalSource_approxF2_uniform_eventually_of_longTailed
    CutoffSeq noiseLaw eta hlong hepsilon_pos hepsilon_lt_one hv htotalSupply_lt_one
    (fun C a => (data C a).toLiteralSourceStableData) hsorted

end

end PG24NoisyMatchingMarkets

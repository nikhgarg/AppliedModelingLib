import GJ19OptimalBinaryRatingSystems.AdaptiveNumericalTransport
import GJ19OptimalBinaryRatingSystems.SourceAllLevelContracts

/-! Population-rate accuracy for the adaptive first-width-exit level search. -/

namespace GJ19OptimalBinaryRatingSystems
noncomputable section
open Set MeasureTheory AppliedModelingLib AppliedModelingLib.Probability

/-- The adaptive program's output, calibration, comparison count and actual
population rate at fixed proper source cuts. The constants precede the number
of levels, cuts and requested accuracy. -/
def SourceAdaptivePopulationAccuracyAndRuntime
    (g : ℝ → ℝ) (_hg : SourceMatchingFunction g) : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (m : ℕ) (cut : Fin ((m + 2) + 1) → ℝ),
      StrictMono cut → cut 0 = 0 → cut (Fin.last (m + 2)) = 1 →
      ∀ eps : ℝ, 0 < eps →
        ∃ grid : ℝ, ∃ hgrid : 0 < grid,
          literalT32Calibrated (sourceEssentialCellCoefficients cut g) C eps grid ∧
          let returned := literalT32Output m (sourceEssentialCellCoefficients cut g) grid hgrid
          ∃ hreturned : BinaryEndpointLevelVector returned,
            ((literalT32OperationCount m (sourceEssentialCellCoefficients cut g) grid hgrid : ℕ) : ℝ) ≤
              ((m + 2 : ℕ) : ℝ) * K *
                (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2 ∧
            ∀ (w : ℝ × ℝ → ℝ),
              (∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1) →
              (∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
                q.2 < q.1 → 0 < w q) →
              (0 : WithTop ℝ) < sourceEndpointExtendedAdjacentRate returned
                (sourceEssentialCellCoefficients cut g) ∧
              HasExtendedExponentialRate (sourceEndpointPopulationGap cut returned hreturned g w)
                (sourceEndpointExtendedAdjacentRate returned
                  (sourceEssentialCellCoefficients cut g)) ∧
              ∀ (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level),
                HasExtendedExponentialRate (sourceEndpointPopulationGap cut level hlevel g w)
                  (sourceEndpointExtendedAdjacentRate level
                    (sourceEssentialCellCoefficients cut g)) ∧
                sourceEndpointExtendedAdjacentRate level (sourceEssentialCellCoefficients cut g) ≤
                  sourceEndpointExtendedAdjacentRate returned (sourceEssentialCellCoefficients cut g) +
                    (eps : WithTop ℝ)

/-- The original sampling law supplies the population interpretation of the
essential-coefficient adaptive numerical guarantee, including two-level
perfect separation. -/
theorem sourceAdaptivePopulationAccuracyAndRuntime_proved
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    SourceAdaptivePopulationAccuracyAndRuntime g hg := by
  obtain ⟨C, K, hC, hK, H⟩ := SourceMatchingFunction_adaptive_essential_uniform_numerical hg
  refine ⟨C, K, hC, hK, ?_⟩
  intro m cut hcut hzero hone eps heps
  obtain ⟨grid, hgrid, hcal, hstrict, hcost, hnum⟩ := H m cut hcut hzero hone eps heps
  let returned := literalT32Output m (sourceEssentialCellCoefficients cut g) grid hgrid
  have hreturned : BinaryEndpointLevelVector returned := by
    refine ⟨?_, ?_, ?_⟩
    · by_cases hm : m = 0
      · subst m
        simp [returned, literalT32Output, firstLevelIndex]
      · simp [returned, literalT32Output, hm, literalT32Candidate, firstLevelIndex]
    · by_cases hm : m = 0
      · subst m
        simp [returned, literalT32Output, lastLevelIndex]
      · simp [returned, literalT32Output, hm, literalT32Candidate, lastLevelIndex,
          literalT32BackwardFromTop]
    · intro i
      exact hstrict.1 (show adjacentLowIndex i < adjacentHighIndex i by
        change i.val < i.val + 1
        omega)
  refine ⟨grid, hgrid, hcal, hreturned, hcost, ?_⟩
  intro w hnorm hpositive
  have hw := sourceOrderedPairWeight_integrable_of_normalized w hnorm
  have hactual := sourceEndpointPopulationGap_has_extended_adjacent_rate
    cut hcut hzero hone returned hreturned g hg w hw hpositive
  have hpos : (0 : WithTop ℝ) < sourceEndpointExtendedAdjacentRate returned
      (sourceEssentialCellCoefficients cut g) := by
    by_cases hm : m = 0
    · simp [sourceEndpointExtendedAdjacentRate, hm]
    · have hp := (sourceEndpointPopulationGap_has_adjacent_rate
        (Nat.pos_of_ne_zero hm) cut hcut hzero hone returned hreturned g hg w hw hpositive).1
      simpa only [sourceEndpointExtendedAdjacentRate, if_neg hm] using
        (show (0 : WithTop ℝ) < (binaryEndpointAwareAdjacentRateObjective returned
          (sourceEssentialCellCoefficients cut g) : WithTop ℝ) by exact_mod_cast hp)
  refine ⟨hpos, hactual, ?_⟩
  intro level hlevel
  refine ⟨sourceEndpointPopulationGap_has_extended_adjacent_rate
    cut hcut hzero hone level hlevel g hg w hw hpositive, ?_⟩
  by_cases hm : m = 0
  · simp [sourceEndpointExtendedAdjacentRate, hm]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hcoef : ∀ i, 0 < sourceEssentialCellCoefficients cut g i := fun i =>
      (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg i).1
    have hcompare := hnum level
      ⟨sourceEndpointLevels_strictMono hlevel, sourceEndpointLevels_probability_bounds hlevel⟩
    rw [literalNumericalAdjacentKLRate_eq_closed hmpos level _
        ⟨sourceEndpointLevels_strictMono hlevel, sourceEndpointLevels_probability_bounds hlevel⟩ hcoef,
      literalNumericalAdjacentKLRate_eq_closed hmpos returned _ hstrict hcoef,
      literalGeneralClosedObjective_eq_endpoint hmpos level _ hlevel hcoef,
      literalGeneralClosedObjective_eq_endpoint hmpos returned _ hreturned hcoef,
      ← EReal.coe_add] at hcompare
    have hreal := EReal.coe_le_coe_iff.mp hcompare
    simpa only [sourceEndpointExtendedAdjacentRate, if_neg hm, ← WithTop.coe_add] using
      (show (binaryEndpointAwareAdjacentRateObjective level
          (sourceEssentialCellCoefficients cut g) : WithTop ℝ) ≤
        ((binaryEndpointAwareAdjacentRateObjective returned
          (sourceEssentialCellCoefficients cut g) + eps : ℝ) : WithTop ℝ) by
        exact_mod_cast hreal)

end
end GJ19OptimalBinaryRatingSystems

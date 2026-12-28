import GJ19OptimalBinaryRatingSystems.SourceGeneralAdjacentRate

/-!
# The actual adjacent extended rate from primitive finite-step source data

A monotone bounded source probability curve with finite range on `(0,1)`
constructs its own proper finite partition. Only positive-length cells count
as effective levels: an isolated probability at a cutpoint introduces no
cell. The rate below uses that derived partition, not a caller-supplied
representation or rate certificate.

One effective level has an empty cross-bin gap and infinite extended rate.
Two effective levels use their unique actual pair rate, with infinity for
the perfect zero/one pair. Three or more effective levels use the general
closed adjacent minimum at essential matching coefficients. Transport along
the proved cell-count equality reindexes the finite vectors without changing
the underlying source beta or actual population objective.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory AppliedModelingLib AppliedModelingLib.Probability

/-- The source-derived actual adjacent rate, classified by the number of
effective positive-length cells. The finite branch uses essential cell
matching coefficients; no ordinary-infimum or boundary-value identity is
asserted. -/
def sourceFiniteStepAdjacentExtendedRate (β g : ℝ → ℝ)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) : WithTop ℝ :=
  let P := finiteSourcePartition β hβmono hfinite
  if hOne : P.M = 1 then ⊤ else
    if hTwo : P.M = 2 then
      let S : SourceProperFiniteCells 2 β := hTwo ▸ P.toSourceProperFiniteCells hβ
      if S.level 0 = 0 ∧ S.level 1 = 1 then ⊤ else
        (weightedBernoulliClosedThresholdRate
          (sourceEssentialCellCoefficients S.cut g 1) (sourceEssentialCellCoefficients S.cut g 0)
          (S.level 1) (S.level 0) : ℝ)
    else
      let m := P.M - 2
      have hm : 0 < m := by
        dsimp only [m]
        have hpos := P.M_pos
        omega
      have hCount : P.M = m + 2 := by
        dsimp only [m]
        have hpos := P.M_pos
        omega
      let S : SourceProperFiniteCells (m + 2) β := hCount ▸ P.toSourceProperFiniteCells hβ
      (sourceGeneralFiniteAdjacentRateObjective hm S.level (sourceEssentialCellCoefficients S.cut g) : ℝ)

/-- Primitive finite-range source assumptions derive the exact positive
extended adjacent rate of the same-beta, variable-matching cross-bin welfare
gap. Unit weight normalization supplies integrability. No finite partition,
optimizer, objective equality or large-deviation certificate is input. -/
theorem sourceFiniteStep_population_gap_adjacent_extended_rate
    (β g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    (0 : WithTop ℝ) < sourceFiniteStepAdjacentExtendedRate β g hβmono hβ hfinite ∧
      HasExtendedExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n)
        (sourceFiniteStepAdjacentExtendedRate β g hβmono hβ hfinite) := by
  have hw : Integrable w lemmaC4SourceOrderedPairMeasure := by
    by_contra hnot
    rw [integral_undef hnot] at hnorm
    norm_num at hnorm
  let P := finiteSourcePartition β hβmono hfinite
  unfold sourceFiniteStepAdjacentExtendedRate
  dsimp only
  by_cases hOne : P.M = 1
  · rw [dif_pos hOne]
    let S : SourceProperFiniteCells 1 β := hOne ▸ P.toSourceProperFiniteCells hβ
    exact ⟨WithTop.coe_lt_top 0,
      sourceOneLevel_population_gap_extended_rate S g hβmono hβ hg w hw⟩
  · rw [dif_neg hOne]
    by_cases hTwo : P.M = 2
    · rw [dif_pos hTwo]
      let S : SourceProperFiniteCells 2 β := hTwo ▸ P.toSourceProperFiniteCells hβ
      exact sourceTwoLevel_population_gap_extended_rate S hβmono hβ g hg w hw hpositive
    · rw [dif_neg hTwo]
      let m := P.M - 2
      have hm : 0 < m := by dsimp only [m]; have hpos := P.M_pos; omega
      have hCount : P.M = m + 2 := by dsimp only [m]; have hpos := P.M_pos; omega
      let S : SourceProperFiniteCells (m + 2) β := hCount ▸ P.toSourceProperFiniteCells hβ
      obtain ⟨hpos, hrate⟩ := sourceProperFiniteCells_population_gap_general_adjacent_rate
        S hm hβmono hβ g hg w hw hpositive
      exact ⟨by exact_mod_cast hpos, HasExtendedExponentialRate.finite hrate⟩

end

end GJ19OptimalBinaryRatingSystems

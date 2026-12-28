import GJ19OptimalBinaryRatingSystems.SourceSingleLevelDesign
import GJ19OptimalBinaryRatingSystems.SourceLexicographicDesign
import GJ19OptimalBinaryRatingSystems.ArchivalThreeLevelDesign

/-!
# Actual archival all-pairs laws for the small-level source designs

The constructed one-level zero curve and two-level deterministic endpoint
curve take values in the special set `{0, 1/2, 1}`.  The checked fair-level
native sampling theorem transfers their cross-bin objectives to the actual
archival all-strict-pairs domain once every source floor count is positive.
Their actual archival gaps are then eventually zero, which has extended
rate infinity, not a finite rate defined by Lean's total real logarithm.

The primary comparison remains the source limiting level-value functional.
No archival rate existence or rate dominance is asserted for arbitrary
non-fair competitors, and no supplied optimizer or gap certificate enters
either primitive source endpoint.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter Topology AppliedModelingLib AppliedModelingLib.Probability
open scoped BigOperators Classical

/-- Every realized two-level endpoint probability is deterministic, including
source cutpoints and the constant continuations outside the quality domain. -/
theorem sourceTwoLevelEndpointRatingCurve_fair_values
    (cut : Fin ((0 + 2) + 1) → ℝ) (θ : ℝ) :
    sourceEndpointRatingCurve cut sourceTwoLevelEndpointLevels θ = 0 ∨
      sourceEndpointRatingCurve cut sourceTwoLevelEndpointLevels θ = 1 / 2 ∨
      sourceEndpointRatingCurve cut sourceTwoLevelEndpointLevels θ = 1 := by
  change sourceTwoLevelEndpointLevels (sourceRatingCellIndex (by omega) cut θ) = 0 ∨
    sourceTwoLevelEndpointLevels (sourceRatingCellIndex (by omega) cut θ) = 1 / 2 ∨
    sourceTwoLevelEndpointLevels (sourceRatingCellIndex (by omega) cut θ) = 1
  generalize sourceRatingCellIndex (by omega : 0 < 0 + 2) cut θ = i
  fin_cases i <;> norm_num [sourceTwoLevelEndpointLevels]

/-- Primitive source data construct a constant-zero one-cell design whose
actual archival all-pairs objective tends to zero and whose actual gap is
eventually zero.  The primary comparison is explicitly the source level
value; no archival competitor-rate statement is made. -/
theorem sourceNormalizedWeight_archivalSingleLevelDesign_exists
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin (1 + 1) → ℝ,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last 1) = 1 ∧
      let β : sourceQualityDomain → ℝ := fun θ =>
        sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ.val
      let hβ0 : ∀ θ, 0 ≤ β θ := fun θ =>
        (sourceRatingCurve_probability_bounds (by norm_num) cut sourceSingleLevelLevels
          sourceSingleLevelLevels_probability_bounds θ.val).1
      let hβ1 : ∀ θ, β θ ≤ 1 := fun θ =>
        (sourceRatingCurve_probability_bounds (by norm_num) cut sourceSingleLevelLevels
          sourceSingleLevelLevels_probability_bounds θ.val).2
      (∀ θ, β θ = 0) ∧ sourcePopulationCrossBinLimitingObjective β w = 0 ∧
      (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w
        =ᶠ[atTop] sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w) ∧
      Tendsto (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w)
        atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, sourcePopulationCrossBinLimitingObjective β w -
        sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k = 0) ∧
      HasExtendedExponentialRate
        (fun k => sourcePopulationCrossBinLimitingObjective β w -
          sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k) ⊤ ∧
      ∀ competitor : ℝ → ℝ, ∀ _hmono : MonotoneOn competitor sourceQualityDomain,
        ∀ _hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ competitor θ ∧ competitor θ ≤ 1,
        ∀ _hfinite : lemmaC4FiniteRangeOnIoo competitor 0 1,
        (competitor '' Ioo (0 : ℝ) 1).ncard ≤ 1 →
          sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w ≤
            sourcePopulationCrossBinLimitingObjective β w := by
  obtain ⟨cut, hcut, hzero, hone, hconstant, hlim, hcrossZero, _hcrossRate, hprimary⟩ :=
    sourceSingleLevelLexicographicDesign_exists g hg w hnorm hpositive
  let β : sourceQualityDomain → ℝ := fun θ =>
    sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ.val
  let hβ0 : ∀ θ, 0 ≤ β θ := fun θ =>
    (sourceRatingCurve_probability_bounds (by norm_num) cut sourceSingleLevelLevels
      sourceSingleLevelLevels_probability_bounds θ.val).1
  let hβ1 : ∀ θ, β θ ≤ 1 := fun θ =>
    (sourceRatingCurve_probability_bounds (by norm_num) cut sourceSingleLevelLevels
      sourceSingleLevelLevels_probability_bounds θ.val).2
  have hmono : Monotone β := by
    intro a b hab
    exact sourceRatingCurve_monotone (by norm_num) cut sourceSingleLevelLevels
      sourceSingleLevelLevels_strict.monotone hab
  have hlevels : ∀ θ, β θ = 0 ∨ β θ = 1 / 2 ∨ β θ = 1 :=
    fun θ => Or.inl (hconstant θ.val)
  have heq := sourceFairThreeLevels_allPairsFiniteObjective_eventually_eq_cross
    β hβ0 hβ1 hmono.measurable g hg hlevels w
  have hlimit := sourceFairThreeLevels_allPairsFiniteObjective_tendsto
    β hβ0 hβ1 hmono g hg hlevels w (sourceOrderedPairWeight_integrable_of_normalized w hnorm)
  rw [hlim] at hlimit
  have harchZero : ∀ᶠ k in atTop, sourcePopulationCrossBinLimitingObjective β w -
      sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k = 0 := by
    filter_upwards [heq] with k hk
    rw [hk]
    exact hcrossZero k
  refine ⟨cut, hcut, hzero, hone, fun θ => hconstant θ.val, hlim, heq, hlimit,
    harchZero, HasExtendedExponentialRate.infinite harchZero, ?_⟩
  intro competitor hmono hprob hfinite hcard
  exact (hprimary competitor hmono hprob hfinite hcard).1

/-- Primitive source data construct a primary-maximizing two-cell endpoint
design whose actual archived objective converges to the primary level value.
After the source matching burn-in its actual gap is zero, hence its extended
rate is infinity.  Primary dominance covers all finite two-level source
curves, while their archival rates remain deliberately outside this theorem. -/
theorem sourceNormalizedWeight_archivalTwoLevelDesign_exists
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin ((0 + 2) + 1) → ℝ,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (0 + 2)) = 1 ∧
      let level := sourceTwoLevelEndpointLevels
      let hlevel := sourceTwoLevelEndpointLevels_feasible
      let β : sourceQualityDomain → ℝ := fun θ => sourceEndpointRatingCurve cut level θ.val
      let hβ0 : ∀ θ, 0 ≤ β θ := fun θ =>
        (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1
      let hβ1 : ∀ θ, β θ ≤ 1 := fun θ =>
        (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2
      (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w
        =ᶠ[atTop] sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w) ∧
      Tendsto (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w)
        atTop (𝓝 (sourcePopulationCrossBinLimitingObjective β w)) ∧
      (∀ᶠ k in atTop, sourcePopulationCrossBinLimitingObjective β w -
        sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k = 0) ∧
      HasExtendedExponentialRate
        (fun k => sourcePopulationCrossBinLimitingObjective β w -
          sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k) ⊤ ∧
      ∀ competitor : ℝ → ℝ, ∀ _hmono : MonotoneOn competitor sourceQualityDomain,
        ∀ _hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ competitor θ ∧ competitor θ ≤ 1,
        ∀ _hfinite : lemmaC4FiniteRangeOnIoo competitor 0 1,
        (competitor '' Ioo (0 : ℝ) 1).ncard ≤ 2 →
          sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w ≤
            sourcePopulationCrossBinLimitingObjective β w := by
  obtain ⟨cut, hcut, hzero, hone, hcrossRate, hprimary, _hcompCrossRates⟩ :=
    sourceTwoLevelLexicographicDesign_exists g hg w hnorm hpositive
  let level := sourceTwoLevelEndpointLevels
  let hlevel := sourceTwoLevelEndpointLevels_feasible
  let β : sourceQualityDomain → ℝ := fun θ => sourceEndpointRatingCurve cut level θ.val
  let hβ0 : ∀ θ, 0 ≤ β θ := fun θ =>
    (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1
  let hβ1 : ∀ θ, β θ ≤ 1 := fun θ =>
    (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2
  have hmono : Monotone β := by
    intro a b hab
    exact sourceEndpointRatingCurve_monotone cut level hlevel hab
  have hlevels : ∀ θ, β θ = 0 ∨ β θ = 1 / 2 ∨ β θ = 1 :=
    fun θ => sourceTwoLevelEndpointRatingCurve_fair_values cut θ.val
  have heq := sourceFairThreeLevels_allPairsFiniteObjective_eventually_eq_cross
    β hβ0 hβ1 hmono.measurable g hg hlevels w
  have hlimit := sourceFairThreeLevels_allPairsFiniteObjective_tendsto
    β hβ0 hβ1 hmono g hg hlevels w (sourceOrderedPairWeight_integrable_of_normalized w hnorm)
  have hcrossZero : ∀ᶠ k in atTop, sourcePopulationCrossBinLimitingObjective β w -
      sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k = 0 := by
    cases hcrossRate with
    | infinite hzero => exact hzero
  have harchZero : ∀ᶠ k in atTop, sourcePopulationCrossBinLimitingObjective β w -
      sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k = 0 := by
    filter_upwards [heq, hcrossZero] with k hk hzero
    rw [hk]
    exact hzero
  exact ⟨cut, hcut, hzero, hone, heq, hlimit, harchZero,
    HasExtendedExponentialRate.infinite harchZero, hprimary⟩

end
end GJ19OptimalBinaryRatingSystems

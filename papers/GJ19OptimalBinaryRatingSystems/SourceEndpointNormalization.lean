import GJ19OptimalBinaryRatingSystems.SourceOptimalLevels
import GJ19OptimalBinaryRatingSystems.SourcePiecewiseIntegralRate

/-!
# Endpoint normalization of actual finite source rating curves

A strictly ordered finite probability vector may have interior extreme
levels. Replacing only its first and last levels by zero and one yields a
feasible endpoint vector. The actual source population gap of the original
curve has the minimum nonperfect cell-pair rate, which is no larger than the
normalized vector's adjacent objective. No adjacency-minimum identity for
the unnormalized curve is required.

All cell coefficients are essential matching infima, and all population gaps
use the same sampled cross-bin source objective. Neither ordinary closed-cell
infima nor cancellation of archival all-pairs same-level contributions is
used in this comparison.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set AppliedModelingLib AppliedModelingLib.Probability

/-- Normalize only the extreme probabilities, preserving every interior level. -/
def sourceNormalizeEndpointLevels {m : ℕ} (level : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) : ℝ :=
  if i.val = 0 then 0 else if i.val = m + 1 then 1 else level i

theorem sourceNormalizeEndpointLevels_eq_interior {m : ℕ}
    (level : Fin (m + 2) → ℝ) (i : Fin (m + 2))
    (hfirst : i.val ≠ 0) (hlast : i.val ≠ m + 1) :
    sourceNormalizeEndpointLevels level i = level i := by
  simp only [sourceNormalizeEndpointLevels, if_neg hfirst, if_neg hlast]

theorem sourceStrictLevels_pos_of_not_first {m : ℕ}
    (level : Fin (m + 2) → ℝ) (hstrict : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1)
    (i : Fin (m + 2)) (hi : i.val ≠ 0) : 0 < level i := by
  have hidx : (firstLevelIndex : Fin (m + 2)) < i := by
    change 0 < i.val
    omega
  exact (hprob firstLevelIndex).1.trans_lt (hstrict hidx)

theorem sourceStrictLevels_lt_one_of_not_last {m : ℕ}
    (level : Fin (m + 2) → ℝ) (hstrict : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1)
    (i : Fin (m + 2)) (hi : i.val ≠ m + 1) : level i < 1 := by
  have hidx : i < (lastLevelIndex : Fin (m + 2)) := by
    change i.val < m + 1
    have hlt := i.isLt
    omega
  exact (hstrict hidx).trans_le (hprob lastLevelIndex).2

/-- Strict bounded levels, including interior extreme levels, produce a
feasible endpoint vector without an additional normalization premise. -/
theorem sourceNormalizeEndpointLevels_feasible {m : ℕ} (hm : 0 < m)
    (level : Fin (m + 2) → ℝ) (hstrict : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1) :
    BinaryEndpointLevelVector (sourceNormalizeEndpointLevels level) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sourceNormalizeEndpointLevels]
  · simp [sourceNormalizeEndpointLevels]
  · intro i
    by_cases hfirst : i.val = 0
    · have hhi_first : (adjacentHighIndex i).val ≠ 0 := by simp [adjacentHighIndex]
      have hhi_last : (adjacentHighIndex i).val ≠ m + 1 := by
        change i.val + 1 ≠ m + 1
        omega
      have hpos := sourceStrictLevels_pos_of_not_first level hstrict hprob
        (adjacentHighIndex i) hhi_first
      have hloNorm : sourceNormalizeEndpointLevels level (adjacentLowIndex i) = 0 := by
        change (if i.val = 0 then 0 else if i.val = m + 1 then 1 else level (adjacentLowIndex i)) = 0
        rw [if_pos hfirst]
      rw [hloNorm, sourceNormalizeEndpointLevels_eq_interior level _ hhi_first hhi_last]
      exact hpos
    · by_cases hlast : i.val = m
      · have hlo_last : (adjacentLowIndex i).val ≠ m + 1 := by
          change i.val ≠ m + 1
          have hi := i.isLt
          omega
        have hlt := sourceStrictLevels_lt_one_of_not_last level hstrict hprob
          (adjacentLowIndex i) hlo_last
        have hhiNorm : sourceNormalizeEndpointLevels level (adjacentHighIndex i) = 1 := by
          change (if i.val + 1 = 0 then 0 else if i.val + 1 = m + 1 then 1 else
            level (adjacentHighIndex i)) = 1
          rw [if_neg (by omega : i.val + 1 ≠ 0), if_pos (by omega : i.val + 1 = m + 1)]
        rw [sourceNormalizeEndpointLevels_eq_interior level _ hfirst hlo_last, hhiNorm]
        exact hlt
      · have hhi_first : (adjacentHighIndex i).val ≠ 0 := by simp [adjacentHighIndex]
        have hhi_last : (adjacentHighIndex i).val ≠ m + 1 := by
          change i.val + 1 ≠ m + 1
          omega
        have hlo_last : (adjacentLowIndex i).val ≠ m + 1 := by
          change i.val ≠ m + 1
          have hi := i.isLt
          omega
        rw [sourceNormalizeEndpointLevels_eq_interior level _ hfirst hlo_last,
          sourceNormalizeEndpointLevels_eq_interior level _ hhi_first hhi_last]
        exact hstrict (by simp [adjacentLowIndex, adjacentHighIndex])

/-- Complementing and swapping Bernoulli laws preserves the closed rate. -/
theorem sourceClosedThresholdRate_complement_swap (gHi gLo pHi pLo : ℝ) :
    weightedBernoulliClosedThresholdRate gHi gLo pHi pLo =
      weightedBernoulliClosedThresholdRate gLo gHi (1 - pLo) (1 - pHi) := by
  have hHi : 1 - (1 - pHi) = pHi := by ring
  have hLo : 1 - (1 - pLo) = pLo := by ring
  simp [weightedBernoulliClosedThresholdRate, weightedBernoulliClosedRateBase,
    weightedBernoulliFailureBase, weightedBernoulliSuccessBase, hHi, hLo,
    add_comm, mul_comm]

/-- The old first-cell rate is bounded by the high-population failure
endpoint rate; reflection reduces the interior case to the native success bound. -/
theorem sourceClosedThresholdRate_le_high_failure_endpoint
    {gHi gLo pHi pLo : ℝ} (hgHi : 0 < gHi) (hgLo : 0 < gLo)
    (hpLo0 : 0 ≤ pLo) (horder : pLo < pHi) (hpHi1 : pHi < 1) :
    weightedBernoulliClosedThresholdRate gHi gLo pHi pLo ≤
      gHi * (-Real.log (1 - pHi)) := by
  by_cases hlo : pLo = 0
  · rw [hlo, weightedBernoulliClosedThresholdRate_low_zero hgHi hgLo hpHi1]
  · have hpLoPos : 0 < pLo := lt_of_le_of_ne hpLo0 (Ne.symm hlo)
    rw [sourceClosedThresholdRate_complement_swap]
    apply weightedBernoulliClosedThresholdRate_le_low_success_endpoint hgLo hgHi
    all_goals linarith

/-- The old final-cell rate is bounded by the low-population success
endpoint rate, including an already deterministic high endpoint. -/
theorem sourceClosedThresholdRate_le_low_success_endpoint
    {gHi gLo pHi pLo : ℝ} (hgHi : 0 < gHi) (hgLo : 0 < gLo)
    (hpLo0 : 0 < pLo) (horder : pLo < pHi) (hpHi1 : pHi ≤ 1) :
    weightedBernoulliClosedThresholdRate gHi gLo pHi pLo ≤
      gLo * (-Real.log pLo) := by
  by_cases hhi : pHi = 1
  · rw [hhi, weightedBernoulliClosedThresholdRate_high_one hgHi hgLo hpLo0]
  · exact weightedBernoulliClosedThresholdRate_le_low_success_endpoint hgHi hgLo
      (hpLo0.trans horder) (lt_of_le_of_ne hpHi1 hhi) hpLo0
      (horder.trans_le hpHi1) horder.le

/-- Normalization weakly increases each adjacent comparison's formula.
Interior adjacencies are unchanged; the two extreme adjacencies use the
one-sided Bernoulli endpoint bounds. -/
theorem sourceNormalizeEndpointLevels_old_adjacent_rate_le {m : ℕ} (hm : 0 < m)
    (level coefficient : Fin (m + 2) → ℝ) (hstrict : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1) (hpos : ∀ i, 0 < coefficient i)
    (i : Fin (m + 1)) :
    weightedBernoulliClosedThresholdRate
        (coefficient (adjacentHighIndex i)) (coefficient (adjacentLowIndex i))
        (level (adjacentHighIndex i)) (level (adjacentLowIndex i)) ≤
      binaryEndpointAwareAdjacentRate (sourceNormalizeEndpointLevels level) coefficient i := by
  have horder : level (adjacentLowIndex i) < level (adjacentHighIndex i) :=
    hstrict (by simp [adjacentLowIndex, adjacentHighIndex])
  by_cases hfirst : i.val = 0
  · have hhi_first : (adjacentHighIndex i).val ≠ 0 := by simp [adjacentHighIndex]
    have hhi_last : (adjacentHighIndex i).val ≠ m + 1 := by
      change i.val + 1 ≠ m + 1
      omega
    rw [binaryEndpointAwareAdjacentRate, if_pos hfirst,
      sourceNormalizeEndpointLevels_eq_interior level _ hhi_first hhi_last]
    exact sourceClosedThresholdRate_le_high_failure_endpoint
      (hpos _) (hpos _) (hprob _).1 horder
      (sourceStrictLevels_lt_one_of_not_last level hstrict hprob _ hhi_last)
  · by_cases hlast : i.val = m
    · have hlo_last : (adjacentLowIndex i).val ≠ m + 1 := by
        change i.val ≠ m + 1
        have hi := i.isLt
        omega
      rw [binaryEndpointAwareAdjacentRate, if_neg hfirst, if_pos hlast,
        sourceNormalizeEndpointLevels_eq_interior level _ hfirst hlo_last]
      exact sourceClosedThresholdRate_le_low_success_endpoint
        (hpos _) (hpos _)
        (sourceStrictLevels_pos_of_not_first level hstrict hprob _ hfirst) horder (hprob _).2
    · have hhi_first : (adjacentHighIndex i).val ≠ 0 := by simp [adjacentHighIndex]
      have hhi_last : (adjacentHighIndex i).val ≠ m + 1 := by
        change i.val + 1 ≠ m + 1
        omega
      have hlo_last : (adjacentLowIndex i).val ≠ m + 1 := by
        change i.val ≠ m + 1
        have hi := i.isLt
        omega
      rw [binaryEndpointAwareAdjacentRate, if_neg hfirst, if_neg hlast,
        sourceNormalizeEndpointLevels_eq_interior level _ hfirst hlo_last,
        sourceNormalizeEndpointLevels_eq_interior level _ hhi_first hhi_last]

/-- The actual minimum nonperfect-pair rate of a proper design with at least
three levels. Nonemptiness is derived from its strict ordered levels. -/
def sourceNonperfectPairRateMinimum {N : ℕ} {β : ℝ → ℝ}
    (S : SourceProperFiniteCells N β) (hN : 3 ≤ N) (g : ℝ → ℝ) : ℝ :=
  letI : Nonempty S.NonperfectPair := S.nonperfectPair_nonempty_of_three_le hN
  finiteMin (fun p : S.NonperfectPair => S.pairRate g p.val)

/-- Every old adjacency remains nonperfect when there is an interior level. -/
def sourceProperAdjacentNonperfectPair {m : ℕ} {β : ℝ → ℝ}
    (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (i : Fin (m + 1)) : S.NonperfectPair := by
  refine ⟨⟨(adjacentHighIndex i, adjacentLowIndex i), ?_⟩, ?_⟩
  · simp [adjacentLowIndex, adjacentHighIndex]
  · by_cases hlast : i.val = m
    · right
      have hidx : (firstLevelIndex : Fin (m + 2)) < adjacentLowIndex i := by
        change 0 < i.val
        omega
      exact (S.level_bounds firstLevelIndex).1.trans_lt (S.level_strict hidx)
    · left
      have hidx : adjacentHighIndex i < (lastLevelIndex : Fin (m + 2)) := by
        change i.val + 1 < m + 1
        have hi := i.isLt
        omega
      exact (S.level_strict hidx).trans_le (S.level_bounds lastLevelIndex).2

theorem sourceNonperfectPairRateMinimum_le_adjacent {m : ℕ} {β : ℝ → ℝ}
    (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m) (g : ℝ → ℝ)
    (i : Fin (m + 1)) :
    sourceNonperfectPairRateMinimum S (by omega) g ≤
      weightedBernoulliClosedThresholdRate
        (sourceEssentialCellCoefficients S.cut g (adjacentHighIndex i))
        (sourceEssentialCellCoefficients S.cut g (adjacentLowIndex i))
        (S.level (adjacentHighIndex i)) (S.level (adjacentLowIndex i)) := by
  letI : Nonempty S.NonperfectPair := S.nonperfectPair_nonempty_of_three_le (by omega)
  exact finiteMin_le (fun p : S.NonperfectPair => S.pairRate g p.val)
    (sourceProperAdjacentNonperfectPair S hm i)

/-- The numerical normalization bound holds for any actual proper source
representation, not only for the canonical right-cell realization. -/
theorem sourceProperFiniteCells_minimum_rate_le_normalized_objective
    {m : ℕ} {β : ℝ → ℝ} (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    sourceNonperfectPairRateMinimum S (by omega) g ≤
      binaryEndpointAwareAdjacentRateObjective (sourceNormalizeEndpointLevels S.level)
        (sourceEssentialCellCoefficients S.cut g) := by
  apply le_finiteMin
  intro i
  exact (sourceNonperfectPairRateMinimum_le_adjacent S hm g i).trans
    (sourceNormalizeEndpointLevels_old_adjacent_rate_le hm S.level _ S.level_strict S.level_bounds
      (fun j => (sourceEssentialCellCoefficients_bounds S.cut S.cut_strict S.cut_zero S.cut_last
        g hg j).1) i)

/-- The actual beta population gap of a proper source representation has
its derived positive minimum nonperfect-pair rate. Boundary representatives
need not coincide with any canonical half-open step curve. -/
theorem sourceProperFiniteCells_gap_has_minimum_rate
    {N : ℕ} {β : ℝ → ℝ} (S : SourceProperFiniteCells N β) (hN : 3 ≤ N)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    0 < sourceNonperfectPairRateMinimum S hN g ∧
      HasExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n) (sourceNonperfectPairRateMinimum S hN g) := by
  letI : Nonempty S.NonperfectPair := S.nonperfectPair_nonempty_of_three_le hN
  obtain ⟨pMin, hmin, hpos, hrate⟩ := S.sourcePopulation_gap_hasExponentialRate_of_three_le
    hN g hβmono hβ hg w hw hpositive
  have heq : sourceNonperfectPairRateMinimum S hN g = S.pairRate g pMin.val := by
    apply le_antisymm
    · exact finiteMin_le (fun p : S.NonperfectPair => S.pairRate g p.val) pMin
    · exact le_finiteMin _ hmin
  rw [← heq] at hpos hrate
  exact ⟨hpos, hrate⟩

/-- Any actual source beta with a proper finite representation has a positive
actual gap exponent bounded by the normalized essential adjacent objective.
The exponent and gap identity are derived, not supplied proof fields. -/
theorem sourceProperFiniteCells_gap_rate_le_normalized_objective
    {m : ℕ} {β : ℝ → ℝ} (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ rate : ℝ, 0 < rate ∧
      HasExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n) rate ∧
      rate ≤ binaryEndpointAwareAdjacentRateObjective (sourceNormalizeEndpointLevels S.level)
        (sourceEssentialCellCoefficients S.cut g) := by
  obtain ⟨hpos, hrate⟩ := sourceProperFiniteCells_gap_has_minimum_rate S (by omega)
    hβmono hβ g hg w hw hpositive
  exact ⟨sourceNonperfectPairRateMinimum S (by omega) g, hpos, hrate,
    sourceProperFiniteCells_minimum_rate_le_normalized_objective S hm g hg⟩

/-- The actual curve's minimum-rate value constructed from primitive cells. -/
def sourceStrictFiniteCurveRate {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (level : Fin (m + 2) → ℝ) (hstrict : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1) (g : ℝ → ℝ) : ℝ :=
  sourceNonperfectPairRateMinimum
    (sourceRatingCurve_finiteCells (by omega) cut hcut hzero hone level hstrict hprob) (by omega) g

/-- Actual sampled population gap of an arbitrary bounded finite level vector. -/
def sourceStrictFinitePopulationGap {m : ℕ}
    (cut : Fin ((m + 2) + 1) → ℝ) (level : Fin (m + 2) → ℝ)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1)
    (g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  sourcePopulationCrossBinLimitingObjective
      (fun θ => sourceEndpointRatingCurve cut level θ.val) w -
    sourcePopulationCrossBinFiniteObjective
      (fun θ => sourceEndpointRatingCurve cut level θ.val)
      (fun θ => (sourceRatingCurve_probability_bounds (by omega) cut level hprob θ.val).1)
      (fun θ => (sourceRatingCurve_probability_bounds (by omega) cut level hprob θ.val).2)
      (fun θ => g θ.val) w n

/-- Arbitrary strict bounded finite levels have a positive finite exact
actual rate equal to the minimum over all their nonperfect cell pairs. -/
theorem sourceStrictFinitePopulationGap_has_minimum_rate {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (level : Fin (m + 2) → ℝ) (hstrict : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    0 < sourceStrictFiniteCurveRate hm cut hcut hzero hone level hstrict hprob g ∧
      HasExponentialRate (sourceStrictFinitePopulationGap cut level hprob g w)
        (sourceStrictFiniteCurveRate hm cut hcut hzero hone level hstrict hprob g) := by
  let S := sourceRatingCurve_finiteCells (by omega) cut hcut hzero hone level hstrict hprob
  exact sourceProperFiniteCells_gap_has_minimum_rate S (by omega)
    ((sourceRatingCurve_monotone (by omega) cut level hstrict.monotone).monotoneOn
      sourceQualityDomain) (fun θ _ => sourceRatingCurve_probability_bounds (by omega) cut level hprob θ) g
    hg w hw hpositive

/-- Endpoint normalization bounds the actual rate of every strict bounded
finite source curve, using only primitive source cuts, matching, and weight.
The original actual rate is named by its derived nonperfect-pair minimum. -/
theorem sourceStrictFinitePopulationGap_rate_le_normalized_objective {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (level : Fin (m + 2) → ℝ) (hstrict : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    BinaryEndpointLevelVector (sourceNormalizeEndpointLevels level) ∧
      0 < sourceStrictFiniteCurveRate hm cut hcut hzero hone level hstrict hprob g ∧
      HasExponentialRate (sourceStrictFinitePopulationGap cut level hprob g w)
        (sourceStrictFiniteCurveRate hm cut hcut hzero hone level hstrict hprob g) ∧
      sourceStrictFiniteCurveRate hm cut hcut hzero hone level hstrict hprob g ≤
        binaryEndpointAwareAdjacentRateObjective (sourceNormalizeEndpointLevels level)
          (sourceEssentialCellCoefficients cut g) := by
  obtain ⟨hpos, hrate⟩ := sourceStrictFinitePopulationGap_has_minimum_rate hm
    cut hcut hzero hone level hstrict hprob g hg w hw hpositive
  refine ⟨sourceNormalizeEndpointLevels_feasible hm level hstrict hprob, hpos, hrate, ?_⟩
  let S := sourceRatingCurve_finiteCells (by omega) cut hcut hzero hone level hstrict hprob
  exact sourceProperFiniteCells_minimum_rate_le_normalized_objective S hm g hg

/-- With two levels, any strict bounded source design has a derived positive
extended rate. The actual deterministic endpoint design has rate infinity
and therefore dominates that rate, whether finite or already infinite. -/
theorem sourceStrictTwoLevelPopulationGap_rate_le_perfect_design
    (cut : Fin ((0 + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (0 + 2)) = 1)
    (level : Fin (0 + 2) → ℝ) (hstrict : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    (∃ rate : WithTop ℝ, (0 : WithTop ℝ) < rate ∧
      HasExtendedExponentialRate (sourceStrictFinitePopulationGap cut level hprob g w) rate ∧
      rate ≤ ⊤) ∧
      HasExtendedExponentialRate
        (sourceEndpointPopulationGap cut sourceTwoLevelEndpointLevels
          sourceTwoLevelEndpointLevels_feasible g w) ⊤ := by
  let S := sourceRatingCurve_finiteCells (by omega) cut hcut hzero hone level hstrict hprob
  obtain ⟨rate, hpos, hrate⟩ := S.sourcePopulation_gap_positive_extended_rate g
    ((sourceRatingCurve_monotone (by omega) cut level hstrict.monotone).monotoneOn sourceQualityDomain)
    (fun θ _ => sourceRatingCurve_probability_bounds (by omega) cut level hprob θ)
    hg w hw hpositive
  exact ⟨⟨rate, hpos, hrate, le_top⟩,
    sourceTwoLevelPopulationGap_infinite_rate cut hcut hzero hone g hg w hw⟩

end

end GJ19OptimalBinaryRatingSystems

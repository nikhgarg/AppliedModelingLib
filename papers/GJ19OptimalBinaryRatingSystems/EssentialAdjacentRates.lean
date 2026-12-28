import GJ19OptimalBinaryRatingSystems.VariableMatchingCellRates
import GJ19OptimalBinaryRatingSystems.FiniteSourcePartition

/-!
# Essential matching coefficients and endpoint-aware adjacent rates

Primitive source matching assumptions give positive, at-most-one, ordered
essential cell coefficients, without right continuity at the cutpoints.
For an optional *actual* endpoint-normalized level vector, the closed cell
rates agree with the retained endpoint-aware rates on nonperfect ordered
pairs, and their finite minimum equals the adjacent minimum.

A general monotone finite-range source curve need not have first probability
zero or last probability one. No endpoint convention is inferred for that
curve. This file identifies finite rate formulas only; it does not assert an
integrated-kernel rate or identify essential coefficients with point infima.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory AppliedModelingLib AppliedModelingLib.Probability

/-- Essential coefficients of a finite source quality chain. -/
def sourceEssentialCellCoefficients {n : ℕ}
    (cut : Fin (n + 1) → ℝ) (g : ℝ → ℝ) (i : Fin n) : ℝ :=
  matchingCellEssentialRate g (cut i.castSucc) (cut i.succ)

/-- Strict cuts with source endpoints define nondegenerate contained cells. -/
theorem sourceEssentialCell_closed_cell_subset {n : ℕ}
    (cut : Fin (n + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last n) = 1) (i : Fin n) :
    Icc (cut i.castSucc) (cut i.succ) ⊆ sourceQualityDomain := by
  intro θ hθ
  have hleft := hcut.monotone (Fin.zero_le i.castSucc)
  have hright := hcut.monotone (Fin.le_last i.succ)
  rw [hzero] at hleft
  rw [hone] at hright
  exact ⟨hleft.trans hθ.1, hθ.2.trans hright⟩

/-- Every essential source coefficient is strictly positive and at most one.
The strict source matching lower bound is inherited, not assumed anew. -/
theorem sourceEssentialCellCoefficients_bounds {n : ℕ}
    (cut : Fin (n + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last n) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (i : Fin n) :
    0 < sourceEssentialCellCoefficients cut g i ∧ sourceEssentialCellCoefficients cut g i ≤ 1 := by
  obtain ⟨r, hr, hlower, hupper⟩ := sourceMatchingCell_essential_rate_bounds hg
    (hcut (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    (sourceEssentialCell_closed_cell_subset cut hcut hzero hone i)
  exact ⟨hr.trans hlower, hupper⟩

/-- Ordered positive-length cells have ordered essential matching rates.
One point in the lower cell bounds every point in the higher cell; taking
the two open-cell infima requires no value or continuity at either boundary. -/
theorem sourceMatchingCell_essential_rate_le_of_cells_ordered
    {g : ℝ → ℝ} {a b c d : ℝ} (hg : SourceMatchingFunction g)
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hLo : Icc a b ⊆ sourceQualityDomain) (hHi : Icc c d ⊆ sourceQualityDomain) :
    matchingCellEssentialRate g a b ≤ matchingCellEssentialRate g c d := by
  have hLoMono := hg.1.mono (Ico_subset_Icc_self.trans hLo)
  have hLoBound := matchingCell_open_image_bddBelow hab hLoMono
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
  have hrate_x : matchingCellEssentialRate g a b ≤ g x :=
    csInf_le hLoBound (mem_image_of_mem g hx)
  apply le_csInf ((nonempty_Ioo.mpr hcd).image g)
  rintro v ⟨y, hy, rfl⟩
  have hxy : x ≤ y := (hx.2.trans_le hsep).le.trans hy.1.le
  exact hrate_x.trans (hg.1 (hLo ⟨hx.1.le, hx.2.le⟩) (hHi ⟨hy.1.le, hy.2.le⟩) hxy)

/-- The whole finite vector of essential coefficients is nondecreasing. -/
theorem sourceEssentialCellCoefficients_monotone {n : ℕ}
    (cut : Fin (n + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last n) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    Monotone (sourceEssentialCellCoefficients cut g) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  have hindices : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_iff.mpr hij
  exact sourceMatchingCell_essential_rate_le_of_cells_ordered hg
    (hcut (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    (hcut (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
    (hcut.monotone hindices)
    (sourceEssentialCell_closed_cell_subset cut hcut hzero hone i)
    (sourceEssentialCell_closed_cell_subset cut hcut hzero hone j)

/-- The primitive coefficient package specializes to a constructed source
partition without adding a matching regularity assumption. -/
theorem FiniteSourcePartitionData.essential_coefficients_bounds_and_monotone
    {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) :
    (∀ i : Fin P.M, 0 < sourceEssentialCellCoefficients P.cut g i ∧
      sourceEssentialCellCoefficients P.cut g i ≤ 1) ∧
      Monotone (sourceEssentialCellCoefficients P.cut g) :=
  ⟨sourceEssentialCellCoefficients_bounds P.cut P.cut_strict P.cut_zero P.cut_one g hg,
    sourceEssentialCellCoefficients_monotone P.cut P.cut_strict P.cut_zero P.cut_one g hg⟩

/-- For an actual endpoint-normalized level vector, the closed Bernoulli
cell rate equals the retained endpoint-aware pair formula on each nonperfect
ordered pair. The excluded perfect endpoint pair has an extended rate and
must not be represented by the totalized real logarithm at zero. -/
theorem endpointNormalized_closedRate_eq_pairRate
    {m : ℕ} (level coefficient : Fin (m + 2) → ℝ)
    (hlevel : BinaryEndpointLevelVector level)
    (hcoefficient : ∀ i, 0 < coefficient i)
    (pair : theorem31OrderedNontrivialPairComponent m) :
    weightedBernoulliClosedThresholdRate
        (coefficient pair.val.2) (coefficient pair.val.1)
        (level pair.val.2) (level pair.val.1) =
      binaryEndpointAwarePairRate level coefficient pair.val.1 pair.val.2 := by
  obtain ⟨⟨low, high⟩, hpair⟩ := pair
  by_cases hlow : low.val = 0
  · have hhigh : high.val ≠ m + 1 := by
      rcases hpair.2 with hlo | hhi
      · exact (hlo hlow).elim
      · exact hhi
    have hlo_index : low = firstLevelIndex := Fin.ext hlow
    have hlo_level : level low = 0 := by simpa only [hlo_index] using hlevel.1
    simp only [binaryEndpointAwarePairRate, if_pos hlow]
    rw [hlo_level]
    exact weightedBernoulliClosedThresholdRate_low_zero (hcoefficient high) (hcoefficient low)
      (BinaryEndpointLevelVector_lt_one_of_not_last hlevel high hhigh)
  · by_cases hhigh : high.val = m + 1
    · have hhi_index : high = lastLevelIndex := Fin.ext hhigh
      have hhi_level : level high = 1 := by simpa only [hhi_index] using hlevel.2.1
      simp only [binaryEndpointAwarePairRate, if_neg hlow, if_pos hhigh]
      rw [hhi_level]
      exact weightedBernoulliClosedThresholdRate_high_one (hcoefficient high) (hcoefficient low)
        (BinaryEndpointLevelVector_pos_of_not_first hlevel low hlow)
    · simp only [binaryEndpointAwarePairRate, if_neg hlow, if_neg hhigh]

/-- With at least three source levels, every adjacent pair is nonperfect
and its closed cell rate agrees with the endpoint-aware adjacent rate. -/
theorem endpointNormalized_closedRate_eq_adjacentRate
    {m : ℕ} (hm : 0 < m) (level coefficient : Fin (m + 2) → ℝ)
    (hlevel : BinaryEndpointLevelVector level)
    (hcoefficient : ∀ i, 0 < coefficient i) (adj : Fin (m + 1)) :
    weightedBernoulliClosedThresholdRate
        (coefficient (adjacentHighIndex adj)) (coefficient (adjacentLowIndex adj))
        (level (adjacentHighIndex adj)) (level (adjacentLowIndex adj)) =
      binaryEndpointAwareAdjacentRate level coefficient adj :=
  (endpointNormalized_closedRate_eq_pairRate level coefficient hlevel hcoefficient
    (theorem31OrderedAdjacentPiece hm adj)).trans
    (binaryEndpointAwarePairRate_adjacent_eq_adjacentRate level coefficient adj)

/-- Primitive source matching data supply the hypotheses of the retained
endpoint-aware dominance theorem. This compares actual essential cell rate
formulas, rather than silently replacing varying matching by endpoint values. -/
theorem sourceEssential_adjacent_witness_dominates_nonperfect_pair
    {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level)
    (pair : theorem31OrderedNontrivialPairComponent m) :
    ∃ adj : Fin (m + 1),
      weightedBernoulliClosedThresholdRate
        (sourceEssentialCellCoefficients cut g (adjacentHighIndex adj))
        (sourceEssentialCellCoefficients cut g (adjacentLowIndex adj))
        (level (adjacentHighIndex adj)) (level (adjacentLowIndex adj)) ≤
      weightedBernoulliClosedThresholdRate
        (sourceEssentialCellCoefficients cut g pair.val.2)
        (sourceEssentialCellCoefficients cut g pair.val.1)
        (level pair.val.2) (level pair.val.1) := by
  have hpos : ∀ i, 0 < sourceEssentialCellCoefficients cut g i :=
    fun i => (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg i).1
  have hmono := sourceEssentialCellCoefficients_monotone cut hcut hzero hone g hg
  obtain ⟨adj, hadj⟩ :=
    theorem31_endpoint_aware_adjacent_witness_dominates_selected_ordered_pair_of_endpointLevelVector
      (sourceEssentialCellCoefficients cut g) level hlevel hpos (fun hab => hmono hab) pair
  refine ⟨adj, ?_⟩
  rw [endpointNormalized_closedRate_eq_adjacentRate hm level _ hlevel hpos,
    endpointNormalized_closedRate_eq_pairRate level _ hlevel hpos]
  exact hadj

/-- The finite minimum of closed rates over nonperfect ordered endpoint
pairs. Nonemptiness is derived from an adjacent pair when there is an
interior level; no minimum equality or rate certificate is input. -/
def endpointNormalizedNonperfectClosedRateMinimum
    {m : ℕ} (hm : 0 < m) (level coefficient : Fin (m + 2) → ℝ) : ℝ :=
  letI : Nonempty (theorem31OrderedNontrivialPairComponent m) :=
    ⟨theorem31OrderedAdjacentPiece hm firstAdjacentIndex⟩
  finiteMin (fun pair : theorem31OrderedNontrivialPairComponent m =>
    weightedBernoulliClosedThresholdRate
      (coefficient pair.val.2) (coefficient pair.val.1)
      (level pair.val.2) (level pair.val.1))

/-- Retained adjacent dominance and actual adjacent witnesses give equality
of the nonperfect ordered-pair minimum and adjacent minimum. -/
theorem endpointNormalized_closedRate_minimum_eq_adjacent
    {m : ℕ} (hm : 0 < m) (level coefficient : Fin (m + 2) → ℝ)
    (hlevel : BinaryEndpointLevelVector level)
    (hpos : ∀ i, 0 < coefficient i) (hmono : Monotone coefficient) :
    endpointNormalizedNonperfectClosedRateMinimum hm level coefficient =
      binaryEndpointAwareAdjacentRateObjective level coefficient := by
  letI : Nonempty (theorem31OrderedNontrivialPairComponent m) :=
    ⟨theorem31OrderedAdjacentPiece hm firstAdjacentIndex⟩
  let pairRate := fun pair : theorem31OrderedNontrivialPairComponent m =>
    weightedBernoulliClosedThresholdRate
      (coefficient pair.val.2) (coefficient pair.val.1)
      (level pair.val.2) (level pair.val.1)
  change finiteMin pairRate = finiteMin (binaryEndpointAwareAdjacentRate level coefficient)
  apply le_antisymm
  · apply le_finiteMin
    intro adj
    exact (finiteMin_le pairRate (theorem31OrderedAdjacentPiece hm adj)).trans_eq
      (endpointNormalized_closedRate_eq_adjacentRate hm level coefficient hlevel hpos adj)
  · apply le_finiteMin
    intro pair
    obtain ⟨adj, hadj⟩ :=
      theorem31_endpoint_aware_adjacent_witness_dominates_selected_ordered_pair_of_endpointLevelVector
        coefficient level hlevel hpos (fun hab => hmono hab) pair
    exact ((finiteMin_le (binaryEndpointAwareAdjacentRate level coefficient) adj).trans hadj).trans_eq
      (endpointNormalized_closedRate_eq_pairRate level coefficient hlevel hpos pair).symm

/-- Source-normalized C.3 / Theorem 3.1 adjacency identification with the
coefficients actually seen by source cell mass. Endpoint normalization of
the supplied level vector is optional source data, never inferred from a
general finite-range curve. -/
theorem sourceEssential_nonperfect_closedRate_minimum_eq_adjacent
    {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level) :
    endpointNormalizedNonperfectClosedRateMinimum hm level (sourceEssentialCellCoefficients cut g) =
      binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g) :=
  endpointNormalized_closedRate_minimum_eq_adjacent hm level _ hlevel
    (fun i => (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg i).1)
    (sourceEssentialCellCoefficients_monotone cut hcut hzero hone g hg)

/-- The identified minimum is strictly positive when there are at least
three actual endpoint-normalized levels. Perfect endpoint pairs stay outside
this real-valued minimum and their extended interpretation is unchanged. -/
theorem sourceEssential_nonperfect_closedRate_minimum_pos
    {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level) :
    0 < endpointNormalizedNonperfectClosedRateMinimum hm level (sourceEssentialCellCoefficients cut g) := by
  rw [sourceEssential_nonperfect_closedRate_minimum_eq_adjacent hm cut hcut hzero hone g hg level hlevel]
  apply finiteMin_pos
  intro adj
  exact binaryEndpointAwareAdjacentRate_pos hm level _ hlevel
    (fun i => (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg (adjacentHighIndex i)).1)
    (fun i => (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg (adjacentLowIndex i)).1) adj

end

end GJ19OptimalBinaryRatingSystems

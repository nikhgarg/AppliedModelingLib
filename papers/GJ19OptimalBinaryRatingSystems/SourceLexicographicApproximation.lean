import GJ19OptimalBinaryRatingSystems.SourceLexicographicDesign
import GJ19OptimalBinaryRatingSystems.EssentialSourceRuntimeBound

/-!
# Global source-rate approximation among all primary-value ties

The primary cut vector is the greatest primary maximizer constructed from
the primitive positive integrable source weight. The literal level-search
runner operates on its essential matching coefficients. Every monotone
bounded finite-range source competitor with at most the allowed number of
probabilities has no larger primary value. A primary tie has the full number
of effective positive-length cells; its actual positive finite gap rate is
derived, normalized, compared at the greatest cuts, and bounded by the
runner's achieved rate plus its error tolerance.

The complexity bound counts the literal NestedBisection *level-search*
operations only. Existence of the primary maximizing cuts is proved
mathematically; no algorithmic cost for computing a partition optimizer from
an arbitrary `L¹` weight is asserted. The rate interpretation uses essential
coefficients and strictly ordered cross-bin population objectives, not the
printed ordinary-cell-infimum or archival all-pairs conventions.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory AppliedModelingLib AppliedModelingLib.Probability

/-- A checked finite-vector approximation at the internally constructed
greatest primary cuts controls the actual rate of every arbitrary source
competitor on a primary tie. Competitor cells and their positive finite gap
rate are derived from the original probability curve, not caller certificates.
The generic finite-vector loss input is supplied by the literal runner in
the canonical primitive theorem below. -/
theorem sourceGreatestPartition_feasible_loss_bounds_all_primary_tie_rates
    {m : ℕ} (hm : 0 < m) (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q)
    (level : Fin (m + 2) → ℝ) (eps : ℝ)
    (hloss : ∀ candidate : Fin (m + 2) → ℝ, BinaryEndpointLevelVector candidate →
      binaryEndpointAwareAdjacentRateObjective candidate
          (sourceEssentialCellCoefficients (sourceGreatestPartitionCut (m + 2) (by omega) w hw hpositive) g) -
        binaryEndpointAwareAdjacentRateObjective level
          (sourceEssentialCellCoefficients (sourceGreatestPartitionCut (m + 2) (by omega) w hw hpositive) g) ≤ eps)
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1)
    (hcard : (β '' Ioo (0 : ℝ) 1).ncard ≤ m + 2)
    (htie : sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w =
      sourceWeightedPartitionValue (m + 2) (sourceGreatestPartitionCut (m + 2) (by omega) w hw hpositive) w) :
    ∃ competitorRate : ℝ, 0 < competitorRate ∧
      HasExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n) competitorRate ∧
      competitorRate ≤ binaryEndpointAwareAdjacentRateObjective level
        (sourceEssentialCellCoefficients (sourceGreatestPartitionCut (m + 2) (by omega) w hw hpositive) g) + eps := by
  let cut := sourceGreatestPartitionCut (m + 2) (by omega) w hw hpositive
  obtain ⟨hcut, hzero, hone, hmax, hgreatest⟩ :=
    sourceGreatestPartitionCut_properties (m + 2) (by omega) w hw hpositive
  let P := finiteSourcePartition β hβmono hfinite
  have hcount : P.M = m + 2 := sourceFiniteRating_effective_count_eq_of_primary_tie
    cut w hw hpositive hmax β hβmono hβ hfinite hcard htie
  let competitor : SourceProperFiniteCells (m + 2) β := hcount ▸ P.toSourceProperFiniteCells hβ
  have hcompValue := competitor.limiting_objective_eq_weighted_partition_value w
  have hcompMem : competitor.cut ∈ sourceClosedCutSpace (m + 2) :=
    ⟨competitor.cut_strict.monotone, competitor.cut_zero, competitor.cut_last⟩
  have hcuts : competitor.cut ≤ cut :=
    hgreatest competitor.cut hcompMem (hcompValue.symm.trans htie)
  obtain ⟨rate, hrate, hactual, hnormalized⟩ := sourceProperFiniteCells_gap_rate_le_normalized_objective
    competitor hm hβmono hβ g hg w hw hpositive
  have hnormalizedLevel := sourceNormalizeEndpointLevels_feasible hm
    competitor.level competitor.level_strict competitor.level_bounds
  have hcutDominance := sourceEssential_adjacentRateObjective_mono_cuts
    competitor.cut cut competitor.cut_strict hcut competitor.cut_zero competitor.cut_last
    hzero hone g hg hcuts (sourceNormalizeEndpointLevels competitor.level) hnormalizedLevel
  let optimal := sourceOptimalEndpointLevels hm cut hcut hzero hone g hg
  have hoptimal := (sourceOptimalEndpointLevels_feasible_and_equalized hm cut hcut hzero hone g hg).1
  have hlevelMax := sourceOptimalEndpointLevels_isMaximizerOn hm cut hcut hzero hone g hg
  have hglobal_bound : rate ≤ binaryEndpointAwareAdjacentRateObjective optimal (sourceEssentialCellCoefficients cut g) :=
    hnormalized.trans (hcutDominance.trans (hlevelMax.2 _ hnormalizedLevel))
  have hrun_loss := hloss optimal hoptimal
  refine ⟨rate, hrate, hactual, ?_⟩
  linarith

/-- Primitive normalized source assumptions produce a greatest primary
partition and a literal epsilon-optimal level-search run. Its actual curve
maximizes the primary value over every monotone bounded finite-range rule
with at most `M` source probabilities, and its actual finite gap rate is
within epsilon of every actual competitor rate on a primary tie.

The constant depends only on the matching function and is chosen before the
cell count, source weight, and tolerance. The operation count concerns only
the literal level-search runner, not computation of the primary cut witness.
No partition optimizer, competitor partition, or rate certificate is supplied.
-/
theorem sourceNormalizedWeight_lexicographicApproximation_uniform_level_search
    {g : ℝ → ℝ} (hg : SourceMatchingFunction g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (hm : 0 < m) (w : ℝ × ℝ → ℝ)
        (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
        (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
          q.2 < q.1 → 0 < w q)
        (eps : ℝ), 0 < eps →
        ∃ cut : Fin ((m + 2) + 1) → ℝ,
          cut = sourceGreatestPartitionCut (m + 2) (by omega) w
            (sourceOrderedPairWeight_integrable_of_normalized w hnorm) hpositive ∧
          StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (m + 2)) = 1 ∧
          ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
            let level := theorem32WeightedNestedBisectionOutput m (L + 1) L
              (sourceEssentialCellCoefficients cut g) grid
            ∃ hlevel : BinaryEndpointLevelVector level,
              Monotone (sourceEndpointRatingCurve cut level) ∧
              (∀ θ : ℝ, 0 ≤ sourceEndpointRatingCurve cut level θ ∧
                sourceEndpointRatingCurve cut level θ ≤ 1) ∧
              Nonempty (SourceProperFiniteCells (m + 2) (sourceEndpointRatingCurve cut level)) ∧
              (∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
                ∀ _hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
                ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
                (β '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
                  sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
                    sourcePopulationCrossBinLimitingObjective
                      (fun θ => sourceEndpointRatingCurve cut level θ.val) w) ∧
              (((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
                ((m + 2 : ℕ) : ℝ) * C *
                  (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2) ∧
              ∃ rate : ℝ, 0 < rate ∧
                rate = binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g) ∧
                HasExponentialRate (sourceEndpointPopulationGap cut level hlevel g w) rate ∧
                ∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
                  ∀ hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
                  ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
                  (β '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
                  sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w =
                    sourcePopulationCrossBinLimitingObjective
                      (fun θ => sourceEndpointRatingCurve cut level θ.val) w →
                  ∃ competitorRate : ℝ, 0 < competitorRate ∧
                    HasExponentialRate
                      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
                        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                          (fun θ => g θ.val) w n) competitorRate ∧
                    competitorRate ≤ rate + eps := by
  obtain ⟨C, hC, hrun⟩ := SourceMatchingFunction_essential_nestedBisection_uniform_log_bound_all_eps hg
  refine ⟨C, hC, ?_⟩
  intro m hm w hnorm hpositive eps heps
  let hw := sourceOrderedPairWeight_integrable_of_normalized w hnorm
  let cut := sourceGreatestPartitionCut (m + 2) (by omega) w hw hpositive
  obtain ⟨hcut, hzero, hone, hmax, _hgreatest⟩ :=
    sourceGreatestPartitionCut_properties (m + 2) (by omega) w hw hpositive
  obtain ⟨grid, hgrid, L, hlevel, hloss, hruntime⟩ := hrun m hm cut hcut hzero hone eps heps
  let level := theorem32WeightedNestedBisectionOutput m (L + 1) L (sourceEssentialCellCoefficients cut g) grid
  let S := sourceEndpointRatingCurve_finiteCells cut hcut hzero hone level hlevel
  have hvalue := S.limiting_objective_eq_weighted_partition_value w
  change sourcePopulationCrossBinLimitingObjective
    (fun θ => sourceEndpointRatingCurve cut level θ.val) w = sourceWeightedPartitionValue (m + 2) cut w at hvalue
  obtain ⟨hpos, hactual⟩ := sourceEndpointPopulationGap_has_adjacent_rate
    hm cut hcut hzero hone level hlevel g hg w hw hpositive
  refine ⟨cut, rfl, hcut, hzero, hone, grid, hgrid, L, hlevel,
    sourceEndpointRatingCurve_monotone cut level hlevel,
    sourceEndpointRatingCurve_probability_bounds cut level hlevel, ⟨S⟩, ?_, hruntime,
    binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g),
    hpos, rfl, hactual, ?_⟩
  · intro β hβmono hβ hfinite hcard
    rw [hvalue]
    exact sourceFiniteRating_limiting_value_le_partition_max cut w hmax β hβmono hβ hfinite hcard
  · intro β hβmono hβ hfinite hcard htie
    exact sourceGreatestPartition_feasible_loss_bounds_all_primary_tie_rates
      hm g hg w hw hpositive level eps hloss β hβmono hβ hfinite hcard (htie.trans hvalue)

end

end GJ19OptimalBinaryRatingSystems

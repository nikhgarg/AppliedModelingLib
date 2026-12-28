import GJ19OptimalBinaryRatingSystems.SourceLexicographicDesign
import GJ19OptimalBinaryRatingSystems.SourceLexicographicApproximation
import GJ19OptimalBinaryRatingSystems.SourceUniformArchiveTransfer

/-!
# Global original-archive design and approximation under uniform matching

The full finite-source optimizer and literal level-search runner are reused.
Uniform matching makes the actual original all-strict-pairs finite objective
equal to the cross-bin finite objective at every horizon. Consequently every
primary value compared below is proved to be the actual limit of that
competitor's original archival experiment, and every primary-tie competitor's
archival gap rate is derived from its original probability curve.

The statements concern `M ≥ 3` and all monotone bounded finite-range source
competitors with at most `M` interior source probabilities, not merely feasible
endpoint level vectors. The small-level infinite cases remain in their
separate owners. No unrestricted variable-matching archival claim is made.
The operation bound counts literal level-search calls only, not computation
of the primary partition from an arbitrary integrable weight or bit cost.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter Topology AppliedModelingLib AppliedModelingLib.Probability
open scoped BigOperators Classical

/-- Uniform matching identifies the actual realized endpoint-curve gap with
its original all-pairs archival gap at every horizon. -/
theorem sourceUniform_endpointPopulationGap_eq_allPairs_gap {m : ℕ}
    (cut : Fin ((m + 2) + 1) → ℝ) (level : Fin (m + 2) → ℝ)
    (hlevel : BinaryEndpointLevelVector level) (c : ℝ) (w : ℝ × ℝ → ℝ) (n : ℕ) :
    sourceEndpointPopulationGap cut level hlevel (fun _ => c) w n =
      sourcePopulationCrossBinLimitingObjective
          (fun θ => sourceEndpointRatingCurve cut level θ.val) w -
        sourcePopulationAllPairsFiniteObjective
          (fun θ => sourceEndpointRatingCurve cut level θ.val)
          (fun θ => (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1)
          (fun θ => (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2)
          (fun _ => c) w n := by
  have hmono : Monotone (fun θ : sourceQualityDomain => sourceEndpointRatingCurve cut level θ.val) := by
    intro a b hab
    exact sourceEndpointRatingCurve_monotone cut level hlevel hab
  rw [sourceUniform_allPairsFiniteObjective_eq_cross _ _ _ hmono.measurable c w n]
  rfl

/-- Primitive normalized positive source weights and positive uniform matching
construct a joint optimizer for the *actual original archival* limiting value
and gap rate. Every arbitrary primary competitor has its archival limit
proved, and each primary tie has a derived positive finite archival gap rate
no larger than the constructed design's rate. No optimizer, partition,
competitor rate, or objective limit is a source input. -/
theorem sourceNormalizedWeight_uniform_archivalLexicographicDesign_exists
    {m : ℕ} (hm : 0 < m) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin ((m + 2) + 1) → ℝ, ∃ level : Fin (m + 2) → ℝ,
      ∃ hlevel : BinaryEndpointLevelVector level,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (m + 2)) = 1 ∧
      let β : sourceQualityDomain → ℝ := fun θ => sourceEndpointRatingCurve cut level θ.val
      let hβ0 : ∀ θ, 0 ≤ β θ := fun θ =>
        (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1
      let hβ1 : ∀ θ, β θ ≤ 1 := fun θ =>
        (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2
      Monotone (sourceEndpointRatingCurve cut level) ∧
      (∀ θ : ℝ, 0 ≤ sourceEndpointRatingCurve cut level θ ∧ sourceEndpointRatingCurve cut level θ ≤ 1) ∧
      Nonempty (SourceProperFiniteCells (m + 2) (sourceEndpointRatingCurve cut level)) ∧
      Tendsto (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun _ => c) w)
        atTop (𝓝 (sourcePopulationCrossBinLimitingObjective β w)) ∧
      (∀ competitor : ℝ → ℝ, ∀ _hmono : MonotoneOn competitor sourceQualityDomain,
        ∀ hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ competitor θ ∧ competitor θ ≤ 1,
        ∀ _hfinite : lemmaC4FiniteRangeOnIoo competitor 0 1,
        (competitor '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
          Tendsto (sourcePopulationAllPairsFiniteObjective (fun θ => competitor θ.val)
              (fun θ => (hprob θ.val θ.property).1) (fun θ => (hprob θ.val θ.property).2)
              (fun _ => c) w)
            atTop (𝓝 (sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w)) ∧
          sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w ≤
            sourcePopulationCrossBinLimitingObjective β w) ∧
      ∃ rate : ℝ, 0 < rate ∧
        rate = binaryEndpointAwareAdjacentRateObjective level (fun _ => c) ∧
        HasExponentialRate
          (fun n => sourcePopulationCrossBinLimitingObjective β w -
            sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun _ => c) w n) rate ∧
        ∀ competitor : ℝ → ℝ, ∀ _hmono : MonotoneOn competitor sourceQualityDomain,
          ∀ hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ competitor θ ∧ competitor θ ≤ 1,
          ∀ _hfinite : lemmaC4FiniteRangeOnIoo competitor 0 1,
          (competitor '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
          sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w =
            sourcePopulationCrossBinLimitingObjective β w →
          ∃ competitorRate : ℝ, 0 < competitorRate ∧
            HasExponentialRate
              (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w -
                sourcePopulationAllPairsFiniteObjective (fun θ => competitor θ.val)
                  (fun θ => (hprob θ.val θ.property).1) (fun θ => (hprob θ.val θ.property).2)
                  (fun _ => c) w n) competitorRate ∧ competitorRate ≤ rate := by
  let hw := sourceOrderedPairWeight_integrable_of_normalized w hnorm
  obtain ⟨cut, level, hlevel, hcut, hzero, hone, hprimary, rate, hrate, hformula, hgap, hcompetitor⟩ :=
    sourceNormalizedWeight_lexicographicDesign_exists hm (fun _ => c)
      (SourceMatchingFunction_const hc0 hc1) w hnorm hpositive
  rw [sourceUniform_essentialCellCoefficients_eq_const cut hcut c] at hformula
  have hmono : Monotone (fun θ : sourceQualityDomain => sourceEndpointRatingCurve cut level θ.val) := by
    intro a b hab
    exact sourceEndpointRatingCurve_monotone cut level hlevel hab
  refine ⟨cut, level, hlevel, hcut, hzero, hone,
    sourceEndpointRatingCurve_monotone cut level hlevel,
    sourceEndpointRatingCurve_probability_bounds cut level hlevel,
    ⟨sourceEndpointRatingCurve_finiteCells cut hcut hzero hone level hlevel⟩,
    sourceUniform_allPairsFiniteObjective_tendsto _ _ _ hmono c hc0 w hw, ?_,
    rate, hrate, hformula, HasExponentialRate.congr_of_forall
      (sourceUniform_endpointPopulationGap_eq_allPairs_gap cut level hlevel c w) hgap, ?_⟩
  · intro competitor hcompMono hprob hfinite hcard
    have hmonoComp : Monotone (fun θ : sourceQualityDomain => competitor θ.val) := by
      intro a b hab
      exact hcompMono a.property b.property hab
    exact ⟨sourceUniform_allPairsFiniteObjective_tendsto _ _ _ hmonoComp c hc0 w hw,
      hprimary competitor hcompMono hprob hfinite hcard⟩
  · intro competitor hcompMono hprob hfinite hcard htie
    obtain ⟨r, hr, hactual, hle⟩ := hcompetitor competitor hcompMono hprob hfinite hcard htie
    have hmonoComp : Monotone (fun θ : sourceQualityDomain => competitor θ.val) := by
      intro a b hab
      exact hcompMono a.property b.property hab
    refine ⟨r, hr, HasExponentialRate.congr_of_forall ?_ hactual, hle⟩
    intro n
    rw [sourceUniform_allPairsFiniteObjective_eq_cross _ _ _ hmonoComp.measurable c w n]

/-- Positive uniform matching gives one constant chosen before the level
count, weight, and tolerance. The primitive greatest primary cut witness and
literal NestedBisection runner at the actual constant coefficients yield an
archival rate within epsilon of every arbitrary primary-tie source competitor.
Every primary comparison is a proved limit of the original all-pairs finite
law, and every competitor rate is derived, not supplied.

The bound concerns level-search operations only. Primary-partition existence
does not assert an oracle, partition-construction, or bit-complexity bound. -/
theorem sourceNormalizedWeight_uniform_archivalLexicographicApproximation_level_search
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (hm : 0 < m) (w : ℝ × ℝ → ℝ)
        (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
        (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
          q.2 < q.1 → 0 < w q) (eps : ℝ), 0 < eps →
        ∃ cut : Fin ((m + 2) + 1) → ℝ,
          cut = sourceGreatestPartitionCut (m + 2) (by omega) w
            (sourceOrderedPairWeight_integrable_of_normalized w hnorm) hpositive ∧
          StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (m + 2)) = 1 ∧
          ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
            let level := theorem32WeightedNestedBisectionOutput m (L + 1) L (fun _ => c) grid
            ∃ hlevel : BinaryEndpointLevelVector level,
              let β : sourceQualityDomain → ℝ := fun θ => sourceEndpointRatingCurve cut level θ.val
              let hβ0 : ∀ θ, 0 ≤ β θ := fun θ =>
                (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1
              let hβ1 : ∀ θ, β θ ≤ 1 := fun θ =>
                (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2
              Monotone (sourceEndpointRatingCurve cut level) ∧
              (∀ θ : ℝ, 0 ≤ sourceEndpointRatingCurve cut level θ ∧ sourceEndpointRatingCurve cut level θ ≤ 1) ∧
              Nonempty (SourceProperFiniteCells (m + 2) (sourceEndpointRatingCurve cut level)) ∧
              Tendsto (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun _ => c) w)
                atTop (𝓝 (sourcePopulationCrossBinLimitingObjective β w)) ∧
              (∀ competitor : ℝ → ℝ, ∀ _hmono : MonotoneOn competitor sourceQualityDomain,
                ∀ hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ competitor θ ∧ competitor θ ≤ 1,
                ∀ _hfinite : lemmaC4FiniteRangeOnIoo competitor 0 1,
                (competitor '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
                  Tendsto (sourcePopulationAllPairsFiniteObjective (fun θ => competitor θ.val)
                      (fun θ => (hprob θ.val θ.property).1) (fun θ => (hprob θ.val θ.property).2)
                      (fun _ => c) w)
                    atTop (𝓝 (sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w)) ∧
                  sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w ≤
                    sourcePopulationCrossBinLimitingObjective β w) ∧
              (((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
                ((m + 2 : ℕ) : ℝ) * C *
                  (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2) ∧
              ∃ rate : ℝ, 0 < rate ∧
                rate = binaryEndpointAwareAdjacentRateObjective level (fun _ => c) ∧
                HasExponentialRate
                  (fun n => sourcePopulationCrossBinLimitingObjective β w -
                    sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun _ => c) w n) rate ∧
                ∀ competitor : ℝ → ℝ, ∀ _hmono : MonotoneOn competitor sourceQualityDomain,
                  ∀ hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ competitor θ ∧ competitor θ ≤ 1,
                  ∀ _hfinite : lemmaC4FiniteRangeOnIoo competitor 0 1,
                  (competitor '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
                  sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w =
                    sourcePopulationCrossBinLimitingObjective β w →
                  ∃ competitorRate : ℝ, 0 < competitorRate ∧
                    HasExponentialRate
                      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w -
                        sourcePopulationAllPairsFiniteObjective (fun θ => competitor θ.val)
                          (fun θ => (hprob θ.val θ.property).1) (fun θ => (hprob θ.val θ.property).2)
                          (fun _ => c) w n) competitorRate ∧ competitorRate ≤ rate + eps := by
  obtain ⟨C, hC, hrun⟩ := sourceNormalizedWeight_lexicographicApproximation_uniform_level_search
    (SourceMatchingFunction_const hc0 hc1)
  refine ⟨C, hC, ?_⟩
  intro m hm w hnorm hpositive eps heps
  let hw := sourceOrderedPairWeight_integrable_of_normalized w hnorm
  obtain ⟨cut, hchosen, hcut, hzero, hone, grid, hgrid, L, hlevel,
    hmono, hbounds, hproper, hprimary, hruntime, rate, hrate, hformula, hgap, hcompetitor⟩ :=
    hrun m hm w hnorm hpositive eps heps
  have hcoefficient := sourceUniform_essentialCellCoefficients_eq_const cut hcut c
  simp only [hcoefficient] at hlevel hmono hbounds hproper hprimary hformula hgap hcompetitor
  let level := theorem32WeightedNestedBisectionOutput m (L + 1) L (fun _ => c) grid
  have hmonoSource : Monotone (fun θ : sourceQualityDomain => sourceEndpointRatingCurve cut level θ.val) := by
    intro a b hab
    exact hmono hab
  have hgapUniform : HasExponentialRate (sourceEndpointPopulationGap cut level hlevel (fun _ => c) w) rate := by
    unfold sourceEndpointPopulationGap at hgap ⊢
    simpa only [hcoefficient] using hgap
  refine ⟨cut, hchosen, hcut, hzero, hone, grid, hgrid, L, hlevel,
    hmono, hbounds, hproper,
    sourceUniform_allPairsFiniteObjective_tendsto _ _ _ hmonoSource c hc0 w hw, ?_, hruntime,
    rate, hrate, hformula, HasExponentialRate.congr_of_forall
      (sourceUniform_endpointPopulationGap_eq_allPairs_gap cut level hlevel c w) hgapUniform, ?_⟩
  · intro competitor hcompMono hprob hfinite hcard
    have hmonoComp : Monotone (fun θ : sourceQualityDomain => competitor θ.val) := by
      intro a b hab
      exact hcompMono a.property b.property hab
    exact ⟨sourceUniform_allPairsFiniteObjective_tendsto _ _ _ hmonoComp c hc0 w hw,
      hprimary competitor hcompMono hprob hfinite hcard⟩
  · intro competitor hcompMono hprob hfinite hcard htie
    obtain ⟨r, hr, hactual, hle⟩ := hcompetitor competitor hcompMono hprob hfinite hcard htie
    have hmonoComp : Monotone (fun θ : sourceQualityDomain => competitor θ.val) := by
      intro a b hab
      exact hcompMono a.property b.property hab
    refine ⟨r, hr, HasExponentialRate.congr_of_forall ?_ hactual, hle⟩
    intro n
    rw [sourceUniform_allPairsFiniteObjective_eq_cross _ _ _ hmonoComp.measurable c w n]

end

end GJ19OptimalBinaryRatingSystems

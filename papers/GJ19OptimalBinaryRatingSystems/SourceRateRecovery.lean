import GJ19OptimalBinaryRatingSystems.SourceTheorem31

/-!
# Finite-cell ranking objectives and adjacent large-deviation rates

For a fixed discretization, each cell is sampled at its derived cell matching
rate. The limiting and finite ranking objectives are explicit sums of cell-pair
weight integrals and Bernoulli comparison accuracies. Their difference is the
selected continuum error integral, whose exponent is the least adjacent rate.

This finite-cell observation model does not identify a varying within-cell
matching function with its cell infimum at every finite horizon.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open AppliedModelingLib.Probability Filter MeasureTheory Topology
open scoped BigOperators

/-- Weight assigned to one ordered pair of distinct rating cells. -/
def theorem31FiniteCellPairWeight {μ : Measure ℝ}
    (S : Theorem31SourceFiniteDiscretizationWeightedModel μ)
    (component : theorem31OrderedNontrivialPairComponent S.m) : ℝ :=
  ∫ x in
    (theorem31_ordered_quality_pair_partition μ (S.m + 2) S.cut S.hcut_mono
      (theorem31OrderedNontrivialPairSelected (m := S.m))).pieceSet component,
    S.weight x ∂(μ.prod μ)

/-- Floor-count Bernoulli comparison error for a pair of finite rating cells. -/
def theorem31FiniteCellPairError {μ : Measure ℝ}
    (S : Theorem31SourceFiniteDiscretizationWeightedModel μ)
    (levels : Fin (S.m + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels)
    (component : theorem31OrderedNontrivialPairComponent S.m) (k : ℕ) : ℝ :=
  twoSampleFloorPkComplementErrorProb
    (binaryRatingModel levels
      (BinaryEndpointLevelVector_nonneg hlevels)
      (BinaryEndpointLevelVector_le_one hlevels))
    S.sampleRate component.val.2 component.val.1 k

/-- Total weight of the cross-cell comparisons in a fixed discretization. -/
def theorem31FiniteCellLimitingObjective {μ : Measure ℝ}
    (S : Theorem31SourceFiniteDiscretizationWeightedModel μ) : ℝ :=
  ∑ component, theorem31FiniteCellPairWeight S component

/-- Finite-horizon weighted signed ranking accuracy for the finite-cell law. -/
def theorem31FiniteCellRankingObjective {μ : Measure ℝ}
    (S : Theorem31SourceFiniteDiscretizationWeightedModel μ)
    (levels : Fin (S.m + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels) (k : ℕ) : ℝ :=
  ∑ component, theorem31FiniteCellPairWeight S component *
    (1 - theorem31FiniteCellPairError S levels hlevels component k)

/-- The explicit ranking-objective gap is the selected error integral. -/
theorem theorem31FiniteCellLimitingObjective_sub_rankingObjective_eq_sourceWbar
    {μ : Measure ℝ}
    (S : Theorem31SourceFiniteDiscretizationWeightedModel μ)
    (levels : Fin (S.m + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels) (k : ℕ) :
    theorem31FiniteCellLimitingObjective S -
        theorem31FiniteCellRankingObjective S levels hlevels k =
      theorem31SourceWbar μ S.cut S.hcut_mono S.sampleRate levels hlevels
        S.weight k := by
  classical
  let P := theorem31_ordered_quality_pair_partition μ (S.m + 2) S.cut
    S.hcut_mono (theorem31OrderedNontrivialPairSelected (m := S.m))
  let p := theorem31FiniteCellPairError S levels hlevels
  have hsum :
      theorem31SourceWbar μ S.cut S.hcut_mono S.sampleRate levels hlevels
        S.weight k =
      ∑ component, theorem31FiniteCellPairWeight S component * p component k := by
    change (∫ x in P.support,
      S.weight x * P.piecewiseConstKernel p k x ∂(μ.prod μ)) = _
    rw [P.setIntegral_eq_sum_componentIntegral
      (fun x => S.weight x * P.piecewiseConstKernel p k x)
      (fun component => P.integrableOn_weighted_piecewiseConstKernel
        S.weight p k component (S.hweight_int component))]
    apply Finset.sum_congr rfl
    intro component _hcomponent
    exact P.componentIntegral_weighted_piecewiseConstKernel S.weight p k component
  rw [hsum]
  unfold theorem31FiniteCellLimitingObjective theorem31FiniteCellRankingObjective
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro component _hcomponent
  dsimp only [p]
  ring

/--
Every strict endpoint level vector, not only an equalized optimizer, has the
least adjacent exponent in the fixed finite-cell observation model. The cell
sampling rates are derived from the primitive matching function.
-/
theorem theorem31_finite_cell_integral_rate_eq_min_adjacent
    (μ : Measure ℝ) [IsFiniteMeasure (μ.prod μ)]
    [Measure.IsOpenPosMeasure (μ.prod μ)]
    (S : Theorem31SourceFiniteDiscretizationWeightedModel μ)
    (levels : Fin (S.m + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels) :
    HasExponentialRate
      (theorem31SourceWbar μ S.cut S.hcut_mono S.sampleRate levels hlevels
        S.weight)
      (binaryEndpointAwareAdjacentRateObjective levels S.sampleRate) := by
  obtain ⟨adjacent, hmin⟩ := AppliedModelingLib.exists_finiteMin_eq
    (binaryEndpointAwareAdjacentRate levels S.sampleRate)
  have hleast : ∀ i : Fin (S.m + 1),
      binaryEndpointAwareAdjacentRate levels S.sampleRate adjacent ≤
        binaryEndpointAwareAdjacentRate levels S.sampleRate i := by
    intro i
    rw [← hmin]
    exact AppliedModelingLib.finiteMin_le _ i
  change HasExponentialRate _
    (AppliedModelingLib.finiteMin (binaryEndpointAwareAdjacentRate levels S.sampleRate))
  rw [hmin]
  simpa only [theorem31SourceWbar] using
    lemmaC3_ordered_quality_endpoint_piecewiseConstKernel_integral_hasExponentialRate_of_adjacent_min_weight_pos_of_cell_midpoints
      μ (show 0 < S.m by have := S.hm; omega) S.cut S.hcut_mono
      S.hcut_strict levels S.sampleRate hlevels S.sampleRate_pos
      (fun {_a _b} hab => S.sampleRate_mono hab) S.weight S.hweight_int
      S.hweight_nonneg S.hweight_cont S.hweight_midpoint_pos adjacent hleast

/--
The finite-cell weighted ranking objective has the minimum adjacent
large-deviation rate, without a caller-supplied objective-gap identity or
exponential-rate certificate.
-/
theorem theorem31_finite_cell_ranking_objective_rate_eq_min_adjacent
    (μ : Measure ℝ) [IsFiniteMeasure (μ.prod μ)]
    [Measure.IsOpenPosMeasure (μ.prod μ)]
    (S : Theorem31SourceFiniteDiscretizationWeightedModel μ)
    (levels : Fin (S.m + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels) :
    HasExponentialRate
      (fun k => theorem31FiniteCellLimitingObjective S -
        theorem31FiniteCellRankingObjective S levels hlevels k)
      (binaryEndpointAwareAdjacentRateObjective levels S.sampleRate) := by
  have hrate := theorem31_finite_cell_integral_rate_eq_min_adjacent μ S levels hlevels
  apply HasExponentialRate.congr _ hrate
  filter_upwards with k
  exact (theorem31FiniteCellLimitingObjective_sub_rankingObjective_eq_sourceWbar
    S levels hlevels k).symm

/--
The weighted common threshold constructs the interior Bernoulli pairwise LDP
data from ordered probabilities and positive sampling rates. No threshold,
dual variable, derivative equation or exponential-rate witness is an input.
-/
def lemmaC1_source_interior_pairwise_rate_certificate
    {Seller Pair : Type*}
    (successProb : Seller → ℝ)
    (hprob : ∀ θ, 0 < successProb θ ∧ successProb θ < 1)
    (sampleRate : Seller → ℝ) (pairHi pairLo : Pair → Seller)
    (hpositive_hi : ∀ p, 0 < sampleRate (pairHi p))
    (hpositive_lo : ∀ p, 0 < sampleRate (pairLo p))
    (hordered : ∀ p, successProb (pairLo p) ≤ successProb (pairHi p)) :
    PairwiseThresholdRateTopLdpCertificate
      (binaryRatingModel successProb (fun θ => (hprob θ).1.le)
        (fun θ => (hprob θ).2.le)) sampleRate pairHi pairLo := by
  apply binaryRatingModel_pairwiseThresholdRateTopLdpCertificate_of_weighted_common_threshold
    successProb (fun θ => (hprob θ).1.le) (fun θ => (hprob θ).2.le)
    (fun θ => (hprob θ).1) (fun θ => (hprob θ).2)
    sampleRate pairHi pairLo hpositive_hi hpositive_lo
  · intro p
    exact (add_pos (hpositive_hi p) (hpositive_lo p)).ne'
  · intro p
    exact weightedBernoulliCommonThreshold_le_hi_of_le
      (hpositive_hi p).le (hpositive_lo p).le
      (add_pos (hpositive_hi p) (hpositive_lo p))
      (hprob (pairHi p)).1 (hprob (pairHi p)).2
      (hprob (pairLo p)).1 (hprob (pairLo p)).2 (hordered p)

/--
For ordered interior Bernoulli laws, the actual floor-count score comparison
has the support-safe threshold rate defined by the log-MGF Legendre functions.
This is the interior-domain C.1 implication; endpoint laws remain separate.
-/
theorem lemmaC1_source_interior_floor_comparison_extended_rate
    {Seller Pair : Type*}
    (successProb : Seller → ℝ)
    (hprob : ∀ θ, 0 < successProb θ ∧ successProb θ < 1)
    (sampleRate : Seller → ℝ) (pairHi pairLo : Pair → Seller)
    (hpositive_hi : ∀ p, 0 < sampleRate (pairHi p))
    (hpositive_lo : ∀ p, 0 < sampleRate (pairLo p))
    (hordered : ∀ p, successProb (pairLo p) ≤ successProb (pairHi p))
    (p : Pair) :
    HasExtendedExponentialRate
      (twoSampleFloorScoreGapLeftTailProb
        (binaryRatingModel successProb (fun θ => (hprob θ).1.le)
          (fun θ => (hprob θ).2.le)) sampleRate (pairHi p) (pairLo p))
      (pairwiseSellerThresholdRateTop
        (binaryRatingModel successProb (fun θ => (hprob θ).1.le)
          (fun θ => (hprob θ).2.le)) sampleRate (pairHi p) (pairLo p)) := by
  let C := lemmaC1_source_interior_pairwise_rate_certificate successProb hprob
    sampleRate pairHi pairLo hpositive_hi hpositive_lo hordered
  rw [C.threshold_rate_top_eq p]
  exact HasExtendedExponentialRate.finite (C.leftTail p).has_rate

end

end GJ19OptimalBinaryRatingSystems

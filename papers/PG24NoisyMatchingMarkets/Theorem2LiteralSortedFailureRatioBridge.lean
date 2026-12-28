import PG24NoisyMatchingMarkets.Theorem2LiteralAppendixClaims
import PG24NoisyMatchingMarkets.Theorem2TwoScaleFailureRatioBridge

open Filter Topology MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v w x

/--
The source's ordered `F₂` suffix has the long-tail failure-ratio package used
before Appendix Proposition 15.  The result first derives the source's suffix
cutoff geometry from literal stable demand and clearing, then chooses the
endpoint accuracy and applies the long-tail comparison.  Thus the ratio is not
an additional premise of the ordered-block route.
-/
theorem theorem2_literalSource_exists_sigma_endpoint_suffixFailureRatio_of_longTailed
    {StudentTypeSeq : ℕ → Type u} [∀ C, MeasurableSpace (StudentTypeSeq C)]
    {OutcomeSeq : ℕ → Type v} [∀ C, MeasurableSpace (OutcomeSeq C)]
    {GlobalCollegeSeq : ℕ → Type w} [∀ C, Fintype (GlobalCollegeSeq C)]
    (CutoffSeq : ℕ → Type x)
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {totalSupply splitTol endpointTol vLow vHigh : ℝ}
    (hsplitTol_pos : 0 < splitTol) (hendpointTol_pos : 0 < endpointTol)
    (htotalSupply_lt_one : totalSupply < 1) (hv : vLow < vHigh)
    (data : ∀ C : ℕ,
      PG24LiteralSourceStableData C noiseLaw eta totalSupply
        (StudentTypeSeq C) (OutcomeSeq C) (GlobalCollegeSeq C) (CutoffSeq C))
    (hsorted :
      ∀ᶠ C : ℕ in atTop,
        ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
          ((data C).toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
            ((data C).toExtendedCoalitionSourceStableInstance.localCutoff j)) :
    ∃ sigma endpoint : ℝ, 0 < sigma ∧ 0 < endpoint ∧ endpoint ≤ 1 ∧
      1 - Real.exp (-(2 * endpoint * sigma)) < endpointTol ∧
      ∀ᶠ C : ℕ in atTop,
        ∀ c ∈ indexSuffixLarge (epsilonFloorSplitIndex splitTol C) C,
          Real.exp (-(2 * endpoint * sigma / ((C + 1 : ℕ) : ℝ))) ≤
              (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
                ((data C).toExtendedCoalitionSourceStableInstance.localCutoff c - vHigh)) /
                (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
                  ((data C).toExtendedCoalitionSourceStableInstance.localCutoff c - vLow)) ∧
            0 < 1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
              ((data C).toExtendedCoalitionSourceStableInstance.localCutoff c - vLow) ∧
            1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
              ((data C).toExtendedCoalitionSourceStableInstance.localCutoff c - vLow) ≤ 1 := by
  rcases theorem2_literalSource_exists_sigma_suffix_geometry_of_longTailed
      CutoffSeq noiseLaw eta hlong
      (splitTol := 2 * splitTol) (vHigh := vHigh)
      (by linarith) htotalSupply_lt_one data hsorted with
    ⟨sigma, hsigma_pos, hcutoff, htail⟩
  rcases theorem2_exists_endpoint_error_after_scale hendpointTol_pos hsigma_pos with
    ⟨endpoint, hendpoint_pos, hendpoint_le_one, hgap⟩
  let large : ∀ C : ℕ, Unit → Finset (Fin (C + 1)) :=
    fun C _ => indexSuffixLarge (epsilonFloorSplitIndex splitTol C) C
  let cutoff : ∀ C : ℕ, Unit → Fin (C + 1) → ℝ :=
    fun C _ => (data C).toExtendedCoalitionSourceStableInstance.localCutoff
  have hsplit : (2 * splitTol) / 2 = splitTol := by ring
  have hcutoff_atTop :
      ∀ B : ℝ, ∀ᶠ C : ℕ in atTop,
        ∀ a : Unit, ∀ c ∈ large C a, B ≤ cutoff C a c := by
    intro B
    rw [hsplit] at hcutoff
    filter_upwards [hcutoff B] with C hcutoffC a c hc
    exact hcutoffC c (by simpa [large] using hc)
  have hhigh_le_sigma_div :
      ∀ᶠ C : ℕ in atTop,
        ∀ a : Unit, ∀ c ∈ large C a,
          AppliedModelingLib.Probability.upperTailMass noiseLaw
              (cutoff C a c - vHigh) ≤
            sigma / ((C + 1 : ℕ) : ℝ) := by
    rw [hsplit] at htail
    filter_upwards [htail] with C htailC a c hc
    exact htailC c (by simpa [large] using hc)
  have hratio :=
    theorem2_eventually_largeFailureRatio_of_longTailed_unboundedCutoffGeometry
      (Admissible := fun _ : ℕ => Unit) (large := large) (cutoff := cutoff)
      noiseLaw hlong hv hendpoint_pos hendpoint_le_one hsigma_pos.le
      hcutoff_atTop hhigh_le_sigma_div
  refine ⟨sigma, endpoint, hsigma_pos, hendpoint_pos, hendpoint_le_one, hgap, ?_⟩
  filter_upwards [hratio] with C hratioC c hc
  simpa [large, cutoff] using hratioC Unit.unit c hc

end

end PG24NoisyMatchingMarkets

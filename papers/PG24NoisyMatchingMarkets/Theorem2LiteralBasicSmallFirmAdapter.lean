import PG24NoisyMatchingMarkets.Theorem2LiteralBasicRegularWindow
import PG24NoisyMatchingMarkets.Theorem2TwoScaleSmallBound

open Filter MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v

/--
Eventual source-model local-context adapter for the small-firm step in Appendix
Proposition 15.  Unlike the generic local lemma, this route receives literal source
instances, source demand and clearing semantics, the `F1/F2` split, and the
failure-ratio facts that derive the capacity-mass inequality.  It is a bridge
for a local Proposition-15 endpoint; deriving its failure-ratio package from
the earlier long-tail route remains a separate source-model bridge.  It does
not alter the existing generic conditional endpoint.
-/
theorem theorem2_literalBasic_eventually_smallFirmSourceBound_of_sourceModel
    {StudentTypeSeq : ℕ → Type u}
    [∀ C : ℕ, MeasurableSpace (StudentTypeSeq C)]
    {CutoffSeq : ℕ → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {totalSupply alpha epsilon sigma vLow vHigh vStar : ℝ}
    (inst : ∀ C : ℕ,
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentTypeSeq C) (CutoffSeq C))
    (small large : ∀ C : ℕ, Finset (Fin (C + 1)))
    (hdisjoint : ∀ C : ℕ, Disjoint (small C) (large C))
    (hcover : ∀ C : ℕ,
      small C ∪ large C = (Finset.univ : Finset (Fin (C + 1))))
    {largeRegion smallRegion : Set ℝ}
    (hlargeRegion_meas : MeasurableSet largeRegion)
    (hlargeRegion_mass : 1 - epsilon ≤ eta.real largeRegion)
    (hlargeRegion_ge : ∀ value : ℝ, value ∈ largeRegion → vLow ≤ value)
    (hsmallRegion_meas : MeasurableSet smallRegion)
    (hsmallRegion_mass : Real.sqrt epsilon ≤ eta.real smallRegion)
    (hsmallRegion_ge : ∀ value : ℝ, value ∈ smallRegion → vStar ≤ value)
    (hsmallRegion_le_high : ∀ value : ℝ, value ∈ smallRegion → value ≤ vHigh)
    (hepsilon_pos : 0 < epsilon)
    (htotalSupply_nonneg : 0 ≤ totalSupply)
    (htotalSupply_epsilon_lt_one : totalSupply + epsilon < 1)
    (hdenom_nonneg :
      0 ≤ theorem2_twoScaleDenominator totalSupply epsilon epsilon sigma)
    (hsigma_nonneg : 0 ≤ sigma)
    (hfailure_ratio : ∀ᶠ C : ℕ in atTop,
      ∀ c ∈ large C,
        Real.exp (-(2 * epsilon * sigma / ((C + 1 : ℕ) : ℝ))) ≤
          (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
            ((inst C).selectedCutoffVector c - vHigh)) /
            (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
              ((inst C).selectedCutoffVector c - vLow)))
    (hlow_failure_pos : ∀ᶠ C : ℕ in atTop,
      ∀ c ∈ large C,
        0 < 1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
          ((inst C).selectedCutoffVector c - vLow))
    (hlow_failure_le_one : ∀ᶠ C : ℕ in atTop,
      ∀ c ∈ large C,
        1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
          ((inst C).selectedCutoffVector c - vLow) ≤ 1)
    (hsmall_card : ∀ C : ℕ,
      ((small C).card : ℝ) ≤ epsilon * ((C + 1 : ℕ) : ℝ))
    (halpha_nonneg : 0 ≤ alpha)
    (hden_pos :
      0 < theorem2_twoScaleDenominator totalSupply epsilon epsilon sigma) :
    ∀ᶠ C : ℕ in atTop, ∀ value : ℝ, value ≤ vStar →
      theorem2_twoScaleSmallFirmSourceBound totalSupply alpha epsilon epsilon sigma
        (cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (small C) value (inst C).selectedCutoffVector) := by
  filter_upwards [hfailure_ratio, hlow_failure_pos, hlow_failure_le_one] with
      C hfailureC hlowPosC hlowLeC value hvalue
  letI : IsProbabilityMeasure (inst C).studentLaw := (inst C).studentLaw_isProbability
  have hC_pos : 0 < ((C + 1 : ℕ) : ℝ) := by positivity
  have hstar :
      theorem2_twoScaleSmallFirmSourceBound totalSupply alpha epsilon epsilon sigma
        (cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (small C) vStar (inst C).selectedCutoffVector) :=
    theorem2_twoScaleSmallFirmSourceBound_of_sourceModel_regional_capacityRegular
      (inst C).studentLaw (inst C).value (inst C).value_measurable eta
      (inst C).value_marginal noiseLaw (small C) (large C) (hdisjoint C)
      (hcover C) (inst C).selectedCutoffVector hlargeRegion_meas
      hlargeRegion_mass hlargeRegion_ge hsmallRegion_meas hsmallRegion_mass
      hsmallRegion_ge hsmallRegion_le_high hepsilon_pos htotalSupply_nonneg
      htotalSupply_epsilon_lt_one hdenom_nonneg hepsilon_pos.le hsigma_nonneg
      hC_pos hfailureC hlowPosC hlowLeC
      ((inst C).literal.demand.demandAt (inst C).literal.selectedCutoff)
      (inst C).selected_demand_none_iff_no_crossed (inst C).selected_demand_feasible
      ((inst C).literal.demand.aggregateDemand (inst C).literal.selectedCutoff)
      (inst C).literal.capacity
      ((inst C).selected_choiceMass_eq_aggregateDemand Finset.univ)
      ((inst C).selected_choiceMass_eq_aggregateDemand (small C))
      (inst C).selected_clearing (inst C).literal.totalCapacity_eq
      (hsmall_card C) halpha_nonneg (inst C).capacity_regular hden_pos
  exact theorem2_twoScaleSmallFirmSourceBound_at_or_below_vStar
    noiseLaw (small C) (inst C).selectedCutoffVector hvalue hstar

end

end PG24NoisyMatchingMarkets

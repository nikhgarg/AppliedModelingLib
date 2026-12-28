import PG24NoisyMatchingMarkets.Theorem2EndpointEstimates
import PG24NoisyMatchingMarkets.Theorem2LiteralBasicRegularWindow

/-!
# PG24 Theorem 2 literal sorted large-firm adapter

This module states the large-firm interval on the actual literal two-scale
source model and its ordered suffix.  It is deliberately separate from the
older local conditional endpoint helper in `PaperInterface`.
-/

open Filter MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v w

/--
The source-facing large-firm interval for the literal basic model.  The active
set is the paper's sorted suffix and the probability is the selected source
matching's `p_mu(v,F₂)`.  The interval-mass lower bound, clearing, capacity regularity,
and ordered source cutoffs supply the endpoint and product inputs rather than
appearing as a prepackaged conditional antecedent.
-/
theorem theorem2_literalBasic_sortedLarge_largeFirm_interval_eventually
    {StudentTypeSeq : ℕ → Type u}
    [∀ C : ℕ, MeasurableSpace (StudentTypeSeq C)]
    {CutoffSeq : ℕ → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {totalSupply alpha epsilon vLow vHigh : ℝ}
    (inst : ∀ C : ℕ,
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentTypeSeq C) (CutoffSeq C))
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (hepsilon_pos : 0 < epsilon) (hv : vLow < vHigh)
    (htotalSupply_nonneg : 0 ≤ totalSupply)
    (htotalSupply_epsilon_lt_one : totalSupply + epsilon < 1)
    (halpha_nonneg : 0 ≤ alpha)
    (hwindow_mass : 1 - epsilon ≤ eta.real (Set.Ioo vLow vHigh))
    (hsorted :
      ∀ C : ℕ, ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
        ((inst C).literal.toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
          ((inst C).literal.toExtendedCoalitionSourceStableInstance.localCutoff j)) :
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ᶠ C : ℕ in atTop, ∀ value : ℝ, vLow < value → value < vHigh →
        totalSupply - (1 + alpha) * epsilon -
            (1 - Real.exp (-(2 * epsilon * sigma)) ) <
          ((inst C).literal.toExtendedCoalitionSourceStableInstance).pMu value
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) ∧
        ((inst C).literal.toExtendedCoalitionSourceStableInstance).pMu value
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) <
          totalSupply + epsilon +
            (1 - Real.exp (-(2 * epsilon * sigma)) ) := by
  let small : ∀ C : ℕ, Finset (Fin (C + 1)) :=
    fun C => indexPrefixSmall (epsilonFloorSplitIndex epsilon C) C
  let large : ∀ C : ℕ, Finset (Fin (C + 1)) :=
    fun C => indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C
  have htotalSupply_lt_one : totalSupply < 1 := by
    linarith
  have hregion_mass : 1 - epsilon ≤ eta.real (Set.Ioo vLow vHigh) := by
    exact hwindow_mass
  have hdisjoint : ∀ C : ℕ, Disjoint (small C) (large C) := by
    intro C
    exact indexPrefixSmall_disjoint_indexSuffixLarge
      (epsilonFloorSplitIndex epsilon C) C
  have hcover : ∀ C : ℕ,
      small C ∪ large C = (Finset.univ : Finset (Fin (C + 1))) := by
    intro C
    exact (indexPrefixSmall_union_indexSuffixLarge
      (epsilonFloorSplitIndex epsilon C) C).symm
  have hsmall_card : ∀ C : ℕ,
      ((small C).card : ℝ) ≤ epsilon * ((C + 1 : ℕ) : ℝ) := by
    intro C
    exact le_trans
      (indexPrefixSmall_card_le_index (epsilonFloorSplitIndex epsilon C) C)
      (epsilonFloorSplitIndex_le epsilon C hepsilon_pos.le)
  have hlow :
      ∀ᶠ C : ℕ in atTop,
        cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (large C) vLow (inst C).selectedCutoffVector ≤
          totalSupply + epsilon := Filter.Eventually.of_forall (fun C => by
    letI : IsProbabilityMeasure (inst C).studentLaw :=
      (inst C).studentLaw_isProbability
    exact theorem2_twoScale_largeLowEndpoint_upper_of_sourceModel_globalClearing
      (inst C).studentLaw (inst C).value (inst C).value_measurable eta
      (inst C).value_marginal noiseLaw (large C) (inst C).selectedCutoffVector
      measurableSet_Ioo hregion_mass (fun value hvalue => le_of_lt hvalue.1)
      hepsilon_pos htotalSupply_nonneg htotalSupply_epsilon_lt_one
      ((inst C).literal.demand.demandAt (inst C).literal.selectedCutoff)
      (inst C).selected_demand_none_iff_no_crossed
      ((inst C).literal.demand.aggregateDemand (inst C).literal.selectedCutoff)
      (inst C).literal.capacity
      ((inst C).selected_choiceMass_eq_aggregateDemand Finset.univ)
      (inst C).selected_clearing (inst C).literal.totalCapacity_eq)
  have hhigh :
      ∀ᶠ C : ℕ in atTop,
        totalSupply - (1 + alpha) * epsilon ≤
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (large C) vHigh (inst C).selectedCutoffVector :=
    Filter.Eventually.of_forall (fun C => by
      letI : IsProbabilityMeasure (inst C).studentLaw :=
        (inst C).studentLaw_isProbability
      have hC_pos : 0 < ((C + 1 : ℕ) : ℝ) := by positivity
      exact theorem2_sourceModel_largeHigh_lower_of_capacityRegular
        (inst C).studentLaw (inst C).value (inst C).value_measurable eta
        (inst C).value_marginal noiseLaw (small C) (large C)
        (hdisjoint C) (hcover C) (inst C).selectedCutoffVector
        measurableSet_Ioo hregion_mass (fun value hvalue => le_of_lt hvalue.2)
        ((inst C).literal.demand.demandAt (inst C).literal.selectedCutoff)
        (inst C).selected_demand_feasible
        ((inst C).literal.demand.aggregateDemand (inst C).literal.selectedCutoff)
        (inst C).literal.capacity
        ((inst C).selected_choiceMass_eq_aggregateDemand (large C))
        (inst C).selected_clearing (inst C).literal.totalCapacity_eq
        (hsmall_card C) halpha_nonneg hC_pos (inst C).capacity_regular)
  rcases theorem2_literalSource_sortedLarge_productGap_eventually_lt_exp_error
      CutoffSeq noiseLaw eta hlong hepsilon_pos hv htotalSupply_lt_one
      (fun C => (inst C).literal) hsorted with
    ⟨sigma, hsigma_pos, hproduct⟩
  have hdiff :
      ∀ᶠ C : ℕ in atTop,
        cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (large C) vHigh (inst C).selectedCutoffVector -
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (large C) vLow (inst C).selectedCutoffVector <
          1 - Real.exp (-(2 * epsilon * sigma)) := by
    filter_upwards [hproduct] with C hproductC
    rw [(inst C).selectedCutoffVector_eq_localCutoff]
    rw [
      cutoffAffordanceProbability_iidProduct_eq_independentAffordanceProbability_upperTailMass,
      cutoffAffordanceProbability_iidProduct_eq_independentAffordanceProbability_upperTailMass]
    simpa [large] using hproductC
  have hmono :
      ∀ᶠ C : ℕ in atTop,
        Monotone (fun value : ℝ =>
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (large C) value (inst C).selectedCutoffVector) :=
    Filter.Eventually.of_forall (fun C => by
      intro x y hxy
      exact cutoffAffordanceProbability_mono_value
        (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)) hxy)
  refine ⟨sigma, hsigma_pos, ?_⟩
  filter_upwards [
    theorem2_largeFirm_strict_interval_eventually_of_endpoint_product_error
      hmono hlow hhigh hdiff
  ] with C hintervalC value hlow_value hhigh_value
  rw [(inst C).selectedCutoffVector_eq_localCutoff] at hintervalC
  simpa [PG24ExtendedCoalitionSourceStableInstance.pMu, large] using
    hintervalC value hlow_value hhigh_value

/--
Uniform source-facing form of the sorted large-firm interval.  The admissible
index can range over the source market's stable matchings.  Its single
eventual threshold is selected before that index is supplied, matching the
source proof's ``any stable matching'' order of quantifiers.  The cutoff order
is an explicit source labelling convention for every admissible instance.
-/
theorem theorem2_literalBasic_sortedLarge_largeFirm_interval_eventually_uniform
    {StudentTypeSeq : ℕ → Type u}
    [∀ C : ℕ, MeasurableSpace (StudentTypeSeq C)]
    {Admissible : ℕ → Type w} {CutoffSeq : ℕ → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {totalSupply alpha epsilon vLow vHigh : ℝ}
    (inst : ∀ C : ℕ, Admissible C →
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentTypeSeq C) (CutoffSeq C))
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (hepsilon_pos : 0 < epsilon) (hv : vLow < vHigh)
    (htotalSupply_nonneg : 0 ≤ totalSupply)
    (htotalSupply_epsilon_lt_one : totalSupply + epsilon < 1)
    (halpha_nonneg : 0 ≤ alpha)
    (hwindow_mass : 1 - epsilon ≤ eta.real (Set.Ioo vLow vHigh))
    (hsorted :
      ∀ (C : ℕ) (a : Admissible C) (i j : Fin (C + 1)), (i : ℕ) ≤ (j : ℕ) →
        ((inst C a).literal.toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
          ((inst C a).literal.toExtendedCoalitionSourceStableInstance.localCutoff j)) :
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C, ∀ value : ℝ,
        vLow < value → value < vHigh →
          totalSupply - (1 + alpha) * epsilon -
              (1 - Real.exp (-(2 * epsilon * sigma)) ) <
            ((inst C a).literal.toExtendedCoalitionSourceStableInstance).pMu value
              (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) ∧
          ((inst C a).literal.toExtendedCoalitionSourceStableInstance).pMu value
              (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) <
            totalSupply + epsilon +
              (1 - Real.exp (-(2 * epsilon * sigma)) ) := by
  let small : ∀ C : ℕ, Finset (Fin (C + 1)) :=
    fun C => indexPrefixSmall (epsilonFloorSplitIndex epsilon C) C
  let large : ∀ C : ℕ, Finset (Fin (C + 1)) :=
    fun C => indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C
  have htotalSupply_lt_one : totalSupply < 1 := by
    linarith
  have hregion_mass : 1 - epsilon ≤ eta.real (Set.Ioo vLow vHigh) := by
    exact hwindow_mass
  have hdisjoint : ∀ C : ℕ, Disjoint (small C) (large C) := by
    intro C
    exact indexPrefixSmall_disjoint_indexSuffixLarge
      (epsilonFloorSplitIndex epsilon C) C
  have hcover : ∀ C : ℕ,
      small C ∪ large C = (Finset.univ : Finset (Fin (C + 1))) := by
    intro C
    exact (indexPrefixSmall_union_indexSuffixLarge
      (epsilonFloorSplitIndex epsilon C) C).symm
  have hsmall_card : ∀ C : ℕ,
      ((small C).card : ℝ) ≤ epsilon * ((C + 1 : ℕ) : ℝ) := by
    intro C
    exact le_trans
      (indexPrefixSmall_card_le_index (epsilonFloorSplitIndex epsilon C) C)
      (epsilonFloorSplitIndex_le epsilon C hepsilon_pos.le)
  have hlow :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (large C) vLow (inst C a).selectedCutoffVector ≤
          totalSupply + epsilon := Filter.Eventually.of_forall (fun C a => by
    letI : IsProbabilityMeasure (inst C a).studentLaw :=
      (inst C a).studentLaw_isProbability
    exact theorem2_twoScale_largeLowEndpoint_upper_of_sourceModel_globalClearing
      (inst C a).studentLaw (inst C a).value (inst C a).value_measurable eta
      (inst C a).value_marginal noiseLaw (large C) (inst C a).selectedCutoffVector
      measurableSet_Ioo hregion_mass (fun value hvalue => le_of_lt hvalue.1)
      hepsilon_pos htotalSupply_nonneg htotalSupply_epsilon_lt_one
      ((inst C a).literal.demand.demandAt (inst C a).literal.selectedCutoff)
      (inst C a).selected_demand_none_iff_no_crossed
      ((inst C a).literal.demand.aggregateDemand (inst C a).literal.selectedCutoff)
      (inst C a).literal.capacity
      ((inst C a).selected_choiceMass_eq_aggregateDemand Finset.univ)
      (inst C a).selected_clearing (inst C a).literal.totalCapacity_eq)
  have hhigh :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        totalSupply - (1 + alpha) * epsilon ≤
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (large C) vHigh (inst C a).selectedCutoffVector :=
    Filter.Eventually.of_forall (fun C a => by
      letI : IsProbabilityMeasure (inst C a).studentLaw :=
        (inst C a).studentLaw_isProbability
      have hC_pos : 0 < ((C + 1 : ℕ) : ℝ) := by positivity
      exact theorem2_sourceModel_largeHigh_lower_of_capacityRegular
        (inst C a).studentLaw (inst C a).value (inst C a).value_measurable eta
        (inst C a).value_marginal noiseLaw (small C) (large C)
        (hdisjoint C) (hcover C) (inst C a).selectedCutoffVector
        measurableSet_Ioo hregion_mass (fun value hvalue => le_of_lt hvalue.2)
        ((inst C a).literal.demand.demandAt (inst C a).literal.selectedCutoff)
        (inst C a).selected_demand_feasible
        ((inst C a).literal.demand.aggregateDemand (inst C a).literal.selectedCutoff)
        (inst C a).literal.capacity
        ((inst C a).selected_choiceMass_eq_aggregateDemand (large C))
        (inst C a).selected_clearing (inst C a).literal.totalCapacity_eq
        (hsmall_card C) halpha_nonneg hC_pos (inst C a).capacity_regular)
  rcases
      PG24ExtendedCoalitionSourceStableInstance.exists_eventually_theorem4_source_instance_low_cutoff_count_of_longTailed
      noiseLaw eta hlong (tol := 2 * epsilon) (by linarith)
      htotalSupply_lt_one with
    ⟨sigma, _valueFloor, hsigma_pos, _hvalueFloor_lt, hcount⟩
  have hquantile_tail :
      ∀ᶠ C : ℕ in atTop,
        AppliedModelingLib.Probability.upperTailMass noiseLaw
            (theorem4HighTailQuantile noiseLaw sigma C) ≤
          sigma / ((C + 1 : ℕ) : ℝ) :=
    theorem4HighTailQuantile_upperTailMass_le_eventually noiseLaw hsigma_pos
  have htail :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C, ∀ c ∈ large C,
        AppliedModelingLib.Probability.upperTailMass noiseLaw
            ((inst C a).literal.toExtendedCoalitionSourceStableInstance.localCutoff c -
              vHigh) ≤ sigma / ((C + 1 : ℕ) : ℝ) := by
    filter_upwards [hcount, hquantile_tail] with C hcountC hquantileC a c hc
    have hsplit : (2 * epsilon) / 2 = epsilon := by ring
    rw [hsplit] at hcountC
    let sourceInst := (inst C a).literal.toExtendedCoalitionSourceStableInstance
    have hfloor :
        vHigh + theorem4HighTailQuantile noiseLaw sigma C ≤ sourceInst.localCutoff c :=
      suffix_floor_of_sorted_lowCutoffIndexSet_card_le (hsorted C a)
        (hcountC (StudentTypeSeq C)
          (StudentTypeSeq C × (Fin (C + 1) → ℝ))
          (Fin (C + 1)) (CutoffSeq C) sourceInst)
        (Finset.mem_filter.mp hc).2
    calc
      AppliedModelingLib.Probability.upperTailMass noiseLaw
          (sourceInst.localCutoff c - vHigh) ≤
        AppliedModelingLib.Probability.upperTailMass noiseLaw
          (theorem4HighTailQuantile noiseLaw sigma C) :=
        AppliedModelingLib.Probability.upperTailMass_antitone noiseLaw (by
          linarith)
      _ ≤ sigma / ((C + 1 : ℕ) : ℝ) := hquantileC
  have hproduct :=
    theorem2_independentAffordanceProbability_difference_uniform_eventually_lt_exp_error_of_upperTailMass_longTailed_highCrossingBound
      (Admissible := Admissible)
      (active := fun C _ => large C)
      (cutoff := fun C a =>
        (inst C a).literal.toExtendedCoalitionSourceStableInstance.localCutoff)
      noiseLaw hlong hv hepsilon_pos hsigma_pos htail
  have hdiff :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (large C) vHigh (inst C a).selectedCutoffVector -
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (large C) vLow (inst C a).selectedCutoffVector <
          1 - Real.exp (-(2 * epsilon * sigma)) := by
    filter_upwards [hproduct] with C hproductC a
    rw [(inst C a).selectedCutoffVector_eq_localCutoff]
    rw [
      cutoffAffordanceProbability_iidProduct_eq_independentAffordanceProbability_upperTailMass,
      cutoffAffordanceProbability_iidProduct_eq_independentAffordanceProbability_upperTailMass]
    simpa [large] using hproductC a
  have hmono :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        Monotone (fun value : ℝ =>
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (large C) value (inst C a).selectedCutoffVector) :=
    Filter.Eventually.of_forall (fun C a => by
      intro x y hxy
      exact cutoffAffordanceProbability_mono_value
        (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)) hxy)
  refine ⟨sigma, hsigma_pos, ?_⟩
  filter_upwards [hmono, hlow, hhigh, hdiff] with C hmonoC hlowC hhighC hdiffC a
  intro value hlow_value hhigh_value
  have hlow_mono :
      cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (large C) vLow (inst C a).selectedCutoffVector ≤
        cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (large C) value (inst C a).selectedCutoffVector :=
    hmonoC a hlow_value.le
  have hhigh_mono :
      cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (large C) value (inst C a).selectedCutoffVector ≤
        cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (large C) vHigh (inst C a).selectedCutoffVector :=
    hmonoC a hhigh_value.le
  have hinterval :
      totalSupply - (1 + alpha) * epsilon -
          (1 - Real.exp (-(2 * epsilon * sigma))) <
        cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (large C) value (inst C a).selectedCutoffVector ∧
      cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (large C) value (inst C a).selectedCutoffVector <
        totalSupply + epsilon +
          (1 - Real.exp (-(2 * epsilon * sigma))) := by
    constructor <;> linarith [hlowC a, hhighC a, hdiffC a]
  rw [(inst C a).selectedCutoffVector_eq_localCutoff] at hinterval
  simpa [PG24ExtendedCoalitionSourceStableInstance.pMu, large] using hinterval

end

end PG24NoisyMatchingMarkets

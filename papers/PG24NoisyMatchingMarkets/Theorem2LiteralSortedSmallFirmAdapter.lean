import PG24NoisyMatchingMarkets.Theorem2LiteralBasicSmallFirmAdapter
import PG24NoisyMatchingMarkets.Theorem2StrictFailureRatio
import PG24NoisyMatchingMarkets.Theorem2TwoScaleReducedModelBoundaryRate

open Filter MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v

/--
The ordered `F₁/F₂` form of the Appendix Proposition-15 small-firm step.
Given the source's preceding suffix cutoff geometry and tail estimate, the
failure-ratio package is derived by long-tailedness and then supplied to the
literal clearing/capacity adapter.  The conclusion therefore concerns the
paper's prefix `F₁`, rather than an arbitrary small block.
-/
theorem theorem2_literalBasic_eventually_prefixSmallFirmSourceBound_of_sortedSuffixGeometry
    {StudentTypeSeq : ℕ → Type u}
    [∀ C : ℕ, MeasurableSpace (StudentTypeSeq C)]
    {CutoffSeq : ℕ → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {totalSupply alpha epsilon sigma vLow vHigh vStar : ℝ}
    (inst : ∀ C : ℕ,
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentTypeSeq C) (CutoffSeq C))
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {largeRegion smallRegion : Set ℝ}
    (hlargeRegion_meas : MeasurableSet largeRegion)
    (hlargeRegion_mass : 1 - epsilon ≤ eta.real largeRegion)
    (hlargeRegion_ge : ∀ value : ℝ, value ∈ largeRegion → vLow ≤ value)
    (hsmallRegion_meas : MeasurableSet smallRegion)
    (hsmallRegion_mass : Real.sqrt epsilon ≤ eta.real smallRegion)
    (hsmallRegion_ge : ∀ value : ℝ, value ∈ smallRegion → vStar ≤ value)
    (hsmallRegion_le_high : ∀ value : ℝ, value ∈ smallRegion → value ≤ vHigh)
    (hwindow : vLow < vHigh)
    (hepsilon_pos : 0 < epsilon) (hepsilon_le_one : epsilon ≤ 1)
    (htotalSupply_nonneg : 0 ≤ totalSupply)
    (htotalSupply_epsilon_lt_one : totalSupply + epsilon < 1)
    (hsigma_pos : 0 < sigma)
    (hden_pos :
      0 < theorem2_twoScaleDenominator totalSupply epsilon epsilon sigma)
    (hcutoff_atTop :
      ∀ B : ℝ, ∀ᶠ C : ℕ in atTop,
        ∀ c ∈ indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C,
          B ≤ (inst C).selectedCutoffVector c)
    (hhigh_le_sigma_div :
      ∀ᶠ C : ℕ in atTop,
        ∀ c ∈ indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C,
          AppliedModelingLib.Probability.upperTailMass noiseLaw
            ((inst C).selectedCutoffVector c - vHigh) ≤
              sigma / ((C + 1 : ℕ) : ℝ))
    (halpha_nonneg : 0 ≤ alpha) :
    ∀ᶠ C : ℕ in atTop, ∀ value : ℝ, value ≤ vStar →
      theorem2_twoScaleSmallFirmSourceBound totalSupply alpha epsilon epsilon sigma
        (cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (indexPrefixSmall (epsilonFloorSplitIndex epsilon C) C) value
          (inst C).selectedCutoffVector) := by
  let small : ∀ C : ℕ, Finset (Fin (C + 1)) :=
    fun C => indexPrefixSmall (epsilonFloorSplitIndex epsilon C) C
  let large : ∀ C : ℕ, Finset (Fin (C + 1)) :=
    fun C => indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C
  let largeForRatio : ∀ C : ℕ, Unit → Finset (Fin (C + 1)) :=
    fun C _ => large C
  let cutoffForRatio : ∀ C : ℕ, Unit → Fin (C + 1) → ℝ :=
    fun C _ => (inst C).selectedCutoffVector
  have hcutoff_atTop' :
      ∀ B : ℝ, ∀ᶠ C : ℕ in atTop,
        ∀ a : Unit, ∀ c ∈ largeForRatio C a, B ≤ cutoffForRatio C a c := by
    intro B
    filter_upwards [hcutoff_atTop B] with C hcutoffC a c hc
    exact hcutoffC c (by simpa [large, largeForRatio] using hc)
  have hhigh_le_sigma_div' :
      ∀ᶠ C : ℕ in atTop,
        ∀ a : Unit, ∀ c ∈ largeForRatio C a,
          AppliedModelingLib.Probability.upperTailMass noiseLaw
              (cutoffForRatio C a c - vHigh) ≤
            sigma / ((C + 1 : ℕ) : ℝ) := by
    filter_upwards [hhigh_le_sigma_div] with C htailC a c hc
    exact htailC c (by simpa [large, largeForRatio] using hc)
  have hratio :=
    theorem2_eventually_largeFailureRatio_of_longTailed_unboundedCutoffGeometry
      (Admissible := fun _ : ℕ => Unit) (large := largeForRatio)
      (cutoff := cutoffForRatio) noiseLaw hlong hwindow hepsilon_pos
      hepsilon_le_one hsigma_pos.le hcutoff_atTop' hhigh_le_sigma_div'
  have hfailure_ratio : ∀ᶠ C : ℕ in atTop,
      ∀ c ∈ large C,
        Real.exp (-(2 * epsilon * sigma / ((C + 1 : ℕ) : ℝ))) ≤
          (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
            ((inst C).selectedCutoffVector c - vHigh)) /
            (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
              ((inst C).selectedCutoffVector c - vLow)) := by
    filter_upwards [hratio] with C hratioC c hc
    exact (hratioC Unit.unit c (by simpa [large, largeForRatio] using hc)).1
  have hlow_failure_pos : ∀ᶠ C : ℕ in atTop,
      ∀ c ∈ large C,
        0 < 1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
          ((inst C).selectedCutoffVector c - vLow) := by
    filter_upwards [hratio] with C hratioC c hc
    exact (hratioC Unit.unit c (by simpa [large, largeForRatio] using hc)).2.1
  have hlow_failure_le_one : ∀ᶠ C : ℕ in atTop,
      ∀ c ∈ large C,
        1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
          ((inst C).selectedCutoffVector c - vLow) ≤ 1 := by
    filter_upwards [hratio] with C hratioC c hc
    exact (hratioC Unit.unit c (by simpa [large, largeForRatio] using hc)).2.2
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
  simpa [small, large] using
    (theorem2_literalBasic_eventually_smallFirmSourceBound_of_sourceModel
      noiseLaw eta inst small large hdisjoint hcover hlargeRegion_meas
      hlargeRegion_mass hlargeRegion_ge hsmallRegion_meas hsmallRegion_mass
      hsmallRegion_ge hsmallRegion_le_high hepsilon_pos htotalSupply_nonneg
      htotalSupply_epsilon_lt_one hden_pos.le hsigma_pos.le hfailure_ratio
      hlow_failure_pos hlow_failure_le_one hsmall_card halpha_nonneg hden_pos)

/--
Source-stable ordered route for the Appendix Proposition-15 small-firm step.
Unlike the local-geometry adapter above, this starts with the literal source
stable record contained in a basic instance and its ordering of actual local
cutoffs.  It derives the suffix geometry on `selectedCutoffVector` by the
record's coordinate-correspondence theorem, so the prefix and suffix are the
paper's ordered `F₁` and `F₂` blocks rather than independent finite sets.

The final implication keeps the source's small-epsilon denominator regime
explicit: long-tailedness supplies a positive sigma and the F2 geometry; when
the displayed Proposition-15 denominator is positive at that sigma, literal
clearing supplies the F1 bound.
-/
theorem theorem2_literalBasic_exists_sigma_prefixSmallFirmSourceBound_of_sortedStable
    {StudentTypeSeq : ℕ → Type u}
    [∀ C : ℕ, MeasurableSpace (StudentTypeSeq C)]
    {CutoffSeq : ℕ → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {totalSupply alpha epsilon vLow vHigh vStar : ℝ}
    (inst : ∀ C : ℕ,
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentTypeSeq C) (CutoffSeq C))
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {largeRegion smallRegion : Set ℝ}
    (hlargeRegion_meas : MeasurableSet largeRegion)
    (hlargeRegion_mass : 1 - epsilon ≤ eta.real largeRegion)
    (hlargeRegion_ge : ∀ value : ℝ, value ∈ largeRegion → vLow ≤ value)
    (hsmallRegion_meas : MeasurableSet smallRegion)
    (hsmallRegion_mass : Real.sqrt epsilon ≤ eta.real smallRegion)
    (hsmallRegion_ge : ∀ value : ℝ, value ∈ smallRegion → vStar ≤ value)
    (hsmallRegion_le_high : ∀ value : ℝ, value ∈ smallRegion → value ≤ vHigh)
    (hwindow : vLow < vHigh)
    (hepsilon_pos : 0 < epsilon) (hepsilon_le_one : epsilon ≤ 1)
    (htotalSupply_nonneg : 0 ≤ totalSupply)
    (htotalSupply_epsilon_lt_one : totalSupply + epsilon < 1)
    (hsorted :
      ∀ᶠ C : ℕ in atTop,
        ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
          ((inst C).literal.toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
            ((inst C).literal.toExtendedCoalitionSourceStableInstance.localCutoff j))
    (halpha_nonneg : 0 ≤ alpha) :
    ∃ sigma : ℝ, 0 < sigma ∧
      (∀ B : ℝ, ∀ᶠ C : ℕ in atTop,
        ∀ c ∈ indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C,
          B ≤ (inst C).selectedCutoffVector c) ∧
      (∀ᶠ C : ℕ in atTop,
        ∀ c ∈ indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C,
          AppliedModelingLib.Probability.upperTailMass noiseLaw
              ((inst C).selectedCutoffVector c - vHigh) ≤
            sigma / ((C + 1 : ℕ) : ℝ)) ∧
      (0 < theorem2_twoScaleDenominator totalSupply epsilon epsilon sigma →
        ∀ᶠ C : ℕ in atTop, ∀ value : ℝ, value ≤ vStar →
          theorem2_twoScaleSmallFirmSourceBound totalSupply alpha epsilon epsilon sigma
            (cutoffAffordanceProbability
              (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
              (indexPrefixSmall (epsilonFloorSplitIndex epsilon C) C) value
              (inst C).selectedCutoffVector)) := by
  have htotalSupply_lt_one : totalSupply < 1 := by
    linarith
  rcases theorem2_literalSource_exists_sigma_suffix_geometry_of_longTailed
      CutoffSeq noiseLaw eta hlong
      (splitTol := 2 * epsilon) (vHigh := vHigh)
      (by linarith) htotalSupply_lt_one (fun C => (inst C).literal) hsorted with
    ⟨sigma, hsigma_pos, hsource_cutoff, hsource_tail⟩
  refine ⟨sigma, hsigma_pos, ?_, ?_, ?_⟩
  · intro B
    have hsplit : (2 * epsilon) / 2 = epsilon := by ring
    rw [hsplit] at hsource_cutoff
    filter_upwards [hsource_cutoff B] with C hcutoffC c hc
    rw [(inst C).selectedCutoffVector_eq_localCutoff]
    exact hcutoffC c hc
  · have hsplit : (2 * epsilon) / 2 = epsilon := by ring
    rw [hsplit] at hsource_tail
    filter_upwards [hsource_tail] with C htailC c hc
    rw [(inst C).selectedCutoffVector_eq_localCutoff]
    exact htailC c hc
  · intro hden_pos
    exact theorem2_literalBasic_eventually_prefixSmallFirmSourceBound_of_sortedSuffixGeometry
      noiseLaw eta inst hlong hlargeRegion_meas hlargeRegion_mass hlargeRegion_ge
      hsmallRegion_meas hsmallRegion_mass hsmallRegion_ge hsmallRegion_le_high
      hwindow hepsilon_pos hepsilon_le_one htotalSupply_nonneg
      htotalSupply_epsilon_lt_one hsigma_pos hden_pos
      (by
        intro B
        have hsplit : (2 * epsilon) / 2 = epsilon := by ring
        rw [hsplit] at hsource_cutoff
        filter_upwards [hsource_cutoff B] with C hcutoffC c hc
        rw [(inst C).selectedCutoffVector_eq_localCutoff]
        exact hcutoffC c hc)
      (by
        have hsplit : (2 * epsilon) / 2 = epsilon := by ring
        rw [hsplit] at hsource_tail
        filter_upwards [hsource_tail] with C htailC c hc
        rw [(inst C).selectedCutoffVector_eq_localCutoff]
        exact htailC c hc)
      halpha_nonneg

end

end PG24NoisyMatchingMarkets

import PG24NoisyMatchingMarkets.Theorem2LiteralAppendixClaims
import PG24NoisyMatchingMarkets.Theorem2StrictFailureRatio
import PG24NoisyMatchingMarkets.Theorem2AppendixSourceClaims

/-! Strict product gaps and endpoint estimates for the literal source model. -/

section

namespace PG24NoisyMatchingMarkets

noncomputable section

open Filter

/--
The source's strict large-block product tolerance follows from the reusable
non-strict long-tail estimate by applying it at a smaller positive tolerance.
This is a strict-slack argument only: it does not identify the paper's sorted
large block or derive the endpoint hypotheses needed by `lt-large-firms`.
-/
theorem theorem2_independentAffordanceProbability_difference_uniform_eventually_lt_exp_error_of_upperTailMass_longTailed_highCrossingBound
    {Admissible : ℕ → Type*}
    (noiseLaw : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure noiseLaw]
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {active : ∀ n : ℕ, Admissible n → Finset (Fin (n + 1))}
    {cutoff : ∀ n : ℕ, Admissible n → Fin (n + 1) → ℝ}
    {vLow vHigh epsilon sigma : ℝ}
    (hv : vLow < vHigh) (hepsilon_pos : 0 < epsilon) (hsigma_pos : 0 < sigma)
    (hhigh_le_sigma_div :
      ∀ᶠ n : ℕ in atTop,
        ∀ mu : Admissible n, ∀ c ∈ active n mu,
          AppliedModelingLib.Probability.upperTailMass noiseLaw
              (cutoff n mu c - vHigh) ≤
            sigma / ((n + 1 : ℕ) : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ mu : Admissible n,
        independentAffordanceProbability
            (active n mu)
            (fun c =>
              AppliedModelingLib.Probability.upperTailMass noiseLaw
                (cutoff n mu c - vHigh)) -
          independentAffordanceProbability
            (active n mu)
            (fun c =>
              AppliedModelingLib.Probability.upperTailMass noiseLaw
                (cutoff n mu c - vLow)) <
          1 - Real.exp (-(2 * epsilon * sigma)) := by
  let rho : ℝ := min 1 (epsilon / 2)
  have hrho_pos : 0 < rho := by
    dsimp [rho]
    exact lt_min (by norm_num) (by linarith)
  have hrho_le_one : rho ≤ 1 := by
    dsimp [rho]
    exact min_le_left _ _
  have hrho_lt_epsilon : rho < epsilon := by
    calc
      rho ≤ epsilon / 2 := by
        dsimp [rho]
        exact min_le_right _ _
      _ < epsilon := by linarith
  have hweak :=
    independentAffordanceProbability_difference_uniform_eventually_le_exp_error_of_upperTailMass_longTailed_highCrossingBound
      (Admissible := Admissible)
      noiseLaw hlong hv hrho_pos hrho_le_one hsigma_pos.le hhigh_le_sigma_div
  have hproduct : rho * sigma < epsilon * sigma :=
    mul_lt_mul_of_pos_right hrho_lt_epsilon hsigma_pos
  have hexponent : -(2 * epsilon * sigma) < -(2 * rho * sigma) := by
    nlinarith
  have hexp : Real.exp (-(2 * epsilon * sigma)) <
      Real.exp (-(2 * rho * sigma)) :=
    Real.exp_lt_exp.mpr hexponent
  have hslack : 1 - Real.exp (-(2 * rho * sigma)) <
      1 - Real.exp (-(2 * epsilon * sigma)) := by
    linarith
  filter_upwards [hweak] with n hn mu
  exact (hn mu).trans_lt hslack

end

end PG24NoisyMatchingMarkets

end

section

open Filter Topology MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v w x

/--
The literal sorted large-firm suffix has the strict product-gap estimate used
by Appendix Proposition `lt-large-firms`.  The theorem keeps the actual source
suffix and local cutoffs; endpoint and clearing estimates remain separate
source-model obligations.
-/
theorem theorem2_literalSource_sortedLarge_productGap_eventually_lt_exp_error
    {StudentTypeSeq : ℕ → Type u} [∀ C, MeasurableSpace (StudentTypeSeq C)]
    {OutcomeSeq : ℕ → Type v} [∀ C, MeasurableSpace (OutcomeSeq C)]
    {GlobalCollegeSeq : ℕ → Type w} [∀ C, Fintype (GlobalCollegeSeq C)]
    (CutoffSeq : ℕ → Type x)
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {totalSupply epsilon vLow vHigh : ℝ}
    (hepsilon_pos : 0 < epsilon) (hv : vLow < vHigh)
    (htotalSupply_lt_one : totalSupply < 1)
    (data : ∀ C : ℕ,
      PG24LiteralSourceStableData C noiseLaw eta totalSupply
        (StudentTypeSeq C) (OutcomeSeq C) (GlobalCollegeSeq C) (CutoffSeq C))
    (hsorted :
      ∀ C : ℕ, ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
        ((data C).toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
          ((data C).toExtendedCoalitionSourceStableInstance.localCutoff j)) :
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ᶠ C : ℕ in atTop,
        independentAffordanceProbability
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C)
            (fun c =>
              AppliedModelingLib.Probability.upperTailMass noiseLaw
                ((data C).toExtendedCoalitionSourceStableInstance.localCutoff c - vHigh)) -
          independentAffordanceProbability
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C)
            (fun c =>
              AppliedModelingLib.Probability.upperTailMass noiseLaw
                ((data C).toExtendedCoalitionSourceStableInstance.localCutoff c - vLow)) <
          1 - Real.exp (-(2 * epsilon * sigma)) := by
  have hsorted_eventually :
      ∀ᶠ C : ℕ in atTop,
        ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
          ((data C).toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
            ((data C).toExtendedCoalitionSourceStableInstance.localCutoff j) :=
    Filter.Eventually.of_forall hsorted
  rcases theorem2_literalSource_exists_sigma_suffix_geometry_of_longTailed
      CutoffSeq noiseLaw eta hlong
      (splitTol := 2 * epsilon) (vHigh := vHigh)
      (by linarith) htotalSupply_lt_one data hsorted_eventually with
    ⟨sigma, hsigma_pos, _hcutoff, htail⟩
  have hsplit : (2 * epsilon) / 2 = epsilon := by ring
  rw [hsplit] at htail
  have hhigh :
      ∀ᶠ C : ℕ in atTop,
        ∀ _mu : Unit, ∀ c ∈ indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C,
          AppliedModelingLib.Probability.upperTailMass noiseLaw
              ((data C).toExtendedCoalitionSourceStableInstance.localCutoff c - vHigh) ≤
            sigma / ((C + 1 : ℕ) : ℝ) := by
    filter_upwards [htail] with C htailC _mu c hc
    exact htailC c hc
  have hgap :=
    theorem2_independentAffordanceProbability_difference_uniform_eventually_lt_exp_error_of_upperTailMass_longTailed_highCrossingBound
      (Admissible := fun _ => Unit)
      (active := fun C _ => indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C)
      (cutoff := fun C _ =>
        (data C).toExtendedCoalitionSourceStableInstance.localCutoff)
      noiseLaw hlong hv hepsilon_pos hsigma_pos hhigh
  refine ⟨sigma, hsigma_pos, ?_⟩
  filter_upwards [hgap] with C hgapC
  exact hgapC Unit.unit

/--
Literal-source closure of Appendix Proposition `lt-approx-F2`.

The appendix obtains its factor comparison from the preceding sorted-suffix
cutoff divergence and its `sigma / C` tail estimate.  Here those two facts are
derived from literal iid demand and clearing.  We retain a factor-two slack in
the tail scale, which turns the atom-safe non-strict failure-ratio estimate
into the strict factor inequality required by the finite-product argument.
-/
theorem theorem2_literalSource_approxF2_eventually_of_longTailed
    {StudentTypeSeq : ℕ → Type u} [∀ C, MeasurableSpace (StudentTypeSeq C)]
    {OutcomeSeq : ℕ → Type v} [∀ C, MeasurableSpace (OutcomeSeq C)]
    {GlobalCollegeSeq : ℕ → Type w} [∀ C, Fintype (GlobalCollegeSeq C)]
    (CutoffSeq : ℕ → Type x)
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {totalSupply epsilon vLow vHigh : ℝ}
    (hepsilon_pos : 0 < epsilon) (hepsilon_lt_one : epsilon < 1)
    (hv : vLow < vHigh) (htotalSupply_lt_one : totalSupply < 1)
    (data : ∀ C : ℕ,
      PG24LiteralSourceStableData C noiseLaw eta totalSupply
        (StudentTypeSeq C) (OutcomeSeq C) (GlobalCollegeSeq C) (CutoffSeq C))
    (hsorted :
      ∀ C : ℕ, ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
        ((data C).toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
          ((data C).toExtendedCoalitionSourceStableInstance.localCutoff j)) :
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ᶠ C : ℕ in atTop,
        cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vHigh
            ((data C).toExtendedCoalitionSourceStableInstance.localCutoff) -
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vLow
            ((data C).toExtendedCoalitionSourceStableInstance.localCutoff) <
          1 - Real.exp (-(2 * epsilon * sigma)) := by
  rcases theorem2_literalSource_large_firm_tail_bound_eventually
      CutoffSeq noiseLaw eta hlong hepsilon_pos htotalSupply_lt_one data hsorted with
    ⟨sigma0, hsigma0_pos, htail⟩
  let active : ∀ C : ℕ, Unit → Finset (Fin (C + 1)) :=
    fun C _ => indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C
  let cutoff : ∀ C : ℕ, Unit → Fin (C + 1) → ℝ :=
    fun C _ => (data C).toExtendedCoalitionSourceStableInstance.localCutoff
  have hcutoff_atTop :
      ∀ B : ℝ, ∀ᶠ C : ℕ in atTop,
        ∀ a : Unit, ∀ c ∈ active C a, B ≤ cutoff C a c := by
    intro B
    filter_upwards
      [theorem2_literalSource_unbounded_cutoffs_eventually
        CutoffSeq noiseLaw eta hlong hepsilon_pos htotalSupply_lt_one data hsorted B]
      with C hfloor a c hc
    exact (hfloor c (by simpa [active] using hc)).le
  have htail_succ :
      ∀ᶠ C : ℕ in atTop,
        ∀ a : Unit, ∀ c ∈ active C a,
          AppliedModelingLib.Probability.upperTailMass noiseLaw
              (cutoff C a c - vHigh) ≤
            (2 * sigma0) / ((C + 1 : ℕ) : ℝ) := by
    filter_upwards [htail, Filter.eventually_atTop.2 ⟨1, fun C hC => hC⟩] with
      C htailC hC a c hc
    have hC_pos : 0 < (C : ℝ) := by
      exact_mod_cast (show 0 < C by omega)
    have hsucc_pos : 0 < ((C + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos C
    have hC_one : (1 : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast hC
    have hsucc_le : ((C + 1 : ℕ) : ℝ) ≤ 2 * (C : ℝ) := by
      norm_num [Nat.cast_add, Nat.cast_one]
      linarith
    have hscale : sigma0 / (C : ℝ) ≤ (2 * sigma0) / ((C + 1 : ℕ) : ℝ) := by
      apply (div_le_div_iff₀ hC_pos hsucc_pos).mpr
      calc
        sigma0 * ((C + 1 : ℕ) : ℝ) ≤ sigma0 * (2 * (C : ℝ)) :=
          mul_le_mul_of_nonneg_left hsucc_le hsigma0_pos.le
        _ = (2 * sigma0) * (C : ℝ) := by ring
    exact (htailC c (by simpa [active] using hc)).trans hscale
  have hratio :=
    theorem2_eventually_largeFailureRatio_strict_of_longTailed_unboundedCutoffGeometry
      (Admissible := fun _ : ℕ => Unit) (large := active) (cutoff := cutoff)
      noiseLaw hlong hv hepsilon_pos hepsilon_lt_one.le (by positivity)
      hcutoff_atTop htail_succ
  have hratio_scaled :
      ∀ᶠ C : ℕ in atTop,
        ∀ c ∈ active C Unit.unit,
          Real.exp (-(2 * epsilon * (4 * sigma0) / ((C + 1 : ℕ) : ℝ))) <
              (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
                (cutoff C Unit.unit c - vHigh)) /
                (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
                  (cutoff C Unit.unit c - vLow)) ∧
            0 < 1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
              (cutoff C Unit.unit c - vLow) ∧
            1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
              (cutoff C Unit.unit c - vLow) ≤ 1 := by
    filter_upwards [hratio] with C hratioC c hc
    refine ⟨?_, (hratioC Unit.unit c hc).2.1, (hratioC Unit.unit c hc).2.2⟩
    convert (hratioC Unit.unit c hc).1 using 1 <;> ring
  have hactive :
      ∀ᶠ C : ℕ in atTop, (active C Unit.unit).Nonempty :=
    Filter.Eventually.of_forall fun C => by
      let k := epsilonFloorSplitIndex epsilon C
      have hk : k < C + 1 :=
        epsilonFloorSplitIndex_lt_succ epsilon C hepsilon_pos.le hepsilon_lt_one
      refine ⟨⟨k, hk⟩, ?_⟩
      simp [active, indexSuffixLarge, k]
  have hproduct :=
    theorem2_independentAffordanceProbability_difference_eventually_lt_exp_error
      (active := fun C => active C Unit.unit)
      (qLow := fun C c =>
        AppliedModelingLib.Probability.upperTailMass noiseLaw (cutoff C Unit.unit c - vLow))
      (qHigh := fun C c =>
        AppliedModelingLib.Probability.upperTailMass noiseLaw (cutoff C Unit.unit c - vHigh))
      (epsilon := epsilon) (sigma := 4 * sigma0)
      hepsilon_pos (by positivity) hactive
      (by
        filter_upwards [hratio_scaled] with C hratioC c hc
        simpa [cutoff] using (hratioC c hc).1)
      (by
        filter_upwards [hratio_scaled] with C hratioC c hc
        simpa [cutoff] using (hratioC c hc).2.1)
      (by
        filter_upwards [hratio_scaled] with C hratioC c hc
        simpa [cutoff] using (hratioC c hc).2.2)
  refine ⟨4 * sigma0, by positivity, ?_⟩
  filter_upwards [hproduct] with C hproductC
  rw [cutoffAffordanceProbability_iidProduct_eq_independentAffordanceProbability_upperTailMass,
    cutoffAffordanceProbability_iidProduct_eq_independentAffordanceProbability_upperTailMass]
  simpa [active, cutoff] using hproductC

/--
Uniform literal-source form of Appendix Proposition `lt-approx-F2`.

The source proposition ranges over every stable matching once the market is
large enough.  Accordingly, the capacity scale is selected before an
admissible source instance is supplied below.  Sorted cutoffs identify the
source's `F2` suffix inside the uniform low-cutoff-count certificate; the
uniform iid product estimate then proves the desired affordance gap.  A
factor-two enlargement of the final witness turns its non-strict estimate into
the source's strict displayed conclusion.
-/
theorem theorem2_literalSource_approxF2_uniform_eventually_of_longTailed
    {StudentTypeSeq : ℕ → Type u} [∀ C, MeasurableSpace (StudentTypeSeq C)]
    {OutcomeSeq : ℕ → Type v} [∀ C, MeasurableSpace (OutcomeSeq C)]
    {GlobalCollegeSeq : ℕ → Type w} [∀ C, Fintype (GlobalCollegeSeq C)]
    {Admissible : ℕ → Type v} (CutoffSeq : ℕ → Type x)
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {totalSupply epsilon vLow vHigh : ℝ}
    (hepsilon_pos : 0 < epsilon) (hepsilon_lt_one : epsilon < 1)
    (hv : vLow < vHigh) (htotalSupply_lt_one : totalSupply < 1)
    (data : ∀ C : ℕ, Admissible C →
      PG24LiteralSourceStableData C noiseLaw eta totalSupply
        (StudentTypeSeq C) (OutcomeSeq C) (GlobalCollegeSeq C) (CutoffSeq C))
    (hsorted :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
          ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
            ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff j)) :
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vHigh
            ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff) -
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vLow
            ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff) <
          1 - Real.exp (-(2 * epsilon * sigma)) := by
  rcases
      PG24ExtendedCoalitionSourceStableInstance.exists_eventually_theorem4_source_instance_low_cutoff_count_of_longTailed
        noiseLaw eta hlong (tol := 2 * epsilon) (vHigh := vHigh)
        (by linarith) htotalSupply_lt_one with
    ⟨sigma0, _valueFloor, hsigma0_pos, _hvalueFloor_lt, hcount⟩
  let active : ∀ C : ℕ, Admissible C → Finset (Fin (C + 1)) :=
    fun C _ => indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C
  let cutoff : ∀ C : ℕ, Admissible C → Fin (C + 1) → ℝ :=
    fun C a => (data C a).toExtendedCoalitionSourceStableInstance.localCutoff
  have hsplit : (2 * epsilon) / 2 = epsilon := by ring
  have hquantile :
      ∀ᶠ C : ℕ in atTop,
        AppliedModelingLib.Probability.upperTailMass noiseLaw
            (theorem4HighTailQuantile noiseLaw sigma0 C) ≤
          sigma0 / ((C + 1 : ℕ) : ℝ) :=
    theorem4HighTailQuantile_upperTailMass_le_eventually noiseLaw hsigma0_pos
  have htail :
      ∀ᶠ C : ℕ in atTop,
        ∀ a : Admissible C, ∀ c ∈ active C a,
          AppliedModelingLib.Probability.upperTailMass noiseLaw
              (cutoff C a c - vHigh) ≤
            sigma0 / ((C + 1 : ℕ) : ℝ) := by
    filter_upwards [hcount, hsorted, hquantile] with
      C hcountC hsortedC hquantileC a c hc
    have hfloor :
        vHigh + theorem4HighTailQuantile noiseLaw sigma0 C ≤ cutoff C a c := by
      apply suffix_floor_of_sorted_lowCutoffIndexSet_card_le (hsortedC a)
      · simpa [cutoff, hsplit] using
          (hcountC (StudentTypeSeq C) (OutcomeSeq C) (GlobalCollegeSeq C)
            (CutoffSeq C)
            ((data C a).toExtendedCoalitionSourceStableInstance))
      · simpa [active] using (Finset.mem_filter.mp hc).2
    calc
      AppliedModelingLib.Probability.upperTailMass noiseLaw (cutoff C a c - vHigh) ≤
          AppliedModelingLib.Probability.upperTailMass noiseLaw
            (theorem4HighTailQuantile noiseLaw sigma0 C) :=
        AppliedModelingLib.Probability.upperTailMass_antitone noiseLaw (by linarith)
      _ ≤ sigma0 / ((C + 1 : ℕ) : ℝ) := hquantileC
  have hgap :=
    independentAffordanceProbability_difference_uniform_eventually_le_exp_error_of_upperTailMass_longTailed_highCrossingBound
      (Admissible := Admissible) (active := active) (cutoff := cutoff)
      noiseLaw hlong hv hepsilon_pos hepsilon_lt_one.le hsigma0_pos.le htail
  refine ⟨2 * sigma0, by positivity, ?_⟩
  filter_upwards [hgap] with C hgapC a
  have hexp :
      Real.exp (-(2 * epsilon * (2 * sigma0))) <
        Real.exp (-(2 * epsilon * sigma0)) :=
    Real.exp_lt_exp.mpr (by nlinarith [hepsilon_pos, hsigma0_pos])
  have hstrict :
      1 - Real.exp (-(2 * epsilon * sigma0)) <
        1 - Real.exp (-(2 * epsilon * (2 * sigma0))) := by
    linarith
  rw [cutoffAffordanceProbability_iidProduct_eq_independentAffordanceProbability_upperTailMass,
    cutoffAffordanceProbability_iidProduct_eq_independentAffordanceProbability_upperTailMass]
  exact lt_of_le_of_lt (by simpa [active, cutoff] using hgapC a) (by
    convert hstrict using 1 <;> ring)

/--
Uniform literal-source form of Appendix Proposition `lt-large-firms`.

The two endpoint inequalities are separate source-model consequences: the
low endpoint comes from the clearing integral and the high endpoint from the
large-block capacity calculation.  This theorem keeps them as such and uses
the preceding uniform `lt-approx-F2` bridge only for the intervening product
gap.  Monotonicity in the value argument is supplied by the iid
cutoff-affordance definition itself.
-/
theorem theorem2_literalSource_largeFirms_uniform_eventually_of_endpoints
    {StudentTypeSeq : ℕ → Type u} [∀ C, MeasurableSpace (StudentTypeSeq C)]
    {OutcomeSeq : ℕ → Type v} [∀ C, MeasurableSpace (OutcomeSeq C)]
    {GlobalCollegeSeq : ℕ → Type w} [∀ C, Fintype (GlobalCollegeSeq C)]
    {Admissible : ℕ → Type v} (CutoffSeq : ℕ → Type x)
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {totalSupply alpha epsilon vLow vHigh : ℝ}
    (hepsilon_pos : 0 < epsilon) (hepsilon_lt_one : epsilon < 1)
    (hv : vLow < vHigh) (htotalSupply_lt_one : totalSupply < 1)
    (data : ∀ C : ℕ, Admissible C →
      PG24LiteralSourceStableData C noiseLaw eta totalSupply
        (StudentTypeSeq C) (OutcomeSeq C) (GlobalCollegeSeq C) (CutoffSeq C))
    (hsorted :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
          ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
            ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff j))
    (hlow_endpoint :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vLow
            ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff) ≤
          totalSupply + epsilon)
    (hhigh_endpoint :
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        totalSupply - (1 + alpha) * epsilon ≤
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vHigh
            ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff)) :
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C, ∀ value : ℝ,
        vLow < value → value < vHigh →
          totalSupply - (1 + alpha) * epsilon -
              (1 - Real.exp (-(2 * epsilon * sigma))) <
            cutoffAffordanceProbability
              (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
              (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) value
              ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff) ∧
          cutoffAffordanceProbability
              (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
              (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) value
              ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff) <
            totalSupply + epsilon +
              (1 - Real.exp (-(2 * epsilon * sigma))) := by
  rcases theorem2_literalSource_approxF2_uniform_eventually_of_longTailed
      CutoffSeq noiseLaw eta hlong hepsilon_pos hepsilon_lt_one hv
      htotalSupply_lt_one data hsorted with
    ⟨sigma, hsigma_pos, hgap⟩
  refine ⟨sigma, hsigma_pos, ?_⟩
  filter_upwards [hlow_endpoint, hhigh_endpoint, hgap] with
    C hlowC hhighC hgapC a value hvalue_low hvalue_high
  have hmono_low :
      cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vLow
          ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff) ≤
        cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) value
          ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff) :=
    cutoffAffordanceProbability_mono_value
      (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)) hvalue_low.le
  have hmono_high :
      cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) value
          ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff) ≤
        cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) vHigh
          ((data C a).toExtendedCoalitionSourceStableInstance.localCutoff) :=
    cutoffAffordanceProbability_mono_value
      (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)) hvalue_high.le
  constructor <;> nlinarith [hlowC a, hhighC a, hgapC a]

end

end PG24NoisyMatchingMarkets

end

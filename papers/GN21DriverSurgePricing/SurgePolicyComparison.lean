import GN21DriverSurgePricing.MainTheorems

/-!
# Surge-state accept-all comparison

The accept-all bounds in Lemma 9 control the native structured kernel even
when the current surge policy has zero accepted mass. The upper-endpoint
argument uses the affine static margin on the whole interval between the
switch rate and the accept-all exit weight, rather than dividing by the
current excess exit weight.
-/

namespace GN21DriverSurgePricing.SurgePolicyComparison

noncomputable section

open MeasureTheory

/-- Every structured CTMC price satisfies the source's linear-growth
requirement on positive trip lengths, including signed additive coefficients. -/
theorem structured_price_linear_growth_bound
    (m z switchIJ switchJI : ℝ) (hswitch : 0 < switchIJ)
    (hsum : 0 < switchIJ + switchJI) :
    ∃ c : ℝ, ∀ τ : ℝ, 0 < τ →
      ctmcStructuredSurgePrice m z switchIJ switchJI τ / τ ≤ c := by
  refine ⟨|m| + |z| * switchIJ, ?_⟩
  intro τ hτ
  have hq := paper_lemma2_switch_probability_nonneg switchIJ switchJI τ
    hswitch.le hsum hτ.le
  have hq_upper := (paper_remark4_switch_probability_lt_rate_mul_time
    switchIJ switchJI τ hswitch hsum hτ).le
  have hm := mul_le_mul_of_nonneg_right (le_abs_self m) hτ.le
  have hz := mul_le_mul_of_nonneg_right (le_abs_self z) hq
  have hbound := mul_le_mul_of_nonneg_left hq_upper (abs_nonneg z)
  apply (div_le_iff₀ hτ).2
  unfold ctmcStructuredSurgePrice structuredSurgePrice
  nlinarith only [hm, hz, hbound]

/-- Lemma 9's accept-all upper bound makes its affine static margin positive
throughout the closed interval of current exit weights. -/
theorem lemma9_static_margin_pos_of_acceptAll_upper
    (ratio T Q Qcurrent Qall switchRate : ℝ)
    (hT : 0 ≤ T) (hQ : 0 < Q) (hswitch : 0 < switchRate)
    (hcurrent : switchRate ≤ Qcurrent) (hcurrent_all : Qcurrent ≤ Qall)
    (hall : switchRate < Qall)
    (hupper : ratio < lemma9StructuredUpperFromExitWeight T Q Qall switchRate) :
    0 < Qcurrent * T + Q - ratio * (Q * (Qcurrent - switchRate)) := by
  have hden : 0 < Q * (Qall - switchRate) :=
    mul_pos hQ (sub_pos.mpr hall)
  have hbar : 0 < Qall * T + Q - ratio * (Q * (Qall - switchRate)) := by
    unfold lemma9StructuredUpperFromExitWeight at hupper
    have h := (lt_div_iff₀ hden).mp hupper
    linarith
  by_cases hslope : 0 ≤ T - ratio * Q
  · have hbase : 0 < switchRate * T + Q :=
      add_pos_of_nonneg_of_pos (mul_nonneg hswitch.le hT) hQ
    have hstep : 0 ≤ (Qcurrent - switchRate) * (T - ratio * Q) :=
      mul_nonneg (sub_nonneg.mpr hcurrent) hslope
    nlinarith only [hbase, hstep]
  · have hstep : 0 ≤ (Qcurrent - Qall) * (T - ratio * Q) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hcurrent_all)
        (le_of_not_ge hslope)
    nlinarith only [hbar, hstep]

/-- The native structured surge kernel is positive under the accept-all
Lemma 9 bounds. Only the weak current exit-weight bound is required. -/
theorem structured_kernel_pos_of_acceptAll_bounds
    (ratio u T1 Q1 T2 Q2 Tall Qall switch21 switch12 m R1 z : ℝ)
    (hbounds : lemma9StructuredBounds ratio T1 Q1 Tall Qall switch21)
    (hz : z = ratio * (m - R1)) (hmR : 0 < m - R1)
    (hR1 : 0 ≤ R1) (hT1 : 0 ≤ T1) (hQ1 : 0 < Q1)
    (hswitch : 0 < switch21) (hsum : 0 < switch21 + switch12)
    (hu : 0 < u) (hQ2 : switch21 ≤ Q2) (hQ2_all : Q2 ≤ Qall)
    (hall : switch21 < Qall)
    (hgap : 0 ≤ switch21 * T2 - Q2)
    (hgap_all : switch21 * T2 - Q2 ≤ switch21 * Tall - Qall) :
    0 < gn21StructuredDerivativeSignKernel
      (gn21SwitchProb switch21 switch12 u) u m z switch21 Q2 Q1 T2 T1 R1 := by
  have hmargin := lemma9_static_margin_pos_of_acceptAll_upper
    ratio T1 Q1 Q2 Qall switch21 hT1 hQ1 hswitch hQ2 hQ2_all hall
    (by simpa [lemma9StructuredUpper_eq_upperFromExitWeight] using hbounds.2)
  have hstatic_eq : gn21StructuredDerivativeStaticTerm m z switch21 Q2 Q1 T1 R1 =
      (m - R1) * (Q2 * T1 + Q1 - ratio * (Q1 * (Q2 - switch21))) +
        Q1 * R1 := by
    unfold gn21StructuredDerivativeStaticTerm
    rw [hz]
    ring
  have hstatic : 0 < gn21StructuredDerivativeStaticTerm m z switch21 Q2 Q1 T1 R1 := by
    rw [hstatic_eq]
    exact add_pos_of_pos_of_nonneg (mul_pos hmR hmargin) (mul_nonneg hQ1.le hR1)
  have hmono := lemma9StructuredLowerFromGap_mono T1 Q1
    (switch21 * T2 - Q2) (switch21 * Tall - Qall) switch21
    hT1 hQ1 hswitch hgap hgap_all
  have hlower : lemma9StructuredLowerFromGap T1 Q1
      (switch21 * T2 - Q2) switch21 < ratio := by
    apply lt_of_le_of_lt hmono
    simpa [lemma9StructuredLower_eq_lowerFromGap] using hbounds.1
  have hB : 0 < Q1 + T1 * switch21 :=
    add_pos_of_pos_of_nonneg hQ1 (mul_nonneg hT1 hswitch.le)
  have hden : 0 < Q1 * (switch21 * T2 - Q2) +
      switch21 * (Q1 + T1 * switch21) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hQ1.le hgap) (mul_pos hswitch hB)
  have hlinear := lemma9StructuredLinearEndpoint_pos_of_lower_bound
    ratio T1 Q1 T2 Q2 switch21 m R1 z hlower hz hmR hR1 hB.le hden
  exact paper_remark2_structured_derivative_kernel_pos_of_ctmc_switch_and_tail
    u m z switch21 switch12 Q2 Q1 T2 T1 R1 hswitch hsum hu hstatic hlinear

/-- Measured feasible surge policies supply all weak-current and monotone
aggregate conditions, including the empty policy. Positive mass is required
only of the accept-all carrier used in the source bounds. -/
theorem measured_structured_kernel_pos_of_acceptAll_bounds
    (μ : Measure ℝ) (arrival switch21 switch12 ratio m R1 z T1 Q1 : ℝ)
    (σ : Set ℝ)
    (harrival : 0 < arrival) (hswitch : 0 < switch21)
    (hsum : 0 < switch21 + switch12)
    (hmR : 0 < m - R1) (hR1 : 0 ≤ R1) (hT1 : 0 ≤ T1) (hQ1 : 0 < Q1)
    (hz : z = ratio * (m - R1))
    (hσ_meas : MeasurableSet σ) (hσ_subset : σ ⊆ acceptAllPolicy)
    (htime_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ)
    (hmass_all : 0 < μ acceptAllPolicy)
    (hbounds : lemma9StructuredBounds ratio T1 Q1
      (gn21ScaledStateTime μ arrival acceptAllPolicy)
      (gn21ExitWeightIntegral μ arrival switch21 switch12 acceptAllPolicy) switch21) :
    ∀ u : ℝ, 0 < u →
      0 < gn21StructuredDerivativeSignKernel
        (gn21SwitchProb switch21 switch12 u) u m z switch21
        (gn21ExitWeightIntegral μ arrival switch21 switch12 σ) Q1
        (gn21ScaledStateTime μ arrival σ) T1 R1 := by
  have ht := htime_all.mono_set hσ_subset
  have hq_all := integrableOn_gn21SwitchProb_of_time_integrable
    μ switch21 switch12 acceptAllPolicy hswitch.le hsum (fun _ h => h)
    measurableSet_acceptAllPolicy htime_all
  have hq := hq_all.mono_set hσ_subset
  have hQ := gn21ExitWeightIntegral_ge_switch_of_nonneg
    μ arrival switch21 switch12 σ harrival.le hswitch.le hsum hσ_meas hσ_subset
  have hQall := paper_remark4_exit_weight_integral_le_acceptAll
    μ arrival switch21 switch12 σ harrival.le hswitch.le hsum hq_all hσ_subset
  have hstrict_all := paper_remark4_exit_weight_gt_switch_of_positive_measure
    μ arrival switch21 switch12 acceptAllPolicy harrival hswitch hsum
    measurableSet_acceptAllPolicy (fun _ h => h) hq_all hmass_all
  have hgap : 0 ≤ switch21 * gn21ScaledStateTime μ arrival σ -
      gn21ExitWeightIntegral μ arrival switch21 switch12 σ := by
    rw [paper_remark4_scaled_time_minus_exit_weight_eq_integral
      μ arrival switch21 switch12 σ ht hq]
    exact paper_remark4_scaled_time_minus_exit_weight_nonneg
      μ arrival switch21 switch12 σ harrival.le hswitch.le hsum hσ_meas hσ_subset
  have hgap_all := paper_remark4_scaled_time_minus_exit_weight_measured_le_acceptAll
    μ arrival switch21 switch12 σ harrival.le hswitch.le hsum ht hq
    htime_all hq_all hσ_subset
  intro u hu
  exact structured_kernel_pos_of_acceptAll_bounds ratio u T1 Q1
    (gn21ScaledStateTime μ arrival σ)
    (gn21ExitWeightIntegral μ arrival switch21 switch12 σ)
    (gn21ScaledStateTime μ arrival acceptAllPolicy)
    (gn21ExitWeightIntegral μ arrival switch21 switch12 acceptAllPolicy)
    switch21 switch12 m R1 z hbounds hz hmR hR1 hT1 hQ1 hswitch hsum hu
    hQ hQall hstrict_all hgap hgap_all

/-- A trip's payment after charging elapsed time at rate `g` and crediting
the expected change of a two-state continuation value. -/
def continuationNetPayment (w : ℝ → ℝ) (g v switchIJ switchJI τ : ℝ) : ℝ :=
  w τ - g * τ + v * gn21SwitchProb switchIJ switchJI τ

/-- Scaled state accounting at a fixed average earning rate and continuation
value. Opposite continuation values cancel in the two-state numerator. -/
def continuationResidual
    (μ : Measure ℝ) (arrival switchIJ switchJI : ℝ) (w : ℝ → ℝ)
    (σ : Set ℝ) (g v : ℝ) : ℝ :=
  gn21ScaledStateEarning μ arrival w σ - g * gn21ScaledStateTime μ arrival σ +
    v * gn21ExitWeightIntegral μ arrival switchIJ switchJI σ

/-- Rejecting trips subtracts their integrated continuation-adjusted payment
from the scaled state residual. -/
theorem continuationResidual_acceptAll_eq_add_complement
    (μ : Measure ℝ) (arrival switchIJ switchJI g v : ℝ)
    (w : ℝ → ℝ) (σ : Set ℝ)
    (hσ_meas : MeasurableSet σ) (hσ_subset : σ ⊆ acceptAllPolicy)
    (ht_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ)
    (hq_all : IntegrableOn (fun τ : ℝ => gn21SwitchProb switchIJ switchJI τ)
      acceptAllPolicy μ)
    (hw_all : IntegrableOn w acceptAllPolicy μ) :
    continuationResidual μ arrival switchIJ switchJI w acceptAllPolicy g v =
      continuationResidual μ arrival switchIJ switchJI w σ g v +
        arrival * ∫ τ in acceptAllPolicy \ σ,
          continuationNetPayment w g v switchIJ switchJI τ ∂μ := by
  let rejected := acceptAllPolicy \ σ
  have hrej_meas : MeasurableSet rejected := measurableSet_acceptAllPolicy.diff hσ_meas
  have hdisjoint : Disjoint σ rejected := by
    rw [Set.disjoint_left]
    exact fun _ hσ hrej => hrej.2 hσ
  have ht := ht_all.mono_set hσ_subset
  have hq := hq_all.mono_set hσ_subset
  have hw := hw_all.mono_set hσ_subset
  have htr := ht_all.mono_set (Set.diff_subset : rejected ⊆ acceptAllPolicy)
  have hqr := hq_all.mono_set (Set.diff_subset : rejected ⊆ acceptAllPolicy)
  have hwr := hw_all.mono_set (Set.diff_subset : rejected ⊆ acceptAllPolicy)
  have hT := gn21ScaledStateTime_union μ arrival σ rejected hdisjoint hrej_meas ht htr
  have hQ := gn21ExitWeightIntegral_union μ arrival switchIJ switchJI σ rejected
    hdisjoint hrej_meas hq hqr
  have hW := gn21ScaledStateEarning_union μ arrival w σ rejected
    hdisjoint hrej_meas hw hwr
  rw [union_acceptAll_diff_of_subset hσ_subset] at hT hQ hW
  have hnet : ∫ τ in rejected, continuationNetPayment w g v switchIJ switchJI τ ∂μ =
      (∫ τ in rejected, w τ ∂μ) - g * (∫ τ in rejected, τ ∂μ) +
        v * (∫ τ in rejected, gn21SwitchProb switchIJ switchJI τ ∂μ) := by
    unfold continuationNetPayment
    have hadd : (∫ τ in rejected, (w τ - g * τ) +
        v * gn21SwitchProb switchIJ switchJI τ ∂μ) =
        (∫ τ in rejected, w τ - g * τ ∂μ) +
          ∫ τ in rejected, v * gn21SwitchProb switchIJ switchJI τ ∂μ := by
      simpa only [Pi.add_apply, Pi.sub_apply] using
        integral_add (μ := μ.restrict rejected)
          (f := w - fun τ : ℝ => g * τ)
          (g := fun τ : ℝ => v * gn21SwitchProb switchIJ switchJI τ)
          (hwr.sub (htr.const_mul g)) (hqr.const_mul v)
    have hsub : (∫ τ in rejected, w τ - g * τ ∂μ) =
        (∫ τ in rejected, w τ ∂μ) - ∫ τ in rejected, g * τ ∂μ := by
      simpa only [Pi.sub_apply] using
        integral_sub (μ := μ.restrict rejected)
          (f := w) (g := fun τ : ℝ => g * τ) hwr (htr.const_mul g)
    rw [hadd, hsub, integral_const_mul, integral_const_mul]
  unfold continuationResidual
  rw [hT, hQ, hW, hnet]
  ring

/-- Strictly positive continuation-adjusted payments and zero accept-all
residual give weak dominance, strictly so for a positive rejected mass. -/
theorem continuationResidual_nonpos_and_strict_of_net_pos
    (μ : Measure ℝ) (arrival switchIJ switchJI g v : ℝ)
    (w : ℝ → ℝ) (σ : Set ℝ)
    (harrival : 0 < arrival)
    (hσ_meas : MeasurableSet σ) (hσ_subset : σ ⊆ acceptAllPolicy)
    (ht_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ)
    (hq_all : IntegrableOn (fun τ : ℝ => gn21SwitchProb switchIJ switchJI τ)
      acceptAllPolicy μ)
    (hw_all : IntegrableOn w acceptAllPolicy μ)
    (hzero : continuationResidual μ arrival switchIJ switchJI w acceptAllPolicy g v = 0)
    (hnet_pos : ∀ τ : ℝ, 0 < τ →
      0 < continuationNetPayment w g v switchIJ switchJI τ) :
    continuationResidual μ arrival switchIJ switchJI w σ g v ≤ 0 ∧
      (0 < μ (acceptAllPolicy \ σ) →
        continuationResidual μ arrival switchIJ switchJI w σ g v < 0) := by
  let rejected := acceptAllPolicy \ σ
  let net := fun τ : ℝ => continuationNetPayment w g v switchIJ switchJI τ
  have hrej_meas : MeasurableSet rejected := measurableSet_acceptAllPolicy.diff hσ_meas
  have hpos : ∀ τ ∈ rejected, 0 < net τ := fun τ hτ => hnet_pos τ hτ.1
  have heq := continuationResidual_acceptAll_eq_add_complement
    μ arrival switchIJ switchJI g v w σ hσ_meas hσ_subset ht_all hq_all hw_all
  rw [hzero] at heq
  have hint_nonneg : 0 ≤ ∫ τ in rejected, net τ ∂μ :=
    setIntegral_nonneg hrej_meas (fun τ hτ => (hpos τ hτ).le)
  have hscaled_nonneg := mul_nonneg harrival.le hint_nonneg
  refine ⟨by linarith, ?_⟩
  intro hmass
  have htr := ht_all.mono_set (Set.diff_subset : rejected ⊆ acceptAllPolicy)
  have hqr := hq_all.mono_set (Set.diff_subset : rejected ⊆ acceptAllPolicy)
  have hwr := hw_all.mono_set (Set.diff_subset : rejected ⊆ acceptAllPolicy)
  have hnet_int : IntegrableOn net rejected μ :=
    (hwr.sub (htr.const_mul g)).add (hqr.const_mul v)
  have hnonneg : 0 ≤ᵐ[μ.restrict rejected] net :=
    (ae_restrict_iff' hrej_meas).2
      (Filter.Eventually.of_forall (fun τ hτ => (hpos τ hτ).le))
  have hsupport := measure_support_inter_pos_of_pos_on μ net rejected hmass hpos
  have hint_pos : 0 < ∫ τ in rejected, net τ ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hnet_int).2 hsupport
  have hscaled_pos := mul_pos harrival hint_pos
  linarith

/-- A fixed pair of continuation-adjusted strictly positive prices makes
accept-all uniquely optimal up to null changes for the native aggregate
reward. The comparison includes null current policies. -/
theorem aggregate_acceptAll_comparison_of_continuation_net_pos
    (μI μJ : Measure ℝ) (arrivalI arrivalJ switchIJ switchJI g v : ℝ)
    (wI wJ : ℝ → ℝ) (σI σJ : Set ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hσI_meas : MeasurableSet σI) (hσI_subset : σI ⊆ acceptAllPolicy)
    (hσJ_meas : MeasurableSet σJ) (hσJ_subset : σJ ⊆ acceptAllPolicy)
    (htI : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μJ)
    (hwI : IntegrableOn wI acceptAllPolicy μI) (hwJ : IntegrableOn wJ acceptAllPolicy μJ)
    (hzeroI : continuationResidual μI arrivalI switchIJ switchJI wI acceptAllPolicy g v = 0)
    (hzeroJ : continuationResidual μJ arrivalJ switchJI switchIJ wJ acceptAllPolicy g (-v) = 0)
    (hnetI : ∀ τ : ℝ, 0 < τ → 0 < continuationNetPayment wI g v switchIJ switchJI τ)
    (hnetJ : ∀ τ : ℝ, 0 < τ → 0 < continuationNetPayment wJ g (-v) switchJI switchIJ τ) :
    gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ ≤ g ∧
      ((0 < μI (acceptAllPolicy \ σI) ∨ 0 < μJ (acceptAllPolicy \ σJ)) →
        gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ < g) := by
  have hsum : 0 < switchIJ + switchJI := add_pos hswitchIJ hswitchJI
  have hsumJ : 0 < switchJI + switchIJ := add_pos hswitchJI hswitchIJ
  have hqI := integrableOn_gn21SwitchProb_of_time_integrable μI switchIJ switchJI
    acceptAllPolicy hswitchIJ.le hsum (fun _ h => h) measurableSet_acceptAllPolicy htI
  have hqJ := integrableOn_gn21SwitchProb_of_time_integrable μJ switchJI switchIJ
    acceptAllPolicy hswitchJI.le hsumJ (fun _ h => h) measurableSet_acceptAllPolicy htJ
  have hresI := continuationResidual_nonpos_and_strict_of_net_pos
    μI arrivalI switchIJ switchJI g v wI σI harrivalI hσI_meas hσI_subset htI hqI hwI hzeroI hnetI
  have hresJ := continuationResidual_nonpos_and_strict_of_net_pos
    μJ arrivalJ switchJI switchIJ g (-v) wJ σJ harrivalJ hσJ_meas hσJ_subset htJ hqJ hwJ hzeroJ hnetJ
  let QI := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI
  let QJ := gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ
  let TI := gn21ScaledStateTime μI arrivalI σI
  let TJ := gn21ScaledStateTime μJ arrivalJ σJ
  let WI := gn21ScaledStateEarning μI arrivalI wI σI
  let WJ := gn21ScaledStateEarning μJ arrivalJ wJ σJ
  have hQI : 0 < QI := gn21ExitWeightIntegral_pos_of_switch_pos
    μI arrivalI switchIJ switchJI σI harrivalI.le hswitchIJ hsum hσI_meas hσI_subset
  have hQJ : 0 < QJ := gn21ExitWeightIntegral_pos_of_switch_pos
    μJ arrivalJ switchJI switchIJ σJ harrivalJ.le hswitchJI hsumJ hσJ_meas hσJ_subset
  have hTI : 0 < TI := gn21ScaledStateTime_pos_of_nonneg μI arrivalI σI harrivalI.le hσI_meas hσI_subset
  have hTJ : 0 < TJ := gn21ScaledStateTime_pos_of_nonneg μJ arrivalJ σJ harrivalJ.le hσJ_meas hσJ_subset
  have hden := gn21AggregateDenominator_pos_of_pos QI QJ TI TJ hQI hQJ hTI hTJ
  have hidentity : QI * WJ + QJ * WI - g * (QI * TJ + QJ * TI) =
      QJ * continuationResidual μI arrivalI switchIJ switchJI wI σI g v +
        QI * continuationResidual μJ arrivalJ switchJI switchIJ wJ σJ g (-v) := by
    dsimp [QI, QJ, TI, TJ, WI, WJ, continuationResidual]
    ring
  have hI_nonpos := mul_nonpos_of_nonneg_of_nonpos hQJ.le hresI.1
  have hJ_nonpos := mul_nonpos_of_nonneg_of_nonpos hQI.le hresJ.1
  change (QI * WJ + QJ * WI) / (QI * TJ + QJ * TI) ≤ g ∧
    ((0 < μI (acceptAllPolicy \ σI) ∨ 0 < μJ (acceptAllPolicy \ σJ)) →
      (QI * WJ + QJ * WI) / (QI * TJ + QJ * TI) < g)
  refine ⟨(div_le_iff₀ hden).2 (by linarith), ?_⟩
  intro hrejected
  apply (div_lt_iff₀ hden).2
  rcases hrejected with hI | hJ
  · have hstrict := mul_neg_of_pos_of_neg hQJ (hresI.2 hI)
    linarith
  · have hstrict := mul_neg_of_pos_of_neg hQI (hresJ.2 hJ)
    linarith

/-- Accept-all aggregate reward at the two prescribed state earning rates. -/
def acceptAllTargetAverage (rho R2 T1 T2 Q1 Q2 : ℝ) : ℝ :=
  gn21AggregateDynamicReward Q1 Q2 T1 T2 ((rho * R2) * T1) (R2 * T2)

/-- The accept-all continuation-value difference between surge and non-surge. -/
def acceptAllTargetContinuation (rho R2 T1 T2 Q1 Q2 : ℝ) : ℝ :=
  (R2 - rho * R2) * T1 * T2 / (Q1 * T2 + Q2 * T1)

/-- Surge multiplier when its additive coefficient equals the accept-all
continuation-value difference. -/
def surgeMultiplierFromContinuation
    (rho R2 T1 T2 Q1 Q2 switch21 : ℝ) : ℝ :=
  (R2 * T2 - acceptAllTargetContinuation rho R2 T1 T2 Q1 Q2 *
    (Q2 - switch21)) / (T2 - 1)

/-- The source's ratio condition gives one fixed structured price pair with
positive continuation-adjusted payment for every positive trip length. -/
theorem continuation_parameters_of_theorem3_ratio
    (rho R2 T1 T2 Q1 Q2 switch12 switch21 : ℝ)
    (hR2 : 0 < R2) (hrho : 0 < rho) (hrho_one : rho < 1)
    (hT1 : 0 < T1) (hT2 : 1 < T2) (hQ1 : switch12 < Q1) (hQ2 : 0 < Q2)
    (hswitch12 : 0 < switch12) (hswitch21 : 0 < switch21)
    (hgap : 0 ≤ switch12 * T1 - Q1)
    (hC : theorem3FeasibilityThresholdC T1 T2 Q1 Q2 switch12 < rho) :
    let g := acceptAllTargetAverage rho R2 T1 T2 Q1 Q2
    let v := acceptAllTargetContinuation rho R2 T1 T2 Q1 Q2
    let z1 := R2 * theorem3NonsurgeZRatio rho T1 Q1 switch12
    let m2 := surgeMultiplierFromContinuation rho R2 T1 T2 Q1 Q2 switch21
    0 < g ∧ 0 < v ∧ g < m2 ∧
      R2 * (T1 - 1) + z1 * (Q1 - switch12) = (rho * R2) * T1 ∧
      m2 * (T2 - 1) + v * (Q2 - switch21) = R2 * T2 ∧
      (rho * R2) * T1 - g * T1 + v * Q1 = 0 ∧
      R2 * T2 - g * T2 - v * Q2 = 0 ∧
      (∀ τ : ℝ, 0 < τ →
        0 < continuationNetPayment (ctmcStructuredSurgePrice R2 z1 switch12 switch21)
          g v switch12 switch21 τ) ∧
      (∀ τ : ℝ, 0 < τ →
        0 < continuationNetPayment (ctmcStructuredSurgePrice m2 v switch21 switch12)
          g (-v) switch21 switch12 τ) := by
  let g := acceptAllTargetAverage rho R2 T1 T2 Q1 Q2
  let v := acceptAllTargetContinuation rho R2 T1 T2 Q1 Q2
  let z1 := R2 * theorem3NonsurgeZRatio rho T1 Q1 switch12
  let m2 := surgeMultiplierFromContinuation rho R2 T1 T2 Q1 Q2 switch21
  let D := Q1 * T2 + Q2 * T1
  have hQ1_pos : 0 < Q1 := lt_trans hswitch12 hQ1
  have hT2_pos : 0 < T2 := lt_trans zero_lt_one hT2
  have hD : 0 < D := gn21AggregateDenominator_pos_of_pos Q1 Q2 T1 T2 hQ1_pos hQ2 hT1 hT2_pos
  have hDne : Q1 * T2 + Q2 * T1 ≠ 0 := hD.ne'
  have hg : 0 < g := by
    unfold g acceptAllTargetAverage gn21AggregateDynamicReward
    exact div_pos
      (add_pos (mul_pos hQ1_pos (mul_pos hR2 hT2_pos))
        (mul_pos hQ2 (mul_pos (mul_pos hrho hR2) hT1))) hD
  have hv : 0 < v := by
    unfold v acceptAllTargetContinuation
    have hRgap : 0 < R2 - rho * R2 := by
      nlinarith only [mul_pos hR2 (sub_pos.mpr hrho_one)]
    exact div_pos (mul_pos (mul_pos hRgap hT1) hT2_pos) hD
  have hresI : (rho * R2) * T1 - g * T1 + v * Q1 = 0 := by
    dsimp [g, v, acceptAllTargetAverage, acceptAllTargetContinuation, gn21AggregateDynamicReward]
    field_simp [hDne]
    ring
  have hresJ : R2 * T2 - g * T2 - v * Q2 = 0 := by
    dsimp [g, v, acceptAllTargetAverage, acceptAllTargetContinuation, gn21AggregateDynamicReward]
    field_simp [hDne]
    ring
  have hT2ne : T2 - 1 ≠ 0 := (sub_pos.mpr hT2).ne'
  have haccJ : m2 * (T2 - 1) + v * (Q2 - switch21) = R2 * T2 := by
    dsimp [m2, surgeMultiplierFromContinuation]
    rw [div_mul_cancel₀ _ hT2ne]
    ring
  have hm2 : g < m2 := by
    have hmul : (m2 - g) * (T2 - 1) = g + v * switch21 := by
      nlinarith only [haccJ, hresJ]
    have hright : 0 < g + v * switch21 := add_pos hg (mul_pos hv hswitch21)
    have hprod : 0 < (m2 - g) * (T2 - 1) := by rwa [hmul]
    exact sub_pos.mp (pos_of_mul_pos_left hprod (sub_pos.mpr hT2).le)
  have haccI : R2 * (T1 - 1) + z1 * (Q1 - switch12) = (rho * R2) * T1 :=
    theorem3NonsurgeZRatio_accounting rho R2 T1 Q1 switch12 (sub_pos.mpr hQ1).ne'
  have hA : 0 < T2 * switch12 + Q2 := add_pos (mul_pos hT2_pos hswitch12) hQ2
  have hden : 0 < theorem3FeasibilityDenominator T1 T2 Q1 Q2 switch12 := by
    unfold theorem3FeasibilityDenominator
    exact add_pos_of_nonneg_of_pos (mul_nonneg hQ2.le hgap) (mul_pos hswitch12 hA)
  have hbounds := lemma10StructuredBounds_of_theorem3_ratio rho T1 T2 Q1 Q2 switch12
    hC hrho_one hT1 (sub_pos.mpr hQ1) hden
  have hsum : 0 < switch12 + switch21 := add_pos hswitch12 hswitch21
  have hnetI : ∀ τ : ℝ, 0 < τ →
      0 < continuationNetPayment (ctmcStructuredSurgePrice R2 z1 switch12 switch21)
        g v switch12 switch21 τ := by
    intro τ hτ
    have hkernel := paper_lemma10_derivative_sign_kernel_pos_of_current_bounds
      (theorem3NonsurgeZRatio rho T1 Q1 switch12) τ T2 Q2 T1 Q1 switch12 switch21 R2 z1
      hbounds (by dsimp [z1]; ring) hR2 hQ2 hswitch12 hsum hτ hQ1 hgap hA
    rw [haccI] at hkernel
    have heq : gn21DerivativeSignKernel (gn21SwitchProb switch12 switch21 τ) τ
        (ctmcStructuredSurgePrice R2 z1 switch12 switch21 τ) Q1 Q2 T1 T2
        ((rho * R2) * T1) (R2 * T2) =
        D * continuationNetPayment (ctmcStructuredSurgePrice R2 z1 switch12 switch21)
          g v switch12 switch21 τ := by
      dsimp [D, g, v, acceptAllTargetAverage, acceptAllTargetContinuation,
        gn21AggregateDynamicReward, continuationNetPayment, gn21DerivativeSignKernel]
      field_simp [hDne]
      ring
    rw [heq] at hkernel
    exact pos_of_mul_pos_right hkernel hD.le
  have hnetJ : ∀ τ : ℝ, 0 < τ →
      0 < continuationNetPayment (ctmcStructuredSurgePrice m2 v switch21 switch12)
        g (-v) switch21 switch12 τ := by
    intro τ hτ
    have heq : continuationNetPayment (ctmcStructuredSurgePrice m2 v switch21 switch12)
        g (-v) switch21 switch12 τ = (m2 - g) * τ := by
      unfold continuationNetPayment ctmcStructuredSurgePrice structuredSurgePrice
      ring
    rw [heq]
    exact mul_pos (sub_pos.mpr hm2) hτ
  exact ⟨hg, hv, hm2, haccI, haccJ, hresI, hresJ, hnetI, hnetJ⟩

/-- The usual non-surge target-accounting price gives every feasible policy
a state earning rate strictly below the target surge rate. The exact
accept-all exit weight controls a positive additive coefficient. -/
theorem nonsurge_current_rate_lt_target_surge
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (arrival switchIJ switchJI rho R2 : ℝ) (σ : Set ℝ)
    (harrival : 0 < arrival) (hswitchIJ : 0 < switchIJ)
    (hsum : 0 < switchIJ + switchJI) (hR2 : 0 < R2) (hrho : rho < 1)
    (hσ_meas : MeasurableSet σ) (hσ_subset : σ ⊆ acceptAllPolicy)
    (ht_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ)
    (hmass_all : 0 < μ acceptAllPolicy) :
    let T := gn21ScaledStateTime μ arrival acceptAllPolicy
    let Q := gn21ExitWeightIntegral μ arrival switchIJ switchJI acceptAllPolicy
    let z := R2 * theorem3NonsurgeZRatio rho T Q switchIJ
    gn21MeasuredStateRewardRate μ arrival (ctmcStructuredSurgePrice R2 z switchIJ switchJI) σ < R2 := by
  let T := gn21ScaledStateTime μ arrival acceptAllPolicy
  let Q := gn21ExitWeightIntegral μ arrival switchIJ switchJI acceptAllPolicy
  let z := R2 * theorem3NonsurgeZRatio rho T Q switchIJ
  let w := ctmcStructuredSurgePrice R2 z switchIJ switchJI
  let Ts := gn21ScaledStateTime μ arrival σ
  let Qs := gn21ExitWeightIntegral μ arrival switchIJ switchJI σ
  have ht := ht_all.mono_set hσ_subset
  have hq_all := integrableOn_gn21SwitchProb_of_time_integrable μ switchIJ switchJI
    acceptAllPolicy hswitchIJ.le hsum (fun _ h => h) measurableSet_acceptAllPolicy ht_all
  have hq := hq_all.mono_set hσ_subset
  have hT : 0 < T := gn21ScaledStateTime_pos_of_nonneg μ arrival acceptAllPolicy
    harrival.le measurableSet_acceptAllPolicy (fun _ h => h)
  have hTs : 0 < Ts := gn21ScaledStateTime_pos_of_nonneg μ arrival σ
    harrival.le hσ_meas hσ_subset
  have hQ : switchIJ < Q := paper_remark4_exit_weight_gt_switch_of_positive_measure
    μ arrival switchIJ switchJI acceptAllPolicy harrival hswitchIJ hsum
    measurableSet_acceptAllPolicy (fun _ h => h) hq_all hmass_all
  have hQs : switchIJ ≤ Qs := gn21ExitWeightIntegral_ge_switch_of_nonneg
    μ arrival switchIJ switchJI σ harrival.le hswitchIJ.le hsum hσ_meas hσ_subset
  have hQs_all : Qs ≤ Q := paper_remark4_exit_weight_integral_le_acceptAll
    μ arrival switchIJ switchJI σ harrival.le hswitchIJ.le hsum hq_all hσ_subset
  have hacc : R2 * (T - 1) + z * (Q - switchIJ) = (rho * R2) * T :=
    theorem3NonsurgeZRatio_accounting rho R2 T Q switchIJ (sub_pos.mpr hQ).ne'
  have hW := paper_remark2_structured_scaled_earning_algebra μ arrival R2 z switchIJ switchJI σ ht hq
  have hWlt : gn21ScaledStateEarning μ arrival w σ < R2 * Ts := by
    change gn21ScaledStateEarning μ arrival (ctmcStructuredSurgePrice R2 z switchIJ switchJI) σ < _
    rw [hW]
    by_cases hz : z ≤ 0
    · have hterm : z * (Qs - switchIJ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr hQs)
      change R2 * (Ts - 1) + z * (Qs - switchIJ) < R2 * Ts
      nlinarith only [hR2, hterm]
    · have hz_nonneg : 0 ≤ z := (lt_of_not_ge hz).le
      have hterm : z * (Qs - switchIJ) ≤ z * (Q - switchIJ) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hQs_all switchIJ) hz_nonneg
      have hgap : 0 < (R2 - rho * R2) * T := by
        have hRgap : 0 < R2 - rho * R2 := by
          nlinarith only [mul_pos hR2 (sub_pos.mpr hrho)]
        exact mul_pos hRgap hT
      change R2 * (Ts - 1) + z * (Qs - switchIJ) < R2 * Ts
      nlinarith only [hterm, hacc, hgap]
  have hrate := gn21ScaledStateEarning_eq_reward_mul_scaled_time_of_measuredStateRewardRate_endpoint
    μ arrival (gn21MeasuredStateRewardRate μ arrival w σ) w σ
    harrival hσ_meas hσ_subset rfl
  rw [hrate] at hWlt
  exact lt_of_mul_lt_mul_right hWlt hTs.le

/-- For the source's fully incentive-compatible ratio range, one fixed
structured price pair attains the prescribed accept-all state earning rates
and makes accept-all uniquely optimal, up to null changes, for the native
measured aggregate reward over all feasible measurable policies. -/
theorem theorem3_fixed_prices_exist_and_aggregate_ae_unique
    (μI μJ : Measure ℝ) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (arrivalI arrivalJ switchIJ switchJI rho R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR2 : 0 < R2)
    (htI : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μJ)
    (hmassI : 0 < μI acceptAllPolicy) (hmassJ : 0 < μJ acceptAllPolicy)
    (hC : theorem3FeasibilityThresholdC
      (gn21ScaledStateTime μI arrivalI acceptAllPolicy)
      (gn21ScaledStateTime μJ arrivalJ acceptAllPolicy)
      (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy)
      (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy) switchIJ < rho)
    (hrho_one : rho < 1) :
    let T1 := gn21ScaledStateTime μI arrivalI acceptAllPolicy
    let Q1 := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy
    let z1 := R2 * theorem3NonsurgeZRatio rho T1 Q1 switchIJ
    let wI := ctmcStructuredSurgePrice R2 z1 switchIJ switchJI
    ∃ m2 z2 : ℝ, 0 ≤ m2 ∧ 0 ≤ z2 ∧
      gn21MeasuredStateRewardRate μI arrivalI wI acceptAllPolicy = rho * R2 ∧
      gn21MeasuredStateRewardRate μJ arrivalJ
        (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy = R2 ∧
      ∀ σI σJ : Set ℝ, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        MeasurableSet σJ → σJ ⊆ acceptAllPolicy →
        let wJ := ctmcStructuredSurgePrice m2 z2 switchJI switchIJ
        let current := gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ
          switchIJ switchJI wI wJ σI σJ
        let all := gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ
          switchIJ switchJI wI wJ acceptAllPolicy acceptAllPolicy
        current ≤ all ∧
          ((0 < μI (acceptAllPolicy \ σI) ∨ 0 < μJ (acceptAllPolicy \ σJ)) → current < all) ∧
          (current = all ↔ μI (acceptAllPolicy \ σI) = 0 ∧ μJ (acceptAllPolicy \ σJ) = 0) := by
  let T1 := gn21ScaledStateTime μI arrivalI acceptAllPolicy
  let T2 := gn21ScaledStateTime μJ arrivalJ acceptAllPolicy
  let Q1 := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy
  let Q2 := gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy
  let z1 := R2 * theorem3NonsurgeZRatio rho T1 Q1 switchIJ
  let g := acceptAllTargetAverage rho R2 T1 T2 Q1 Q2
  let v := acceptAllTargetContinuation rho R2 T1 T2 Q1 Q2
  let m2 := surgeMultiplierFromContinuation rho R2 T1 T2 Q1 Q2 switchJI
  let wI := ctmcStructuredSurgePrice R2 z1 switchIJ switchJI
  let wJ := ctmcStructuredSurgePrice m2 v switchJI switchIJ
  have hsum : 0 < switchIJ + switchJI := add_pos hswitchIJ hswitchJI
  have hsumJ : 0 < switchJI + switchIJ := add_pos hswitchJI hswitchIJ
  have hqI := integrableOn_gn21SwitchProb_of_time_integrable μI switchIJ switchJI
    acceptAllPolicy hswitchIJ.le hsum (fun _ h => h) measurableSet_acceptAllPolicy htI
  have hqJ := integrableOn_gn21SwitchProb_of_time_integrable μJ switchJI switchIJ
    acceptAllPolicy hswitchJI.le hsumJ (fun _ h => h) measurableSet_acceptAllPolicy htJ
  have hT1 : 0 < T1 := gn21ScaledStateTime_pos_of_nonneg μI arrivalI acceptAllPolicy
    harrivalI.le measurableSet_acceptAllPolicy (fun _ h => h)
  have hQ1 : switchIJ < Q1 := paper_remark4_exit_weight_gt_switch_of_positive_measure
    μI arrivalI switchIJ switchJI acceptAllPolicy harrivalI hswitchIJ hsum
    measurableSet_acceptAllPolicy (fun _ h => h) hqI hmassI
  have hQ2 : switchJI < Q2 := paper_remark4_exit_weight_gt_switch_of_positive_measure
    μJ arrivalJ switchJI switchIJ acceptAllPolicy harrivalJ hswitchJI hsumJ
    measurableSet_acceptAllPolicy (fun _ h => h) hqJ hmassJ
  have hgapI : 0 ≤ switchIJ * T1 - Q1 := by
    rw [paper_remark4_scaled_time_minus_exit_weight_eq_integral μI arrivalI switchIJ switchJI
      acceptAllPolicy htI hqI]
    exact paper_remark4_scaled_time_minus_exit_weight_nonneg μI arrivalI switchIJ switchJI
      acceptAllPolicy harrivalI.le hswitchIJ.le hsum measurableSet_acceptAllPolicy (fun _ h => h)
  have hgapJ : 0 ≤ switchJI * T2 - Q2 := by
    rw [paper_remark4_scaled_time_minus_exit_weight_eq_integral μJ arrivalJ switchJI switchIJ
      acceptAllPolicy htJ hqJ]
    exact paper_remark4_scaled_time_minus_exit_weight_nonneg μJ arrivalJ switchJI switchIJ
      acceptAllPolicy harrivalJ.le hswitchJI.le hsumJ measurableSet_acceptAllPolicy (fun _ h => h)
  have hT2 : 1 < T2 := by
    have hprod : 0 < switchJI * (T2 - 1) := by
      nlinarith only [hgapJ, hQ2]
    exact sub_pos.mp (pos_of_mul_pos_right hprod hswitchJI.le)
  have hC_nonneg :=
    (paper_theorem3_feasibility_thresholdC_mem_Ico_acceptAll_of_measured_primitives_closed
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ.le hswitchIJ hswitchJI
      htI hqI hmassI).1
  have hrho : 0 < rho := lt_of_le_of_lt hC_nonneg hC
  rcases continuation_parameters_of_theorem3_ratio rho R2 T1 T2 Q1 Q2 switchIJ switchJI
      hR2 hrho hrho_one hT1 hT2 hQ1 (lt_trans hswitchJI hQ2) hswitchIJ hswitchJI hgapI hC with
    ⟨hg, hv, hm2, haccI, haccJ, hresI, hresJ, hnetI, hnetJ⟩
  have hWI : gn21ScaledStateEarning μI arrivalI wI acceptAllPolicy = (rho * R2) * T1 := by
    rw [paper_remark2_structured_scaled_earning_algebra μI arrivalI R2 z1
      switchIJ switchJI acceptAllPolicy htI hqI]
    exact haccI
  have hWJ : gn21ScaledStateEarning μJ arrivalJ wJ acceptAllPolicy = R2 * T2 := by
    rw [paper_remark2_structured_scaled_earning_algebra μJ arrivalJ m2 v
      switchJI switchIJ acceptAllPolicy htJ hqJ]
    exact haccJ
  have hzeroI : continuationResidual μI arrivalI switchIJ switchJI wI acceptAllPolicy g v = 0 := by
    unfold continuationResidual
    rw [hWI]
    exact hresI
  have hzeroJ : continuationResidual μJ arrivalJ switchJI switchIJ wJ acceptAllPolicy g (-v) = 0 := by
    unfold continuationResidual
    rw [hWJ]
    simpa only [neg_mul, sub_eq_add_neg] using hresJ
  have hwI := integrableOn_ctmcStructuredSurgePrice μI R2 z1 switchIJ switchJI acceptAllPolicy htI hqI
  have hwJ := integrableOn_ctmcStructuredSurgePrice μJ m2 v switchJI switchIJ acceptAllPolicy htJ hqJ
  have hmassI_real := singleStateTripMass_pos_of_measure_ne_zero_ne_top
    μI acceptAllPolicy hmassI.ne' (measure_ne_top μI acceptAllPolicy)
  have hmassJ_real := singleStateTripMass_pos_of_measure_ne_zero_ne_top
    μJ acceptAllPolicy hmassJ.ne' (measure_ne_top μJ acceptAllPolicy)
  have hrateI : gn21MeasuredStateRewardRate μI arrivalI wI acceptAllPolicy = rho * R2 := by
    rw [gn21MeasuredStateRewardRate_eq_scaled_primitives μI arrivalI wI acceptAllPolicy
      hmassI_real.ne' (mul_pos harrivalI hmassI_real).ne', hWI]
    exact mul_div_cancel_right₀ _ hT1.ne'
  have hrateJ : gn21MeasuredStateRewardRate μJ arrivalJ wJ acceptAllPolicy = R2 := by
    rw [gn21MeasuredStateRewardRate_eq_scaled_primitives μJ arrivalJ wJ acceptAllPolicy
      hmassJ_real.ne' (mul_pos harrivalJ hmassJ_real).ne', hWJ]
    exact mul_div_cancel_right₀ _ (lt_trans zero_lt_one hT2).ne'
  have hAA : gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
      wI wJ acceptAllPolicy acceptAllPolicy = g := by
    unfold gn21MeasuredAggregateRewardPrimitives
    rw [hWI, hWJ]
    rfl
  refine ⟨m2, v, (lt_trans hg hm2).le, hv.le, hrateI, hrateJ, ?_⟩
  intro σI σJ hσI_meas hσI_subset hσJ_meas hσJ_subset
  have hcmp := aggregate_acceptAll_comparison_of_continuation_net_pos
    μI μJ arrivalI arrivalJ switchIJ switchJI g v wI wJ σI σJ harrivalI harrivalJ
    hswitchIJ hswitchJI hσI_meas hσI_subset hσJ_meas hσJ_subset htI htJ hwI hwJ
    hzeroI hzeroJ hnetI hnetJ
  change gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ ≤
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ acceptAllPolicy acceptAllPolicy ∧ _
  rw [hAA]
  refine ⟨hcmp.1, hcmp.2, ?_⟩
  constructor
  · intro heq
    constructor
    · by_contra hnull
      exact (ne_of_lt (hcmp.2 (Or.inl (pos_iff_ne_zero.mpr hnull)))) heq
    · by_contra hnull
      exact (ne_of_lt (hcmp.2 (Or.inr (pos_iff_ne_zero.mpr hnull)))) heq
  · rintro ⟨hnullI, hnullJ⟩
    have hleftI : μI (σI \ acceptAllPolicy) = 0 := by
      rw [Set.diff_eq_empty.mpr hσI_subset]
      exact measure_empty
    have hleftJ : μJ (σJ \ acceptAllPolicy) = 0 := by
      rw [Set.diff_eq_empty.mpr hσJ_subset]
      exact measure_empty
    have haeI := policyAlmostEverywhereEq_of_diff_null μI hleftI hnullI
    have haeJ := policyAlmostEverywhereEq_of_diff_null μJ hleftJ hnullJ
    calc
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ =
          gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ acceptAllPolicy σJ :=
        gn21MeasuredAggregateRewardPrimitives_congr_left_policy_ae
          μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ haeI
      _ = gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ acceptAllPolicy acceptAllPolicy :=
        gn21MeasuredAggregateRewardPrimitives_congr_right_policy_ae
          μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ haeJ
      _ = g := hAA

end

end GN21DriverSurgePricing.SurgePolicyComparison

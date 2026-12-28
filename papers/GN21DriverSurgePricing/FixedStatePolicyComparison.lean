import GN21DriverSurgePricing.MainTheorems

/-!
# Measured kernel and fixed-state comparison for GN21 Lemma 10

The nonpositive-ratio branch of the structured derivative kernel needs only
the weak current exit-weight inequality. Measured feasible policies supply
that inequality and the accept-all gap comparison, including at null policies.
Endpoint differentiation and its positive-density sign transfer are separate.
Both coefficient signs are also covered by the accept-all bounds.
-/

namespace GN21DriverSurgePricing.FixedStatePolicyComparison

theorem structured_kernel_pos_of_nonpositive_ratio
    (q u ratio R2 T2 Q2 T1 Q1 Tbar1 Qbar1 switch12 : ℝ)
    (hu : 0 < u) (hq : 0 ≤ q) (hq_le : q ≤ switch12 * u)
    (hR2 : 0 < R2) (hQ2 : 0 < Q2) (hswitch : 0 < switch12)
    (hA : 0 < T2 * switch12 + Q2)
    (hratio : ratio ≤ 0) (hQ1 : switch12 ≤ Q1)
    (hgap : 0 ≤ switch12 * T1 - Q1)
    (hgap_le : switch12 * T1 - Q1 ≤ switch12 * Tbar1 - Qbar1)
    (hlower :
      -((T2 * switch12 + Q2) /
        (Q2 * (switch12 * Tbar1 - Qbar1) +
          switch12 * (T2 * switch12 + Q2))) < ratio) :
    0 < q * (R2 * T2 + ratio * R2 * (Q2 * T1 + T2 * switch12)) +
      u * (Q2 * (R2 - ratio * R2 * (Q1 - switch12))) := by
  let A := T2 * switch12 + Q2
  let D := Q2 * (switch12 * T1 - Q1) + switch12 * A
  let Dbar := Q2 * (switch12 * Tbar1 - Qbar1) + switch12 * A
  let B := R2 * T2 + ratio * R2 * (Q2 * T1 + T2 * switch12)
  let C := Q2 * (R2 - ratio * R2 * (Q1 - switch12))
  have hbar_gap : 0 ≤ switch12 * Tbar1 - Qbar1 := hgap.trans hgap_le
  have hDbar : 0 < Dbar :=
    add_pos_of_nonneg_of_pos (mul_nonneg hQ2.le hbar_gap) (mul_pos hswitch hA)
  have hDle : D ≤ Dbar := by
    have h := mul_le_mul_of_nonneg_left hgap_le hQ2.le
    dsimp [D, Dbar]
    linarith
  have hlower' : -(A / Dbar) < ratio := hlower
  have hprod : -A < ratio * Dbar :=
    (div_lt_iff₀ hDbar).mp (by simpa only [neg_div] using hlower')
  have hreverse : ratio * Dbar ≤ ratio * D :=
    mul_le_mul_of_nonpos_left hDle hratio
  have hlinear_ratio : 0 < A + ratio * D := by linarith
  have hnonpos : ratio * R2 * (Q1 - switch12) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hratio hR2.le) (sub_nonneg.mpr hQ1)
  have hC : 0 < C := mul_pos hQ2 (by linarith)
  have hlinear_eq : switch12 * B + C = R2 * (A + ratio * D) := by
    dsimp [A, B, C, D]
    ring
  have hlinear : 0 < switch12 * B + C := by
    rw [hlinear_eq]
    exact mul_pos hR2 hlinear_ratio
  change 0 < q * B + u * C
  by_cases hB : 0 ≤ B
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hq hB) (mul_pos hu hC)
  · have hB_nonpos : B ≤ 0 := by linarith
    have hmul : switch12 * u * B ≤ q * B :=
      mul_le_mul_of_nonpos_right hq_le hB_nonpos
    have hle : u * (switch12 * B + C) ≤ q * B + u * C := by
      nlinarith only [hmul]
    exact lt_of_lt_of_le (mul_pos hu hlinear) hle

/-- Exact polynomial reduction of the structured kernel on the nonpositive
coefficient branch. -/
theorem structured_kernel_reduction
    (q u ratio R2 T2 Q2 T1 Q1 switch12 : ℝ) :
    q * ((R2 - R2) * T2 * T1 + R2 * T2 +
      (ratio * R2) * Q2 * T1 + (ratio * R2) * T2 * switch12) +
        u * (Q1 * T2 * (R2 - R2) +
          Q2 * (R2 - (ratio * R2) * Q1 + (ratio * R2) * switch12)) =
      q * (R2 * T2 + ratio * R2 * (Q2 * T1 + T2 * switch12)) +
        u * (Q2 * (R2 - ratio * R2 * (Q1 - switch12))) := by
  ring

open GN21DriverSurgePricing

/-- The scalar bound applied to the GN21 CTMC and structured
kernel. Only the weak current exit-weight bound is needed on this branch. -/
theorem gn21_structured_kernel_pos_of_nonpositive_ratio
    (u ratio R2 T2 Q2 T1 Q1 Tbar1 Qbar1 switch12 switch21 : ℝ)
    (hu : 0 < u) (hR2 : 0 < R2) (hQ2 : 0 < Q2)
    (hswitch : 0 < switch12) (hsum : 0 < switch12 + switch21)
    (hA : 0 < T2 * switch12 + Q2)
    (hratio : ratio ≤ 0) (hQ1 : switch12 ≤ Q1)
    (hgap : 0 ≤ switch12 * T1 - Q1)
    (hgap_le : switch12 * T1 - Q1 ≤ switch12 * Tbar1 - Qbar1)
    (hbounds : lemma10StructuredBounds ratio T2 Q2 Tbar1 Qbar1 switch12) :
    0 < gn21StructuredDerivativeSignKernel
      (gn21SwitchProb switch12 switch21 u) u R2 (ratio * R2)
      switch12 Q1 Q2 T1 T2 R2 := by
  have hq := paper_lemma2_switch_probability_nonneg
    switch12 switch21 u hswitch.le hsum hu.le
  have hq_le := (paper_remark4_switch_probability_lt_rate_mul_time
    switch12 switch21 u hswitch hsum hu).le
  have hlower :
      -((T2 * switch12 + Q2) /
        (Q2 * (switch12 * Tbar1 - Qbar1) +
          switch12 * (T2 * switch12 + Q2))) < ratio := by
    simpa [lemma10StructuredLower, lemma10StructuredLowerNumerator,
      lemma10StructuredLowerDenominator] using hbounds.1
  have h := structured_kernel_pos_of_nonpositive_ratio
    (gn21SwitchProb switch12 switch21 u) u ratio R2 T2 Q2 T1 Q1
    Tbar1 Qbar1 switch12 hu hq hq_le hR2 hQ2 hswitch hA hratio hQ1 hgap
    hgap_le hlower
  unfold gn21StructuredDerivativeSignKernel
  rw [structured_kernel_reduction]
  exact h

open MeasureTheory

/-- Actual measured accept-all/current aggregates supply the weak exit and
gap bounds for every measurable feasible non-surge policy, including null
policies. No positive current-policy measure is a premise. -/
theorem gn21_measured_kernel_pos_of_nonpositive_ratio
    (μ : Measure ℝ) (arrivalRate switch12 switch21 ratio R2 T2 Q2 : ℝ)
    (σ : Set ℝ)
    (harrival : 0 ≤ arrivalRate) (hswitch : 0 < switch12)
    (hsum : 0 < switch12 + switch21) (hR2 : 0 < R2) (hQ2 : 0 < Q2)
    (hA : 0 < T2 * switch12 + Q2) (hratio : ratio ≤ 0)
    (hσ_meas : MeasurableSet σ) (hσ_subset : σ ⊆ acceptAllPolicy)
    (htime : IntegrableOn (fun τ : ℝ => τ) σ μ)
    (hq : IntegrableOn (fun τ : ℝ => gn21SwitchProb switch12 switch21 τ) σ μ)
    (htime_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ)
    (hq_all : IntegrableOn (fun τ : ℝ => gn21SwitchProb switch12 switch21 τ)
      acceptAllPolicy μ)
    (hbounds : lemma10StructuredBounds ratio T2 Q2
      (gn21ScaledStateTime μ arrivalRate acceptAllPolicy)
      (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 acceptAllPolicy)
      switch12) :
    ∀ u : ℝ, 0 < u →
      0 < gn21StructuredDerivativeSignKernel
        (gn21SwitchProb switch12 switch21 u) u R2 (ratio * R2) switch12
        (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 σ) Q2
        (gn21ScaledStateTime μ arrivalRate σ) T2 R2 := by
  have hQ1 := gn21ExitWeightIntegral_ge_switch_of_nonneg
    μ arrivalRate switch12 switch21 σ harrival hswitch.le hsum hσ_meas hσ_subset
  have hgap : 0 ≤ switch12 * gn21ScaledStateTime μ arrivalRate σ -
      gn21ExitWeightIntegral μ arrivalRate switch12 switch21 σ := by
    rw [paper_remark4_scaled_time_minus_exit_weight_eq_integral
      μ arrivalRate switch12 switch21 σ htime hq]
    exact paper_remark4_scaled_time_minus_exit_weight_nonneg
      μ arrivalRate switch12 switch21 σ harrival hswitch.le hsum hσ_meas hσ_subset
  have hgap_le := paper_remark4_scaled_time_minus_exit_weight_measured_le_acceptAll
    μ arrivalRate switch12 switch21 σ harrival hswitch.le hsum htime hq
    htime_all hq_all hσ_subset
  intro u hu
  exact gn21_structured_kernel_pos_of_nonpositive_ratio
    u ratio R2 T2 Q2 (gn21ScaledStateTime μ arrivalRate σ)
    (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 σ)
    (gn21ScaledStateTime μ arrivalRate acceptAllPolicy)
    (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 acceptAllPolicy)
    switch12 switch21 hu hR2 hQ2 hswitch hsum hA hratio hQ1 hgap hgap_le hbounds

/-- Source nonpositivity of the payment coefficient supplies ratio
nonpositivity; no additional ratio-sign premise is required. -/
theorem gn21_measured_kernel_pos_of_nonpositive_coefficient
    (μ : Measure ℝ) (arrivalRate switch12 switch21 ratio R2 z T2 Q2 : ℝ)
    (σ : Set ℝ)
    (harrival : 0 ≤ arrivalRate) (hswitch : 0 < switch12)
    (hsum : 0 < switch12 + switch21) (hR2 : 0 < R2) (hQ2 : 0 < Q2)
    (hA : 0 < T2 * switch12 + Q2) (hz : z = ratio * R2) (hz_nonpos : z ≤ 0)
    (hσ_meas : MeasurableSet σ) (hσ_subset : σ ⊆ acceptAllPolicy)
    (htime : IntegrableOn (fun τ : ℝ => τ) σ μ)
    (hq : IntegrableOn (fun τ : ℝ => gn21SwitchProb switch12 switch21 τ) σ μ)
    (htime_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ)
    (hq_all : IntegrableOn (fun τ : ℝ => gn21SwitchProb switch12 switch21 τ)
      acceptAllPolicy μ)
    (hbounds : lemma10StructuredBounds ratio T2 Q2
      (gn21ScaledStateTime μ arrivalRate acceptAllPolicy)
      (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 acceptAllPolicy)
      switch12) :
    ∀ u : ℝ, 0 < u →
      0 < gn21StructuredDerivativeSignKernel
        (gn21SwitchProb switch12 switch21 u) u R2 z switch12
        (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 σ) Q2
        (gn21ScaledStateTime μ arrivalRate σ) T2 R2 := by
  have hratio : ratio ≤ 0 := by
    by_contra h
    have hr : 0 < ratio := lt_of_not_ge h
    have hz_pos : 0 < z := by rw [hz]; exact mul_pos hr hR2
    linarith
  have h := gn21_measured_kernel_pos_of_nonpositive_ratio
    μ arrivalRate switch12 switch21 ratio R2 T2 Q2 σ harrival hswitch hsum
    hR2 hQ2 hA hratio hσ_meas hσ_subset htime hq htime_all hq_all hbounds
  intro u hu
  simpa only [hz] using h u hu

/-- A single primitive trip-time integrability premise supplies every
current/accept-all integrability obligation used by the measured kernel. -/
theorem gn21_measured_kernel_pos_of_nonpositive_coefficient_of_time_integrable
    (μ : Measure ℝ) (arrivalRate switch12 switch21 ratio R2 z T2 Q2 : ℝ)
    (σ : Set ℝ)
    (harrival : 0 ≤ arrivalRate) (hswitch : 0 < switch12)
    (hsum : 0 < switch12 + switch21) (hR2 : 0 < R2) (hQ2 : 0 < Q2)
    (hA : 0 < T2 * switch12 + Q2) (hz : z = ratio * R2) (hz_nonpos : z ≤ 0)
    (hσ_meas : MeasurableSet σ) (hσ_subset : σ ⊆ acceptAllPolicy)
    (htime_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ)
    (hbounds : lemma10StructuredBounds ratio T2 Q2
      (gn21ScaledStateTime μ arrivalRate acceptAllPolicy)
      (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 acceptAllPolicy)
      switch12) :
    ∀ u : ℝ, 0 < u →
      0 < gn21StructuredDerivativeSignKernel
        (gn21SwitchProb switch12 switch21 u) u R2 z switch12
        (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 σ) Q2
        (gn21ScaledStateTime μ arrivalRate σ) T2 R2 := by
  have htime := htime_all.mono_set hσ_subset
  have hq := integrableOn_gn21SwitchProb_of_time_integrable
    μ switch12 switch21 σ hswitch.le hsum hσ_subset hσ_meas htime
  have hq_all := integrableOn_gn21SwitchProb_of_time_integrable
    μ switch12 switch21 acceptAllPolicy hswitch.le hsum (fun _ h => h)
    measurableSet_acceptAllPolicy htime_all
  exact gn21_measured_kernel_pos_of_nonpositive_coefficient
    μ arrivalRate switch12 switch21 ratio R2 z T2 Q2 σ harrival hswitch hsum
    hR2 hQ2 hA hz hz_nonpos hσ_meas hσ_subset htime hq htime_all hq_all hbounds

/-- Accept-all bounds control both endpoint terms for either coefficient
sign. The current exit weight need only be weakly above the switch rate. -/
theorem gn21_structured_kernel_pos_of_acceptAll_bounds_weak_current
    (u ratio R2 z T2 Q2 T1 Q1 Tbar1 Qbar1 switch12 switch21 : ℝ)
    (hu : 0 < u) (hR2 : 0 < R2) (hQ2 : 0 < Q2)
    (hswitch : 0 < switch12) (hsum : 0 < switch12 + switch21)
    (hA : 0 < T2 * switch12 + Q2) (hz : z = ratio * R2)
    (hQ1_lower : switch12 ≤ Q1) (hQ1_upper : Q1 ≤ Qbar1)
    (hQbar : switch12 < Qbar1)
    (hgap : 0 ≤ switch12 * T1 - Q1)
    (hgap_le : switch12 * T1 - Q1 ≤ switch12 * Tbar1 - Qbar1)
    (hbounds : lemma10StructuredBounds ratio T2 Q2 Tbar1 Qbar1 switch12) :
    0 < gn21StructuredDerivativeSignKernel
      (gn21SwitchProb switch12 switch21 u) u R2 z switch12 Q1 Q2 T1 T2 R2 := by
  have hmargin : 0 < 1 - ratio * (Q1 - switch12) := by
    by_cases hr : ratio ≤ 0
    · have hnonpos := mul_nonpos_of_nonpos_of_nonneg hr (sub_nonneg.mpr hQ1_lower)
      linarith
    · have hr_nonneg : 0 ≤ ratio := (lt_of_not_ge hr).le
      have hupper : ratio < 1 / (Qbar1 - switch12) := by
        simpa [lemma10StructuredUpper, lemma10StructuredUpperDenominator] using hbounds.2
      have hprod := (lt_div_iff₀ (sub_pos.mpr hQbar)).mp hupper
      have hle := mul_le_mul_of_nonneg_left
        (sub_le_sub_right hQ1_upper switch12) hr_nonneg
      linarith
  have hstatic :
      0 < gn21StructuredDerivativeStaticTerm R2 z switch12 Q1 Q2 T2 R2 := by
    have heq : gn21StructuredDerivativeStaticTerm R2 z switch12 Q1 Q2 T2 R2 =
        Q2 * R2 * (1 - ratio * (Q1 - switch12)) := by
      unfold gn21StructuredDerivativeStaticTerm
      rw [hz]
      ring
    rw [heq]
    exact mul_pos (mul_pos hQ2 hR2) hmargin
  have hmono := lemma10StructuredLowerFromGap_mono
    T2 Q2 (switch12 * T1 - Q1) (switch12 * Tbar1 - Qbar1) switch12
    hA hQ2.le hswitch hgap hgap_le
  have hlower : lemma10StructuredLowerFromGap T2 Q2
      (switch12 * T1 - Q1) switch12 < ratio := by
    apply lt_of_le_of_lt hmono
    simpa [lemma10StructuredLower_eq_lowerFromGap] using hbounds.1
  have hden : 0 < Q2 * (switch12 * T1 - Q1) + switch12 * (T2 * switch12 + Q2) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hQ2.le hgap) (mul_pos hswitch hA)
  have hlinear := lemma10StructuredLinearEndpoint_pos_of_lower_bound
    ratio T2 Q2 T1 Q1 switch12 R2 z hlower hz hR2 hden
  exact paper_lemma10_structured_derivative_kernel_pos_of_endpoint_terms
    u T2 Q2 T1 Q1 switch12 switch21 R2 R2 z hswitch hsum hu hstatic hlinear

/-- Measured accept-all bounds yield the signed-coefficient kernel for every
feasible policy. Positive measure is required only of the trip-law carrier,
not of the current accepted set. -/
theorem gn21_measured_kernel_pos_of_acceptAll_bounds
    (μ : Measure ℝ) (arrivalRate switch12 switch21 ratio R2 z T2 Q2 : ℝ)
    (σ : Set ℝ)
    (harrival : 0 < arrivalRate) (hswitch : 0 < switch12)
    (hsum : 0 < switch12 + switch21) (hR2 : 0 < R2) (hQ2 : 0 < Q2)
    (hA : 0 < T2 * switch12 + Q2) (hz : z = ratio * R2)
    (hσ_meas : MeasurableSet σ) (hσ_subset : σ ⊆ acceptAllPolicy)
    (htime_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ)
    (hmass_all : 0 < μ acceptAllPolicy)
    (hbounds : lemma10StructuredBounds ratio T2 Q2
      (gn21ScaledStateTime μ arrivalRate acceptAllPolicy)
      (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 acceptAllPolicy)
      switch12) :
    ∀ u : ℝ, 0 < u →
      0 < gn21StructuredDerivativeSignKernel
        (gn21SwitchProb switch12 switch21 u) u R2 z switch12
        (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 σ) Q2
        (gn21ScaledStateTime μ arrivalRate σ) T2 R2 := by
  have htime := htime_all.mono_set hσ_subset
  have hq := integrableOn_gn21SwitchProb_of_time_integrable
    μ switch12 switch21 σ hswitch.le hsum hσ_subset hσ_meas htime
  have hq_all := integrableOn_gn21SwitchProb_of_time_integrable
    μ switch12 switch21 acceptAllPolicy hswitch.le hsum (fun _ h => h)
    measurableSet_acceptAllPolicy htime_all
  have hQ1 := gn21ExitWeightIntegral_ge_switch_of_nonneg
    μ arrivalRate switch12 switch21 σ harrival.le hswitch.le hsum hσ_meas hσ_subset
  have hQ1_upper := paper_remark4_exit_weight_integral_le_acceptAll
    μ arrivalRate switch12 switch21 σ harrival.le hswitch.le hsum hq_all hσ_subset
  have hQbar := paper_remark4_exit_weight_gt_switch_of_positive_measure
    μ arrivalRate switch12 switch21 acceptAllPolicy harrival hswitch hsum
    measurableSet_acceptAllPolicy (fun _ h => h) hq_all hmass_all
  have hgap : 0 ≤ switch12 * gn21ScaledStateTime μ arrivalRate σ -
      gn21ExitWeightIntegral μ arrivalRate switch12 switch21 σ := by
    rw [paper_remark4_scaled_time_minus_exit_weight_eq_integral
      μ arrivalRate switch12 switch21 σ htime hq]
    exact paper_remark4_scaled_time_minus_exit_weight_nonneg
      μ arrivalRate switch12 switch21 σ harrival.le hswitch.le hsum hσ_meas hσ_subset
  have hgap_le := paper_remark4_scaled_time_minus_exit_weight_measured_le_acceptAll
    μ arrivalRate switch12 switch21 σ harrival.le hswitch.le hsum htime hq
    htime_all hq_all hσ_subset
  intro u hu
  exact gn21_structured_kernel_pos_of_acceptAll_bounds_weak_current
    u ratio R2 z T2 Q2 (gn21ScaledStateTime μ arrivalRate σ)
    (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 σ)
    (gn21ScaledStateTime μ arrivalRate acceptAllPolicy)
    (gn21ExitWeightIntegral μ arrivalRate switch12 switch21 acceptAllPolicy)
    switch12 switch21 hu hR2 hQ2 hswitch hsum hA hz hQ1 hQ1_upper hQbar
    hgap hgap_le hbounds

/-- A positive native marginal kernel gives the global accept-all comparison
and characterizes equality by a null rejected complement. All aggregate
denominators are obtained from the actual feasible policy primitives. -/
theorem acceptAll_reward_comparison_left_of_kernel_pos
    (μI μJ : Measure ℝ) (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (wI wJ : ℝ → ℝ) (σI σJ : Set ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hσI_meas : MeasurableSet σI) (hσI_subset : σI ⊆ acceptAllPolicy)
    (hσJ_meas : MeasurableSet σJ) (hσJ_subset : σJ ⊆ acceptAllPolicy)
    (htime_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μI)
    (hw_all : IntegrableOn wI acceptAllPolicy μI)
    (hkernel : ∀ τ : ℝ, 0 < τ → 0 < gn21DerivativeSignKernel
      (gn21SwitchProb switchIJ switchJI τ) τ (wI τ)
      (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI)
      (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ)
      (gn21ScaledStateTime μI arrivalI σI) (gn21ScaledStateTime μJ arrivalJ σJ)
      (gn21ScaledStateEarning μI arrivalI wI σI)
      (gn21ScaledStateEarning μJ arrivalJ wJ σJ)) :
    gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        wI wJ σI σJ ≤
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        wI wJ acceptAllPolicy σJ ∧
    (0 < μI (acceptAllPolicy \ σI) →
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          wI wJ σI σJ <
        gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          wI wJ acceptAllPolicy σJ) ∧
    (gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        wI wJ σI σJ =
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        wI wJ acceptAllPolicy σJ ↔ μI (acceptAllPolicy \ σI) = 0) := by
  let rejected := acceptAllPolicy \ σI
  let T2 := gn21ScaledStateTime μJ arrivalJ σJ
  let Q2 := gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ
  have hsum : 0 < switchIJ + switchJI := add_pos hswitchIJ hswitchJI
  have hsumJ : 0 < switchJI + switchIJ := add_pos hswitchJI hswitchIJ
  have hT2 : 0 < T2 := gn21ScaledStateTime_pos_of_nonneg
    μJ arrivalJ σJ harrivalJ.le hσJ_meas hσJ_subset
  have hQ2 : 0 < Q2 := gn21ExitWeightIntegral_pos_of_switch_pos
    μJ arrivalJ switchJI switchIJ σJ harrivalJ.le hswitchJI hsumJ hσJ_meas hσJ_subset
  have htI := htime_all.mono_set hσI_subset
  have ht_rejected := htime_all.mono_set (Set.diff_subset : rejected ⊆ acceptAllPolicy)
  have hq_all := integrableOn_gn21SwitchProb_of_time_integrable
    μI switchIJ switchJI acceptAllPolicy hswitchIJ.le hsum (fun _ h => h)
    measurableSet_acceptAllPolicy htime_all
  have hqI := hq_all.mono_set hσI_subset
  have hq_rejected := hq_all.mono_set (Set.diff_subset : rejected ⊆ acceptAllPolicy)
  have hwI := hw_all.mono_set hσI_subset
  have hw_rejected := hw_all.mono_set (Set.diff_subset : rejected ⊆ acceptAllPolicy)
  have hdisjoint : Disjoint σI rejected := by
    rw [Set.disjoint_left]
    exact fun _ hI hrej => hrej.2 hI
  have hrej_meas : MeasurableSet rejected := measurableSet_acceptAllPolicy.diff hσI_meas
  have hQadd : gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI +
      arrivalI * ∫ τ in rejected, gn21SwitchProb switchIJ switchJI τ ∂μI =
        gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy := by
    have h := gn21ExitWeightIntegral_union μI arrivalI switchIJ switchJI σI rejected
      hdisjoint hrej_meas hqI hq_rejected
    rw [union_acceptAll_diff_of_subset hσI_subset] at h
    exact h.symm
  have hTadd : gn21ScaledStateTime μI arrivalI σI +
      arrivalI * ∫ τ in rejected, τ ∂μI =
        gn21ScaledStateTime μI arrivalI acceptAllPolicy := by
    have h := gn21ScaledStateTime_union μI arrivalI σI rejected
      hdisjoint hrej_meas htI ht_rejected
    rw [union_acceptAll_diff_of_subset hσI_subset] at h
    exact h.symm
  have hQI := gn21ExitWeightIntegral_pos_of_switch_pos μI arrivalI switchIJ switchJI σI
    harrivalI.le hswitchIJ hsum hσI_meas hσI_subset
  have hTI := gn21ScaledStateTime_pos_of_nonneg
    μI arrivalI σI harrivalI.le hσI_meas hσI_subset
  have hQall := gn21ExitWeightIntegral_pos_of_switch_pos
    μI arrivalI switchIJ switchJI acceptAllPolicy harrivalI.le hswitchIJ hsum
    measurableSet_acceptAllPolicy (fun _ h => h)
  have hTall := gn21ScaledStateTime_pos_of_nonneg
    μI arrivalI acceptAllPolicy harrivalI.le measurableSet_acceptAllPolicy (fun _ h => h)
  have hden := gn21AggregateDenominator_pos_of_pos _ Q2 _ T2 hQI hQ2 hTI hT2
  have hden_add : 0 <
      (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI +
        arrivalI * ∫ τ in rejected, gn21SwitchProb switchIJ switchJI τ ∂μI) * T2 +
        Q2 * (gn21ScaledStateTime μI arrivalI σI + arrivalI * ∫ τ in rejected, τ ∂μI) := by
    rw [hQadd, hTadd]
    exact gn21AggregateDenominator_pos_of_pos _ Q2 _ T2 hQall hQ2 hTall hT2
  let rewardCurrent := gn21MeasuredAggregateRewardPrimitives
    μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ
  let rewardAll := gn21MeasuredAggregateRewardPrimitives
    μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ acceptAllPolicy σJ
  have hweak : rewardCurrent ≤ rewardAll :=
    gn21MeasuredAggregateRewardPrimitives_le_acceptAll_left_of_complement_pointwise_kernel_nonneg
      μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ hσI_subset hσI_meas
      harrivalI.le hqI hq_rejected htI ht_rejected hwI hw_rejected hden hden_add hQ2.le
      (fun τ hτ => (hkernel τ hτ.1).le)
  have hstrict : 0 < μI rejected → rewardCurrent < rewardAll := by
    intro hrejected
    have hsupport : Function.support (fun τ : ℝ => gn21DerivativeSignKernel
        (gn21SwitchProb switchIJ switchJI τ) τ (wI τ)
        (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI) Q2
        (gn21ScaledStateTime μI arrivalI σI) T2
        (gn21ScaledStateEarning μI arrivalI wI σI)
        (gn21ScaledStateEarning μJ arrivalJ wJ σJ)) ∩ rejected = rejected := by
      ext τ
      constructor
      · exact fun h => h.2
      · intro hτ
        exact ⟨ne_of_gt (hkernel τ hτ.1), hτ⟩
    apply gn21MeasuredAggregateRewardPrimitives_lt_acceptAll_left_of_complement_pointwise_kernel_nonneg
      μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ hσI_subset hσI_meas
      harrivalI hqI hq_rejected htI ht_rejected hwI hw_rejected hden hden_add hQ2
      (fun τ hτ => (hkernel τ hτ.1).le)
    rw [hsupport]
    exact hrejected
  refine ⟨hweak, hstrict, ?_⟩
  constructor
  · intro heq
    by_contra hnull
    have hpos : 0 < μI rejected := pos_iff_ne_zero.mpr hnull
    exact (ne_of_lt (hstrict hpos)) heq
  · intro hnull
    have hleft : μI (σI \ acceptAllPolicy) = 0 := by
      rw [Set.diff_eq_empty.mpr hσI_subset]
      exact measure_empty
    have hae := policyAlmostEverywhereEq_of_diff_null μI hleft hnull
    exact gn21MeasuredAggregateRewardPrimitives_congr_left_policy_ae
      μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ hae

/-- With the other state fixed, the source bounds at the actual accept-all
aggregates make accepting all trips weakly improve measured aggregate reward.
The non-surge price is chosen before the current non-surge policy. -/
theorem nonsurge_acceptAll_reward_comparison_fixed_state
    (μI μJ : Measure ℝ) [IsFiniteMeasure μJ]
    (arrivalI arrivalJ switchIJ switchJI z : ℝ)
    (wJ : ℝ → ℝ) (σJ σI : Set ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hσJ_meas : MeasurableSet σJ) (hσJ_subset : σJ ⊆ acceptAllPolicy)
    (hσI_meas : MeasurableSet σI) (hσI_subset : σI ⊆ acceptAllPolicy)
    (htime_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μI)
    (hmass_all : 0 < μI acceptAllPolicy)
    (hR2 : 0 < gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ)
    (hbounds : lemma10StructuredBounds
      (z / gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ)
      (gn21ScaledStateTime μJ arrivalJ σJ)
      (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ)
      (gn21ScaledStateTime μI arrivalI acceptAllPolicy)
      (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy)
      switchIJ) :
    gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        (ctmcStructuredSurgePrice (gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ)
          z switchIJ switchJI) wJ σI σJ ≤
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        (ctmcStructuredSurgePrice (gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ)
          z switchIJ switchJI) wJ acceptAllPolicy σJ ∧
    (0 < μI (acceptAllPolicy \ σI) →
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          (ctmcStructuredSurgePrice (gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ)
            z switchIJ switchJI) wJ σI σJ <
        gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          (ctmcStructuredSurgePrice (gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ)
            z switchIJ switchJI) wJ acceptAllPolicy σJ) ∧
    (gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        (ctmcStructuredSurgePrice (gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ)
          z switchIJ switchJI) wJ σI σJ =
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        (ctmcStructuredSurgePrice (gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ)
          z switchIJ switchJI) wJ acceptAllPolicy σJ ↔
        μI (acceptAllPolicy \ σI) = 0) := by
  let R2 := gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ
  let T2 := gn21ScaledStateTime μJ arrivalJ σJ
  let Q2 := gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ
  let wI := ctmcStructuredSurgePrice R2 z switchIJ switchJI
  have hsum : 0 < switchIJ + switchJI := add_pos hswitchIJ hswitchJI
  have hsumJ : 0 < switchJI + switchIJ := by linarith
  have hT2 : 0 < T2 := gn21ScaledStateTime_pos_of_nonneg
    μJ arrivalJ σJ harrivalJ.le hσJ_meas hσJ_subset
  have hQ2 : 0 < Q2 := gn21ExitWeightIntegral_pos_of_switch_pos
    μJ arrivalJ switchJI switchIJ σJ harrivalJ.le hswitchJI hsumJ hσJ_meas hσJ_subset
  have hA : 0 < T2 * switchIJ + Q2 := add_pos (mul_pos hT2 hswitchIJ) hQ2
  have hz : z = (z / R2) * R2 := (div_mul_cancel₀ z hR2.ne').symm
  have htI := htime_all.mono_set hσI_subset
  have hq_all := integrableOn_gn21SwitchProb_of_time_integrable
    μI switchIJ switchJI acceptAllPolicy hswitchIJ.le hsum (fun _ h => h)
    measurableSet_acceptAllPolicy htime_all
  have hqI := hq_all.mono_set hσI_subset
  have hw_all : IntegrableOn wI acceptAllPolicy μI := by
    simpa [wI, ctmcStructuredSurgePrice, structuredSurgePrice] using
      (htime_all.const_mul R2).add (hq_all.const_mul z)
  have hWI := paper_remark2_structured_scaled_earning_algebra
    μI arrivalI R2 z switchIJ switchJI σI htI hqI
  have hWJ := gn21ScaledStateEarning_eq_reward_mul_scaled_time_of_measuredStateRewardRate_endpoint
    μJ arrivalJ R2 wJ σJ harrivalJ hσJ_meas hσJ_subset rfl
  have hstructured := gn21_measured_kernel_pos_of_acceptAll_bounds
    μI arrivalI switchIJ switchJI (z / R2) R2 z T2 Q2 σI harrivalI hswitchIJ hsum
    hR2 hQ2 hA hz hσI_meas hσI_subset htime_all hmass_all hbounds
  have hkernel : ∀ τ : ℝ, 0 < τ → 0 < gn21DerivativeSignKernel
      (gn21SwitchProb switchIJ switchJI τ) τ (wI τ)
      (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI) Q2
      (gn21ScaledStateTime μI arrivalI σI) T2
      (gn21ScaledStateEarning μI arrivalI wI σI)
      (gn21ScaledStateEarning μJ arrivalJ wJ σJ) := by
    intro τ hτ_pos
    change 0 < gn21DerivativeSignKernel _ _ (ctmcStructuredSurgePrice R2 z switchIJ switchJI τ)
      _ _ _ _ (gn21ScaledStateEarning μI arrivalI
        (ctmcStructuredSurgePrice R2 z switchIJ switchJI) σI) _
    rw [hWI, hWJ]
    change 0 < gn21DerivativeSignKernel
      (gn21SwitchProb switchIJ switchJI τ) τ
      (R2 * τ + z * gn21SwitchProb switchIJ switchJI τ)
      (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI) Q2
      (gn21ScaledStateTime μI arrivalI σI) T2
      (R2 * (gn21ScaledStateTime μI arrivalI σI - 1) +
        z * (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI - switchIJ)) (R2 * T2)
    rw [paper_remark2_structured_derivative_kernel_algebra]
    exact hstructured τ hτ_pos
  exact acceptAll_reward_comparison_left_of_kernel_pos
    μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ
    harrivalI harrivalJ hswitchIJ hswitchJI hσI_meas hσI_subset hσJ_meas hσJ_subset
    htime_all hw_all hkernel

end GN21DriverSurgePricing.FixedStatePolicyComparison

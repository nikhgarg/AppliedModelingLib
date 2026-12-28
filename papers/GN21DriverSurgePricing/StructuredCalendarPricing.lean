import GN21DriverSurgePricing.NullPolicyRewardBridge
import GN21DriverSurgePricing.InitialStateRewardBridge
import GN21DriverSurgePricing.SurgePolicyComparison
import GN21DriverSurgePricing.SourceCutoffConstruction

/-!
# Structured prices and actual calendar earnings

Primitive accept-all trip first moments imply payment integrability for every
feasible measurable policy. One fixed constructed price pair then compares
actual lifetime earnings, with a separate almost-sure event for each policy.
Calendar paths may begin open in either state.
-/

namespace GN21DriverSurgePricing.StructuredCalendarPricing

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open CalendarHistoryEarnings
open scoped Topology

def pricePair (mI zI mJ zJ switchIJ switchJI : ℝ) : Fin 2 → PricingFunction :=
  fun state => if state = 0 then ctmcStructuredSurgePrice mI zI switchIJ switchJI
    else ctmcStructuredSurgePrice mJ zJ switchJI switchIJ

def policyPair (σI σJ : TripPolicy) : Fin 2 → TripPolicy :=
  fun state => if state = 0 then σI else σJ

/-- Continuous prices with a uniform linear upper bound on positive lengths. -/
def regularPrice (w : PricingFunction) : Prop :=
  Continuous w ∧ ∃ c : ℝ, ∀ τ : ℝ, 0 < τ → w τ / τ ≤ c

/-- Lifetime earnings of accepted jobs on the literal calendar source,
with either initially open state. -/
def calendarLifetime (μI μJ : Measure TripLength)
    (initial : Fin 2) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) : ℝ :=
  Filter.liminf (fun t : ℝ => nullableCalendarEarning μI μJ initial w policy seed t / t) atTop

theorem ctmcStructuredSurgePrice_regular
    (m z switchIJ switchJI : ℝ) (hswitchIJ : 0 < switchIJ) (hsum : 0 < switchIJ + switchJI) :
    regularPrice (ctmcStructuredSurgePrice m z switchIJ switchJI) :=
  ⟨continuous_ctmcStructuredSurgePrice m z switchIJ switchJI,
   SurgePolicyComparison.structured_price_linear_growth_bound m z switchIJ switchJI hswitchIJ hsum⟩

/-- Switch-probability and price integrability follow from primitive trip
first moments, without imposing payment moment certificates on deviations. -/
theorem structured_price_integrable_of_acceptAll_first_moment
    (μ : Measure TripLength) (m z switchIJ switchJI : ℝ)
    (hswitchIJ : 0 < switchIJ) (hsum : 0 < switchIJ + switchJI)
    (ht_all : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μ)
    (σ : TripPolicy) (hσ : MeasurableSet σ) (hsubset : σ ⊆ acceptAllPolicy) :
    IntegrableOn (ctmcStructuredSurgePrice m z switchIJ switchJI) σ μ := by
  have ht := ht_all.mono_set hsubset
  have hq := integrableOn_gn21SwitchProb_of_time_integrable μ switchIJ switchJI σ
    hswitchIJ.le hsum hsubset hσ ht
  exact integrableOn_ctmcStructuredSurgePrice μ m z switchIJ switchJI σ ht hq

section SourceLaw

variable (μI μJ : Measure TripLength) (arrivalI arrivalJ switchIJ switchJI : ℝ)
variable [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
variable (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
variable (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)

include harrivalI harrivalJ hswitchIJ hswitchJI

/-- Every feasible policy has the actual structured-price calendar rate
predicted by the native aggregate formula, using only primitive accept-all
trip first moments. Null acceptance in either state is included. -/
theorem ae_structured_calendar_lifetime_eq_aggregate
    (initial : Fin 2) (mI zI mJ zJ : ℝ)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ)
    (hmassI : 0 < μI acceptAllPolicy) (hmassJ : 0 < μJ acceptAllPolicy)
    (σI σJ : TripPolicy) (hσI : MeasurableSet σI) (hsubsetI : σI ⊆ acceptAllPolicy)
    (hσJ : MeasurableSet σJ) (hsubsetJ : σJ ⊆ acceptAllPolicy) :
    let w := pricePair mI zI mJ zJ switchIJ switchJI
    let policy := policyPair σI σJ
    let rate := gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
      (ctmcStructuredSurgePrice mI zI switchIJ switchJI)
      (ctmcStructuredSurgePrice mJ zJ switchJI switchIJ) σI σJ
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      Tendsto (fun t : ℝ => nullableCalendarEarning μI μJ initial w policy seed t / t) atTop (𝓝 rate) ∧
        calendarLifetime μI μJ initial w policy seed = rate := by
  let w := pricePair mI zI mJ zJ switchIJ switchJI
  let policy := policyPair σI σJ
  have hpolicy : ∀ state, MeasurableSet (policy state) := by
    intro state
    fin_cases state
    · exact hσI
    · exact hσJ
  have hsubset : ∀ state, policy state ⊆ acceptAllPolicy := by
    intro state
    fin_cases state
    · exact hsubsetI
    · exact hsubsetJ
  have hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy := by
    intro state
    fin_cases state
    · exact singleStateTripMass_pos_of_measure_ne_zero_ne_top μI acceptAllPolicy hmassI.ne'
        (measure_ne_top _ _)
    · exact singleStateTripMass_pos_of_measure_ne_zero_ne_top μJ acceptAllPolicy hmassJ.ne'
        (measure_ne_top _ _)
  have hw : ∀ state, Measurable (w state) := by
    intro state
    fin_cases state
    · exact (continuous_ctmcStructuredSurgePrice mI zI switchIJ switchJI).measurable
    · exact (continuous_ctmcStructuredSurgePrice mJ zJ switchJI switchIJ).measurable
  have htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state) := by
    intro state
    fin_cases state
    · exact htI.mono_set hsubsetI
    · exact htJ.mono_set hsubsetJ
  have hpayment : ∀ state, IntegrableOn (w state) (policy state) (gn21CycleMarkLaw μI μJ state) := by
    intro state
    fin_cases state
    · exact structured_price_integrable_of_acceptAll_first_moment μI mI zI switchIJ switchJI
        hswitchIJ (add_pos hswitchIJ hswitchJI) htI σI hσI hsubsetI
    · exact structured_price_integrable_of_acceptAll_first_moment μJ mJ zJ switchJI switchIJ
        hswitchJI (add_pos hswitchJI hswitchIJ) htJ σJ hσJ hsubsetJ
  exact InitialStateRewardBridge.ae_calendar_lifetime_rate_eq_aggregate
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    initial w policy hpolicy hsubset hcarrier hw htime hpayment

end SourceLaw

/-- One fixed fully incentive-compatible structured price pair has the
prescribed accept-all state rates and uniquely maximizes actual lifetime
earnings up to null policy changes. Almost-sure comparisons are pointwise in
the policy quantifier; no common event over uncountably many policies is used. -/
theorem theorem3_fixed_prices_exist_and_calendar_ae_unique
    (μI μJ : Measure TripLength) [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (arrivalI arrivalJ switchIJ switchJI rho R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI) (hR2 : 0 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ)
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
    ∃ m2 z2 : ℝ, 0 ≤ m2 ∧ 0 ≤ z2 ∧ regularPrice wI ∧
      regularPrice (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) ∧
      gn21MeasuredStateRewardRate μI arrivalI wI acceptAllPolicy = rho * R2 ∧
      gn21MeasuredStateRewardRate μJ arrivalJ
        (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy = R2 ∧
      (∀ σI : TripPolicy, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        gn21MeasuredStateRewardRate μI arrivalI wI σI < R2) ∧
      ∀ σI σJ : TripPolicy, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        MeasurableSet σJ → σJ ⊆ acceptAllPolicy →
        let w := pricePair R2 z1 m2 z2 switchIJ switchJI
        ∀ initial : Fin 2,
        ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
          let current := calendarLifetime μI μJ initial w (policyPair σI σJ) seed
          let all := calendarLifetime μI μJ initial w (policyPair acceptAllPolicy acceptAllPolicy) seed
          current ≤ all ∧
            ((0 < μI (acceptAllPolicy \ σI) ∨ 0 < μJ (acceptAllPolicy \ σJ)) → current < all) ∧
            (current = all ↔ μI (acceptAllPolicy \ σI) = 0 ∧ μJ (acceptAllPolicy \ σJ) = 0) := by
  let T1 := gn21ScaledStateTime μI arrivalI acceptAllPolicy
  let Q1 := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy
  let z1 := R2 * theorem3NonsurgeZRatio rho T1 Q1 switchIJ
  let wI := ctmcStructuredSurgePrice R2 z1 switchIJ switchJI
  rcases SurgePolicyComparison.theorem3_fixed_prices_exist_and_aggregate_ae_unique
      μI μJ arrivalI arrivalJ switchIJ switchJI rho R2 harrivalI harrivalJ hswitchIJ hswitchJI
      hR2 htI htJ hmassI hmassJ hC hrho_one with
    ⟨m2, z2, hm2, hz2, hrateI, hrateJ, hcompare⟩
  refine ⟨m2, z2, hm2, hz2,
    ctmcStructuredSurgePrice_regular R2 z1 switchIJ switchJI hswitchIJ (add_pos hswitchIJ hswitchJI),
    ctmcStructuredSurgePrice_regular m2 z2 switchJI switchIJ hswitchJI (add_pos hswitchJI hswitchIJ),
    hrateI, hrateJ, ?_, ?_⟩
  · intro σI hσI hsubsetI
    exact SurgePolicyComparison.nonsurge_current_rate_lt_target_surge μI arrivalI switchIJ switchJI
      rho R2 σI harrivalI hswitchIJ (add_pos hswitchIJ hswitchJI) hR2 hrho_one
      hσI hsubsetI htI hmassI
  · intro σI σJ hσI hsubsetI hσJ hsubsetJ
    dsimp only
    intro initial
    have hcurrent := ae_structured_calendar_lifetime_eq_aggregate μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI initial R2 z1 m2 z2 htI htJ hmassI hmassJ
      σI σJ hσI hsubsetI hσJ hsubsetJ
    have hall := ae_structured_calendar_lifetime_eq_aggregate μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI initial R2 z1 m2 z2 htI htJ hmassI hmassJ
      acceptAllPolicy acceptAllPolicy measurableSet_acceptAllPolicy (Set.Subset.refl _)
      measurableSet_acceptAllPolicy (Set.Subset.refl _)
    filter_upwards [hcurrent, hall] with seed hc ha
    rw [hc.2, ha.2]
    exact hcompare σI σJ hσI hsubsetI hσJ hsubsetJ

/-- Outside the fully IC ratio range, one fixed price pair has an open
initial-cutoff non-surge policy and accept-all surge policy maximizing actual
calendar lifetime earnings. The target accept-all state rates remain exact. -/
theorem theorem3_initial_cutoff_prices_exist_and_calendar_optimal_of_ratio_le_C
    (μI μJ : Measure TripLength) [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (arrivalI arrivalJ switchIJ switchJI R1 R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR1 : 0 ≤ R1) (hR1R2 : R1 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ)
    (hmassI : 0 < μI acceptAllPolicy) (hmassJ : 0 < μJ acceptAllPolicy)
    (hratio : R1 / R2 ≤ theorem3FeasibilityThresholdC
      (gn21ScaledStateTime μI arrivalI acceptAllPolicy)
      (gn21ScaledStateTime μJ arrivalJ acceptAllPolicy)
      (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy)
      (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy) switchIJ) :
    ∃ m1 m2 z2 : ℝ, ∃ σstar : TripPolicy,
      0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ z2 ∧
      regularPrice (ctmcStructuredSurgePrice m1 0 switchIJ switchJI) ∧
      regularPrice (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) ∧
      IsOpen σstar ∧ MeasurableSet σstar ∧ σstar ⊆ acceptAllPolicy ∧
      (σstar = acceptAllPolicy ∨ ∃ t : ℝ, 0 ≤ t ∧ σstar = Set.Ioo 0 t) ∧
      gn21MeasuredStateRewardRate μI arrivalI
        (ctmcStructuredSurgePrice m1 0 switchIJ switchJI) acceptAllPolicy = R1 ∧
      gn21MeasuredStateRewardRate μJ arrivalJ
        (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy = R2 ∧
      (∀ σI : TripPolicy, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        gn21MeasuredStateRewardRate μI arrivalI
          (ctmcStructuredSurgePrice m1 0 switchIJ switchJI) σI < R2) ∧
      ∀ σI σJ : TripPolicy, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        MeasurableSet σJ → σJ ⊆ acceptAllPolicy →
        let w := pricePair m1 0 m2 z2 switchIJ switchJI
        ∀ initial : Fin 2,
        ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
          calendarLifetime μI μJ initial w (policyPair σI σJ) seed ≤
            calendarLifetime μI μJ initial w (policyPair σstar acceptAllPolicy) seed := by
  rcases SourceCutoffConstruction.theorem3_initial_cutoff_prices_exist_of_ratio_le_C
      μI μJ arrivalI arrivalJ switchIJ switchJI R1 R2 harrivalI harrivalJ hswitchIJ hswitchJI
      hR1 hR1R2 htI htJ hmassI hmassJ hratio with
    ⟨m1, m2, z2, σstar, hm1, hm2, hz2, hopen, hstar_meas, hstar_subset,
      hshape, hrateI, hrateJ, hsurge, hcompare⟩
  refine ⟨m1, m2, z2, σstar, hm1, hm2, hz2,
    ctmcStructuredSurgePrice_regular m1 0 switchIJ switchJI hswitchIJ (add_pos hswitchIJ hswitchJI),
    ctmcStructuredSurgePrice_regular m2 z2 switchJI switchIJ hswitchJI (add_pos hswitchJI hswitchIJ),
    hopen, hstar_meas, hstar_subset, hshape, hrateI, hrateJ, hsurge, ?_⟩
  intro σI σJ hσI hsubsetI hσJ hsubsetJ
  dsimp only
  intro initial
  have hcurrent := ae_structured_calendar_lifetime_eq_aggregate μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial m1 0 m2 z2 htI htJ hmassI hmassJ
    σI σJ hσI hsubsetI hσJ hsubsetJ
  have htarget := ae_structured_calendar_lifetime_eq_aggregate μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial m1 0 m2 z2 htI htJ hmassI hmassJ
    σstar acceptAllPolicy hstar_meas hstar_subset measurableSet_acceptAllPolicy (Set.Subset.refl _)
  filter_upwards [hcurrent, htarget] with seed hc ht
  rw [hc.2, ht.2]
  exact hcompare σI σJ hσI hsubsetI hσJ hsubsetJ

/-- For nonnegative prescribed target rates, the two ratio ranges give the
first clause of Theorem 3 on actual calendar earnings. Coefficients and the
open cutoff policy are selected once, before quantifying over deviations. -/
theorem theorem3_calendar_prices_and_initial_cutoff_exist
    (μI μJ : Measure TripLength) [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (arrivalI arrivalJ switchIJ switchJI R1 R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR1 : 0 ≤ R1) (hR1R2 : R1 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ)
    (hmassI : 0 < μI acceptAllPolicy) (hmassJ : 0 < μJ acceptAllPolicy) :
    ∃ m1 z1 m2 z2 : ℝ, ∃ σstar : TripPolicy,
      0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ z2 ∧
      regularPrice (ctmcStructuredSurgePrice m1 z1 switchIJ switchJI) ∧
      regularPrice (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) ∧
      IsOpen σstar ∧ MeasurableSet σstar ∧ σstar ⊆ acceptAllPolicy ∧
      (σstar = acceptAllPolicy ∨ ∃ t : ℝ, 0 ≤ t ∧ σstar = Set.Ioo 0 t) ∧
      gn21MeasuredStateRewardRate μI arrivalI
        (ctmcStructuredSurgePrice m1 z1 switchIJ switchJI) acceptAllPolicy = R1 ∧
      gn21MeasuredStateRewardRate μJ arrivalJ
        (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy = R2 ∧
      (∀ σI : TripPolicy, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        gn21MeasuredStateRewardRate μI arrivalI
          (ctmcStructuredSurgePrice m1 z1 switchIJ switchJI) σI < R2) ∧
      ∀ σI σJ : TripPolicy, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        MeasurableSet σJ → σJ ⊆ acceptAllPolicy →
        let w := pricePair m1 z1 m2 z2 switchIJ switchJI
        ∀ initial : Fin 2,
        ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
          calendarLifetime μI μJ initial w (policyPair σI σJ) seed ≤
            calendarLifetime μI μJ initial w (policyPair σstar acceptAllPolicy) seed := by
  classical
  let C := theorem3FeasibilityThresholdC
    (gn21ScaledStateTime μI arrivalI acceptAllPolicy)
    (gn21ScaledStateTime μJ arrivalJ acceptAllPolicy)
    (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy)
    (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy) switchIJ
  by_cases hratio : R1 / R2 ≤ C
  · rcases theorem3_initial_cutoff_prices_exist_and_calendar_optimal_of_ratio_le_C
        μI μJ arrivalI arrivalJ switchIJ switchJI R1 R2 harrivalI harrivalJ hswitchIJ hswitchJI
        hR1 hR1R2 htI htJ hmassI hmassJ hratio with
      ⟨m1, m2, z2, σstar, hm1, hm2, hz2, hregI, hregJ, hopen, hstar_meas,
        hstar_subset, hshape, hrateI, hrateJ, hsurge, hcompare⟩
    exact ⟨m1, 0, m2, z2, σstar, hm1, hm2, hz2, hregI, hregJ, hopen, hstar_meas,
      hstar_subset, hshape, hrateI, hrateJ, hsurge, hcompare⟩
  · have hR2 : 0 < R2 := lt_of_le_of_lt hR1 hR1R2
    have hC : C < R1 / R2 := lt_of_not_ge hratio
    have hrho : R1 / R2 < 1 := (div_lt_one hR2).2 hR1R2
    let T1 := gn21ScaledStateTime μI arrivalI acceptAllPolicy
    let Q1 := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy
    let z1 := R2 * theorem3NonsurgeZRatio (R1 / R2) T1 Q1 switchIJ
    rcases theorem3_fixed_prices_exist_and_calendar_ae_unique μI μJ
        arrivalI arrivalJ switchIJ switchJI (R1 / R2) R2 harrivalI harrivalJ hswitchIJ hswitchJI
        hR2 htI htJ hmassI hmassJ hC hrho with
      ⟨m2, z2, hm2, hz2, hregI, hregJ, hrateI, hrateJ, hsurge, hcompare⟩
    have hrateI' : gn21MeasuredStateRewardRate μI arrivalI
        (ctmcStructuredSurgePrice R2 z1 switchIJ switchJI) acceptAllPolicy = R1 := by
      simpa only [div_mul_cancel₀ R1 hR2.ne'] using hrateI
    refine ⟨R2, z1, m2, z2, acceptAllPolicy, hR2.le, hm2, hz2, hregI, hregJ,
      isOpen_Ioi, measurableSet_acceptAllPolicy, Set.Subset.refl _, Or.inl rfl,
      hrateI', hrateJ, hsurge, ?_⟩
    intro σI σJ hσI hsubsetI hσJ hsubsetJ
    dsimp only
    intro initial
    exact (hcompare σI σJ hσI hsubsetI hσJ hsubsetJ initial).mono (fun _ h => h.1)

end

end GN21DriverSurgePricing.StructuredCalendarPricing

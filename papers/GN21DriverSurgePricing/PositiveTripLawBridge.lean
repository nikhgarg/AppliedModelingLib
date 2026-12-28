import GN21DriverSurgePricing.StructuredCalendarPricing

/-!
# Probability normalization on the source positive-trip carrier

A finite source measure may contain irrelevant mass outside positive trip
lengths. Unit mass on the positive carrier gives a genuine probability law
by restriction. Every feasible policy sees exactly the same restricted
measure, so all native measured primitives and actual calendar conclusions
transport without a global unit-mass assumption on the original measure.
-/

namespace GN21DriverSurgePricing.PositiveTripLawBridge

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open StructuredCalendarPricing CalendarHistoryEarnings
open scoped Topology

/-- The actual trip-mark probability is the source measure restricted to
its positive-length carrier, without normalizing irrelevant outside mass. -/
def positiveTripLaw (μ : Measure TripLength) : Measure TripLength := μ.restrict acceptAllPolicy

theorem isProbabilityMeasure_positiveTripLaw
    (μ : Measure TripLength) (hunit : singleStateTripMass μ acceptAllPolicy = 1) :
    IsProbabilityMeasure (positiveTripLaw μ) where
  measure_univ := by
    rw [positiveTripLaw, Measure.restrict_apply_univ]
    exact (ENNReal.toReal_eq_one_iff (μ acceptAllPolicy)).mp hunit

theorem positiveTripLaw_noAtoms (μ : Measure TripLength) [NoAtoms μ] :
    NoAtoms (positiveTripLaw μ) := by
  unfold positiveTripLaw
  infer_instance

theorem ae_positiveTripLaw_positive (μ : Measure TripLength) :
    ∀ᵐ τ ∂positiveTripLaw μ, 0 < τ :=
  ae_restrict_mem measurableSet_acceptAllPolicy

/-- Feasible policies retain their entire restricted source measure. -/
theorem restrict_positiveTripLaw
    (μ : Measure TripLength) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    (positiveTripLaw μ).restrict σ = μ.restrict σ :=
  Measure.restrict_restrict_of_subset hsubset

theorem measure_positiveTripLaw
    (μ : Measure TripLength) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    positiveTripLaw μ σ = μ σ := by
  rw [positiveTripLaw, Measure.restrict_apply' measurableSet_acceptAllPolicy,
    Set.inter_eq_left.mpr hsubset]

theorem integral_positiveTripLaw
    (μ : Measure TripLength) (f : TripLength → ℝ) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    (∫ τ in σ, f τ ∂positiveTripLaw μ) = ∫ τ in σ, f τ ∂μ := by
  rw [restrict_positiveTripLaw μ σ hsubset]

theorem integrableOn_positiveTripLaw_iff
    (μ : Measure TripLength) (f : TripLength → ℝ) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    IntegrableOn f σ (positiveTripLaw μ) ↔ IntegrableOn f σ μ := by
  unfold IntegrableOn
  rw [restrict_positiveTripLaw μ σ hsubset]

theorem trip_mass_positiveTripLaw
    (μ : Measure TripLength) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    singleStateTripMass (positiveTripLaw μ) σ = singleStateTripMass μ σ := by
  unfold singleStateTripMass
  rw [measure_positiveTripLaw μ σ hsubset]

theorem trip_time_positiveTripLaw
    (μ : Measure TripLength) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    singleStateTripTime (positiveTripLaw μ) σ = singleStateTripTime μ σ :=
  integral_positiveTripLaw μ (fun τ => τ) σ hsubset

theorem trip_payment_positiveTripLaw
    (μ : Measure TripLength) (w : PricingFunction) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    singleStateTripPayment (positiveTripLaw μ) w σ = singleStateTripPayment μ w σ :=
  integral_positiveTripLaw μ w σ hsubset

theorem state_cycle_time_positiveTripLaw
    (μ : Measure TripLength) (arrival : ℝ) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    gn21StateCycleTime (positiveTripLaw μ) arrival σ = gn21StateCycleTime μ arrival σ := by
  unfold gn21StateCycleTime
  rw [trip_mass_positiveTripLaw μ σ hsubset, trip_time_positiveTripLaw μ σ hsubset]

theorem state_mean_payment_positiveTripLaw
    (μ : Measure TripLength) (w : PricingFunction) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    gn21StateMeanEarning (positiveTripLaw μ) w σ = gn21StateMeanEarning μ w σ := by
  unfold gn21StateMeanEarning
  rw [trip_payment_positiveTripLaw μ w σ hsubset, trip_mass_positiveTripLaw μ σ hsubset]

theorem exit_weight_positiveTripLaw
    (μ : Measure TripLength) (arrival switchIJ switchJI : ℝ) (σ : TripPolicy)
    (hsubset : σ ⊆ acceptAllPolicy) :
    gn21ExitWeightIntegral (positiveTripLaw μ) arrival switchIJ switchJI σ =
      gn21ExitWeightIntegral μ arrival switchIJ switchJI σ := by
  unfold gn21ExitWeightIntegral
  rw [integral_positiveTripLaw μ (gn21SwitchProb switchIJ switchJI) σ hsubset]

theorem scaled_time_positiveTripLaw
    (μ : Measure TripLength) (arrival : ℝ) (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    gn21ScaledStateTime (positiveTripLaw μ) arrival σ = gn21ScaledStateTime μ arrival σ := by
  unfold gn21ScaledStateTime
  rw [trip_time_positiveTripLaw μ σ hsubset]

theorem scaled_payment_positiveTripLaw
    (μ : Measure TripLength) (arrival : ℝ) (w : PricingFunction)
    (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    gn21ScaledStateEarning (positiveTripLaw μ) arrival w σ = gn21ScaledStateEarning μ arrival w σ := by
  unfold gn21ScaledStateEarning
  rw [trip_payment_positiveTripLaw μ w σ hsubset]

theorem state_rate_positiveTripLaw
    (μ : Measure TripLength) (arrival : ℝ) (w : PricingFunction)
    (σ : TripPolicy) (hsubset : σ ⊆ acceptAllPolicy) :
    gn21MeasuredStateRewardRate (positiveTripLaw μ) arrival w σ =
      gn21MeasuredStateRewardRate μ arrival w σ := by
  unfold gn21MeasuredStateRewardRate
  rw [state_mean_payment_positiveTripLaw μ w σ hsubset,
    state_cycle_time_positiveTripLaw μ arrival σ hsubset]

theorem aggregate_positiveTripLaw
    (μI μJ : Measure TripLength) (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (wI wJ : PricingFunction) (σI σJ : TripPolicy)
    (hsubsetI : σI ⊆ acceptAllPolicy) (hsubsetJ : σJ ⊆ acceptAllPolicy) :
    gn21MeasuredAggregateRewardPrimitives (positiveTripLaw μI) (positiveTripLaw μJ)
      arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ =
    gn21MeasuredAggregateRewardPrimitives μI μJ
      arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ := by
  unfold gn21MeasuredAggregateRewardPrimitives
  rw [exit_weight_positiveTripLaw μI arrivalI switchIJ switchJI σI hsubsetI,
    exit_weight_positiveTripLaw μJ arrivalJ switchJI switchIJ σJ hsubsetJ,
    scaled_time_positiveTripLaw μI arrivalI σI hsubsetI,
    scaled_time_positiveTripLaw μJ arrivalJ σJ hsubsetJ,
    scaled_payment_positiveTripLaw μI arrivalI wI σI hsubsetI,
    scaled_payment_positiveTripLaw μJ arrivalJ wJ σJ hsubsetJ]

/-- Arbitrary measurable source prices with primitive policy trip/payment
moments have the native actual lifetime rate under the positive-trip law.
The identified aggregate still uses the original finite source measure. -/
theorem ae_calendar_lifetime_original_aggregate
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (hunitJ : singleStateTripMass μJ acceptAllPolicy = 1)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state))
    (hpayment : ∀ state, IntegrableOn (w state) (policy state) (gn21CycleMarkLaw μI μJ state)) :
    let νI := positiveTripLaw μI
    let νJ := positiveTripLaw μJ
    let rate := gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
      (w 0) (w 1) (policy 0) (policy 1)
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure νI νJ arrivalI arrivalJ switchIJ switchJI,
      Tendsto (fun t : ℝ => nullableCalendarEarning νI νJ initial w policy seed t / t) atTop (𝓝 rate) ∧
        calendarLifetime νI νJ initial w policy seed = rate := by
  letI := isProbabilityMeasure_positiveTripLaw μI hunitI
  letI := isProbabilityMeasure_positiveTripLaw μJ hunitJ
  have hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw (positiveTripLaw μI) (positiveTripLaw μJ) state)
        acceptAllPolicy := by
    intro state
    fin_cases state
    · change 0 < singleStateTripMass (positiveTripLaw μI) acceptAllPolicy
      rw [trip_mass_positiveTripLaw μI acceptAllPolicy (Set.Subset.refl _), hunitI]
      exact zero_lt_one
    · change 0 < singleStateTripMass (positiveTripLaw μJ) acceptAllPolicy
      rw [trip_mass_positiveTripLaw μJ acceptAllPolicy (Set.Subset.refl _), hunitJ]
      exact zero_lt_one
  have htime' : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw (positiveTripLaw μI) (positiveTripLaw μJ) state) := by
    intro state
    fin_cases state
    · exact (integrableOn_positiveTripLaw_iff μI _ (policy 0) (hsubset 0)).mpr (htime 0)
    · exact (integrableOn_positiveTripLaw_iff μJ _ (policy 1) (hsubset 1)).mpr (htime 1)
  have hpayment' : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw (positiveTripLaw μI) (positiveTripLaw μJ) state) := by
    intro state
    fin_cases state
    · exact (integrableOn_positiveTripLaw_iff μI _ (policy 0) (hsubset 0)).mpr (hpayment 0)
    · exact (integrableOn_positiveTripLaw_iff μJ _ (policy 1) (hsubset 1)).mpr (hpayment 1)
  have h := InitialStateRewardBridge.ae_calendar_lifetime_rate_eq_aggregate
    (positiveTripLaw μI) (positiveTripLaw μJ) arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier hw htime' hpayment'
  simpa only [aggregate_positiveTripLaw μI μJ arrivalI arrivalJ switchIJ switchJI
    (w 0) (w 1) (policy 0) (policy 1) (hsubset 0) (hsubset 1)] using h

/-- Native actual calendar laws use the positive trip probability and return
the original, unrestricted measured aggregate. Only the source's unit
positive-carrier mass and primitive trip moments are required. -/
theorem ae_structured_calendar_lifetime_original_aggregate
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (hunitJ : singleStateTripMass μJ acceptAllPolicy = 1)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (mI zI mJ zJ : ℝ)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ)
    (σI σJ : TripPolicy) (hσI : MeasurableSet σI) (hsubsetI : σI ⊆ acceptAllPolicy)
    (hσJ : MeasurableSet σJ) (hsubsetJ : σJ ⊆ acceptAllPolicy) :
    let νI := positiveTripLaw μI
    let νJ := positiveTripLaw μJ
    let w := pricePair mI zI mJ zJ switchIJ switchJI
    let policy := policyPair σI σJ
    let rate := gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
      (ctmcStructuredSurgePrice mI zI switchIJ switchJI)
      (ctmcStructuredSurgePrice mJ zJ switchJI switchIJ) σI σJ
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure νI νJ arrivalI arrivalJ switchIJ switchJI,
      Tendsto (fun t : ℝ => nullableCalendarEarning νI νJ initial w policy seed t / t) atTop (𝓝 rate) ∧
        calendarLifetime νI νJ initial w policy seed = rate := by
  letI := isProbabilityMeasure_positiveTripLaw μI hunitI
  letI := isProbabilityMeasure_positiveTripLaw μJ hunitJ
  have htI' := (integrableOn_positiveTripLaw_iff μI (fun τ => τ) acceptAllPolicy (Set.Subset.refl _)).mpr htI
  have htJ' := (integrableOn_positiveTripLaw_iff μJ (fun τ => τ) acceptAllPolicy (Set.Subset.refl _)).mpr htJ
  have hmassI : 0 < positiveTripLaw μI acceptAllPolicy := by
    rw [measure_positiveTripLaw μI acceptAllPolicy (Set.Subset.refl _),
      (ENNReal.toReal_eq_one_iff (μI acceptAllPolicy)).mp hunitI]
    exact zero_lt_one
  have hmassJ : 0 < positiveTripLaw μJ acceptAllPolicy := by
    rw [measure_positiveTripLaw μJ acceptAllPolicy (Set.Subset.refl _),
      (ENNReal.toReal_eq_one_iff (μJ acceptAllPolicy)).mp hunitJ]
    exact zero_lt_one
  have h := StructuredCalendarPricing.ae_structured_calendar_lifetime_eq_aggregate
    (positiveTripLaw μI) (positiveTripLaw μJ) arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial mI zI mJ zJ htI' htJ' hmassI hmassJ
    σI σJ hσI hsubsetI hσJ hsubsetJ
  simpa only [aggregate_positiveTripLaw μI μJ arrivalI arrivalJ switchIJ switchJI
    (ctmcStructuredSurgePrice mI zI switchIJ switchJI)
    (ctmcStructuredSurgePrice mJ zJ switchJI switchIJ) σI σJ hsubsetI hsubsetJ] using h

/-- Fully IC structured prices for the existing finite-measure source
domain. The actual mark law is restricted to positive lengths, while target
rates and null-policy-change conditions use the original source measure. -/
theorem theorem3_finite_source_prices_exist_and_calendar_ae_unique
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (hunitJ : singleStateTripMass μJ acceptAllPolicy = 1)
    (arrivalI arrivalJ switchIJ switchJI rho R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI) (hR2 : 0 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ)
    (hC : theorem3FeasibilityThresholdC
      (gn21ScaledStateTime μI arrivalI acceptAllPolicy)
      (gn21ScaledStateTime μJ arrivalJ acceptAllPolicy)
      (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy)
      (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy) switchIJ < rho)
    (hrho_one : rho < 1) :
    let νI := positiveTripLaw μI
    let νJ := positiveTripLaw μJ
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
        ∀ᵐ seed ∂gn21RawCycleSeedMeasure νI νJ arrivalI arrivalJ switchIJ switchJI,
          let current := calendarLifetime νI νJ initial w (policyPair σI σJ) seed
          let all := calendarLifetime νI νJ initial w (policyPair acceptAllPolicy acceptAllPolicy) seed
          current ≤ all ∧
            ((0 < μI (acceptAllPolicy \ σI) ∨ 0 < μJ (acceptAllPolicy \ σJ)) → current < all) ∧
            (current = all ↔ μI (acceptAllPolicy \ σI) = 0 ∧ μJ (acceptAllPolicy \ σJ) = 0) := by
  letI := isProbabilityMeasure_positiveTripLaw μI hunitI
  letI := isProbabilityMeasure_positiveTripLaw μJ hunitJ
  let T1 := gn21ScaledStateTime μI arrivalI acceptAllPolicy
  let Q1 := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy
  let z1 := R2 * theorem3NonsurgeZRatio rho T1 Q1 switchIJ
  let wI := ctmcStructuredSurgePrice R2 z1 switchIJ switchJI
  have htI' := (integrableOn_positiveTripLaw_iff μI (fun τ => τ) acceptAllPolicy (Set.Subset.refl _)).mpr htI
  have htJ' := (integrableOn_positiveTripLaw_iff μJ (fun τ => τ) acceptAllPolicy (Set.Subset.refl _)).mpr htJ
  have hmassI : 0 < positiveTripLaw μI acceptAllPolicy := by
    rw [measure_positiveTripLaw μI acceptAllPolicy (Set.Subset.refl _),
      (ENNReal.toReal_eq_one_iff (μI acceptAllPolicy)).mp hunitI]
    exact zero_lt_one
  have hmassJ : 0 < positiveTripLaw μJ acceptAllPolicy := by
    rw [measure_positiveTripLaw μJ acceptAllPolicy (Set.Subset.refl _),
      (ENNReal.toReal_eq_one_iff (μJ acceptAllPolicy)).mp hunitJ]
    exact zero_lt_one
  have hC' : theorem3FeasibilityThresholdC
      (gn21ScaledStateTime (positiveTripLaw μI) arrivalI acceptAllPolicy)
      (gn21ScaledStateTime (positiveTripLaw μJ) arrivalJ acceptAllPolicy)
      (gn21ExitWeightIntegral (positiveTripLaw μI) arrivalI switchIJ switchJI acceptAllPolicy)
      (gn21ExitWeightIntegral (positiveTripLaw μJ) arrivalJ switchJI switchIJ acceptAllPolicy)
      switchIJ < rho := by
    simpa only [scaled_time_positiveTripLaw μI arrivalI acceptAllPolicy (Set.Subset.refl _),
      scaled_time_positiveTripLaw μJ arrivalJ acceptAllPolicy (Set.Subset.refl _),
      exit_weight_positiveTripLaw μI arrivalI switchIJ switchJI acceptAllPolicy (Set.Subset.refl _),
      exit_weight_positiveTripLaw μJ arrivalJ switchJI switchIJ acceptAllPolicy (Set.Subset.refl _)] using hC
  have h := StructuredCalendarPricing.theorem3_fixed_prices_exist_and_calendar_ae_unique
    (positiveTripLaw μI) (positiveTripLaw μJ) arrivalI arrivalJ switchIJ switchJI rho R2
    harrivalI harrivalJ hswitchIJ hswitchJI hR2 htI' htJ' hmassI hmassJ hC' hrho_one
  rw [scaled_time_positiveTripLaw μI arrivalI acceptAllPolicy (Set.Subset.refl _),
    exit_weight_positiveTripLaw μI arrivalI switchIJ switchJI acceptAllPolicy (Set.Subset.refl _)] at h
  rcases h with ⟨m2, z2, hm2, hz2, hregI, hregJ, hrateI, hrateJ, hsurge, hcompare⟩
  have hrateI' : gn21MeasuredStateRewardRate μI arrivalI wI acceptAllPolicy = rho * R2 := by
    rw [← state_rate_positiveTripLaw μI arrivalI wI acceptAllPolicy (Set.Subset.refl _)]
    exact hrateI
  have hrateJ' : gn21MeasuredStateRewardRate μJ arrivalJ
      (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy = R2 := by
    rw [← state_rate_positiveTripLaw μJ arrivalJ
      (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy (Set.Subset.refl _)]
    exact hrateJ
  refine ⟨m2, z2, hm2, hz2, hregI, hregJ, hrateI', hrateJ', ?_, ?_⟩
  · intro σI hσI hsubsetI
    rw [← state_rate_positiveTripLaw μI arrivalI wI σI hsubsetI]
    exact hsurge σI hσI hsubsetI
  · intro σI σJ hσI hsubsetI hσJ hsubsetJ
    dsimp only
    intro initial
    have hc := hcompare σI σJ hσI hsubsetI hσJ hsubsetJ initial
    filter_upwards [hc] with seed hc
    simpa only [measure_positiveTripLaw μI (acceptAllPolicy \ σI) Set.diff_subset,
      measure_positiveTripLaw μJ (acceptAllPolicy \ σJ) Set.diff_subset] using hc

/-- General structured cutoff pricing on the exact finite source domain,
with an actual positive-trip raw calendar law and original measured targets. -/
theorem theorem3_finite_source_calendar_prices_and_initial_cutoff_exist
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (hunitJ : singleStateTripMass μJ acceptAllPolicy = 1)
    (arrivalI arrivalJ switchIJ switchJI R1 R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR1 : 0 ≤ R1) (hR1R2 : R1 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ) :
    let νI := positiveTripLaw μI
    let νJ := positiveTripLaw μJ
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
        ∀ᵐ seed ∂gn21RawCycleSeedMeasure νI νJ arrivalI arrivalJ switchIJ switchJI,
          calendarLifetime νI νJ initial w (policyPair σI σJ) seed ≤
            calendarLifetime νI νJ initial w (policyPair σstar acceptAllPolicy) seed := by
  letI := isProbabilityMeasure_positiveTripLaw μI hunitI
  letI := isProbabilityMeasure_positiveTripLaw μJ hunitJ
  have htI' := (integrableOn_positiveTripLaw_iff μI (fun τ => τ) acceptAllPolicy (Set.Subset.refl _)).mpr htI
  have htJ' := (integrableOn_positiveTripLaw_iff μJ (fun τ => τ) acceptAllPolicy (Set.Subset.refl _)).mpr htJ
  have hmassI : 0 < positiveTripLaw μI acceptAllPolicy := by
    rw [measure_positiveTripLaw μI acceptAllPolicy (Set.Subset.refl _),
      (ENNReal.toReal_eq_one_iff (μI acceptAllPolicy)).mp hunitI]
    exact zero_lt_one
  have hmassJ : 0 < positiveTripLaw μJ acceptAllPolicy := by
    rw [measure_positiveTripLaw μJ acceptAllPolicy (Set.Subset.refl _),
      (ENNReal.toReal_eq_one_iff (μJ acceptAllPolicy)).mp hunitJ]
    exact zero_lt_one
  rcases StructuredCalendarPricing.theorem3_calendar_prices_and_initial_cutoff_exist
      (positiveTripLaw μI) (positiveTripLaw μJ) arrivalI arrivalJ switchIJ switchJI R1 R2
      harrivalI harrivalJ hswitchIJ hswitchJI hR1 hR1R2 htI' htJ' hmassI hmassJ with
    ⟨m1, z1, m2, z2, σstar, hm1, hm2, hz2, hregI, hregJ, hopen, hstar_meas,
      hstar_subset, hshape, hrateI, hrateJ, hsurge, hcompare⟩
  have hrateI' : gn21MeasuredStateRewardRate μI arrivalI
      (ctmcStructuredSurgePrice m1 z1 switchIJ switchJI) acceptAllPolicy = R1 := by
    rw [← state_rate_positiveTripLaw μI arrivalI
      (ctmcStructuredSurgePrice m1 z1 switchIJ switchJI) acceptAllPolicy (Set.Subset.refl _)]
    exact hrateI
  have hrateJ' : gn21MeasuredStateRewardRate μJ arrivalJ
      (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy = R2 := by
    rw [← state_rate_positiveTripLaw μJ arrivalJ
      (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy (Set.Subset.refl _)]
    exact hrateJ
  refine ⟨m1, z1, m2, z2, σstar, hm1, hm2, hz2, hregI, hregJ, hopen, hstar_meas,
    hstar_subset, hshape, hrateI', hrateJ', ?_, hcompare⟩
  intro σI hσI hsubsetI
  rw [← state_rate_positiveTripLaw μI arrivalI
    (ctmcStructuredSurgePrice m1 z1 switchIJ switchJI) σI hsubsetI]
  exact hsurge σI hσI hsubsetI

end

end GN21DriverSurgePricing.PositiveTripLawBridge

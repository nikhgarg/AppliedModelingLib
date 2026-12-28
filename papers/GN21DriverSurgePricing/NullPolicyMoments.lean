import GN21DriverSurgePricing.NullPolicyCalendar
import AppliedModelingLib.Foundations.Probability.ExponentialMoments

/-!
# Moments of literal nullable state sojourns

A positive-mass state's stopped history is unchanged by replacing the other
state's policy. A null-mass state's sojourn instead consists of its actual
exponential switch head and zero payments. Both cases have means given by the
scaled time, earning, and exit-weight primitives.
-/

namespace GN21DriverSurgePricing.NullPolicyMoments

open MeasureTheory ProbabilityTheory
open NullPolicyCalendar
open scoped ENNReal ProbabilityTheory

noncomputable section

private def filledPolicy (initial : Fin 2) (policy : Fin 2 → TripPolicy) :
    Fin 2 → TripPolicy :=
  fun state => if state = initial then policy initial else acceptAllPolicy

@[simp] private theorem filledPolicy_initial
    (initial : Fin 2) (policy : Fin 2 → TripPolicy) :
    filledPolicy initial policy initial = policy initial := by
  simp [filledPolicy]

private theorem filledPolicy_properties
    (μI μJ : Measure TripLength) (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hmass : 0 < singleStateTripMass (gn21CycleMarkLaw μI μJ initial) (policy initial)) :
    (∀ state, MeasurableSet (filledPolicy initial policy state)) ∧
      (∀ state, filledPolicy initial policy state ⊆ acceptAllPolicy) ∧
        ∀ state, 0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state)
          (filledPolicy initial policy state) := by
  refine ⟨?_, ?_, ?_⟩
  · intro state
    dsimp [filledPolicy]
    split_ifs
    · exact hpolicy initial
    · exact measurableSet_acceptAllPolicy
  · intro state
    dsimp [filledPolicy]
    split_ifs
    · exact hsubset initial
    · exact Set.Subset.refl _
  · intro state
    dsimp [filledPolicy]
    split_ifs with hstate
    · simpa only [hstate] using hmass
    · exact hcarrier state

private theorem first_exit_time_congr
    (initial : Fin 2) (policy alternative : Fin 2 → TripPolicy)
    (hpolicy : policy initial = alternative initial) :
    gn21RawCalendarFirstExitAccumulatedTime initial policy =
      gn21RawCalendarFirstExitAccumulatedTime initial alternative := by
  funext seed
  exact first_exit_history_fold_congr_policy_at_initial initial policy alternative
    hpolicy 0 (fun elapsed history => elapsed + gn21RawPostThinningRaceHistoryTime history) seed

private theorem first_exit_earning_congr
    (initial : Fin 2) (w : PricingFunction) (policy alternative : Fin 2 → TripPolicy)
    (hpolicy : policy initial = alternative initial) :
    gn21RawCalendarFirstExitAccumulatedEarning initial w policy =
      gn21RawCalendarFirstExitAccumulatedEarning initial w alternative := by
  funext seed
  exact first_exit_history_fold_congr_policy_at_initial initial policy alternative
    hpolicy 0
    (fun earned history => earned + gn21RawPostThinningRaceHistoryEarning w history) seed

private theorem expected_time_eq_scaled
    (μ : Measure TripLength) (arrival switchIJ switchJI : ℝ) (σ : TripPolicy)
    (harrival : 0 < arrival) (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hσ : MeasurableSet σ) (hsubset : σ ⊆ acceptAllPolicy)
    (hmass : 0 < singleStateTripMass μ σ) :
    gn21ExpectedStateTimeInRenewalCycle arrival (singleStateTripMass μ σ) switchIJ
      (gn21StateCycleTime μ arrival σ) (gn21ExitWeightIntegral μ arrival switchIJ switchJI σ) =
      gn21ScaledStateTime μ arrival σ / gn21ExitWeightIntegral μ arrival switchIJ switchJI σ := by
  have hden := add_pos (mul_pos harrival hmass) hswitchIJ
  have hQ := gn21ExitWeightIntegral_pos_of_switch_pos μ arrival switchIJ switchJI σ
    harrival.le hswitchIJ (add_pos hswitchIJ hswitchJI) hσ hsubset
  unfold gn21ExpectedStateTimeInRenewalCycle gn21SubcycleLength gn21CrossSubcycleProb
    gn21StateCycleTime gn21ScaledStateTime
  field_simp [hmass.ne', harrival.ne', hden.ne', hQ.ne']

private theorem expected_earning_eq_scaled
    (μ : Measure TripLength) (arrival switchIJ switchJI : ℝ)
    (w : PricingFunction) (σ : TripPolicy)
    (harrival : 0 < arrival) (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hσ : MeasurableSet σ) (hsubset : σ ⊆ acceptAllPolicy)
    (hmass : 0 < singleStateTripMass μ σ) :
    gn21ExpectedStateEarningInRenewalCycle arrival (singleStateTripMass μ σ) switchIJ
      (gn21StateMeanEarning μ w σ) (gn21ExitWeightIntegral μ arrival switchIJ switchJI σ) =
      gn21ScaledStateEarning μ arrival w σ /
        gn21ExitWeightIntegral μ arrival switchIJ switchJI σ := by
  have hden := add_pos (mul_pos harrival hmass) hswitchIJ
  have hQ := gn21ExitWeightIntegral_pos_of_switch_pos μ arrival switchIJ switchJI σ
    harrival.le hswitchIJ (add_pos hswitchIJ hswitchJI) hσ hsubset
  unfold gn21ExpectedStateEarningInRenewalCycle gn21SubcycleEarning gn21CrossSubcycleProb
    gn21StateMeanEarning gn21ScaledStateEarning
  field_simp [hmass.ne', hden.ne', hQ.ne']

private theorem exit_weight_eq_switch_of_null
    (μ : Measure TripLength) (arrival switchIJ switchJI : ℝ)
    (σ : TripPolicy) (hnull : μ σ = 0) :
    gn21ExitWeightIntegral μ arrival switchIJ switchJI σ = switchIJ := by
  unfold gn21ExitWeightIntegral
  rw [Measure.restrict_eq_zero.mpr hnull]
  simp

section SourceLaw

variable (μI μJ : Measure TripLength)
variable (arrivalI arrivalJ switchIJ switchJI : ℝ)
variable [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
variable (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
variable (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)

include harrivalI harrivalJ hswitchIJ hswitchJI

/-- The actual stopped time has its scaled `T/Q` mean when the initial
policy has positive mass; the other policy may have null acceptance. -/
theorem time_moments_of_positive_initial_mass
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hmass : 0 < singleStateTripMass (gn21CycleMarkLaw μI μJ initial) (policy initial))
    (htime : IntegrableOn (fun τ : TripLength => τ) (policy initial)
      (gn21CycleMarkLaw μI μJ initial)) :
    Integrable (gn21RawCalendarFirstExitAccumulatedTime initial policy)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, gn21RawCalendarFirstExitAccumulatedTime initial policy seed
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        gn21ScaledStateTime (gn21CycleMarkLaw μI μJ initial)
          (if initial = 0 then arrivalI else arrivalJ) (policy initial) /
        gn21ExitWeightIntegral (gn21CycleMarkLaw μI μJ initial)
          (if initial = 0 then arrivalI else arrivalJ)
          (if initial = 0 then switchIJ else switchJI)
          (if initial = 0 then switchJI else switchIJ) (policy initial) := by
  have haux := filledPolicy_properties μI μJ initial policy hpolicy hsubset hcarrier hmass
  have htimeAux : IntegrableOn (fun τ : TripLength => τ)
      (filledPolicy initial policy initial) (gn21CycleMarkLaw μI μJ initial) := by
    simpa only [filledPolicy_initial] using htime
  have hfold := first_exit_time_congr initial policy (filledPolicy initial policy)
    (filledPolicy_initial initial policy).symm
  constructor
  · rw [hfold]
    exact integrable_gn21RawCalendarFirstExitAccumulatedTime μI μJ
      arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      initial (filledPolicy initial policy) haux.1 haux.2.1 haux.2.2 htimeAux
  · rw [hfold, integral_gn21RawCalendarFirstExitAccumulatedTime_eq_expectedStateTimeInRenewalCycle
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      initial (filledPolicy initial policy) haux.1 haux.2.1 haux.2.2 htimeAux]
    simp only [filledPolicy_initial]
    fin_cases initial
    · simpa [gn21CycleMarkLaw, gn21CycleClockRate, gn21ArrivalClockIndex,
        RawTwoStateCTMC.switchClockIndex,
        AppliedModelingLib.Probability.TwoStateSwitching.otherState] using
        expected_time_eq_scaled μI arrivalI switchIJ switchJI (policy 0)
          harrivalI hswitchIJ hswitchJI (hpolicy 0) (hsubset 0)
          (by simpa [gn21CycleMarkLaw] using hmass)
    · simpa [gn21CycleMarkLaw, gn21CycleClockRate, gn21ArrivalClockIndex,
        RawTwoStateCTMC.switchClockIndex,
        AppliedModelingLib.Probability.TwoStateSwitching.otherState] using
        expected_time_eq_scaled μJ arrivalJ switchJI switchIJ (policy 1)
          harrivalJ hswitchJI hswitchIJ (hpolicy 1) (hsubset 1)
          (by simpa [gn21CycleMarkLaw] using hmass)

/-- Actual stopped payments have their scaled `W/Q` mean without a
positive-mass requirement on the policy in the other state. -/
theorem earning_moments_of_positive_initial_mass
    (initial : Fin 2) (w : PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hmass : 0 < singleStateTripMass (gn21CycleMarkLaw μI μJ initial) (policy initial))
    (hpayment : IntegrableOn w (policy initial) (gn21CycleMarkLaw μI μJ initial)) :
    Integrable (gn21RawCalendarFirstExitAccumulatedEarning initial w policy)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, gn21RawCalendarFirstExitAccumulatedEarning initial w policy seed
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        gn21ScaledStateEarning (gn21CycleMarkLaw μI μJ initial)
          (if initial = 0 then arrivalI else arrivalJ) w (policy initial) /
        gn21ExitWeightIntegral (gn21CycleMarkLaw μI μJ initial)
          (if initial = 0 then arrivalI else arrivalJ)
          (if initial = 0 then switchIJ else switchJI)
          (if initial = 0 then switchJI else switchIJ) (policy initial) := by
  have haux := filledPolicy_properties μI μJ initial policy hpolicy hsubset hcarrier hmass
  have hpaymentAux : IntegrableOn w (filledPolicy initial policy initial)
      (gn21CycleMarkLaw μI μJ initial) := by
    simpa only [filledPolicy_initial] using hpayment
  have hfold := first_exit_earning_congr initial w policy (filledPolicy initial policy)
    (filledPolicy_initial initial policy).symm
  constructor
  · rw [hfold]
    exact integrable_gn21RawCalendarFirstExitAccumulatedEarning μI μJ
      arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      initial w (filledPolicy initial policy) haux.1 haux.2.1 haux.2.2 hpaymentAux
  · rw [hfold, integral_gn21RawCalendarFirstExitAccumulatedEarning_eq_expectedStateEarningInRenewalCycle
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      initial w (filledPolicy initial policy) haux.1 haux.2.1 haux.2.2 hpaymentAux]
    simp only [filledPolicy_initial]
    fin_cases initial
    · simpa [gn21CycleMarkLaw, gn21CycleClockRate, gn21ArrivalClockIndex,
        RawTwoStateCTMC.switchClockIndex,
        AppliedModelingLib.Probability.TwoStateSwitching.otherState] using
        expected_earning_eq_scaled μI arrivalI switchIJ switchJI w (policy 0)
          harrivalI hswitchIJ hswitchJI (hpolicy 0) (hsubset 0)
          (by simpa [gn21CycleMarkLaw] using hmass)
    · simpa [gn21CycleMarkLaw, gn21CycleClockRate, gn21ArrivalClockIndex,
        RawTwoStateCTMC.switchClockIndex,
        AppliedModelingLib.Probability.TwoStateSwitching.otherState] using
        expected_earning_eq_scaled μJ arrivalJ switchJI switchIJ w (policy 1)
          harrivalJ hswitchJI hswitchIJ (hpolicy 1) (hsubset 1)
          (by simpa [gn21CycleMarkLaw] using hmass)

/-- The actual switch-only head at null acceptance is integrable with mean
`1 / λ`; its law comes from the same deterministic head/tail source map. -/
theorem null_switch_head_time_moments
    (initial : Fin 2) (σ : TripPolicy) (hσ : MeasurableSet σ)
    (hnull : gn21CycleMarkLaw μI μJ initial σ = 0) :
    Integrable (fun seed => (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        1 / (if initial = 0 then switchIJ else switchJI) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let rate := if initial = 0 then switchIJ else switchJI
  have hrate : 0 < rate := by
    dsimp [rate]
    split_ifs
    · exact hswitchIJ
    · exact hswitchJI
  letI : IsProbabilityMeasure P := isProbabilityMeasure_gn21RawCycleSeedMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
  letI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  have hjoint : HasLaw (gn21RawSwitchFirstHeadAndNextCycleSeed initial)
      ((expMeasure rate).prod P) P := by
    by_cases hstate : initial = 0 <;>
      simpa [rate, P, hstate] using raw_switch_head_and_next_seed_hasLaw_of_policy_null
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      initial σ hσ hnull
  have hhead : HasLaw (fun seed => (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1)
      (expMeasure rate) P := by
    simpa only [Function.comp_def] using
      (measurePreserving_fst (μ := expMeasure rate) (ν := P)).hasLaw.comp hjoint
  constructor
  · have hpreserving := hhead.measurePreserving
      (measurable_fst.comp (measurable_gn21RawSwitchFirstHeadAndNextCycleSeed initial))
    have h := hpreserving.integrable_comp_of_integrable
      (AppliedModelingLib.Probability.integrable_id_expMeasure hrate)
    simpa only [Function.comp_def] using h
  · exact hhead.integral_eq.trans (AppliedModelingLib.Probability.integral_id_expMeasure hrate)

/-- Every nullable literal sojourn has integrable time and the actual
scaled `T/Q` mean, including its switch-only null-policy branch. -/
theorem nullable_sojourn_time_moments
    (initial : Fin 2) (w : PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (htime : IntegrableOn (fun τ : TripLength => τ) (policy initial)
      (gn21CycleMarkLaw μI μJ initial)) :
    Integrable (fun seed => (nullableSojournSummary μI μJ initial w policy seed).1)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, (nullableSojournSummary μI μJ initial w policy seed).1
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        gn21ScaledStateTime (gn21CycleMarkLaw μI μJ initial)
          (if initial = 0 then arrivalI else arrivalJ) (policy initial) /
        gn21ExitWeightIntegral (gn21CycleMarkLaw μI μJ initial)
          (if initial = 0 then arrivalI else arrivalJ)
          (if initial = 0 then switchIJ else switchJI)
          (if initial = 0 then switchJI else switchIJ) (policy initial) := by
  classical
  by_cases hnull : gn21CycleMarkLaw μI μJ initial (policy initial) = 0
  · have hhead := null_switch_head_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI initial (policy initial) (hpolicy initial) hnull
    have htimeZero := singleStateTripTime_eq_zero_of_measure_zero
      (gn21CycleMarkLaw μI μJ initial) (policy initial) hnull
    have hQ := exit_weight_eq_switch_of_null (gn21CycleMarkLaw μI μJ initial)
      (if initial = 0 then arrivalI else arrivalJ)
      (if initial = 0 then switchIJ else switchJI)
      (if initial = 0 then switchJI else switchIJ) (policy initial) hnull
    constructor
    · simpa only [nullableSojournSummary, nullableSojournStep, if_pos hnull] using hhead.1
    · simpa only [nullableSojournSummary, nullableSojournStep, if_pos hnull,
        gn21ScaledStateTime, htimeZero, mul_zero, add_zero, hQ] using hhead.2
  · letI : IsProbabilityMeasure (gn21CycleMarkLaw μI μJ initial) := by
      fin_cases initial <;> simp only [gn21CycleMarkLaw] <;> infer_instance
    have hmass := singleStateTripMass_pos_of_measure_ne_zero_ne_top
      (gn21CycleMarkLaw μI μJ initial) (policy initial) hnull (measure_ne_top _ _)
    simpa only [nullableSojournSummary, nullableSojournStep, if_neg hnull] using
      time_moments_of_positive_initial_mass μI μJ arrivalI arrivalJ switchIJ switchJI
        harrivalI harrivalJ hswitchIJ hswitchJI initial policy hpolicy hsubset hcarrier hmass htime

/-- Every nullable literal sojourn has integrable payments and scaled
`W/Q` mean. The actual null-policy branch earns zero rather than using a
conditional accepted-trip formula with zero mass. -/
theorem nullable_sojourn_earning_moments
    (initial : Fin 2) (w : PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hpayment : IntegrableOn w (policy initial) (gn21CycleMarkLaw μI μJ initial)) :
    Integrable (fun seed => (nullableSojournSummary μI μJ initial w policy seed).2)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, (nullableSojournSummary μI μJ initial w policy seed).2
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        gn21ScaledStateEarning (gn21CycleMarkLaw μI μJ initial)
          (if initial = 0 then arrivalI else arrivalJ) w (policy initial) /
        gn21ExitWeightIntegral (gn21CycleMarkLaw μI μJ initial)
          (if initial = 0 then arrivalI else arrivalJ)
          (if initial = 0 then switchIJ else switchJI)
          (if initial = 0 then switchJI else switchIJ) (policy initial) := by
  classical
  letI : IsProbabilityMeasure
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) :=
    isProbabilityMeasure_gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI
  by_cases hnull : gn21CycleMarkLaw μI μJ initial (policy initial) = 0
  · have hW := gn21ScaledStateEarning_eq_zero_of_measure_zero
      (gn21CycleMarkLaw μI μJ initial)
      (if initial = 0 then arrivalI else arrivalJ) w (policy initial) hnull
    constructor
    · simpa only [nullableSojournSummary, nullableSojournStep, if_pos hnull] using
        (integrable_const (0 : ℝ) : Integrable (fun _ : GN21RawCycleSeed => (0 : ℝ))
          (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI))
    · simp only [nullableSojournSummary, nullableSojournStep, if_pos hnull,
        integral_zero, hW, zero_div]
  · letI : IsProbabilityMeasure (gn21CycleMarkLaw μI μJ initial) := by
      fin_cases initial <;> simp only [gn21CycleMarkLaw] <;> infer_instance
    have hmass := singleStateTripMass_pos_of_measure_ne_zero_ne_top
      (gn21CycleMarkLaw μI μJ initial) (policy initial) hnull (measure_ne_top _ _)
    simpa only [nullableSojournSummary, nullableSojournStep, if_neg hnull] using
      earning_moments_of_positive_initial_mass μI μJ arrivalI arrivalJ switchIJ switchJI
        harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier
        hmass hpayment

end SourceLaw

end

end GN21DriverSurgePricing.NullPolicyMoments

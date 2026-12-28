import GN21DriverSurgePricing.NullPolicyOccupation
import GN21DriverSurgePricing.DomainBridge

/-!
# A boundary of the mass-normalized Lean model

A continuous positive-trip law and the open policy pair `(∅, (0, ∞))`
give different values for the older mass-normalized totalization and the
literal calendar process. The null state retains positive open waiting time.
This comparison concerns the two Lean models, not the meaning of a printed
quotient outside its nonzero normalization domain.
-/

namespace GN21DriverSurgePricing.NullPolicyModelBoundary

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open AppliedModelingLib AppliedModelingLib.Probability
open scoped ENNReal Topology

/-- A common atom-free trip distribution with unit positive first moment. -/
def tripLaw : Measure TripLength := expMeasure 1

instance : IsProbabilityMeasure tripLaw := isProbabilityMeasure_expMeasure zero_lt_one

instance : NoAtoms tripLaw := by
  unfold tripLaw expMeasure gammaMeasure
  infer_instance

theorem tripLaw_acceptAll_mass : singleStateTripMass tripLaw acceptAllPolicy = 1 := by
  let M : Exponential.Model := Exponential.Model.mk 1 zero_lt_one
  simpa [singleStateTripMass, tripLaw, acceptAllPolicy, positiveTripLengths,
    Exponential.Model.measure, M] using
    M.measure_Ioi_toReal (x := 0) (le_refl 0)

theorem tripLaw_acceptAll_measure : tripLaw acceptAllPolicy = 1 :=
  (ENNReal.toReal_eq_one_iff _).mp tripLaw_acceptAll_mass

theorem ae_positive_trip : ∀ᵐ τ ∂tripLaw, τ ∈ acceptAllPolicy := by
  apply (ae_mem_iff_measure_eq measurableSet_acceptAllPolicy.nullMeasurableSet).2
  rw [tripLaw_acceptAll_measure, measure_univ]

theorem tripLaw_restrict_acceptAll : tripLaw.restrict acceptAllPolicy = tripLaw :=
  Measure.restrict_eq_self_of_ae_mem ae_positive_trip

theorem trip_time_integrable : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy tripLaw := by
  rw [IntegrableOn, tripLaw_restrict_acceptAll]
  exact integrable_id_expMeasure zero_lt_one

theorem trip_time_mean : singleStateTripTime tripLaw acceptAllPolicy = 1 := by
  unfold singleStateTripTime
  rw [tripLaw_restrict_acceptAll]
  simpa [tripLaw] using integral_id_expMeasure (rate := 1) zero_lt_one

/-- All driver-arrival and world-clock rates in this example are one. -/
def policy : Fin 2 → TripPolicy := fun state => if state = 0 then ∅ else acceptAllPolicy

/-- The surge state pays twice the length; the other state pays the length. -/
def prices : Fin 2 → PricingFunction :=
  fun state => multiplicativePricing (if state = 0 then 1 else 2)

theorem policy_open : dynamicFeasibleOpenPolicy policy := by
  intro state
  fin_cases state
  · exact ⟨Set.empty_subset _, isOpen_empty⟩
  · exact ⟨Set.Subset.rfl, isOpen_Ioi⟩

theorem policy_measurable : ∀ state, MeasurableSet (policy state) :=
  fun state => (policy_open state).2.measurableSet

theorem policy_subset : ∀ state, policy state ⊆ acceptAllPolicy :=
  fun state => (policy_open state).1

theorem price_measurable : ∀ state, Measurable (prices state) :=
  fun state => (continuous_multiplicativePricing (if state = 0 then 1 else 2)).measurable

theorem carrier_mass_positive : ∀ state,
    0 < singleStateTripMass (gn21CycleMarkLaw tripLaw tripLaw state) acceptAllPolicy := by
  intro state
  fin_cases state <;> simp [gn21CycleMarkLaw, tripLaw_acceptAll_mass]

theorem policy_time_integrable : ∀ state,
    IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw tripLaw tripLaw state) := by
  intro state
  fin_cases state
  · simp [policy, gn21CycleMarkLaw]
  · simpa [policy, gn21CycleMarkLaw] using trip_time_integrable

theorem policy_payment_integrable : ∀ state,
    IntegrableOn (prices state) (policy state)
      (gn21CycleMarkLaw tripLaw tripLaw state) := by
  intro state
  exact integrableOn_multiplicativePricing _ _ _ (policy_time_integrable state)

/-- The empty state contributes the mean of its literal unit-rate switch
clock, even though its accepted-trip mass and payment are both zero. -/
theorem actual_null_state_mean_time :
    (∫ seed, NullPolicyOccupation.cycleStateTime tripLaw tripLaw 0 policy seed
      ∂gn21RawCycleSeedMeasure tripLaw tripLaw 1 1 1 1) = 1 := by
  have h := NullPolicyOccupation.cycle_state_time_moments
    tripLaw tripLaw 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    0 policy policy_measurable policy_subset carrier_mass_positive policy_time_integrable
  simpa [policy, gn21ScaledStateTime_empty, gn21ExitWeightIntegral_empty] using h.2

theorem acceptAll_exit_weight :
    gn21ExitWeightIntegral tripLaw 1 1 1 acceptAllPolicy = 4 / 3 := by
  have hExp : Integrable (fun τ : ℝ => Real.exp ((-2) * τ)) tripLaw :=
    integrable_exp_mul_id_expMeasure (rate := 1) (tilt := -2) zero_lt_one (by norm_num)
  have hExpMean : (∫ τ, Real.exp ((-2) * τ) ∂tripLaw) = 1 / 3 := by
    convert integral_exp_mul_id_expMeasure
      (rate := 1) (tilt := -2) zero_lt_one (by norm_num) using 1
    norm_num [tripLaw]
  have hfun : gn21SwitchProb 1 1 =
      fun τ => (1 / 2 : ℝ) * (1 - Real.exp ((-2) * τ)) := by
    funext τ
    unfold gn21SwitchProb twoStateCtmcSwitchProb
    norm_num
  unfold gn21ExitWeightIntegral
  rw [tripLaw_restrict_acceptAll, hfun, integral_const_mul,
    integral_sub (integrable_const 1) hExp, integral_const, hExpMean]
  norm_num [MeasureTheory.measureReal_def]

theorem acceptAll_scaled_time : gn21ScaledStateTime tripLaw 1 acceptAllPolicy = 2 := by
  norm_num [gn21ScaledStateTime, trip_time_mean]

theorem acceptAll_scaled_earning (m : ℝ) :
    gn21ScaledStateEarning tripLaw 1 (multiplicativePricing m) acceptAllPolicy = m := by
  rw [gn21ScaledStateEarning_multiplicativePricing, acceptAll_scaled_time]
  ring

theorem acceptAll_state_rate (m : ℝ) :
    gn21MeasuredStateRewardRate tripLaw 1 (multiplicativePricing m) acceptAllPolicy = m / 2 := by
  rw [gn21MeasuredStateRewardRate_eq_scaled_primitives tripLaw 1
    (multiplicativePricing m) acceptAllPolicy
    (by rw [tripLaw_acceptAll_mass]; norm_num)
    (by rw [tripLaw_acceptAll_mass]; norm_num),
    acceptAll_scaled_earning, acceptAll_scaled_time]

/-- The example satisfies the source's stronger surge-state premise: one
open surge policy has higher state reward than every open non-surge policy. -/
theorem source_surge_dominance :
    gn21SourceSurgeStateDominance (fun _ => tripLaw) (fun _ => 1) prices := by
  refine ⟨acceptAllPolicy, Set.Subset.rfl, isOpen_Ioi, ?_⟩
  intro σ hsubset hopen
  change gn21MeasuredStateRewardRate tripLaw 1 (multiplicativePricing 1) σ <
    gn21MeasuredStateRewardRate tripLaw 1 (multiplicativePricing 2) acceptAllPolicy
  rw [acceptAll_state_rate]
  norm_num only
  by_cases hmass : singleStateTripMass tripLaw σ = 0
  · simp [gn21MeasuredStateRewardRate, gn21StateRewardRate, gn21StateMeanEarning, hmass]
  · rw [gn21MeasuredStateRewardRate_eq_scaled_primitives tripLaw 1
      (multiplicativePricing 1) σ hmass (by simpa using hmass)]
    rw [gn21ScaledStateEarning_multiplicativePricing]
    have hT := gn21ScaledStateTime_pos_of_nonneg tripLaw 1 σ
      (by norm_num) hopen.measurableSet hsubset
    apply (div_lt_one hT).2
    linarith

/-- The old totalization attributes no time to the empty non-surge state. -/
theorem old_left_fraction :
    gn21MeasuredTimeFraction tripLaw tripLaw 1 1 1 1 ∅ acceptAllPolicy = 0 := by
  simp [gn21MeasuredTimeFraction, gn21TimeFractionFormula, singleStateTripMass]

/-- The old totalization attributes all time to the accept-all surge state. -/
theorem old_right_fraction :
    gn21MeasuredTimeFraction tripLaw tripLaw 1 1 1 1 acceptAllPolicy ∅ = 1 := by
  simp [gn21MeasuredTimeFraction, gn21TimeFractionFormula, gn21StateCycleTime,
    gn21ExitWeightIntegral_empty, singleStateTripMass_empty, tripLaw_acceptAll_mass,
    trip_time_mean]

theorem old_reward :
    gn21MeasuredDynamicReward tripLaw tripLaw 1 1 1 1
      (multiplicativePricing 1) (multiplicativePricing 2) ∅ acceptAllPolicy = 1 := by
  simp [gn21MeasuredDynamicReward, gn21DynamicRewardFormula,
    old_left_fraction, old_right_fraction, acceptAll_state_rate]

/-- Actual aggregate accounting retains the null-state mean holding time. -/
theorem physical_reward :
    gn21MeasuredAggregateRewardPrimitives tripLaw tripLaw 1 1 1 1
      (multiplicativePricing 1) (multiplicativePricing 2) ∅ acceptAllPolicy = 3 / 5 := by
  simp [gn21MeasuredAggregateRewardPrimitives, gn21AggregateDynamicReward,
    gn21ExitWeightIntegral_empty, gn21ScaledStateTime_empty,
    gn21ScaledStateEarning_empty, acceptAll_exit_weight,
    acceptAll_scaled_time, acceptAll_scaled_earning]
  norm_num

theorem physical_left_fraction :
    NullPolicyOccupation.scaledOccupationFraction tripLaw tripLaw 1 1 1 1
      ∅ acceptAllPolicy 0 = 2 / 5 := by
  simp [NullPolicyOccupation.scaledOccupationFraction, gn21ExitWeightIntegral_empty,
    gn21ScaledStateTime_empty, acceptAll_exit_weight, acceptAll_scaled_time]
  norm_num

theorem physical_right_fraction :
    NullPolicyOccupation.scaledOccupationFraction tripLaw tripLaw 1 1 1 1
      ∅ acceptAllPolicy 1 = 3 / 5 := by
  simp [NullPolicyOccupation.scaledOccupationFraction, gn21ExitWeightIntegral_empty,
    gn21ScaledStateTime_empty, acceptAll_exit_weight, acceptAll_scaled_time]
  norm_num

/-- Strict disagreement follows from a proper smooth law and primitive
positive moments, not from a supplied comparison of the two reward models. -/
theorem physical_reward_lt_old_totalization :
    gn21MeasuredAggregateRewardPrimitives tripLaw tripLaw 1 1 1 1
        (multiplicativePricing 1) (multiplicativePricing 2) ∅ acceptAllPolicy <
      gn21MeasuredDynamicReward tripLaw tripLaw 1 1 1 1
        (multiplicativePricing 1) (multiplicativePricing 2) ∅ acceptAllPolicy := by
  rw [physical_reward, old_reward]
  norm_num

theorem physical_left_fraction_ne_old_totalization :
    NullPolicyOccupation.scaledOccupationFraction tripLaw tripLaw 1 1 1 1
        ∅ acceptAllPolicy 0 ≠
      gn21MeasuredTimeFraction tripLaw tripLaw 1 1 1 1 ∅ acceptAllPolicy := by
  rw [physical_left_fraction, old_left_fraction]
  norm_num

/-- The literal source-clock calendar process realizes the smaller physical
rate over all real times and in the lifetime liminf. -/
theorem ae_calendar_reward_is_physical :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure tripLaw tripLaw 1 1 1 1,
      Tendsto (fun t : ℝ =>
        CalendarHistoryEarnings.nullableCalendarEarning tripLaw tripLaw 0 prices policy seed t / t)
        atTop (𝓝 (3 / 5 : ℝ)) ∧
      Filter.liminf (fun t : ℝ =>
        CalendarHistoryEarnings.nullableCalendarEarning tripLaw tripLaw 0 prices policy seed t / t)
        atTop = 3 / 5 := by
  have h := NullPolicyRewardBridge.ae_calendar_lifetime_rate_eq_aggregate
    tripLaw tripLaw 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    prices policy policy_measurable policy_subset carrier_mass_positive
    price_measurable policy_time_integrable policy_payment_integrable
  simpa only [prices, policy, if_pos rfl, ite_true,
    if_neg (show (1 : Fin 2) ≠ 0 by decide), physical_reward] using h

/-- Open waiting in the empty state has positive physical time share. -/
theorem ae_calendar_left_occupation_is_physical :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure tripLaw tripLaw 1 1 1 1,
      Tendsto (fun t : ℝ =>
        NullPolicyOccupation.nullableCalendarOccupation tripLaw tripLaw 0 policy seed t / t)
        atTop (𝓝 (2 / 5 : ℝ)) := by
  have h := NullPolicyOccupation.ae_calendar_occupation_fraction_eq_scaled
    tripLaw tripLaw 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    policy policy_measurable policy_subset carrier_mass_positive policy_time_integrable
  filter_upwards [h] with seed hseed
  simpa only [policy, if_pos rfl, ite_true, if_neg (show (1 : Fin 2) ≠ 0 by decide),
    physical_left_fraction] using hseed 0

/-- The older totalized reward cannot be identified with this literal
calendar process's lifetime rate. -/
theorem ae_calendar_lifetime_ne_old_totalization :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure tripLaw tripLaw 1 1 1 1,
      Filter.liminf (fun t : ℝ =>
        CalendarHistoryEarnings.nullableCalendarEarning tripLaw tripLaw 0 prices policy seed t / t)
          atTop ≠
        gn21MeasuredDynamicReward tripLaw tripLaw 1 1 1 1
          (multiplicativePricing 1) (multiplicativePricing 2) ∅ acceptAllPolicy := by
  filter_upwards [ae_calendar_reward_is_physical] with seed hseed
  rw [hseed.2, old_reward]
  norm_num

/-- The physical occupation process does not converge to the older
zero-accepted-mass time-fraction totalization. -/
theorem ae_calendar_left_occupation_not_old_totalization :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure tripLaw tripLaw 1 1 1 1,
      ¬ Tendsto (fun t : ℝ =>
        NullPolicyOccupation.nullableCalendarOccupation tripLaw tripLaw 0 policy seed t / t)
        atTop (𝓝 (gn21MeasuredTimeFraction tripLaw tripLaw 1 1 1 1 ∅ acceptAllPolicy)) := by
  filter_upwards [ae_calendar_left_occupation_is_physical] with seed hseed
  intro hold
  have heq := tendsto_nhds_unique hseed hold
  rw [old_left_fraction] at heq
  norm_num at heq

end

end GN21DriverSurgePricing.NullPolicyModelBoundary

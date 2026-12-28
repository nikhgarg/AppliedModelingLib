import GN21DriverSurgePricing.NullPolicyOccupation
import GN21DriverSurgePricing.InitialStateRewardBridge
import GN21DriverSurgePricing.InitialStateOccupation

/-!
# Physical occupation and dynamic reward decomposition

The source's state reward rates are weighted by occupation of the actual
calendar: open time and the whole duration of trips started in that state.
Scaled occupation fractions retain the waiting time of a null-acceptance
state. The one-state reward still vanishes there, so the dynamic decomposition
continues to hold without a positive-acceptance premise.
-/

namespace GN21DriverSurgePricing.SourceRewardDecomposition

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open NullPolicyCalendar NullPolicyOccupation CalendarHistoryEarnings
open scoped Topology

/-- The measured aggregate equals the state reward rates weighted by scaled
calendar occupation, including a zero-accepted-mass state. -/
theorem aggregate_eq_scaled_occupation_weighted_state_rates
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (wI wJ : PricingFunction) (σI σJ : TripPolicy)
    (hσI : MeasurableSet σI) (hσJ : MeasurableSet σJ)
    (hsubI : σI ⊆ acceptAllPolicy) (hsubJ : σJ ⊆ acceptAllPolicy) :
    gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
      wI wJ σI σJ =
      scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI σI σJ 0 *
        gn21MeasuredStateRewardRate μI arrivalI wI σI +
      scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI σI σJ 1 *
        gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ := by
  have hWI := gn21ScaledStateEarning_eq_reward_mul_scaled_time_of_measuredStateRewardRate_endpoint
    μI arrivalI (gn21MeasuredStateRewardRate μI arrivalI wI σI) wI σI
    harrivalI hσI hsubI rfl
  have hWJ := gn21ScaledStateEarning_eq_reward_mul_scaled_time_of_measuredStateRewardRate_endpoint
    μJ arrivalJ (gn21MeasuredStateRewardRate μJ arrivalJ wJ σJ) wJ σJ
    harrivalJ hσJ hsubJ rfl
  unfold gn21MeasuredAggregateRewardPrimitives gn21AggregateDynamicReward
    scaledOccupationFraction
  simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, if_true]
  rw [hWI, hWJ]
  have hden :
      gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI *
          gn21ScaledStateTime μJ arrivalJ σJ +
        gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ *
          gn21ScaledStateTime μI arrivalI σI =
      gn21ScaledStateTime μI arrivalI σI *
          gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ +
        gn21ScaledStateTime μJ arrivalJ σJ *
          gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI := by ring
  rw [hden]
  simp only [div_eq_mul_inv]
  ring

/-- Native calendar laws jointly establish the source dynamic decomposition
and both physical occupation limits. Neither desired convergence nor a
renewal/IID record is a caller premise. The event is for the given policy. -/
theorem ae_calendar_reward_decomposition
    (μI μJ : Measure TripLength) [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state))
    (hpayment : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    let rate :=
      scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI
        (policy 0) (policy 1) 0 *
        gn21MeasuredStateRewardRate μI arrivalI (w 0) (policy 0) +
      scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI
        (policy 0) (policy 1) 1 *
        gn21MeasuredStateRewardRate μJ arrivalJ (w 1) (policy 1)
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      (∀ state : Fin 2, Tendsto
        (fun t : ℝ => InitialStateOccupation.nullableCalendarOccupation
          μI μJ initial state policy seed t / t) atTop
        (𝓝 (scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI
          (policy 0) (policy 1) state))) ∧
      Tendsto (fun t : ℝ => nullableCalendarEarning μI μJ initial w policy seed t / t)
        atTop (𝓝 rate) ∧
      Filter.liminf (fun t : ℝ => nullableCalendarEarning μI μJ initial w policy seed t / t)
        atTop = rate := by
  have hreward := InitialStateRewardBridge.ae_calendar_lifetime_rate_eq_aggregate
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    initial w policy hpolicy hsubset hcarrier hw htime hpayment
  have hoccupation := InitialStateOccupation.ae_calendar_occupation_fraction_eq_scaled
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    initial policy hpolicy hsubset hcarrier htime
  have hdecomp := aggregate_eq_scaled_occupation_weighted_state_rates
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ
    (w 0) (w 1) (policy 0) (policy 1)
    (hpolicy 0) (hpolicy 1) (hsubset 0) (hsubset 1)
  filter_upwards [hreward, hoccupation] with seed hR hO
  exact ⟨hO, by simpa only [hdecomp] using hR⟩

end

end GN21DriverSurgePricing.SourceRewardDecomposition

import GN21DriverSurgePricing.NullPolicyRewardBridge

/-!
# Nullable calendar earnings from either initial world state

Starting in state one reverses the order of the two actual sojourns. The first
sojourn's literal fresh tail preserves the source law, so reversing this order
does not change the sum of their time or payment means. The calendar process
and its histories retain the specified initial state throughout.
-/

namespace GN21DriverSurgePricing.InitialStateRewardBridge

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open NullPolicyCalendar NullPolicyMoments CalendarHistoryEarnings
open AppliedModelingLib.Probability
open scoped Topology

private theorem integrable_sum_on_preserving_tail
    {P : Measure GN21RawCycleSeed} {first second : GN21RawCycleSeed → ℝ}
    {tail : GN21RawCycleSeed → GN21RawCycleSeed}
    (htail : MeasurePreserving tail P P) (hfirst : Integrable first P)
    (hsecond : Integrable second P) :
    Integrable (fun seed => first seed + second (tail seed)) P ∧
      (∫ seed, first seed + second (tail seed) ∂P) =
        (∫ seed, first seed ∂P) + ∫ seed, second seed ∂P := by
  have hcomp := htail.integrable_comp_of_integrable hsecond
  refine ⟨hfirst.add hcomp, ?_⟩
  change (∫ seed, first seed + (second ∘ tail) seed ∂P) = _
  rw [integral_add hfirst hcomp]
  congr 1
  exact htail.hasLaw.integral_comp hsecond.aestronglyMeasurable

section SourceLaw

variable (μI μJ : Measure TripLength) (arrivalI arrivalJ switchIJ switchJI : ℝ)
variable [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
variable (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
variable (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)

include harrivalI harrivalJ hswitchIJ hswitchJI

/-- The actual cycle history has the same positive time mean from either
initial state; null policies contribute their literal switch holding time. -/
theorem cycle_time_moments
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    Integrable (fun seed => historyTime (nullableCycleHistory μI μJ initial policy seed))
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, historyTime (nullableCycleHistory μI μJ initial policy seed)
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        gn21ScaledStateTime μI arrivalI (policy 0) /
            gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) +
          gn21ScaledStateTime μJ arrivalJ (policy 1) /
            gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) ∧
      0 < ∫ seed, historyTime (nullableCycleHistory μI μJ initial policy seed)
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  have hzero := NullPolicyRewardBridge.cycle_time_moments
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    w policy hpolicy hsubset hcarrier hw htime
  fin_cases initial
  · change Integrable (fun seed => historyTime (nullableCycleHistory μI μJ 0 policy seed)) P ∧
      (∫ seed, historyTime (nullableCycleHistory μI μJ 0 policy seed) ∂P) = _ ∧
      0 < ∫ seed, historyTime (nullableCycleHistory μI μJ 0 policy seed) ∂P
    rw [NullPolicyRewardBridge.history_time_eq_cycleTime μI μJ w policy]
    exact hzero
  · change Integrable (fun seed => historyTime (nullableCycleHistory μI μJ 1 policy seed)) P ∧
      (∫ seed, historyTime (nullableCycleHistory μI μJ 1 policy seed) ∂P) = _ ∧
      0 < ∫ seed, historyTime (nullableCycleHistory μI μJ 1 policy seed) ∂P
    let first := fun seed => (nullableSojournSummary μI μJ 1 (w 1) policy seed).1
    let second := fun seed => (nullableSojournSummary μI μJ 0 (w 0) policy seed).1
    let tail := fun seed => (nullableSojournStep μI μJ 1 (w 1) policy seed).2
    have htail : MeasurePreserving tail P P :=
      NullPolicyRewardBridge.sojourn_tail_measurePreserving
        μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
        1 (w 1) policy hpolicy hsubset hcarrier (hw 1)
    have hfirst := nullable_sojourn_time_moments
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      1 (w 1) policy hpolicy hsubset hcarrier (htime 1)
    have hsecond := nullable_sojourn_time_moments
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      0 (w 0) policy hpolicy hsubset hcarrier (htime 0)
    have hsum := integrable_sum_on_preserving_tail htail hfirst.1 hsecond.1
    have hfun : (fun seed => historyTime (nullableCycleHistory μI μJ 1 policy seed)) =
        fun seed => first seed + second (tail seed) := by
      funext seed
      exact nullableCycleHistory_time μI μJ 1 w policy seed
    have hfirstMean : (∫ seed, first seed ∂P) =
        gn21ScaledStateTime μJ arrivalJ (policy 1) /
          gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
      simpa only [first, P, gn21CycleMarkLaw,
        if_neg (show (1 : Fin 2) ≠ 0 by decide)] using hfirst.2
    have hsecondMean : (∫ seed, second seed ∂P) =
        gn21ScaledStateTime μI arrivalI (policy 0) /
          gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) := by
      simpa only [second, P, gn21CycleMarkLaw, if_pos rfl] using hsecond.2
    have hmean : (∫ seed, historyTime (nullableCycleHistory μI μJ 1 policy seed) ∂P) =
        gn21ScaledStateTime μI arrivalI (policy 0) /
            gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) +
          gn21ScaledStateTime μJ arrivalJ (policy 1) /
            gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
      rw [hfun, hsum.2, hfirstMean, hsecondMean]
      exact add_comm _ _
    refine ⟨?_, hmean, ?_⟩
    · rw [hfun]
      exact hsum.1
    · rw [hmean, ← hzero.2.1]
      exact hzero.2.2

/-- Reversing the initial state preserves the actual cycle's signed payment
mean. The second sojourn is read from the first sojourn's physical tail. -/
theorem cycle_earning_moments
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (hpayment : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    Integrable (fun seed => historyReward w (nullableCycleHistory μI μJ initial policy seed))
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, historyReward w (nullableCycleHistory μI μJ initial policy seed)
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        gn21ScaledStateEarning μI arrivalI (w 0) (policy 0) /
            gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) +
          gn21ScaledStateEarning μJ arrivalJ (w 1) (policy 1) /
            gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  have hzero := NullPolicyRewardBridge.cycle_earning_moments
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    w policy hpolicy hsubset hcarrier hw hpayment
  fin_cases initial
  · change Integrable (fun seed => historyReward w (nullableCycleHistory μI μJ 0 policy seed)) P ∧
      (∫ seed, historyReward w (nullableCycleHistory μI μJ 0 policy seed) ∂P) = _
    rw [NullPolicyRewardBridge.history_reward_eq_cycleEarning μI μJ w policy]
    exact hzero
  · change Integrable (fun seed => historyReward w (nullableCycleHistory μI μJ 1 policy seed)) P ∧
      (∫ seed, historyReward w (nullableCycleHistory μI μJ 1 policy seed) ∂P) = _
    let first := fun seed => (nullableSojournSummary μI μJ 1 (w 1) policy seed).2
    let second := fun seed => (nullableSojournSummary μI μJ 0 (w 0) policy seed).2
    let tail := fun seed => (nullableSojournStep μI μJ 1 (w 1) policy seed).2
    have htail : MeasurePreserving tail P P :=
      NullPolicyRewardBridge.sojourn_tail_measurePreserving
        μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
        1 (w 1) policy hpolicy hsubset hcarrier (hw 1)
    have hfirst := nullable_sojourn_earning_moments
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      1 (w 1) policy hpolicy hsubset hcarrier (hpayment 1)
    have hsecond := nullable_sojourn_earning_moments
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      0 (w 0) policy hpolicy hsubset hcarrier (hpayment 0)
    have hsum := integrable_sum_on_preserving_tail htail hfirst.1 hsecond.1
    have hfun : (fun seed => historyReward w (nullableCycleHistory μI μJ 1 policy seed)) =
        fun seed => first seed + second (tail seed) := by
      funext seed
      exact nullableCycleHistory_reward μI μJ 1 w policy seed
    have hfirstMean : (∫ seed, first seed ∂P) =
        gn21ScaledStateEarning μJ arrivalJ (w 1) (policy 1) /
          gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
      simpa only [first, P, gn21CycleMarkLaw,
        if_neg (show (1 : Fin 2) ≠ 0 by decide)] using hfirst.2
    have hsecondMean : (∫ seed, second seed ∂P) =
        gn21ScaledStateEarning μI arrivalI (w 0) (policy 0) /
          gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) := by
      simpa only [second, P, gn21CycleMarkLaw, if_pos rfl] using hsecond.2
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hsum.1
    · rw [hfun, hsum.2, hfirstMean, hsecondMean]
      exact add_comm _ _

/-- Absolute payments are integrable on the same chronological history;
the assumption is primitive signed per-trip payment integrability. -/
theorem cycle_gross_integrable
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (hpayment : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    Integrable (fun seed => historyGross w (nullableCycleHistory μI μJ initial policy seed))
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) := by
  have habs : ∀ state, IntegrableOn (fun τ => |w state τ|) (policy state)
      (gn21CycleMarkLaw μI μJ state) := by
    intro state
    simpa only [Real.norm_eq_abs] using (hpayment state).norm
  have h := cycle_earning_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial
    (fun state τ => |w state τ|) policy hpolicy hsubset hcarrier
    (fun state => (hw state).abs) habs
  have hfun : (fun seed => historyGross w (nullableCycleHistory μI μJ initial policy seed)) =
      fun seed => historyReward (fun state τ => |w state τ|)
        (nullableCycleHistory μI μJ initial policy seed) := by
    funext seed
    exact historyGross_eq_abs_price w _
  rw [hfun]
  exact h.1

/-- For either initial world state, primitive policy time/payment
integrability yields the actual earnings limit over all real calendar times
and the source lifetime liminf, including either or both null policies. -/
theorem ae_calendar_lifetime_rate_eq_aggregate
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
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      Tendsto (fun t : ℝ => nullableCalendarEarning μI μJ initial w policy seed t / t)
        atTop (𝓝 (gn21MeasuredAggregateRewardPrimitives μI μJ
          arrivalI arrivalJ switchIJ switchJI (w 0) (w 1) (policy 0) (policy 1))) ∧
      Filter.liminf (fun t : ℝ => nullableCalendarEarning μI μJ initial w policy seed t / t)
        atTop = gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          (w 0) (w 1) (policy 0) (policy 1) := by
  have hT := cycle_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier hw htime
  have hW := cycle_earning_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier hw hpayment
  have hG := cycle_gross_integrable μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier hw hpayment
  have hzeroT := NullPolicyRewardBridge.cycle_time_moments
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    w policy hpolicy hsubset hcarrier hw htime
  have hzeroW := NullPolicyRewardBridge.cycle_earning_moments
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    w policy hpolicy hsubset hcarrier hw hpayment
  have hratio := NullPolicyRewardBridge.mean_cycle_reward_ratio_eq_aggregate
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    w policy hpolicy hsubset hcarrier hw htime hpayment
  rw [hzeroT.2.1, hzeroW.2] at hratio
  have hmeanRatio :
      (∫ seed, historyReward w (nullableCycleHistory μI μJ initial policy seed)
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) /
      (∫ seed, historyTime (nullableCycleHistory μI μJ initial policy seed)
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        (w 0) (w 1) (policy 0) (policy 1) := by
    rw [hT.2.1, hW.2]
    exact hratio
  have hlimit := ae_nullableCalendarEarning_lifetime_rate_of_cycle_integrability
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    initial w policy hpolicy hsubset hcarrier hw hT.1 hW.1 hG hT.2.2
  simpa only [hmeanRatio] using hlimit

end SourceLaw

end

end GN21DriverSurgePricing.InitialStateRewardBridge

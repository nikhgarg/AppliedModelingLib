import GN21DriverSurgePricing.InitialStateRewardBridge
import GN21DriverSurgePricing.NullPolicyOccupation

/-!
# Incoming-state calendar occupation from either initial state

Occupation is credited to the state in which the driver is open or accepts a
trip, including the whole subsequent busy trip. Reversing the initial state
reverses the order of the two actual sojourn summaries, not their state tags.
-/

namespace GN21DriverSurgePricing.InitialStateOccupation

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open CalendarHistoryEarnings CalendarTimeRewardBridge
open NullPolicyCalendar NullPolicyMoments NullPolicyOccupation
open AppliedModelingLib.Probability
open scoped Topology Function

/-- The summary coordinate belonging to the observed incoming state. -/
def summaryStateTime (initial state : Fin 2) (summary : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if initial = state then summary.1.1 else summary.2.1

theorem measurable_summaryStateTime (initial state : Fin 2) :
    Measurable (summaryStateTime initial state) := by
  unfold summaryStateTime
  split_ifs
  · exact measurable_fst.comp measurable_fst
  · exact measurable_fst.comp measurable_snd

theorem nullableCycleHistory_stateTime
    (μI μJ : Measure TripLength) (initial state : Fin 2)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    historyStateTime state (nullableCycleHistory μI μJ initial policy seed) =
      summaryStateTime initial state (nullableCycleStep μI μJ initial zeroPrices policy seed).1 := by
  unfold nullableCycleHistory
  rw [historyStateTime_append, NullPolicyOccupation.nullableSojournHistory_stateTime,
    NullPolicyOccupation.nullableSojournHistory_stateTime]
  fin_cases initial <;> fin_cases state <;>
    (simp [summaryStateTime, nullableCycleStep, TwoStateSwitching.otherState]; rfl)

theorem nullableCycleHistories_stateTime
    (μI μJ : Measure TripLength) (initial state : Fin 2)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) (n : ℕ) :
    historyStateTime state (nullableCycleHistories μI μJ initial policy seed n) =
      summaryStateTime initial state
        (regenerativeSummary (nullableCycleStep μI μJ initial zeroPrices policy) n seed) := by
  unfold nullableCycleHistories
  rw [nullableCycleHistory_stateTime]
  rfl

/-- Actual elapsed occupation of the specified incoming state, starting
open in the specified initial world state. -/
def nullableCalendarOccupation (μI μJ : Measure TripLength) (initial state : Fin 2)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) (t : ℝ) : ℝ :=
  calendarOccupation state (nullableCycleHistories μI μJ initial policy seed) t

private theorem divided_means_fraction
    (TI TJ QI QJ : ℝ) (state : Fin 2)
    (hTI : 0 < TI) (hTJ : 0 < TJ) (hQI : 0 < QI) (hQJ : 0 < QJ) :
    (if state = 0 then TI / QI else TJ / QJ) / (TI / QI + TJ / QJ) =
      (if state = 0 then TI * QJ else TJ * QI) / (TI * QJ + TJ * QI) := by
  have hsum := add_pos (div_pos hTI hQI) (div_pos hTJ hQJ)
  have hden := add_pos (mul_pos hTI hQJ) (mul_pos hTJ hQI)
  fin_cases state
  · change (TI / QI) / (TI / QI + TJ / QJ) = (TI * QJ) / (TI * QJ + TJ * QI)
    field_simp [hQI.ne', hQJ.ne', hsum.ne', hden.ne']
  · change (TJ / QJ) / (TI / QI + TJ / QJ) = (TJ * QI) / (TI * QJ + TJ * QI)
    field_simp [hQI.ne', hQJ.ne', hsum.ne', hden.ne']

section SourceLaw

variable (μI μJ : Measure TripLength) (arrivalI arrivalJ switchIJ switchJI : ℝ)
variable [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
variable (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
variable (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)

include harrivalI harrivalJ hswitchIJ hswitchJI

/-- Each state's actual tagged history has integrable time and scaled mean
`T_i/Q_i`, regardless of which state starts the cycle. -/
theorem cycle_state_time_moments
    (initial state : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    Integrable (fun seed => historyStateTime state (nullableCycleHistory μI μJ initial policy seed))
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, historyStateTime state (nullableCycleHistory μI μJ initial policy seed)
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        if state = 0 then
          gn21ScaledStateTime μI arrivalI (policy 0) /
            gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0)
        else
          gn21ScaledStateTime μJ arrivalJ (policy 1) /
            gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  fin_cases initial
  · change Integrable (fun seed => historyStateTime state (nullableCycleHistory μI μJ 0 policy seed)) P ∧
      (∫ seed, historyStateTime state (nullableCycleHistory μI μJ 0 policy seed) ∂P) = _
    have hfun : (fun seed => historyStateTime state (nullableCycleHistory μI μJ 0 policy seed)) =
        NullPolicyOccupation.cycleStateTime μI μJ state policy := by
      funext seed
      exact NullPolicyOccupation.nullableCycleHistory_stateTime μI μJ state policy seed
    rw [hfun]
    exact NullPolicyOccupation.cycle_state_time_moments
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      state policy hpolicy hsubset hcarrier htime
  · let tail := fun seed => (nullableSojournStep μI μJ 1 (fun _ => 0) policy seed).2
    have htail : MeasurePreserving tail P P :=
      NullPolicyRewardBridge.sojourn_tail_measurePreserving
        μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
        1 (fun _ => 0) policy hpolicy hsubset hcarrier measurable_const
    have hfirst := nullable_sojourn_time_moments
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      1 (fun _ => 0) policy hpolicy hsubset hcarrier (htime 1)
    have hsecond := nullable_sojourn_time_moments
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      0 (fun _ => 0) policy hpolicy hsubset hcarrier (htime 0)
    fin_cases state
    · change Integrable (fun seed => historyStateTime 0 (nullableCycleHistory μI μJ 1 policy seed)) P ∧
        (∫ seed, historyStateTime 0 (nullableCycleHistory μI μJ 1 policy seed) ∂P) =
          gn21ScaledStateTime μI arrivalI (policy 0) /
            gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0)
      let second := fun seed => (nullableSojournSummary μI μJ 0 (fun _ => 0) policy seed).1
      have hfun : (fun seed => historyStateTime 0 (nullableCycleHistory μI μJ 1 policy seed)) =
          second ∘ tail := by
        funext seed
        rw [nullableCycleHistory_stateTime]
        rfl
      rw [hfun]
      refine ⟨htail.integrable_comp_of_integrable hsecond.1, ?_⟩
      calc
        (∫ seed, (second ∘ tail) seed ∂P) = ∫ seed, second seed ∂P :=
          htail.hasLaw.integral_comp hsecond.1.aestronglyMeasurable
        _ = _ := by
          simpa only [second, P, gn21CycleMarkLaw, if_pos rfl] using hsecond.2
    · change Integrable (fun seed => historyStateTime 1 (nullableCycleHistory μI μJ 1 policy seed)) P ∧
        (∫ seed, historyStateTime 1 (nullableCycleHistory μI μJ 1 policy seed) ∂P) =
          gn21ScaledStateTime μJ arrivalJ (policy 1) /
            gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1)
      let first := fun seed => (nullableSojournSummary μI μJ 1 (fun _ => 0) policy seed).1
      have hfun : (fun seed => historyStateTime 1 (nullableCycleHistory μI μJ 1 policy seed)) = first := by
        funext seed
        rw [nullableCycleHistory_stateTime]
        rfl
      rw [hfun]
      exact ⟨hfirst.1, by
        simpa only [first, P, gn21CycleMarkLaw,
          if_neg (show (1 : Fin 2) ≠ 0 by decide)] using hfirst.2⟩

/-- For each fixed policy and initial state, both incoming-state occupation
fractions converge over all real calendar times. Every cycle law, moment,
chronological validity and unfinished-cycle bound is derived from the native
source construction; either or both acceptance policies may be null. -/
theorem ae_calendar_occupation_fraction_eq_scaled
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      ∀ state : Fin 2, Tendsto
        (fun t : ℝ => nullableCalendarOccupation μI μJ initial state policy seed t / t) atTop
        (𝓝 (scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI
          (policy 0) (policy 1) state)) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let cycles : ℕ → GN21RawCycleSeed → List History := fun n seed =>
    nullableCycleHistories μI μJ initial policy seed n
  let T : ℕ → GN21RawCycleSeed → ℝ := fun n seed => historyTime (cycles n seed)
  have hTmom := InitialStateRewardBridge.cycle_time_moments
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    initial zeroPrices policy hpolicy hsubset hcarrier (fun _ => measurable_const) htime
  have hT_int : Integrable (T 0) P := hTmom.1
  have hT_pos : 0 < ∫ seed, T 0 seed ∂P := hTmom.2.2
  have hTmean : (∫ seed, T 0 seed ∂P) =
      gn21ScaledStateTime μI arrivalI (policy 0) /
          gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) +
        gn21ScaledStateTime μJ arrivalJ (policy 1) /
          gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := hTmom.2.1
  have hT_eq (n : ℕ) : T n = NullPolicyRewardBridge.summaryTime ∘
      regenerativeSummary (nullableCycleStep μI μJ initial zeroPrices policy) n := by
    funext seed
    exact nullableCycleHistories_time μI μJ initial zeroPrices policy seed n
  have hT_iid := nullable_cycle_observation_iid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial zeroPrices policy hpolicy hsubset hcarrier
    (fun _ => measurable_const) NullPolicyRewardBridge.summaryTime NullPolicyRewardBridge.measurable_summaryTime
  have hT_indep : Pairwise ((· ⟂ᵢ[P] ·) on T) := by
    intro n m hnm
    change IndepFun (T n) (T m) P
    rw [hT_eq n, hT_eq m]
    exact hT_iid.1 hnm
  have hT_ident : ∀ n, IdentDistrib (T n) (T 0) P P := by
    intro n
    rw [hT_eq n, hT_eq 0]
    exact hT_iid.2 n
  have hT_law := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid T hT_int hT_indep hT_ident
  have hvalid := ae_nullableCycleHistories_valid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial policy hpolicy hsubset hcarrier
  apply eventually_countable_forall.mpr
  intro state
  let S : ℕ → GN21RawCycleSeed → ℝ := fun n seed => historyStateTime state (cycles n seed)
  have hSmom := cycle_state_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial state policy hpolicy hsubset hcarrier htime
  have hS_int : Integrable (S 0) P := hSmom.1
  have hSmean : (∫ seed, S 0 seed ∂P) =
      if state = 0 then
        gn21ScaledStateTime μI arrivalI (policy 0) /
          gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0)
      else
        gn21ScaledStateTime μJ arrivalJ (policy 1) /
          gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := hSmom.2
  have hS_eq (n : ℕ) : S n = summaryStateTime initial state ∘
      regenerativeSummary (nullableCycleStep μI μJ initial zeroPrices policy) n := by
    funext seed
    exact nullableCycleHistories_stateTime μI μJ initial state policy seed n
  have hS_iid := nullable_cycle_observation_iid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial zeroPrices policy
    hpolicy hsubset hcarrier (fun _ => measurable_const)
    (summaryStateTime initial state) (measurable_summaryStateTime initial state)
  have hS_indep : Pairwise ((· ⟂ᵢ[P] ·) on S) := by
    intro n m hnm
    change IndepFun (S n) (S m) P
    rw [hS_eq n, hS_eq m]
    exact hS_iid.1 hnm
  have hS_ident : ∀ n, IdentDistrib (S n) (S 0) P P := by
    intro n
    rw [hS_eq n, hS_eq 0]
    exact hS_iid.2 n
  have hS_law := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid S hS_int hS_indep hS_ident
  have hratio : (∫ seed, S 0 seed ∂P) / (∫ seed, T 0 seed ∂P) =
      scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1) state := by
    rw [hSmean, hTmean]
    exact divided_means_fraction _ _ _ _ state
      (gn21ScaledStateTime_pos_of_nonneg μI arrivalI (policy 0) harrivalI.le (hpolicy 0) (hsubset 0))
      (gn21ScaledStateTime_pos_of_nonneg μJ arrivalJ (policy 1) harrivalJ.le (hpolicy 1) (hsubset 1))
      (gn21ExitWeightIntegral_pos_of_switch_pos μI arrivalI switchIJ switchJI (policy 0)
        harrivalI.le hswitchIJ (add_pos hswitchIJ hswitchJI) (hpolicy 0) (hsubset 0))
      (gn21ExitWeightIntegral_pos_of_switch_pos μJ arrivalJ switchJI switchIJ (policy 1)
        harrivalJ.le hswitchJI (add_pos hswitchJI hswitchIJ) (hpolicy 1) (hsubset 1))
  filter_upwards [hT_law, hS_law, hvalid] with seed hT hS hvalid
  have hlimit := calendarOccupation_tendsto_of_cycle_means state (fun n => cycles n seed) hvalid
    (∫ seed, T 0 seed ∂P) (∫ seed, S 0 seed ∂P) hT hS hT_pos
  simpa only [nullableCalendarOccupation, cycles, hratio] using hlimit

end SourceLaw

end

end GN21DriverSurgePricing.InitialStateOccupation

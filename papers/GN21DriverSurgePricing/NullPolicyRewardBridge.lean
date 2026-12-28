import GN21DriverSurgePricing.NullPolicyMoments
import GN21DriverSurgePricing.CalendarHistoryEarnings

/-!
# Nullable source-cycle reward accounting

Two consecutive literal state sojourns form one cycle. Their source-derived
fresh-tail law supplies the cycle moments and the laws of subsequent cycles.
Absolute payouts use the same physical tail as signed payouts.
-/

namespace GN21DriverSurgePricing.NullPolicyRewardBridge

open MeasureTheory ProbabilityTheory Filter
open NullPolicyCalendar NullPolicyMoments
open AppliedModelingLib.Probability
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

abbrev CycleSummary := (ℝ × ℝ) × (ℝ × ℝ)

def summaryTime (summary : CycleSummary) : ℝ := summary.1.1 + summary.2.1

def summaryEarning (summary : CycleSummary) : ℝ := summary.1.2 + summary.2.2

theorem measurable_summaryTime : Measurable summaryTime :=
  (measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)

theorem measurable_summaryEarning : Measurable summaryEarning :=
  (measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)

def absolutePrices (w : Fin 2 → PricingFunction) : Fin 2 → PricingFunction :=
  fun state τ => |w state τ|

def cycleTime (μI μJ : Measure TripLength)
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy) : GN21RawCycleSeed → ℝ :=
  fun seed => summaryTime (nullableCycleStep μI μJ 0 w policy seed).1

def cycleEarning (μI μJ : Measure TripLength)
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy) : GN21RawCycleSeed → ℝ :=
  fun seed => summaryEarning (nullableCycleStep μI μJ 0 w policy seed).1

def cycleGrossEarning (μI μJ : Measure TripLength)
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy) : GN21RawCycleSeed → ℝ :=
  cycleEarning μI μJ (absolutePrices w) policy

def cycleTimeObservation (μI μJ : Measure TripLength)
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy) (n : ℕ) : GN21RawCycleSeed → ℝ :=
  summaryTime ∘ regenerativeSummary (nullableCycleStep μI μJ 0 w policy) n

def cycleEarningObservation (μI μJ : Measure TripLength)
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy) (n : ℕ) : GN21RawCycleSeed → ℝ :=
  summaryEarning ∘ regenerativeSummary (nullableCycleStep μI μJ 0 w policy) n

def cycleGrossObservation (μI μJ : Measure TripLength)
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy) (n : ℕ) : GN21RawCycleSeed → ℝ :=
  cycleEarningObservation μI μJ (absolutePrices w) policy n

/-- Gross payments at cycle `n` are evaluated at the actual signed-price
process's physical tail, not at an independently resampled continuation. -/
theorem gross_observation_eq_at_signed_tail
    (μI μJ : Measure TripLength) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (n : ℕ) (seed : GN21RawCycleSeed) :
    cycleGrossObservation μI μJ w policy n seed =
      cycleGrossEarning μI μJ w policy
        ((regenerativeTail (nullableCycleStep μI μJ 0 w policy))^[n] seed) := by
  unfold cycleGrossObservation cycleEarningObservation regenerativeSummary
    cycleGrossEarning cycleEarning
  rw [nullableCycle_regenerativeTail_price_independent μI μJ 0 (absolutePrices w) w policy]
  rfl

/-- A price change preserves every cycle's two physical time coordinates. -/
theorem cycle_time_price_independent
    (μI μJ : Measure TripLength) (w v : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    cycleTime μI μJ w policy seed = cycleTime μI μJ v policy seed := by
  have h := nullableCycleStep_times_price_independent μI μJ 0 w v policy seed
  exact congrArg (fun value : ℝ × ℝ => value.1 + value.2) h

theorem history_time_eq_cycleTime
    (μI μJ : Measure TripLength) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) :
    (fun seed => CalendarHistoryEarnings.historyTime
      (CalendarHistoryEarnings.nullableCycleHistory μI μJ 0 policy seed)) =
      cycleTime μI μJ w policy := by
  funext seed
  exact CalendarHistoryEarnings.nullableCycleHistory_time μI μJ 0 w policy seed

theorem history_reward_eq_cycleEarning
    (μI μJ : Measure TripLength) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) :
    (fun seed => CalendarHistoryEarnings.historyReward w
      (CalendarHistoryEarnings.nullableCycleHistory μI μJ 0 policy seed)) =
      cycleEarning μI μJ w policy := by
  funext seed
  exact CalendarHistoryEarnings.nullableCycleHistory_reward μI μJ 0 w policy seed

theorem history_gross_eq_cycleGrossEarning
    (μI μJ : Measure TripLength) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) :
    (fun seed => CalendarHistoryEarnings.historyGross w
      (CalendarHistoryEarnings.nullableCycleHistory μI μJ 0 policy seed)) =
      cycleGrossEarning μI μJ w policy := by
  funext seed
  exact CalendarHistoryEarnings.nullableCycleHistory_gross μI μJ 0 w policy seed

private theorem divided_means_ratio_eq_aggregate
    (QI QJ TI TJ WI WJ : ℝ)
    (hQI : 0 < QI) (hQJ : 0 < QJ) (hTI : 0 < TI) (hTJ : 0 < TJ) :
    (WI / QI + WJ / QJ) / (TI / QI + TJ / QJ) =
      gn21AggregateDynamicReward QI QJ TI TJ WI WJ := by
  have hden := gn21AggregateDenominator_pos_of_pos QI QJ TI TJ hQI hQJ hTI hTJ
  unfold gn21AggregateDynamicReward
  field_simp [hQI.ne', hQJ.ne', hden.ne']
  ring

section SourceLaw

variable (μI μJ : Measure TripLength)
variable (arrivalI arrivalJ switchIJ switchJI : ℝ)
variable [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
variable (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
variable (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)

include harrivalI harrivalJ hswitchIJ hswitchJI

/-- Every actual nullable sojourn leaves a measure-preserving physical tail. -/
theorem sojourn_tail_measurePreserving
    (initial : Fin 2) (w : PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : Measurable w) :
    MeasurePreserving (fun seed => (nullableSojournStep μI μJ initial w policy seed).2)
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI)
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let B := Measure.map (nullableSojournSummary μI μJ initial w policy) P
  letI : IsProbabilityMeasure P := isProbabilityMeasure_gn21RawCycleSeedMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
  have hstep := measurable_nullableSojournStep μI μJ initial w policy hpolicy hw
  exact regenerativeTail_measurePreserving P B (nullableSojournStep μI μJ initial w policy)
    hstep (map_nullableSojournStep μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier hw)

/-- A complete nullable cycle has integrable physical time, scaled sojourn
mean `T_I/Q_I + T_J/Q_J`, and strictly positive mean duration. -/
theorem cycle_time_moments
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    Integrable (cycleTime μI μJ w policy)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, cycleTime μI μJ w policy seed
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        gn21ScaledStateTime μI arrivalI (policy 0) /
            gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) +
          gn21ScaledStateTime μJ arrivalJ (policy 1) /
            gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) ∧
      0 < ∫ seed, cycleTime μI μJ w policy seed
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let tail := fun seed => (nullableSojournStep μI μJ 0 (w 0) policy seed).2
  let first := fun seed => (nullableSojournSummary μI μJ 0 (w 0) policy seed).1
  let second := fun seed => (nullableSojournSummary μI μJ 1 (w 1) policy seed).1
  have htail : MeasurePreserving tail P P :=
    sojourn_tail_measurePreserving μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI 0 (w 0) policy hpolicy hsubset hcarrier (hw 0)
  have h0 := nullable_sojourn_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI 0 (w 0) policy hpolicy hsubset hcarrier (htime 0)
  have h1 := nullable_sojourn_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI 1 (w 1) policy hpolicy hsubset hcarrier (htime 1)
  have hsecond : Integrable (second ∘ tail) P := htail.integrable_comp_of_integrable h1.1
  have hfirst : Integrable first P := h0.1
  have htailMean : (∫ seed, (second ∘ tail) seed ∂P) = ∫ seed, second seed ∂P :=
    htail.hasLaw.integral_comp (show AEStronglyMeasurable second P from h1.1.aestronglyMeasurable)
  have hfirstMean : (∫ seed, first seed ∂P) =
      gn21ScaledStateTime μI arrivalI (policy 0) /
        gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) := by
    simpa only [first, P, gn21CycleMarkLaw, if_pos rfl] using h0.2
  have hsecondMean : (∫ seed, second seed ∂P) =
      gn21ScaledStateTime μJ arrivalJ (policy 1) /
        gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
    simpa only [second, P, gn21CycleMarkLaw,
      if_neg (show (1 : Fin 2) ≠ 0 by decide)] using h1.2
  have hfun : cycleTime μI μJ w policy = first + second ∘ tail := by
    funext seed
    rfl
  have hmean : (∫ seed, cycleTime μI μJ w policy seed ∂P) =
      gn21ScaledStateTime μI arrivalI (policy 0) /
          gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) +
        gn21ScaledStateTime μJ arrivalJ (policy 1) /
          gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
    rw [hfun]
    change (∫ seed, first seed + (second ∘ tail) seed ∂P) = _
    rw [integral_add hfirst hsecond, htailMean, hfirstMean, hsecondMean]
  refine ⟨?_, hmean, ?_⟩
  · rw [hfun]
    exact hfirst.add hsecond
  · rw [hmean]
    exact add_pos
      (div_pos (gn21ScaledStateTime_pos_of_nonneg μI arrivalI (policy 0)
        harrivalI.le (hpolicy 0) (hsubset 0))
        (gn21ExitWeightIntegral_pos_of_switch_pos μI arrivalI switchIJ switchJI (policy 0)
          harrivalI.le hswitchIJ (add_pos hswitchIJ hswitchJI) (hpolicy 0) (hsubset 0)))
      (div_pos (gn21ScaledStateTime_pos_of_nonneg μJ arrivalJ (policy 1)
        harrivalJ.le (hpolicy 1) (hsubset 1))
        (gn21ExitWeightIntegral_pos_of_switch_pos μJ arrivalJ switchJI switchIJ (policy 1)
          harrivalJ.le hswitchJI (add_pos hswitchJI hswitchIJ) (hpolicy 1) (hsubset 1)))

/-- Signed cycle payments are integrable and have mean `W_I/Q_I + W_J/Q_J`;
the second-state payment is read from the first state's actual source tail. -/
theorem cycle_earning_moments
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (hpayment : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    Integrable (cycleEarning μI μJ w policy)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, cycleEarning μI μJ w policy seed
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        gn21ScaledStateEarning μI arrivalI (w 0) (policy 0) /
            gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) +
          gn21ScaledStateEarning μJ arrivalJ (w 1) (policy 1) /
            gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let tail := fun seed => (nullableSojournStep μI μJ 0 (w 0) policy seed).2
  let first := fun seed => (nullableSojournSummary μI μJ 0 (w 0) policy seed).2
  let second := fun seed => (nullableSojournSummary μI μJ 1 (w 1) policy seed).2
  have htail : MeasurePreserving tail P P :=
    sojourn_tail_measurePreserving μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI 0 (w 0) policy hpolicy hsubset hcarrier (hw 0)
  have h0 := nullable_sojourn_earning_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI 0 (w 0) policy hpolicy hsubset hcarrier (hpayment 0)
  have h1 := nullable_sojourn_earning_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI 1 (w 1) policy hpolicy hsubset hcarrier (hpayment 1)
  have hsecond : Integrable (second ∘ tail) P := htail.integrable_comp_of_integrable h1.1
  have hfirst : Integrable first P := h0.1
  have htailMean : (∫ seed, (second ∘ tail) seed ∂P) = ∫ seed, second seed ∂P :=
    htail.hasLaw.integral_comp (show AEStronglyMeasurable second P from h1.1.aestronglyMeasurable)
  have hfirstMean : (∫ seed, first seed ∂P) =
      gn21ScaledStateEarning μI arrivalI (w 0) (policy 0) /
        gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) := by
    simpa only [first, P, gn21CycleMarkLaw, if_pos rfl] using h0.2
  have hsecondMean : (∫ seed, second seed ∂P) =
      gn21ScaledStateEarning μJ arrivalJ (w 1) (policy 1) /
        gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
    simpa only [second, P, gn21CycleMarkLaw,
      if_neg (show (1 : Fin 2) ≠ 0 by decide)] using h1.2
  have hfun : cycleEarning μI μJ w policy = first + second ∘ tail := by
    funext seed
    rfl
  constructor
  · rw [hfun]
    exact hfirst.add hsecond
  · rw [hfun]
    change (∫ seed, first seed + (second ∘ tail) seed ∂P) = _
    rw [integral_add hfirst hsecond, htailMean, hfirstMean, hsecondMean]

/-- Gross payments use absolute per-trip payouts on the same physical
cycle. Their integrability follows from signed payment integrability. -/
theorem cycle_gross_moments
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (hpayment : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    Integrable (cycleGrossEarning μI μJ w policy)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, cycleGrossEarning μI μJ w policy seed
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        gn21ScaledStateEarning μI arrivalI (fun τ => |w 0 τ|) (policy 0) /
            gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0) +
          gn21ScaledStateEarning μJ arrivalJ (fun τ => |w 1 τ|) (policy 1) /
            gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
  have habs : ∀ state, IntegrableOn (absolutePrices w state) (policy state)
      (gn21CycleMarkLaw μI μJ state) := by
    intro state
    simpa only [absolutePrices, Real.norm_eq_abs] using (hpayment state).norm
  simpa only [cycleGrossEarning, absolutePrices] using
    cycle_earning_moments μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI (absolutePrices w) policy
      hpolicy hsubset hcarrier (fun state => (hw state).abs) habs

/-- Actual mean payment divided by actual mean cycle time is the native
scaled aggregate reward, even when either policy accepts no trips. -/
theorem mean_cycle_reward_ratio_eq_aggregate
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state))
    (hpayment : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    (∫ seed, cycleEarning μI μJ w policy seed
      ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) /
      (∫ seed, cycleTime μI μJ w policy seed
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
      gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
        (w 0) (w 1) (policy 0) (policy 1) := by
  have hT := cycle_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI w policy hpolicy hsubset hcarrier hw htime
  have hW := cycle_earning_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI w policy hpolicy hsubset hcarrier hw hpayment
  rw [hT.2.1, hW.2]
  exact divided_means_ratio_eq_aggregate
    (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0))
    (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1))
    (gn21ScaledStateTime μI arrivalI (policy 0))
    (gn21ScaledStateTime μJ arrivalJ (policy 1))
    (gn21ScaledStateEarning μI arrivalI (w 0) (policy 0))
    (gn21ScaledStateEarning μJ arrivalJ (w 1) (policy 1))
    (gn21ExitWeightIntegral_pos_of_switch_pos μI arrivalI switchIJ switchJI (policy 0)
      harrivalI.le hswitchIJ (add_pos hswitchIJ hswitchJI) (hpolicy 0) (hsubset 0))
    (gn21ExitWeightIntegral_pos_of_switch_pos μJ arrivalJ switchJI switchIJ (policy 1)
      harrivalJ.le hswitchJI (add_pos hswitchJI hswitchIJ) (hpolicy 1) (hsubset 1))
    (gn21ScaledStateTime_pos_of_nonneg μI arrivalI (policy 0)
      harrivalI.le (hpolicy 0) (hsubset 0))
    (gn21ScaledStateTime_pos_of_nonneg μJ arrivalJ (policy 1)
      harrivalJ.le (hpolicy 1) (hsubset 1))

/-- Primitive source integrability yields the actual earnings rate over all
real calendar times, with the source's lifetime liminf equal to the aggregate
reward. Null acceptance in either or both states is included. -/
theorem ae_calendar_lifetime_rate_eq_aggregate
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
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
      Tendsto (fun t : ℝ =>
        CalendarHistoryEarnings.nullableCalendarEarning μI μJ 0 w policy seed t / t)
        atTop (𝓝 (gn21MeasuredAggregateRewardPrimitives μI μJ
          arrivalI arrivalJ switchIJ switchJI (w 0) (w 1) (policy 0) (policy 1))) ∧
      Filter.liminf (fun t : ℝ =>
        CalendarHistoryEarnings.nullableCalendarEarning μI μJ 0 w policy seed t / t) atTop =
        gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          (w 0) (w 1) (policy 0) (policy 1) := by
  have hT := cycle_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI w policy hpolicy hsubset hcarrier hw htime
  have hW := cycle_earning_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI w policy hpolicy hsubset hcarrier hw hpayment
  have hG := cycle_gross_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI w policy hpolicy hsubset hcarrier hw hpayment
  have htimeInt : Integrable (fun seed => CalendarHistoryEarnings.historyTime
      (CalendarHistoryEarnings.nullableCycleHistory μI μJ 0 policy seed))
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) := by
    rw [history_time_eq_cycleTime μI μJ w policy]
    exact hT.1
  have hrewardInt : Integrable (fun seed => CalendarHistoryEarnings.historyReward w
      (CalendarHistoryEarnings.nullableCycleHistory μI μJ 0 policy seed))
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) := by
    rw [history_reward_eq_cycleEarning μI μJ w policy]
    exact hW.1
  have hgrossInt : Integrable (fun seed => CalendarHistoryEarnings.historyGross w
      (CalendarHistoryEarnings.nullableCycleHistory μI μJ 0 policy seed))
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) := by
    rw [history_gross_eq_cycleGrossEarning μI μJ w policy]
    exact hG.1
  have hmeanTime : 0 < ∫ seed, CalendarHistoryEarnings.historyTime
      (CalendarHistoryEarnings.nullableCycleHistory μI μJ 0 policy seed)
      ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI := by
    rw [history_time_eq_cycleTime μI μJ w policy]
    exact hT.2.2
  have hlimit := CalendarHistoryEarnings.ae_nullableCalendarEarning_lifetime_rate_of_cycle_integrability
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    0 w policy hpolicy hsubset hcarrier hw htimeInt hrewardInt hgrossInt hmeanTime
  have hratio := mean_cycle_reward_ratio_eq_aggregate μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI w policy hpolicy hsubset hcarrier hw htime hpayment
  simpa only [history_time_eq_cycleTime μI μJ w policy,
    history_reward_eq_cycleEarning μI μJ w policy, hratio] using hlimit

end SourceLaw

end

end GN21DriverSurgePricing.NullPolicyRewardBridge

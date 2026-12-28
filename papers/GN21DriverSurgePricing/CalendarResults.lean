import GN21DriverSurgePricing.Theorem2BothCutoffModel
import GN21DriverSurgePricing.ProofBridge
import GN21DriverSurgePricing.RawTwoStateCTMC
import GN21DriverSurgePricing.PositiveTripLawBridge
import GN21DriverSurgePricing.SourceRewardDecomposition
import Mathlib.Data.EReal.Basic
import GN21DriverSurgePricing.TwoCutoffWitness
import GN21DriverSurgePricing.Theorem3CalendarSpec

/-! # Long-run earnings and optimal cutoffs

The calendar-time results below compare each fixed feasible policy from
either initial state. The cutoff example uses one continuous trip law for
both states. -/

namespace GN21DriverSurgePricing.CalendarResults

open GN21DriverSurgePricing.ProofBridge
open MeasureTheory
open scoped ENNReal
open GN21DriverSurgePricing.TwoCutoffWitness
open GN21DriverSurgePricing.PositiveTripLawBridge
open GN21DriverSurgePricing.StructuredCalendarPricing

/-- A single source-domain multiplicative-pricing instance has an optimal
positive finite cutoff in both states and is not IC in either state. -/
def review_theorem2_optimal_positive_finite_cutoff_parametersSpec : Prop :=
  ∃ (μ : Fin 2 → Measure TripLength) (arrival multiplier : Fin 2 → ℝ)
    (switch12 switch21 t1 t2 : ℝ) (σ lowDeviation highDeviation : Fin 2 → TripPolicy),
    let seedMeasure := gn21RawCycleSeedMeasure (positiveTripLaw (μ 0))
      (positiveTripLaw (μ 1)) (arrival 0) (arrival 1) switch12 switch21
    let lifetime := fun initial policy seed =>
      calendarLifetime (positiveTripLaw (μ 0)) (positiveTripLaw (μ 1)) initial
        (fun i => multiplicativePricing (multiplier i)) policy seed
    IsProbabilityMeasure seedMeasure ∧
    (∀ i, IsProbabilityMeasure (positiveTripLaw (μ i)) ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ positiveTripLaw (μ i) ≤ C • volume) ∧
    (∀ i, 0 < arrival i ∧ 0 < multiplier i) ∧ 0 < switch12 ∧ 0 < switch21 ∧
    gn21SourceSurgeStateDominance μ arrival (fun i => multiplicativePricing (multiplier i)) ∧
    dynamicFeasibleOpenPolicy σ ∧ 0 < t1 ∧ 0 < t2 ∧
    rejectsLongTrips t1 (σ 0) ∧ rejectsShortTrips t2 (σ 1) ∧
    dynamicFeasibleOpenPolicy lowDeviation ∧ dynamicFeasibleOpenPolicy highDeviation ∧
    lowDeviation 1 = acceptAllPolicy ∧ highDeviation 0 = acceptAllPolicy ∧
    (∀ initial : Fin 2, ∀ ρ : Fin 2 → TripPolicy,
      dynamicFeasibleOpenPolicy ρ →
        ∀ᵐ seed ∂seedMeasure, lifetime initial ρ seed ≤ lifetime initial σ seed) ∧
    (∀ initial : Fin 2, ∀ᵐ seed ∂seedMeasure,
      lifetime initial acceptAllDynamicPolicy seed < lifetime initial lowDeviation seed ∧
      lifetime initial acceptAllDynamicPolicy seed < lifetime initial highDeviation seed)

/-- The witness trip law is dominated by a finite multiple of volume. -/
private theorem witness_positive_trip_law_bounded_density :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      PositiveTripLawBridge.positiveTripLaw theorem2BothStatesContinuousMix ≤ C • volume := by
  refine ⟨((1 : ℝ≥0∞) / 2) * 50 + ((1 : ℝ≥0∞) / 2) * 50, ?_, ?_⟩
  · finiteness
  · calc
      PositiveTripLawBridge.positiveTripLaw theorem2BothStatesContinuousMix ≤
          theorem2BothStatesContinuousMix := Measure.restrict_le_self
      _ = ((1 : ℝ≥0∞) / 2) • ((50 : ℝ≥0∞) • volume.restrict
            (Set.Icc ((99 : ℝ) / 100) ((101 : ℝ) / 100))) +
          ((1 : ℝ≥0∞) / 2) • ((50 : ℝ≥0∞) • volume.restrict
            (Set.Icc ((599 : ℝ) / 100) ((601 : ℝ) / 100))) := by rfl
      _ ≤ ((1 : ℝ≥0∞) / 2) • ((50 : ℝ≥0∞) • volume) +
          ((1 : ℝ≥0∞) / 2) • ((50 : ℝ≥0∞) • volume) := by
        apply add_le_add <;> apply Measure.le_iff'.2 <;> intro s
        all_goals
          simp only [Measure.smul_apply, smul_eq_mul]
          gcongr
          exact Measure.restrict_le_self
      _ = (((1 : ℝ≥0∞) / 2) * 50 + ((1 : ℝ≥0∞) / 2) * 50) • volume := by
        simp only [smul_smul, add_smul]

theorem review_theorem2_optimal_positive_finite_cutoff_parameters :
    review_theorem2_optimal_positive_finite_cutoff_parametersSpec := by
  obtain ⟨hshape0, hshape1, hm0, hmr0, hm1, hmr1⟩ :=
    two_bin_candidate_shapes_and_masses
  obtain ⟨hfeas0, hfeas1⟩ := both_state_unilateral_deviations_feasible
  have hprob : IsProbabilityMeasure (PositiveTripLawBridge.positiveTripLaw
      theorem2BothStatesContinuousMix) :=
    PositiveTripLawBridge.isProbabilityMeasure_positiveTripLaw _
      theorem2BothStatesContinuousMix_acceptAll_mass
  refine ⟨theorem2BothStatesContinuousMu, bothStateArrival, bothStateMultiplier,
    1 / 4, 1 / 4, 2, 2, twoBinCandidate, lowOnlyDeviation, highOnlyDeviation,
    both_state_seed_measure_probability, ?_, ?_, by norm_num, by norm_num,
    both_state_source_surge_dominance, two_bin_candidate_feasible,
    by norm_num, by norm_num, hshape0, hshape1, hfeas0, hfeas1, rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact ⟨hprob, witness_positive_trip_law_bounded_density⟩
  · intro i
    fin_cases i <;> norm_num [bothStateArrival, bothStateMultiplier]
  · intro initial ρ hρ
    exact both_state_candidate_calendar_dominates_fixed_policy initial ρ hρ
  · intro initial
    exact both_state_unilateral_deviations_profitable_calendar initial

/-- Lemma 1: literal calendar earnings are the state reward rates weighted
by physical incoming-state occupation, including null acceptance policies. -/
def review_lemma1_measured_dynamic_reward_decompositionSpec
    (muI muJ : Measure TripLength)
    [NoAtoms muI] [NoAtoms muJ] [IsFiniteMeasure muI] [IsFiniteMeasure muJ]
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (hmassI : singleStateTripMass muI acceptAllPolicy = 1)
    (hmassJ : singleStateTripMass muJ acceptAllPolicy = 1)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hw : ∀ state, Continuous (w state))
    (hw_growth : ∀ state, ∃ c : ℝ,
      Filter.liminf (fun tau : ℝ => ((w state tau / tau : ℝ) : EReal)) Filter.atTop ≤ (c : EReal))
    (hpolicy : dynamicFeasibleOpenPolicy policy)
    (htime : ∀ state, IntegrableOn (fun tau : TripLength => tau) (policy state)
      (gn21CycleMarkLaw muI muJ state))
    (hpayment : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw muI muJ state)) : Prop :=
  let nuI := PositiveTripLawBridge.positiveTripLaw muI
  let nuJ := PositiveTripLawBridge.positiveTripLaw muJ
  let fraction := NullPolicyOccupation.scaledOccupationFraction muI muJ
    arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1)
  let rate := fraction 0 * gn21MeasuredStateRewardRate muI arrivalI (w 0) (policy 0) +
    fraction 1 * gn21MeasuredStateRewardRate muJ arrivalJ (w 1) (policy 1)
  ∀ᵐ seed ∂gn21RawCycleSeedMeasure nuI nuJ arrivalI arrivalJ switchIJ switchJI,
    (∀ state : Fin 2, Filter.Tendsto
      (fun t : ℝ => InitialStateOccupation.nullableCalendarOccupation
        nuI nuJ initial state policy seed t / t) Filter.atTop (nhds (fraction state))) ∧
    Filter.Tendsto (fun t : ℝ => CalendarHistoryEarnings.nullableCalendarEarning
      nuI nuJ initial w policy seed t / t) Filter.atTop (nhds rate) ∧
    Filter.liminf (fun t : ℝ => CalendarHistoryEarnings.nullableCalendarEarning
      nuI nuJ initial w policy seed t / t) Filter.atTop = rate

/-- Lemma 2: the probability of occupying the opposite state after elapsed
time `s` under the source's alternating exponential world-state clocks. -/
def review_lemma2_switch_probability_formulaSpec
    (lambdaIJ lambdaJI s : ℝ)
    (hlambdaIJ : 0 < lambdaIJ) (hlambdaJI : 0 < lambdaJI)
    (hs : 0 ≤ s) : Prop :=
  ((AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure
      lambdaIJ).prod
      (AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure
        lambdaJI)).real
      {pair | AppliedModelingLib.Probability.TwoStateSwitching.stateAtPairAtTime
        0 (pair, s) = 1} =
      lambdaIJ / (lambdaIJ + lambdaJI) *
        (1 - Real.exp (-(lambdaIJ + lambdaJI) * s)) ∧
    ((AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure
      lambdaIJ).prod
      (AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure
        lambdaJI)).real
      {pair | AppliedModelingLib.Probability.TwoStateSwitching.stateAtPairAtTime
        1 (pair, s) = 0} =
      lambdaJI / (lambdaJI + lambdaIJ) *
        (1 - Real.exp (-(lambdaJI + lambdaIJ) * s))

/-- Lemma 3: both physical incoming-state occupation fractions converge to
the scaled formula, which equals the printed normalized formula wherever
both accepted-trip masses are nonzero. -/
def review_lemma3_measured_time_fraction_formulaSpec
    (muI muJ : Measure TripLength)
    [NoAtoms muI] [NoAtoms muJ] [IsFiniteMeasure muI] [IsFiniteMeasure muJ]
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (hmassI : singleStateTripMass muI acceptAllPolicy = 1)
    (hmassJ : singleStateTripMass muJ acceptAllPolicy = 1)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : dynamicFeasibleOpenPolicy policy)
    (htime : ∀ state, IntegrableOn (fun tau : TripLength => tau) (policy state)
      (gn21CycleMarkLaw muI muJ state)) : Prop :=
  let nuI := PositiveTripLawBridge.positiveTripLaw muI
  let nuJ := PositiveTripLawBridge.positiveTripLaw muJ
  let fraction := NullPolicyOccupation.scaledOccupationFraction muI muJ
    arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1)
  (∀ᵐ seed ∂gn21RawCycleSeedMeasure nuI nuJ arrivalI arrivalJ switchIJ switchJI,
    ∀ state : Fin 2, Filter.Tendsto
      (fun t : ℝ => InitialStateOccupation.nullableCalendarOccupation
        nuI nuJ initial state policy seed t / t) Filter.atTop (nhds (fraction state))) ∧
    (singleStateTripMass muI (policy 0) ≠ 0 → singleStateTripMass muJ (policy 1) ≠ 0 →
      ∀ state : Fin 2, fraction state =
        if state = 0 then
          gn21MeasuredTimeFraction muI muJ arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1)
        else
          gn21MeasuredTimeFraction muJ muI arrivalJ arrivalI switchJI switchIJ (policy 1) (policy 0))

theorem review_lemma1_measured_dynamic_reward_decomposition
    (muI muJ : Measure TripLength)
    [NoAtoms muI] [NoAtoms muJ] [IsFiniteMeasure muI] [IsFiniteMeasure muJ]
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (hmassI : singleStateTripMass muI acceptAllPolicy = 1)
    (hmassJ : singleStateTripMass muJ acceptAllPolicy = 1)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hw : ∀ state, Continuous (w state))
    (hw_growth : ∀ state, ∃ c : ℝ,
      Filter.liminf (fun tau : ℝ => ((w state tau / tau : ℝ) : EReal)) Filter.atTop ≤ (c : EReal))
    (hpolicy : dynamicFeasibleOpenPolicy policy)
    (htime : ∀ state, IntegrableOn (fun tau : TripLength => tau) (policy state)
      (gn21CycleMarkLaw muI muJ state))
    (hpayment : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw muI muJ state)) :
    review_lemma1_measured_dynamic_reward_decompositionSpec muI muJ
      arrivalI arrivalJ switchIJ switchJI hmassI hmassJ harrivalI harrivalJ
      hswitchIJ hswitchJI initial w policy hw hw_growth hpolicy htime hpayment := by
  letI := PositiveTripLawBridge.isProbabilityMeasure_positiveTripLaw muI hmassI
  letI := PositiveTripLawBridge.isProbabilityMeasure_positiveTripLaw muJ hmassJ
  have hmeas : ∀ state, MeasurableSet (policy state) :=
    fun state => (hpolicy state).2.measurableSet
  have hsubset : ∀ state, policy state ⊆ acceptAllPolicy := fun state => (hpolicy state).1
  have hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw
        (PositiveTripLawBridge.positiveTripLaw muI) (PositiveTripLawBridge.positiveTripLaw muJ) state)
          acceptAllPolicy := by
    intro state
    fin_cases state
    · change 0 < singleStateTripMass (PositiveTripLawBridge.positiveTripLaw muI) acceptAllPolicy
      rw [PositiveTripLawBridge.trip_mass_positiveTripLaw muI acceptAllPolicy (Set.Subset.refl _), hmassI]
      exact zero_lt_one
    · change 0 < singleStateTripMass (PositiveTripLawBridge.positiveTripLaw muJ) acceptAllPolicy
      rw [PositiveTripLawBridge.trip_mass_positiveTripLaw muJ acceptAllPolicy (Set.Subset.refl _), hmassJ]
      exact zero_lt_one
  have htime' : ∀ state, IntegrableOn (fun tau : TripLength => tau) (policy state)
      (gn21CycleMarkLaw (PositiveTripLawBridge.positiveTripLaw muI)
        (PositiveTripLawBridge.positiveTripLaw muJ) state) := by
    intro state
    fin_cases state
    · exact (PositiveTripLawBridge.integrableOn_positiveTripLaw_iff
        muI (fun tau => tau) (policy 0) (hsubset 0)).mpr (htime 0)
    · exact (PositiveTripLawBridge.integrableOn_positiveTripLaw_iff
        muJ (fun tau => tau) (policy 1) (hsubset 1)).mpr (htime 1)
  have hpayment' : ∀ state, IntegrableOn (w state) (policy state)
      (gn21CycleMarkLaw (PositiveTripLawBridge.positiveTripLaw muI)
        (PositiveTripLawBridge.positiveTripLaw muJ) state) := by
    intro state
    fin_cases state
    · exact (PositiveTripLawBridge.integrableOn_positiveTripLaw_iff
        muI (w 0) (policy 0) (hsubset 0)).mpr (hpayment 0)
    · exact (PositiveTripLawBridge.integrableOn_positiveTripLaw_iff
        muJ (w 1) (policy 1) (hsubset 1)).mpr (hpayment 1)
  have hscaled (state : Fin 2) :
      NullPolicyOccupation.scaledOccupationFraction
        (PositiveTripLawBridge.positiveTripLaw muI) (PositiveTripLawBridge.positiveTripLaw muJ)
          arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1) state =
      NullPolicyOccupation.scaledOccupationFraction muI muJ
          arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1) state := by
    unfold NullPolicyOccupation.scaledOccupationFraction
    rw [PositiveTripLawBridge.scaled_time_positiveTripLaw muI arrivalI (policy 0) (hsubset 0),
      PositiveTripLawBridge.scaled_time_positiveTripLaw muJ arrivalJ (policy 1) (hsubset 1),
      PositiveTripLawBridge.exit_weight_positiveTripLaw muI arrivalI switchIJ switchJI (policy 0) (hsubset 0),
      PositiveTripLawBridge.exit_weight_positiveTripLaw muJ arrivalJ switchJI switchIJ (policy 1) (hsubset 1)]
  have hactual := SourceRewardDecomposition.ae_calendar_reward_decomposition
    (PositiveTripLawBridge.positiveTripLaw muI) (PositiveTripLawBridge.positiveTripLaw muJ)
    arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    initial w policy hmeas hsubset hcarrier (fun state => (hw state).measurable) htime' hpayment'
  simpa only [review_lemma1_measured_dynamic_reward_decompositionSpec, hscaled,
    PositiveTripLawBridge.state_rate_positiveTripLaw muI arrivalI (w 0) (policy 0) (hsubset 0),
    PositiveTripLawBridge.state_rate_positiveTripLaw muJ arrivalJ (w 1) (policy 1) (hsubset 1)] using hactual

theorem review_lemma2_switch_probability_formula
    (lambdaIJ lambdaJI s : ℝ)
    (hlambdaIJ : 0 < lambdaIJ) (hlambdaJI : 0 < lambdaJI)
    (hs : 0 ≤ s) :
    review_lemma2_switch_probability_formulaSpec lambdaIJ lambdaJI s
      hlambdaIJ hlambdaJI hs := by
  let mu : Measure TripLength := Measure.dirac 1
  letI : IsProbabilityMeasure mu := by
    dsimp [mu]
    infer_instance
  have hpair (initial target : Fin 2) :
      ((AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure
        lambdaIJ).prod
        (AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure
          lambdaJI)).real
        {pair | AppliedModelingLib.Probability.TwoStateSwitching.stateAtPairAtTime
          initial (pair, s) = target} =
        RawTwoStateCTMC.rawStateProbabilityReal mu mu 1 1
          lambdaIJ lambdaJI initial target s := by
    simpa only [Measure.real,
      AppliedModelingLib.Probability.TwoStateSwitching.stateAtPairAtTime,
      RawTwoStateCTMC.rawStateProbabilityReal,
      RawTwoStateCTMC.rawStateProbability_eq_measure_rawStateAt] using
      congrArg ENNReal.toReal
        (RawTwoStateCTMC.measure_rawSwitchGapPair_stateAt_eq mu mu 1 1
          lambdaIJ lambdaJI (by norm_num) (by norm_num)
          hlambdaIJ hlambdaJI initial target s)
  constructor
  · rw [hpair 0 1]
    simpa only [AppliedModelingLib.Probability.TwoStateSwitching.otherState_zero,
      AppliedModelingLib.twoStateCtmcSwitchProb] using
      RawTwoStateCTMC.rawStateProbabilityReal_other_zero_eq_twoStateCtmcSwitchProb
        mu mu 1 1 lambdaIJ lambdaJI
        (by norm_num) (by norm_num) hlambdaIJ hlambdaJI s hs
  · rw [hpair 1 0]
    simpa only [AppliedModelingLib.Probability.TwoStateSwitching.otherState_one,
      AppliedModelingLib.twoStateCtmcSwitchProb] using
      RawTwoStateCTMC.rawStateProbabilityReal_other_one_eq_twoStateCtmcSwitchProb
        mu mu 1 1 lambdaIJ lambdaJI
        (by norm_num) (by norm_num) hlambdaIJ hlambdaJI s hs

theorem review_lemma3_measured_time_fraction_formula
    (muI muJ : Measure TripLength)
    [NoAtoms muI] [NoAtoms muJ] [IsFiniteMeasure muI] [IsFiniteMeasure muJ]
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (hmassI : singleStateTripMass muI acceptAllPolicy = 1)
    (hmassJ : singleStateTripMass muJ acceptAllPolicy = 1)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : dynamicFeasibleOpenPolicy policy)
    (htime : ∀ state, IntegrableOn (fun tau : TripLength => tau) (policy state)
      (gn21CycleMarkLaw muI muJ state)) :
    review_lemma3_measured_time_fraction_formulaSpec muI muJ
      arrivalI arrivalJ switchIJ switchJI hmassI hmassJ harrivalI harrivalJ
      hswitchIJ hswitchJI initial policy hpolicy htime := by
  letI := PositiveTripLawBridge.isProbabilityMeasure_positiveTripLaw muI hmassI
  letI := PositiveTripLawBridge.isProbabilityMeasure_positiveTripLaw muJ hmassJ
  have hmeas : ∀ state, MeasurableSet (policy state) :=
    fun state => (hpolicy state).2.measurableSet
  have hsubset : ∀ state, policy state ⊆ acceptAllPolicy := fun state => (hpolicy state).1
  have hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw
        (PositiveTripLawBridge.positiveTripLaw muI) (PositiveTripLawBridge.positiveTripLaw muJ) state)
          acceptAllPolicy := by
    intro state
    fin_cases state
    · change 0 < singleStateTripMass (PositiveTripLawBridge.positiveTripLaw muI) acceptAllPolicy
      rw [PositiveTripLawBridge.trip_mass_positiveTripLaw muI acceptAllPolicy (Set.Subset.refl _), hmassI]
      exact zero_lt_one
    · change 0 < singleStateTripMass (PositiveTripLawBridge.positiveTripLaw muJ) acceptAllPolicy
      rw [PositiveTripLawBridge.trip_mass_positiveTripLaw muJ acceptAllPolicy (Set.Subset.refl _), hmassJ]
      exact zero_lt_one
  have htime' : ∀ state, IntegrableOn (fun tau : TripLength => tau) (policy state)
      (gn21CycleMarkLaw (PositiveTripLawBridge.positiveTripLaw muI)
        (PositiveTripLawBridge.positiveTripLaw muJ) state) := by
    intro state
    fin_cases state
    · exact (PositiveTripLawBridge.integrableOn_positiveTripLaw_iff
        muI (fun tau => tau) (policy 0) (hsubset 0)).mpr (htime 0)
    · exact (PositiveTripLawBridge.integrableOn_positiveTripLaw_iff
        muJ (fun tau => tau) (policy 1) (hsubset 1)).mpr (htime 1)
  have hscaled (state : Fin 2) :
      NullPolicyOccupation.scaledOccupationFraction
        (PositiveTripLawBridge.positiveTripLaw muI) (PositiveTripLawBridge.positiveTripLaw muJ)
          arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1) state =
      NullPolicyOccupation.scaledOccupationFraction muI muJ
          arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1) state := by
    unfold NullPolicyOccupation.scaledOccupationFraction
    rw [PositiveTripLawBridge.scaled_time_positiveTripLaw muI arrivalI (policy 0) (hsubset 0),
      PositiveTripLawBridge.scaled_time_positiveTripLaw muJ arrivalJ (policy 1) (hsubset 1),
      PositiveTripLawBridge.exit_weight_positiveTripLaw muI arrivalI switchIJ switchJI (policy 0) (hsubset 0),
      PositiveTripLawBridge.exit_weight_positiveTripLaw muJ arrivalJ switchJI switchIJ (policy 1) (hsubset 1)]
  unfold review_lemma3_measured_time_fraction_formulaSpec
  dsimp only
  constructor
  · have hactual := InitialStateOccupation.ae_calendar_occupation_fraction_eq_scaled
      (PositiveTripLawBridge.positiveTripLaw muI) (PositiveTripLawBridge.positiveTripLaw muJ)
      arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      initial policy hmeas hsubset hcarrier htime'
    simpa only [hscaled] using hactual
  · intro hacceptedI hacceptedJ state
    fin_cases state
    · change NullPolicyOccupation.scaledOccupationFraction muI muJ
          arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1) 0 = _
      exact NullPolicyOccupation.scaledOccupationFraction_eq_measured_of_positive_mass
        muI muJ arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1)
        hacceptedI hacceptedJ (mul_ne_zero harrivalI.ne' hacceptedI) (mul_ne_zero harrivalJ.ne' hacceptedJ)
    · change NullPolicyOccupation.scaledOccupationFraction muI muJ
          arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1) 1 = _
      simpa [NullPolicyOccupation.scaledOccupationFraction, add_comm] using
        NullPolicyOccupation.scaledOccupationFraction_eq_measured_of_positive_mass
          muJ muI arrivalJ arrivalI switchJI switchIJ (policy 1) (policy 0)
          hacceptedJ hacceptedI (mul_ne_zero harrivalJ.ne' hacceptedJ) (mul_ne_zero harrivalI.ne' hacceptedI)

section Theorem3Calendar

open StructuredCalendarPricing CalendarHistoryEarnings PositiveTripLawBridge

/-- Theorem 3 on the actual calendar: structured prices attain the target
accept-all rates and an initial cutoff is optimal; above the stated threshold,
accept-all is uniquely optimal up to null policy differences. Each comparison
holds almost surely for the fixed policy and initial state. -/
def review_theorem3_calendarSpec
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (hunitJ : singleStateTripMass μJ acceptAllPolicy = 1)
    (arrivalI arrivalJ switchIJ switchJI R1 R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR1 : 0 ≤ R1) (hR1R2 : R1 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ) : Prop :=
  let C := theorem3FeasibilityThresholdC
    (gn21ScaledStateTime μI arrivalI acceptAllPolicy)
    (gn21ScaledStateTime μJ arrivalJ acceptAllPolicy)
    (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy)
    (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy) switchIJ
  (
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
              calendarLifetime νI νJ initial w (policyPair σstar acceptAllPolicy) seed) ∧
  (C < R1 / R2 →
      let νI := positiveTripLaw μI
      let νJ := positiveTripLaw μJ
      let T1 := gn21ScaledStateTime μI arrivalI acceptAllPolicy
      let Q1 := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy
      let z1 := R2 * theorem3NonsurgeZRatio (R1 / R2) T1 Q1 switchIJ
      let wI := ctmcStructuredSurgePrice R2 z1 switchIJ switchJI
      ∃ m2 z2 : ℝ, 0 ≤ m2 ∧ 0 ≤ z2 ∧ regularPrice wI ∧
        regularPrice (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) ∧
        gn21MeasuredStateRewardRate μI arrivalI wI acceptAllPolicy = R1 ∧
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
              (current = all ↔ μI (acceptAllPolicy \ σI) = 0 ∧ μJ (acceptAllPolicy \ σJ) = 0)) ∧
  0 ≤ C ∧ C < 1

end Theorem3Calendar

/-- The structured-price construction proves the three calendar clauses. -/
theorem review_theorem3_calendar
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (hunitJ : singleStateTripMass μJ acceptAllPolicy = 1)
    (arrivalI arrivalJ switchIJ switchJI R1 R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR1 : 0 ≤ R1) (hR1R2 : R1 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ) :
    review_theorem3_calendarSpec μI μJ hunitI hunitJ arrivalI arrivalJ switchIJ switchJI
      R1 R2 harrivalI harrivalJ hswitchIJ hswitchJI hR1 hR1R2 htI htJ := by
  have h := Theorem3CalendarSpec.theorem3_calendar μI μJ hunitI hunitJ
    arrivalI arrivalJ switchIJ switchJI R1 R2 harrivalI harrivalJ hswitchIJ hswitchJI
    hR1 hR1R2 htI htJ
  unfold Theorem3CalendarSpec.theorem3_calendarSpec at h
  dsimp only at h
  rcases h with ⟨hgeneral, hic, hbound⟩
  unfold review_theorem3_calendarSpec
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact hgeneral
  · intro hC
    have hR2 : 0 < R2 := lt_of_le_of_lt hR1 hR1R2
    have h := hic hC
    simpa only [Theorem3CalendarSpec.theorem3_fully_ic_calendarSpec,
      div_mul_cancel₀ R1 hR2.ne'] using h
  · exact hbound

end GN21DriverSurgePricing.CalendarResults

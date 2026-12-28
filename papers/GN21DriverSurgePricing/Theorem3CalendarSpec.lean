import GN21DriverSurgePricing.PositiveTripLawBridge

/-!
# Theorem 3 on the actual calendar

The two clauses state general structured-price existence and the stricter
fully incentive-compatible case. Trip laws are the source measures restricted
to positive lengths; target rates and null differences use the source measures.
-/

namespace GN21DriverSurgePricing.Theorem3CalendarSpec

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open StructuredCalendarPricing CalendarHistoryEarnings PositiveTripLawBridge
open scoped Topology

/-- The general structured-price clause, with optimality on the actual
calendar for each fixed measurable feasible policy and initial state. -/
def theorem3_general_calendarSpec
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (hunitJ : singleStateTripMass μJ acceptAllPolicy = 1)
    (arrivalI arrivalJ switchIJ switchJI R1 R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR1 : 0 ≤ R1) (hR1R2 : R1 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ) : Prop :=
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
            calendarLifetime νI νJ initial w (policyPair σstar acceptAllPolicy) seed

/-- The calendar clause follows from the structured-price construction. -/
theorem theorem3_general_calendar
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (hunitJ : singleStateTripMass μJ acceptAllPolicy = 1)
    (arrivalI arrivalJ switchIJ switchJI R1 R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR1 : 0 ≤ R1) (hR1R2 : R1 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ) :
    theorem3_general_calendarSpec μI μJ hunitI hunitJ arrivalI arrivalJ switchIJ switchJI
      R1 R2 harrivalI harrivalJ hswitchIJ hswitchJI hR1 hR1R2 htI htJ := by
  exact PositiveTripLawBridge.theorem3_finite_source_calendar_prices_and_initial_cutoff_exist
    μI μJ hunitI hunitJ arrivalI arrivalJ switchIJ switchJI R1 R2
    harrivalI harrivalJ hswitchIJ hswitchJI hR1 hR1R2 htI htJ

/-- The fully incentive-compatible clause: for each fixed measurable feasible
policy and initial state, accepting all trips is calendar-optimal almost surely,
with equality exactly for null policy differences. The target rates are
`rho * R2` and `R2`. -/
def theorem3_fully_ic_calendarSpec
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
    (hrho_one : rho < 1) : Prop :=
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
            (current = all ↔ μI (acceptAllPolicy \ σI) = 0 ∧ μJ (acceptAllPolicy \ σJ) = 0)

/-- The calendar clause follows from the structured-price construction. -/
theorem theorem3_fully_ic_calendar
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
    theorem3_fully_ic_calendarSpec μI μJ hunitI hunitJ arrivalI arrivalJ switchIJ switchJI
      rho R2 harrivalI harrivalJ hswitchIJ hswitchJI hR2 htI htJ hC hrho_one := by
  exact PositiveTripLawBridge.theorem3_finite_source_prices_exist_and_calendar_ae_unique
    μI μJ hunitI hunitJ arrivalI arrivalJ switchIJ switchJI rho R2
    harrivalI harrivalJ hswitchIJ hswitchJI hR2 htI htJ hC hrho_one

/-- The source threshold for accept-all trip primitives lies in `[0, 1)`. -/
def theorem3_feasibility_threshold_calendarSpec
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI) : Prop :=
  let C := theorem3FeasibilityThresholdC
    (gn21ScaledStateTime μI arrivalI acceptAllPolicy)
    (gn21ScaledStateTime μJ arrivalJ acceptAllPolicy)
    (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy)
    (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy) switchIJ
  0 ≤ C ∧ C < 1

/-- The threshold bound follows from the positive-trip primitives. -/
theorem theorem3_feasibility_threshold_calendar
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI) :
    theorem3_feasibility_threshold_calendarSpec μI μJ arrivalI arrivalJ switchIJ switchJI
      hunitI harrivalI harrivalJ hswitchIJ hswitchJI htI := by
  have hqI := integrableOn_gn21SwitchProb_of_time_integrable μI switchIJ switchJI
    acceptAllPolicy hswitchIJ.le (add_pos hswitchIJ hswitchJI)
    (Set.Subset.refl _) measurableSet_acceptAllPolicy htI
  have hmassI : 0 < μI acceptAllPolicy := by
    rw [(ENNReal.toReal_eq_one_iff (μI acceptAllPolicy)).mp hunitI]
    exact zero_lt_one
  exact paper_theorem3_feasibility_thresholdC_mem_Ico_acceptAll_of_measured_primitives_closed
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ.le hswitchIJ hswitchJI
    htI hqI hmassI

/-- Theorem 3: structured prices and an optimal initial cutoff exist;
above the feasibility threshold, accepting all trips is uniquely optimal up
to null policy differences. The calendar comparisons hold almost surely for
each fixed feasible policy and initial state. -/
def theorem3_calendarSpec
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
  let hR2 : 0 < R2 := lt_of_le_of_lt hR1 hR1R2
  let hratio : R1 / R2 < 1 := (div_lt_one hR2).2 hR1R2
  theorem3_general_calendarSpec μI μJ hunitI hunitJ arrivalI arrivalJ switchIJ switchJI
      R1 R2 harrivalI harrivalJ hswitchIJ hswitchJI hR1 hR1R2 htI htJ ∧
    (∀ hC : C < R1 / R2,
      theorem3_fully_ic_calendarSpec μI μJ hunitI hunitJ arrivalI arrivalJ switchIJ switchJI
        (R1 / R2) R2 harrivalI harrivalJ hswitchIJ hswitchJI hR2 htI htJ hC hratio) ∧
    theorem3_feasibility_threshold_calendarSpec μI μJ arrivalI arrivalJ switchIJ switchJI
      hunitI harrivalI harrivalJ hswitchIJ hswitchJI htI

/-- The general, fully incentive-compatible, and threshold clauses follow
from the measured structured-price construction. -/
theorem theorem3_calendar
    (μI μJ : Measure TripLength) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hunitI : singleStateTripMass μI acceptAllPolicy = 1)
    (hunitJ : singleStateTripMass μJ acceptAllPolicy = 1)
    (arrivalI arrivalJ switchIJ switchJI R1 R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR1 : 0 ≤ R1) (hR1R2 : R1 < R2)
    (htI : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μJ) :
    theorem3_calendarSpec μI μJ hunitI hunitJ arrivalI arrivalJ switchIJ switchJI
      R1 R2 harrivalI harrivalJ hswitchIJ hswitchJI hR1 hR1R2 htI htJ := by
  unfold theorem3_calendarSpec
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact theorem3_general_calendar μI μJ hunitI hunitJ arrivalI arrivalJ switchIJ switchJI
      R1 R2 harrivalI harrivalJ hswitchIJ hswitchJI hR1 hR1R2 htI htJ
  · intro hC
    exact theorem3_fully_ic_calendar μI μJ hunitI hunitJ arrivalI arrivalJ
      switchIJ switchJI (R1 / R2) R2 harrivalI harrivalJ hswitchIJ hswitchJI
      (lt_of_le_of_lt hR1 hR1R2) htI htJ hC
      ((div_lt_one (lt_of_le_of_lt hR1 hR1R2)).2 hR1R2)
  · exact theorem3_feasibility_threshold_calendar μI μJ arrivalI arrivalJ switchIJ switchJI
      hunitI harrivalI harrivalJ hswitchIJ hswitchJI htI

end

end GN21DriverSurgePricing.Theorem3CalendarSpec

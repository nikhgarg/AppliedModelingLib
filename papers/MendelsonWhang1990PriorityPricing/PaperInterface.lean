import MendelsonWhang1990PriorityPricing.StationaryPopulation
import MendelsonWhang1990PriorityPricing.MainTheorems
import MendelsonWhang1990PriorityPricing.Assumptions

/-! Lean statements. -/

namespace MendelsonWhang1990PriorityPricing

noncomputable section

local instance paperInterfaceClassicalDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

/-- Assumption A2: every class value is differentiable, nondecreasing, and
concave on the source's nonnegative flow domain. -/
def sourceValueFunctionConditions
    {Class : Type*} [Fintype Class] (value : Class → ℝ → ℝ) : Prop :=
  (∀ i, DifferentiableOn ℝ (value i) (Set.Ici 0)) ∧
    (∀ i, MonotoneOn (value i) (Set.Ici 0)) ∧
      ∀ i, ConcaveOn ℝ (Set.Ici 0) (value i)

/-- Assumption A3: each class has a nonnegative delay cost per unit time. -/
def sourceDelayCostConditions
    {Class : Type*} [Fintype Class] (delayCost : Class → ℝ) : Prop :=
  ∀ i, 0 ≤ delayCost i

/-- Equation (5) under Assumption A5's atomistic individual decision rule:
the class's marginal value equals its direct price plus expected delay cost. -/
def individualDemandCondition
    {Class : Type*} [Fintype Class]
    (value : Class → ℝ → ℝ) (delayCost flow price : Class → ℝ)
    (waitingTime : Class → (Class → ℝ) → ℝ)
    (i : Class) (marginalValue : ℝ) : Prop :=
  HasDerivAt (value i) marginalValue (flow i) ∧
    marginalValue =
      price i + delayCost i * waitingTime i flow

/--
Appendix (A-1): the literal stationary marked-Poisson nonpreemptive-priority
queue has the displayed mean time-in-system formula.  Its source population
notation is made explicit through Little's-law population and the displayed
population-to-arrival-rate ratio.  Lower `Fin` indices are the source's higher
priorities.
-/
def appendixPriorityQueueingTimeSpec : Prop :=
  ∀ {n : ℕ} (arrivalRate meanService : Fin n → ℝ),
    ∀ (harrivalRate : ∀ j, 0 < arrivalRate j),
    (∀ j, 0 < meanService j) →
    (∑ j, arrivalRate j * meanService j < 1) →
    ∀ i,
      (∫ z, AppliedModelingLib.Queueing.stationaryPriorityClassTaggedResponseTime
          meanService i z
        ∂AppliedModelingLib.Queueing.stationaryPriorityClassTaggedPalmMeasure
          arrivalRate harrivalRate i) =
        prioritySojournTime arrivalRate meanService i ∧
      priorityPopulation arrivalRate meanService i =
        arrivalRate i * prioritySojournTime arrivalRate meanService i ∧
      priorityPopulation arrivalRate meanService i / arrivalRate i =
        prioritySojournTime arrivalRate meanService i

/-- Appendix (A-1) with the class population measured as the actual
original-arrival job count. Positive class rates, positive mean service and
strict load stability derive count finiteness and integrability. -/
def appendixStationaryPopulationSpec : Prop :=
  ∀ {n : ℕ} (arrivalRate meanService : Fin n → ℝ),
    ∀ (harrivalRate : ∀ j, 0 < arrivalRate j),
    (∀ j, 0 < meanService j) →
    (∑ j, arrivalRate j * meanService j < 1) →
    ∀ i,
      (∫ z, AppliedModelingLib.Queueing.stationaryPriorityClassTaggedResponseTime
          meanService i z
        ∂AppliedModelingLib.Queueing.stationaryPriorityClassTaggedPalmMeasure
          arrivalRate harrivalRate i) = prioritySojournTime arrivalRate meanService i ∧
      (∀ᵐ omega ∂AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
        arrivalRate,
        stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega < ⊤) ∧
      MeasureTheory.Integrable (fun omega =>
        (stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega).toReal)
        (AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
          arrivalRate) ∧
      (∫ omega, (stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega).toReal ∂
        AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
          arrivalRate) = priorityPopulation arrivalRate meanService i ∧
      (∫ omega, (stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega).toReal ∂
        AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
          arrivalRate) / arrivalRate i = prioritySojournTime arrivalRate meanService i

/-- Theorem 1. -/
def theoremOneExternalityPricingSpec : Prop :=
  ∀ {Class : Type*} [Fintype Class]
    (value : Class → ℝ → ℝ) (delayCost flow price meanService : Class → ℝ)
    (waitingTime : Class → (Class → ℝ) → ℝ)
    (i : Class) (marginalValue : ℝ) (partialWaiting : Class → ℝ),
    sourceValueFunctionConditions value →
    sourceDelayCostConditions delayCost →
    (∀ j, 0 ≤ flow j) →
    0 < flow i →
    (∀ j, 0 < meanService j) →
    (∑ j, flow j * meanService j < 1) →
    IsMaxOn
      (netValue value delayCost waitingTime)
      (stablePriorityFlowDomain meanService) flow →
    individualDemandCondition value delayCost flow price waitingTime i
      marginalValue →
    (∀ j,
      HasDerivAt
        (fun t => waitingTime j (Function.update flow i t))
        (partialWaiting j) (flow i)) →
    price i = externalityPrice delayCost flow partialWaiting

/-- The expected private cost of a class `i` customer that declares priority
`selectedPriority` in the homogeneous-service model of Section 2. -/
noncomputable def homogeneousPriorityExpectedCost
    {n : ℕ} (arrivalRate delayCost : Fin n → ℝ)
    (i selectedPriority : Fin n) : ℝ :=
  homogeneousPriorityPrice arrivalRate delayCost selectedPriority +
    delayCost i * homogeneousPrioritySojournTime arrivalRate selectedPriority

/-- Theorem 2. -/
def theoremTwoPriorityIncentiveCompatibilitySpec : Prop :=
  ∀ {n : ℕ} (arrivalRate delayCost : Fin n → ℝ),
    (∀ j, 0 < arrivalRate j) →
    (∑ j, arrivalRate j < 1) →
    (∀ {i k : Fin n}, i < k → delayCost k < delayCost i) →
    ∀ i selectedPriority : Fin n,
      selectedPriority ≠ i →
        homogeneousPriorityExpectedCost arrivalRate delayCost i i <
          homogeneousPriorityExpectedCost arrivalRate delayCost i selectedPriority

/-- The stationary expected PTD charge paid by a class-`customer` job that
declares `declaredPriority`, with its service requirement sampled from the
source's class-specific exponential service law. -/
noncomputable def stationaryClassTaggedExpectedPriorityTimeDependentPrice
    {n : ℕ} (arrivalRate delayCost meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j)
    (customer declaredPriority : Fin n) : ℝ :=
  ∫ omega, heterogeneousPriorityTimeDependentPrice arrivalRate delayCost
      meanService declaredPriority
      (AppliedModelingLib.Queueing.stationaryPriorityClassTaggedWorkRequirement
        meanService customer omega)
    ∂(AppliedModelingLib.Probability.Palm.targetPassiveTaggedArrivalAtZero
      (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkTaggedArrivalAtZero
        (harrivalRate customer))
      (AppliedModelingLib.Queueing.multiclassStationaryPoissonWorkRestLaw
        arrivalRate harrivalRate customer)).Ptag

/--
Equations (12)--(15), together with the source's preceding joint
priority-and-arrival comparison: a PTD schedule is optimal and
incentive-compatible when the induced flow and its displayed priority order
jointly maximize stationary net value, each class's assigned priority is its
expected-total-cost minimizer, its marginal-user demand equality holds at that
assigned priority, and the assignment is truthful.  Theorem 3 later supplies
the particular PTD schedule in Equation (19).
-/
def priorityTimeDependentPricingOptimalAndIncentiveCompatibleAt
    {n : ℕ} (value : Fin n → ℝ → ℝ)
    (arrivalRate delayCost meanService marginalValue : Fin n → ℝ)
    (hmeanService : ∀ j, 0 < meanService j)
    (pricing : Fin n → ℝ → ℝ) (assignedPriority : Fin n → Fin n) : Prop :=
  IsMaxOn
      (fun pair : (Fin n → ℝ) × Equiv.Perm (Fin n) =>
        priorityScheduleNetValue value pair.1 delayCost meanService pair.2)
      (Set.prod (stablePriorityFlowDomain meanService) Set.univ)
      (arrivalRate, Equiv.refl _) ∧
    (∀ i,
      HasDerivAt (value i) (marginalValue i) (arrivalRate i) ∧
        marginalValue i = priorityTimeDependentExpectedCost
          arrivalRate delayCost meanService pricing i (assignedPriority i)) ∧
    (∀ i selectedPriority : Fin n,
      priorityTimeDependentExpectedCost
          arrivalRate delayCost meanService pricing i (assignedPriority i) ≤
        priorityTimeDependentExpectedCost
          arrivalRate delayCost meanService pricing i selectedPriority) ∧
    (∀ i, assignedPriority i = i)

/--
Theorem 3 (pp. 879--880). At the stable welfare-maximizing flow, the PTD
schedule is optimal and incentive-compatible in the source's Equations
(12)--(15) sense;
the proof identifies its expected charge with the Theorem 1 externality price
and establishes a strict penalty for every distinct reported priority.  The
separate PTD definition remains the source's weak-best-response definition.
Positive equilibrium flows are explicit in this theorem's author-approved
interior target because they are needed for its strict conclusion.
-/
def theoremThreePriorityTimeDependentPricingSpec : Prop :=
  ∀ {n : ℕ} (value : Fin n → ℝ → ℝ)
    (arrivalRate delayCost meanService marginalValue : Fin n → ℝ),
    sourceValueFunctionConditions value →
    sourceDelayCostConditions delayCost →
    (harrivalRate : ∀ j, 0 < arrivalRate j) →
    (hmeanService : ∀ j, 0 < meanService j) →
    (htotalStable : ∑ j, arrivalRate j * meanService j < 1) →
    (hpriority : ∀ {i k : Fin n}, i < k →
      meanService i * delayCost k < meanService k * delayCost i) →
    (∀ i, HasDerivAt (value i) (marginalValue i) (arrivalRate i)) →
    IsMaxOn
      (fun flow => netValue value delayCost
        (fun k rates => prioritySojournTime rates meanService k) flow)
      (stablePriorityFlowDomain meanService) arrivalRate →
    priorityTimeDependentPricingOptimalAndIncentiveCompatibleAt
      value arrivalRate delayCost meanService marginalValue hmeanService
      (heterogeneousPriorityTimeDependentPrice arrivalRate delayCost meanService) id ∧
    (∀ i,
      stationaryClassTaggedExpectedPriorityTimeDependentPrice
        arrivalRate delayCost meanService harrivalRate i i =
        externalityPrice delayCost arrivalRate
          (prioritySojournDerivative arrivalRate meanService i)) ∧
    (∀ i selectedPriority : Fin n,
      selectedPriority ≠ i →
      0 < priorityCheatingPenalty meanService delayCost
        (priorityQueueingTime arrivalRate meanService)
        (priorityTimeLinearCoefficient arrivalRate delayCost meanService)
        i selectedPriority)

/-- Theorem 4. -/
def theoremFourCheatingPenaltyMonotonicitySpec : Prop :=
  ∀ {n : ℕ} (arrivalRate delayCost meanService : Fin n → ℝ),
    (∀ j, 0 < arrivalRate j) →
    (∀ j, 0 < meanService j) →
    (∑ j, arrivalRate j * meanService j < 1) →
    (∀ {i k : Fin n}, i < k →
      meanService i * delayCost k < meanService k * delayCost i) →
    (∀ i,
      priorityCheatingPenalty meanService delayCost
        (priorityQueueingTime arrivalRate meanService)
        (priorityTimeLinearCoefficient arrivalRate delayCost meanService) i i = 0) ∧
    (∀ {i j k : Fin n}, i < j → j < k →
      priorityCheatingPenalty meanService delayCost
          (priorityQueueingTime arrivalRate meanService)
          (priorityTimeLinearCoefficient arrivalRate delayCost meanService) i j <
        priorityCheatingPenalty meanService delayCost
          (priorityQueueingTime arrivalRate meanService)
          (priorityTimeLinearCoefficient arrivalRate delayCost meanService) i k) ∧
    (∀ {i j k : Fin n}, k < i → j < k →
      priorityCheatingPenalty meanService delayCost
          (priorityQueueingTime arrivalRate meanService)
          (priorityTimeLinearCoefficient arrivalRate delayCost meanService) i k <
        priorityCheatingPenalty meanService delayCost
          (priorityQueueingTime arrivalRate meanService)
          (priorityTimeLinearCoefficient arrivalRate delayCost meanService) i j) ∧
    (∀ i selectedPriority : Fin n,
      selectedPriority ≠ i →
      0 < priorityCheatingPenalty meanService delayCost
        (priorityQueueingTime arrivalRate meanService)
        (priorityTimeLinearCoefficient arrivalRate delayCost meanService)
        i selectedPriority)

end

end MendelsonWhang1990PriorityPricing

import GN21DriverSurgePricing.Theorem2ContinuousInstance
import GN21DriverSurgePricing.DomainBridge
import GN21DriverSurgePricing.PositiveTripLawBridge

/-! Definitions for the concrete continuous witness used for the existence
clause in Theorem 2. This module contains no proof of the claim. -/
open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.PositiveTripLawBridge GN21DriverSurgePricing.StructuredCalendarPricing

namespace GN21DriverSurgePricing.TwoCutoffWitness
noncomputable section

def witnessPolicy (low high : TripPolicy) : Fin 2 → TripPolicy
  | 0 => low
  | 1 => high

def bothStateArrival : Fin 2 → ℝ := fun _ => 4

def bothStateMultiplier : Fin 2 → ℝ := ![1, 4]

def bothStateReward : DynamicReward :=
  gn21AggregateMultiplicativeDynamicReward theorem2BothStatesContinuousMu
    bothStateArrival ((1 : ℝ) / 4) ((1 : ℝ) / 4) bothStateMultiplier

def twoBinCandidate : Fin 2 → TripPolicy :=
  witnessPolicy (rejectLongTripsPolicy 2) (rejectShortTripsPolicy 2)

def lowOnlyDeviation : Fin 2 → TripPolicy :=
  witnessPolicy (rejectLongTripsPolicy 2) acceptAllPolicy

def highOnlyDeviation : Fin 2 → TripPolicy :=
  witnessPolicy acceptAllPolicy (rejectShortTripsPolicy 2)

/-- The source-model seed law and lifetime reward for this fixed instance. -/
def bothStateSeedMeasure : Measure GN21RawCycleSeed :=
  gn21RawCycleSeedMeasure
    (positiveTripLaw theorem2BothStatesContinuousMix)
    (positiveTripLaw theorem2BothStatesContinuousMix)
    4 4 ((1 : ℝ) / 4) ((1 : ℝ) / 4)

def bothStateCalendarLifetime (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) : ℝ :=
  calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
    (positiveTripLaw theorem2BothStatesContinuousMix) initial
    (fun i => multiplicativePricing (bothStateMultiplier i)) policy seed

end
end GN21DriverSurgePricing.TwoCutoffWitness

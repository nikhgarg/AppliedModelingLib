import Naor1969QueueTolls.Definitions
import Naor1969QueueTolls.Assumptions

/-! # Lean statements -/

namespace Naor1969QueueTolls

/--
Finite-capacity stationary law

Paper statement: The queue observed under an admission threshold has the normalized truncated geometric stationary law solving the birth–death balance equations.

Source location: p. 17, section 2, equations (3)–(4)


This transparent proposition is the exact statement-audit target. It is not
proof evidence. Its exact-type proof endpoint is declared in
`ProofInterface.lean`, so this human-facing file presents the full semantic
proposition once. At closeout, source atoms must be independently inventoried
from pinned source quote bytes and bound to this elaborated proposition rather
than inferred from identifiers.
-/
def finiteCapacityStationaryLawSpec : Prop :=
  ∀ (rho serviceRate : ℝ) (capacity : ℕ), 0 < rho → 0 < serviceRate →
    ∃ law : AppliedModelingLib.Probability.Queueing.GeneratorStationaryLaw
      (AppliedModelingLib.Probability.Queueing.finiteCapacityBirthDeathRates
        (rho * serviceRate) serviceRate capacity),
      law.mass = stationaryProbability rho capacity

/--
Stationary generating-function and flow identities

Paper statement: The finite stationary law has the displayed generating
function, and admitted arrivals, rejected arrivals, and completed services
obey the stationary flow equalities.

Source location: p. 18, section 2, equations (5)–(11)

-/
def stationaryPerformanceSpec : Prop :=
  ∀ (rho serviceRate z : ℝ) (capacity : ℕ), 0 < rho → 0 < serviceRate →
    expectedQueueSize rho capacity =
        AppliedModelingLib.Probability.Queueing.finiteCapacityWeightedGeometricSum rho capacity /
          AppliedModelingLib.Probability.Queueing.finiteCapacityGeometricNormalizer rho capacity ∧
      stationaryGeneratingFunction rho z capacity =
        AppliedModelingLib.Probability.Queueing.finiteCapacityGeometricNormalizer (rho * z) capacity /
          AppliedModelingLib.Probability.Queueing.finiteCapacityGeometricNormalizer rho capacity ∧
      divertedArrivalRate (rho * serviceRate) rho capacity +
          admittedArrivalRate (rho * serviceRate) rho capacity = rho * serviceRate ∧
      admittedArrivalRate (rho * serviceRate) rho capacity =
        serviceRate * busyFraction rho capacity ∧
      (0 < capacity →
        busyFraction rho capacity /
            (1 - stationaryProbability rho capacity capacity) = rho)

/--
Self-optimizing admission threshold

Paper statement: A customer joins exactly below the integer threshold obtained by flooring reward times service rate divided by waiting cost.

Source location: p. 19, section 3, equations (12)–(16)


This transparent proposition is the exact statement-audit target. It is not
proof evidence. Its exact-type proof endpoint is declared in
`ProofInterface.lean`, so this human-facing file presents the full semantic
proposition once. At closeout, source atoms must be independently inventoried
from pinned source quote bytes and bound to this elaborated proposition rather
than inferred from identifiers.
-/
def selfOptimizingThresholdSpec : Prop :=
  ∀ (reward queueCost serviceRate : ℝ),
    0 < queueCost → 0 < serviceRate → 1 < serviceValue reward queueCost serviceRate →
      (∀ queueLength : ℕ,
        queueLength < Nat.floor (serviceValue reward queueCost serviceRate) →
          0 ≤ joiningGain reward queueCost serviceRate queueLength) ∧
      (∀ queueLength : ℕ,
        Nat.floor (serviceValue reward queueCost serviceRate) ≤ queueLength →
          joiningGain reward queueCost serviceRate queueLength < 0)

/--
Socially optimal admission threshold

Paper statement: Aggregate reward less queueing cost has a globally optimal
finite admission threshold, which can be selected no higher than the
self-interested threshold. The source's discrete-unimodality sentence is
retained separately as proof support rather than being presented as this
endpoint.

Source location: pp. 19–20, section 4, equations (17)–(25)

-/
def socialOptimalThresholdSpec : Prop :=
  ∀ (rho reward queueCost serviceRate : ℝ),
    0 < rho → 0 < queueCost → 0 < serviceRate →
      1 < serviceValue reward queueCost serviceRate →
      ∃ socialCapacity : ℕ,
        (∀ capacity : ℕ,
          socialWelfare (rho * serviceRate) reward queueCost rho capacity ≤
            socialWelfare (rho * serviceRate) reward queueCost rho socialCapacity) ∧
        socialCapacity ≤ Nat.floor (serviceValue reward queueCost serviceRate)

/--
Ordering of social and revenue thresholds and the associated toll

Paper statement: There are welfare- and toll-revenue-maximizing finite admission
thresholds, ordered no higher than the selfish threshold and with the revenue
threshold no higher than the welfare threshold. The revenue objective uses the
paper's corresponding toll `R - C n_r / μ`.

Source location: pp. 20–23, sections 4 and 6, equations (17)–(25) and (27)–(31)


This transparent proposition is the exact statement-audit target. It is not
proof evidence. Its exact-type proof endpoint is declared in
`ProofInterface.lean`, so this human-facing file presents the full semantic
proposition once. At closeout, source atoms must be independently inventoried
from pinned source quote bytes and bound to this elaborated proposition rather
than inferred from identifiers.
-/
def socialAndRevenueThresholdOrderSpec : Prop :=
  ∀ (rho reward queueCost serviceRate : ℝ),
    0 < rho → 0 < queueCost → 0 < serviceRate →
      1 < serviceValue reward queueCost serviceRate →
      ∃ revenueCapacity socialCapacity : ℕ,
        (∀ capacity : ℕ,
          (capacity : ℝ) ≤ serviceValue reward queueCost serviceRate →
            tollRevenue (rho * serviceRate) reward queueCost serviceRate rho capacity ≤
              tollRevenue (rho * serviceRate) reward queueCost serviceRate rho revenueCapacity) ∧
        (∀ capacity : ℕ,
          socialWelfare (rho * serviceRate) reward queueCost rho capacity ≤
            socialWelfare (rho * serviceRate) reward queueCost rho socialCapacity) ∧
        revenueCapacity ≤ socialCapacity ∧
        socialCapacity ≤ Nat.floor (serviceValue reward queueCost serviceRate)

/--
Socially implementing toll interval

Paper statement: Any toll in the stated interval changes individual joining incentives so that a selected welfare-maximizing threshold is chosen.

Source location: p. 22, section 5, equation (26)


This transparent proposition is the exact statement-audit target. It is not
proof evidence. Its exact-type proof endpoint is declared in
`ProofInterface.lean`, so this human-facing file presents the full semantic
proposition once. At closeout, source atoms must be independently inventoried
from pinned source quote bytes and bound to this elaborated proposition rather
than inferred from identifiers.
-/
def socialTollImplementsOptimalThresholdSpec : Prop :=
  ∀ (rho reward queueCost serviceRate toll : ℝ) (socialCapacity : ℕ),
    0 < rho → 0 < queueCost → 0 < serviceRate →
      1 < serviceValue reward queueCost serviceRate →
      (∀ capacity : ℕ,
        socialWelfare (rho * serviceRate) reward queueCost rho capacity ≤
          socialWelfare (rho * serviceRate) reward queueCost rho socialCapacity) →
      joiningGain reward queueCost serviceRate socialCapacity < toll →
      toll ≤ thresholdFee reward queueCost serviceRate socialCapacity →
      (∀ capacity : ℕ,
        combinedIncomeAfterToll (rho * serviceRate) reward queueCost toll rho capacity ≤
          combinedIncomeAfterToll (rho * serviceRate) reward queueCost toll rho
            socialCapacity) ∧
      Nat.floor ((reward - toll) * serviceRate / queueCost) = socialCapacity

end Naor1969QueueTolls

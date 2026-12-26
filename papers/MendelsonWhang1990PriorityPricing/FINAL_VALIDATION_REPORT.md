# Final Validation Report: Optimal Incentive-Compatible Priority Pricing for the M/M/1 Queue

## 1. Summary

The formalization covers the stationary queueing formula and population identity, marginal-externality pricing, homogeneous priority pricing, priority- and time-dependent pricing, and the strict cheating-penalty comparisons.

## 2. Status

Formalized. Human review covers 0/5 selected items.

## 3. Source and scope

[Optimal Incentive-Compatible Priority Pricing for the M/M/1 Queue](https://pubsonline.informs.org/doi/10.1287/opre.38.5.870) · Haim Mendelson and Seungjin Whang (Operations Research 38(5), 1990).

## 4. Checked results

<!-- BEGIN RESULT CLASSIFICATION -->
| Result | Comparison with the paper |
| --- | --- |
| Theorem 1 | **Exact.** |
| Theorem 2 | **Exact.** |
| Theorem 3 | **Exact.** |
| Theorem 4 | **Exact.** |
| Appendix (A-1) | **Exact.** |
<!-- END RESULT CLASSIFICATION -->

The main results proceed from marginal-externality pricing to homogeneous and time-dependent priority pricing. Appendix (A-1) supplies the stationary queueing and population identities used by the pricing arguments.

## 5. Remaining Boundaries and Gaps

No open proof obligation remains for the five selected results on the source domains stated here.

## 6. Additional Assumptions Beyond Paper

None.

## 7. Proofs

Comparison of the paper and Lean proof strategies remains unreviewed.

**Theorem 2, proof on p.876:** replace the plus between the two total-cost terms by subtraction in the first expansion of `TC_i^i - TC_i^k`. The following line and the checked transitivity proof use that difference. The theorem's strict priority comparison is unchanged. [Source note](docs/SOURCE_CLARIFICATIONS.md#theorem-2-cost-difference).

## 8. Proof Tricks Worth Reusing

The PTD argument separates the expected direct charge of a reported priority from the customer's own service-time law, then compares total expected costs through a single penalty difference. This keeps incentive compatibility tied to the price schedule.

## 9. Generalizations, Conjectures, and Extensions

None.

## 10. Source conventions

The welfare optima in Theorems 1 and 3 compare all nonnegative [stationary feasible flows](docs/SOURCE_CLARIFICATIONS.md#stationary-welfare-domain), with positive service means and total offered work strictly below capacity. The pricing results use the source's intended positive-flow interior reading: the selected optimal-flow coordinate is positive in Theorem 1, and all equilibrium class rates are positive in Theorems 2–4. The [source clarification memo](docs/SOURCE_CLARIFICATIONS.md#positive-flow-interior-reading) explains the first-order and strict-priority interpretations.

## 11. Paper Issues or Caveats

Theorem 2's local proof typo is described in [Section 7](#7-proofs) and the [source note](docs/SOURCE_CLARIFICATIONS.md#theorem-2-cost-difference).

## 12. Lean statements and proofs

The paper-facing interface gives five transparent result targets and their proof endpoints: Theorems 1–4 and Appendix (A-1). The queueing target includes the stationary tagged-customer sojourn mean, finiteness and integrability of the actual class population, equality of its mean with the arrival-rate–sojourn-time product, and the population-to-arrival-rate ratio. Theorem 4 includes zero truthful penalty, strictly positive penalty at every other priority, and both strict monotonicity chains.

## 13. Paper Assumption Provenance

The source supplies independent stationary Poisson arrival streams, independent exponential class service requirements with positive means, nonpreemptive priority, atomistic individual decisions, differentiable nondecreasing concave values, and the delay-cost structure. Strict offered-load stability gives the stationary domain. The positive-flow interpretation in Section 10 gives the interior domain for the marginal and strict comparisons.

## 14. Displayed Formula Provenance

Appendix (A-1) gives mean class sojourn time as the sum of queueing and service time and identifies it with mean class population divided by class arrival rate. Equation (6) gives the marginal-externality price. Equations (9)–(10) specialize queueing and prices to homogeneous unit-mean service. Equations (19)–(21) give the quadratic processing-time charge and its priority-dependent linear coefficient. The penalty decomposition on p.881 expresses the cost of a different priority as the truthful cost plus the cheating penalty.

## 15. Library Lift Pass

The reusable layer supplies stationary marked-Poisson inputs, class-tagged arrival laws, nonpreemptive-priority execution and completion accounting, stationary population quantities, and mean-wait algebra. Pricing schedules and numbered theorem statements remain paper-specific.

## 16. Dependencies

Appendix (A-1) supplies the queueing and population identities for the pricing arguments.

## 17. Build

Build with `lake build MendelsonWhang1990PriorityPricing`. See [Lean statements](PaperInterface.lean) and [proofs](ProofInterface.lean).

## 18. Paper Definitions Checked

The selected semantic context includes stationary class input, mean queueing and sojourn time, actual stationary class population, net value, marginal externality, homogeneous and time-dependent prices, expected total cost at a declared priority, PTD optimality and incentive compatibility, and the cheating penalty.

## 19. Named Theorem Statements Checked

- **Theorem 1:** the optimal price equals the marginal delay externality for each selected participating class.
- **Theorem 2:** each class strictly prefers its assigned homogeneous-service priority.
- **Theorem 3:** the PTD schedule implements the welfare optimum, charges the expected marginal externality, and makes every different priority strictly more costly.
- **Theorem 4:** the truthful penalty is zero, every other priority has positive penalty, and penalties increase strictly away from the truthful priority in both directions.
- **Appendix (A-1):** the stationary tagged-customer sojourn formula agrees with the actual mean population identity and its population-to-arrival-rate ratio.

## 20. Statement comparisons

| Source item | Lean target | Proof declaration |
| --- | --- | --- |
| `appendix_priority_queueing_time` | `appendixStationaryPopulationSpec` | `appendixStationaryPopulation` |
| `theorem_1` | `theoremOneExternalityPricingSpec` | `theoremOneExternalityPricing` |
| `theorem_2` | `theoremTwoPriorityIncentiveCompatibilitySpec` | `theoremTwoPriorityIncentiveCompatibility` |
| `theorem_3` | `theoremThreePriorityTimeDependentPricingSpec` | `theoremThreePriorityTimeDependentPricing` |
| `theorem_4` | `theoremFourCheatingPenaltyMonotonicitySpec` | `theoremFourCheatingPenaltyMonotonicity` |

## 21. Coverage

The source map records the five selected result routes and their governing definitions. The intended positive-flow conventions appear in the associated source-fidelity records and review inputs.

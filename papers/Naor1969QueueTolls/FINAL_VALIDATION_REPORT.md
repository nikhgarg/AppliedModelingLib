# Final Validation Report: The Regulation of Queue Size by Levying Tolls

## 1. Summary

Formalized. The selected theoretical surface of Naor's finite-capacity M/M/1
queueing model is fully proved: the stationary distribution and performance
formulas, private and social admission thresholds, the beneficial-toll
interval, the revenue-maximizing threshold, its toll, and the ordering of the
three thresholds. Each of the six source-facing claim groups has been checked
against the source and formally proved.

## 2. Status

Formalized. Human review covers 0/6 selected items.

## 3. Source and scope

[The Regulation of Queue Size by Levying Tolls](https://www.jstor.org/stable/1909200) · P. Naor (Econometrica 37(1), 1969).

The continuous crossing formulas for `v_0` and `v_r` remain inventoried as
proof support for the corresponding discrete threshold conclusions. The
unnumbered numerical comparison after the social-threshold discussion, the
qualitative extensions in the concluding remarks, and Table I are retained in
the source inventory outside the selected theorem denominator.

## 4. Checked results

<!-- BEGIN RESULT CLASSIFICATION -->
| Result | Comparison with the paper |
| --- | --- |
| Equations (3)–(4): stationary law | **Exact with source clarification.** The formal statement uses the source-supported finite-sum interpretation at traffic intensity one, avoiding the removable singularity in the source's alternative rational display. |
| Equations (12)–(16): individual threshold | **Exact.** |
| Equations (27)–(31): threshold ordering | **Exact with source clarification.** The threshold-order result uses the source-supported finite-sum values at traffic intensity one, where the source's rational stationary formulas require their stated limiting interpretation. |
| Equations (17)–(25): welfare optimum | **Exact with source clarification.** At traffic intensity ρ = 1, the formalization uses finite-sum stationary quantities to realize the finite limiting values that the source explicitly says exist; under that source-supported convention, the global social optimum and its self-interest bound match the source. |
| Equation (26): implementing toll | **Exact.** |
| Equations (5)–(11): stationary performance | **Exact with source clarification.** The formal statement uses the source's finite limiting values at traffic intensity one and states the positive-capacity domain needed for the final ratio identity. |
<!-- END RESULT CLASSIFICATION -->

## 5. Remaining Boundaries and Gaps

None on the selected source surface. The continuous `v_0` and `v_r`
parametrizations are source-visible proof support, not hidden assumptions. The
formalized endpoints do not rely on an axiom, opaque theorem-shaped boundary,
unproved maximizer certificate, or assumed root-existence statement.

## 6. Additional Assumptions Beyond the Paper

None.

## 7. Proofs

The paper introduces real-valued crossing parameters `v_0` and `v_r`, then
identifies integer thresholds with their floors. The formalization proves the
same advertised discrete results directly:

- the exact one-step welfare difference is a positive factor times service
  value minus cumulative delay exposure;
- delay exposure is monotone, so its first crossing is globally optimal; and
- revenue is maximized on the finite social prefix, after which an exact
  one-step identity shows that it cannot increase.

This replaces the proof route without weakening or changing the source
conclusions. The printed crossing calculations remain in the audit inventory
and are not used as assumptions.

## 8. Proof Ideas Worth Reusing

- Finite geometric sums avoid artificial singularities and make stationary
  identities valid directly at traffic intensity one.
- Exact adjacent-threshold differences reduce global discrete optimization to
  a monotone crossing argument.
- Maximizing revenue on the finite social prefix, then proving tail
  monotonicity, produces a concrete finite maximizer without a compactness or
  attainment assumption.
- Separating customer income from transfer-inclusive combined income makes the
  role of toll revenue explicit while preserving the social objective.

## 9. Generalizations and Reusable Contributions

A reusable finite-capacity queueing library provides truncated-geometric
stationary laws, generator balance, generating polynomials, queue-length
moments, flow identities, and exact one-step welfare and revenue formulas. The
paper-specific formalization connects Naor's notation and threshold conventions
to those mathematical components.

The concluding claims about nonexponential service, heterogeneous rewards, and
traffic-dependent rewards are broader modeling directions. They are explicitly
inventoried but are not presented in the source as numbered theorem statements
for the finite M/M/1 analysis.

## 10. Source conventions

At traffic intensity one, the stationary law and performance formulas use
finite geometric sums, matching the source’s limiting interpretation of its
rational displays. The same convention enters the social and revenue threshold
results. The final performance ratio is stated for positive admission capacity;
the zero-capacity model has no admitted traffic. These are explicit source
readings, not repaired conclusions.

## 11. Paper Issues or Caveats

None.

## 12. Lean statements and proofs

[PaperInterface.lean](PaperInterface.lean) presents each of the six direct
source claims once as a transparent target, and
[ProofInterface.lean](ProofInterface.lean) supplies one checked endpoint for
each. The underlying definitions and proofs are in the paper-local queueing
files and the reusable queueing library; no claim receives credit from a
declaration name or result-bearing certificate.

The statement map links each equation group
to its exact source passage, transparent specification and proof endpoint;
Section 19 gives the compact result-to-endpoint table.

## 13. Paper Assumption Provenance

[Assumptions.lean](Assumptions.lean) contains no paper-facing mathematical
assumption. Source model conditions are visible in the expanded specifications.

## 14. Displayed Formula Provenance

The statement map records the six direct
formula groups spanning Equations (3)--(31), their model context, and two
supporting derivations. The source-to-Spec ledger
records direct matches for all six selected targets.

## 15. Library Lift Pass

Reusable content includes finite-capacity birth--death rates, stationary
geometric mass, normalizers and weighted sums, generating polynomials,
admission and service flows, opportunity costs, transfer accounting, and
one-step welfare and revenue identities. Naor-specific grouping, source
numbering, and economic interpretation remain paper-local.

## 16. Dependencies

The stationary distribution and performance identities feed the admission, welfare, revenue and toll results.

## 17. Build

Build with `lake build Naor1969QueueTolls`. See [Lean statements](PaperInterface.lean) and [proofs](ProofInterface.lean).

## 18. Paper Definitions Checked

Thirteen paper-local definitions were checked. The model includes the stationary law, traffic flows and queue moments.

## 19. Named Theorem Statements Checked

| Source result | Lean semantic target | Lean proof endpoint |
| --- | --- | --- |
| Equations (3)--(4) | `finiteCapacityStationaryLawSpec` | `finiteCapacityStationaryLaw` |
| Equations (5)--(11) | `stationaryPerformanceSpec` | `stationaryPerformance` |
| Equations (12)--(16) | `selfOptimizingThresholdSpec` | `selfOptimizingThreshold` |
| Equations (17)--(25) | `socialOptimalThresholdSpec` | `socialOptimalThreshold` |
| Equation (26) | `socialTollImplementsOptimalThresholdSpec` | `socialTollImplementsOptimalThreshold` |
| Equations (27)--(31) | `socialAndRevenueThresholdOrderSpec` | `socialAndRevenueThresholdOrder` |

## 20. Statement comparisons

| Source item | Lean target | Proof declaration |
| --- | --- | --- |
| `finiteCapacityStationaryLaw` | `finiteCapacityStationaryLawSpec` | `finiteCapacityStationaryLaw` |
| `selfOptimizingThreshold` | `selfOptimizingThresholdSpec` | `selfOptimizingThreshold` |
| `socialAndRevenueThresholdOrder` | `socialAndRevenueThresholdOrderSpec` | `socialAndRevenueThresholdOrder` |
| `socialOptimalThreshold` | `socialOptimalThresholdSpec` | `socialOptimalThreshold` |
| `socialTollImplementsOptimalThreshold` | `socialTollImplementsOptimalThresholdSpec` | `socialTollImplementsOptimalThreshold` |
| `stationaryPerformance` | `stationaryPerformanceSpec` | `stationaryPerformance` |

## 21. Coverage

The coverage ledger records two unnumbered
source items as scope exclusions. The six selected equation groups are instead
covered by the statement map and
source-to-Spec ledger. This report
does not treat the two exclusions as proved result rows.

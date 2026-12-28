# Final Validation Report: Who is in Your Top Three? Optimizing Learning in Elections with Many Candidates

Updated: 2026-12-27

## 1. Human Verdict

A fixed scoring rule can match or improve on randomization for the whole election. For a single pair of candidates, one fixed approval cutoff can do at least as well as a random choice of cutoffs. The best cutoff can depend on the pair. When several pairs matter, randomizing over cutoffs can help. An average scoring rule need not be an approval cutoff.

The bounds apply to any positive number of voters. If every ballot gives A more points than B, their probability of a reversal or tie is zero.

## 2. Closeout Status

- Completion status: formalized.
- The dynamic program uses at most $(N+1)^6$ arithmetic operations in the unit-cost model.

## 3. Source and Scope

The canonical pinned source is
[arXiv:1906.08160](https://arxiv.org/pdf/1906.08160) / HCOMP 2019:

- archive: `cited publication`, SHA-256
  `667a8fb232a00e9161afc05cc6b68b3d8d950372531400e779388941fa68d41a`;
- extracted TeX: `cited publication`, SHA-256
  `be8a698dbe73835afaf8cd6079c7fc6a6a566fcaef25fc948c1e9be23771af32`.

The independent source inventory covers the finite ranking model, all three
definitions, all nine named theoretical results, displayed probability and
rate formulas, appendix proof steps, fixed mathematical examples, and the
advertised Mallows joint-location algorithm. Empirical examples, numerical comparisons, datasets and figures are outside scope.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| Proposition 1 | **Exact.** |
| [Proposition 2](docs/SOURCE_CLARIFICATIONS.md#proposition-2-pairwise-rate-and-finite-sample-bound) | **Exact with source clarification.** Counting every tie as an error gives an upper bound. Breaking ties uniformly gives the same rate of decay. |
| [Proposition 3](docs/SOURCE_CLARIFICATIONS.md#proposition-3-approval-scores) | **Exact with source clarification.** Each ballot contributes +1, 0 or −1 to the score gap. Approving both candidates or neither leaves the gap unchanged. |
| [Proposition 4](docs/SOURCE_CLARIFICATIONS.md#proposition-4-outcome-rate-and-m2-bound) | **Exact with source clarification.** The slowest pair determines the election rate. Pairs that are always in the right order contribute zero to the error bound. |
| [Theorem 1](docs/SOURCE_CLARIFICATIONS.md#theorem-1-scoring-rules) | **Exact.** |
| [Theorem 2](docs/SOURCE_CLARIFICATIONS.md#theorem-2-approval-cutoffs) | **Exact with source clarification.** The comparison fixes a pair and breaks ties uniformly. A different pair may need a different approval cutoff. |
| [Corollary 1](docs/SOURCE_CLARIFICATIONS.md#mallows-corollary) | **Exact with source clarification.** At intermediate noise the last winner and first loser determine the rate. At zero noise approving the top $W$ candidates gives zero error. At maximal noise the strict ordering fails. |
| Theorem 3 — Randomizing approval cutoffs can help select $W$ winners | **Exact.** |
| Theorem 4 — Approving the top $W$ candidates can be suboptimal at high noise | **Exact.** |
| Definitions 1–3 | **Exact.** |
| Joint-location dynamic program | **Exact.** |

## 5. Remaining Boundaries and Gaps

The [pairwise bound](FiniteSampleBound.lean#L18) assigns zero error to any pair that is always in the right order. The [election bound](FiniteSampleBound.lean#L66) uses the slowest rate among pairs that can tie or reverse. It is zero if every pair is always in order.

## 6. Additional Assumptions Beyond Paper

The [extended-rate proof](docs/SOURCE_CLARIFICATIONS.md#theorem-1-scoring-rules) covers pairs with zero error. Theorem 2 compares a finite menu of valid approval cutoffs.

## 7. Proof-Strategy Deviations

None.

## 8. Proof Tricks Worth Reusing

- Compare a finite probabilistic recurrence with an independently defined
  `PMF.bind` process rather than proving a recurrence equal to itself.
- Track two candidates with `Option (Fin N)` locations so the same state type
  covers prefixes before and after each tracked insertion.
- Make unreachable saturated updates total, then keep correctness tied to the
  generative process rather than burdening every recurrence with partial-state
  side conditions.
- Count stages, target states, source states, and insertion choices separately;
  `card (Option (Fin N) x Option (Fin N)) = (N+1)^2` then yields the explicit
  `N^2 (N+1)^4 <= (N+1)^6` bound.
- For an iid centered finite score-gap walk, combine the strong law, martingale
  boundedness/convergence equivalences, and positive-mass atom recurrence to
  rule out eventual one-sided correctness. If every supported gap is zero,
  use the independent uniform tie coordinate directly.

## 9. Generalizations, Conjectures, and Extensions

The dynamic-program layer is source-independent enough to be a candidate for
future extraction into the reusable Mallows library. A sparse table over only
reachable states should improve the dense degree-six count, but no stronger
runtime theorem is claimed here. A separate rational or floating-point
implementation could connect exact semantics to executable numerical plots;
that would be an engineering extension rather than an unproved paper endpoint.

## 10. Mathematical Typos or Other Fixes Suggested in the Source Paper

None for the selected results.

## 11. Paper Issues or Caveats

The dynamic program uses at most $(N+1)^6$ arithmetic operations. Proposition 1 includes the paper’s uniform tie-breaking rule.

## 12. Detailed Formalization Evidence

The [statement map](audit/paper_statement_map.json) identifies the selected targets. The [proof interface](ProofInterface.lean) links them to the original proofs. The extensions cover [finite samples and infinite rates](FiniteSampleBound.lean#L18), [randomized scoring](Theorem1ExtendedRateBridge.lean#L54) and [approval voting with uniform tie-breaking](Theorem2SourceRateBridge.lean#L861).

## 13. Paper Assumption Provenance

The selected models expose score and probability laws, randomized weights,
ordered nonempty tiers, Mallows parameters, and valid approval cutoffs.
These source conditions are carried by the actual semantic prerequisites;
no algorithm-correctness conclusion is assumed.

## 14. Displayed Formula Provenance

The [pairwise note](docs/SOURCE_CLARIFICATIONS.md#proposition-2-pairwise-rate-and-finite-sample-bound) distinguishes ties from mistakes. The [outcome note](docs/SOURCE_CLARIFICATIONS.md#proposition-4-outcome-rate-and-m2-bound) explains the effect of an error-free pair.

## 15. Library Lift Pass

The exact Mallows pair-location dynamic program and its PMF semantics are
natural candidates for the shared ranking library. No unresolved library
certificate supports a final paper conclusion.

## 16. DAG Audit

The [dependency diagram](docs/DependencyDAG.pdf) shows how the pairwise bound leads to the bound for the whole election.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

The [closure receipt](FINAL_CLOSURE_RECEIPT.md) records checks on the original selected statements. Section 12 links the additional proofs.

## 18. Paper Definitions Checked

The checked definitions include common limiting outcome, normalized rate,
feasible rate maximization, tier goals, approval mechanisms, Mallows laws, and
the repeated-insertion pair-location process and dynamic program.

## 19. Named Theorem Statements Checked

The checked statements include the four propositions, Theorems 1–4, the Mallows corollary and the joint-location algorithm.

## 20. Statement Review Evidence

The [historical closure receipt](FINAL_CLOSURE_RECEIPT.md) identifies the original checks. The [review packet](docs/HUMAN_REVIEW_PACKET.pdf) shows the statements. Section 12 links the extended proofs.

## 21. Source-Coverage Audit Ledger

The 66-item source inventory distinguishes selected result contracts, source
models, repeated presentations, and proof support. The selected comparison
surface has 15 direct result judgments and 20 prerequisite judgments. Empirical calculations and figures are outside scope.

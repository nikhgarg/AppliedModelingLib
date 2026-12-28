# Final Validation Report: Balancing Producer Fairness and Efficiency via Prior-Weighted Rating System Design

Updated: 2026-12-27

## 1. Human Verdict

Squared bias is nondecreasing as prior strength increases. A stronger prior reduces variance strictly when true quality lies between zero and one. At either endpoint the variance is already zero.

## 2. Closeout Status

- Completion status: formalized.
- Selected named results: Theorems 3.1–3.2.
- Appendix D/E formula corrections are supplementary to those results.

## 3. Source and Scope

- Paper: *Balancing Producer Fairness and Efficiency via Prior-Weighted Rating
  System Design*.
- Authors: Thomas Ma, Michael S. Bernstein, Ramesh Johari, and Nikhil Garg.
- Published source: ICWSM 2025, DOI
  [`10.1609/icwsm.v19i1.35865`](https://doi.org/10.1609/icwsm.v19i1.35865).
Theorems 3.1 and 3.2 compare ratings as the prior changes. The model in Section 2 and Appendix A adds one binary rating at each time step. Time therefore counts a positive whole number of ratings. The prior has positive Beta parameters and nonnegative strength. True quality lies between zero and one, including both endpoints.

Section 4 also covers the formulas in Appendices D and E.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 3.1](docs/SOURCE_CLARIFICATIONS.md#theorem-31-variance-at-bernoulli-endpoints) | **Corrected result (very minor); source clarification.** The paper claims that as prior strength increases, variance falls strictly for every quality $0 \le q_v \le 1$. This holds only for $0 < q_v < 1$. At $q_v=0$ or $1$, variance stays zero. Time counts a positive number of reviews. |
| Theorem 3.2 | **Exact with source clarification.** Time counts a positive number of reviews. |
| [Appendix D, Equation (20)](docs/SOURCE_CLARIFICATIONS.md#appendix-d-equation-20-beta-prior-shape) | **Exact with typos (very minor).** The second parameter of the Beta prior is $1-C$, where the paper prints $1$. |
| [Appendix E, Equation (21)](docs/SOURCE_CLARIFICATIONS.md#appendix-e-equation-21-dirichlet-posterior-average) | **Corrected result (very minor).** The printed average counts only observed ratings. The posterior average also counts the prior ratings in both the numerator and denominator. |

## 5. Remaining Boundaries and Gaps

None.

## 6. Additional Assumptions Beyond Paper

None.

## 7. Proof-Strategy Deviations

None.

## 8. Proof Tricks Worth Reusing

None.

## 9. Generalizations, Conjectures, and Extensions

The proofs use bounds for real numbers and apply them to whole numbers of ratings. Both theorems keep the paper’s discrete time steps.

## 10. Source Clarifications and Exact Readings

In the fixed binary model, time counts reviews. The two theorems concern a product with at least one review.

## 11. Paper Issues or Caveats

[Theorem 3.1](docs/SOURCE_CLARIFICATIONS.md#theorem-31-variance-at-bernoulli-endpoints) needs an exception at endpoint qualities. The appendix also contains a [Beta parameter typo](docs/SOURCE_CLARIFICATIONS.md#appendix-d-equation-20-beta-prior-shape) and a [missing prior term](docs/SOURCE_CLARIFICATIONS.md#appendix-e-equation-21-dirichlet-posterior-average).

## 12. Detailed Formalization Evidence

[PaperInterface.lean](PaperInterface.lean) exposes the fixed binary model and
transparent targets for Theorems 3.1--3.2; [ProofInterface.lean](ProofInterface.lean)
contains their exact proof endpoints. The proofs cast the natural review count
to `Real` only inside analytic identities. Appendix D and E formula repairs
are checked supplemental endpoints rather than extra named results.

## 13. Paper Assumption Provenance

No additional assumption is used. The fixed-model prerequisite carries the
source's discrete positive time, Beta-shape, prior-strength, and Bernoulli
quality domains and has a current matching judgment in the
paper-prerequisite ledger. No
material library prerequisite is selected.

## 14. Displayed Formula Provenance

[The source map](audit/paper_statement_map.json) binds the Beta--Bernoulli
posterior, bias and variance formulas, Appendix D's corrected `Beta(C,1-C)`
identity, and Appendix E's corrected prior-inclusive posterior average. Exact
repairs are in the [source memo](docs/SOURCE_CLARIFICATIONS.md).

## 15. Library Lift Pass

The proofs reuse general real-analytic identities after embedding the natural
count, while the discrete rating model and paper theorem composition remain
paper-local. The accepted graph records no material reusable-library review
row and no new lift is claimed.

## 16. DAG Audit

[The dependency DAG](docs/DependencyDAG.pdf) contains the fixed-model
prerequisite, the two named theorems, and the disclosed supplemental formula
corrections. Its retained one-page visual inspection found all nodes, arrows,
labels, and correction notes legible and unclipped.

## 17. Validation Checks

The completed closeout records one exact direct judgment, one corrected-target
direct judgment, and one matching fixed-model prerequisite. The
[accepted graph](audit/obligation_evidence/current_accepted_graph.json) and
[closure receipt](FINAL_CLOSURE_RECEIPT.md) bind the focused build, source
review, proof routes, and document checks. No new Lean or semantic review was
run for this reorganization.

## 18. Paper Definitions Checked

Checked definitions include the fixed binary rating process, Beta prior and
posterior parameters, posterior mean, squared bias, variance, prior strength,
and Bernoulli quality domain.

## 19. Named Theorem Statements Checked

- **Theorem 3.1:** squared bias is nondecreasing in prior strength, while variance
  decreases weakly on the closed Bernoulli interval and strictly in its
  interior.
- **Theorem 3.2:** the source quality comparison on the fixed binary model.

## 20. Paper-Facing Statement Validator Ledger

The two direct comparisons are in the
source-to-Spec ledger; the model
premise is in the paper-prerequisite ledger,
and correction provenance is in the
source-fidelity ledger.

## 21. Source-Coverage Audit Ledger

The coverage ledger records the current source
presentations as covered. [The source map](audit/paper_statement_map.json)
distinguishes the two named results, the fixed-model prerequisite, and the
supplemental Appendix D/E correction records; the latter do not inflate named
result coverage.

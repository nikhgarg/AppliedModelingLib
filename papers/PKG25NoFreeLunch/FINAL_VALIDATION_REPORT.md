# Final Validation Report: A No Free Lunch Theorem for Human-AI Collaboration

Updated: 2026-12-27

## 1. Human Verdict

Formalized. The checked proof establishes Theorem 1's advertised forward
no-free-lunch result, Proposition 6's mixture construction, Proposition 7,
Lemma 8, and Proposition 9. No selected named result has a remaining
mathematical boundary. Independent human review has not yet been recorded.

## 2. Closeout Status

- Completion status: formalized.
- Every reliable collaboration strategy is non-collaborative in the paper’s calibrated-prediction model.
- The five numbered results are unchanged. Section 4 gives the tie and endpoint conditions for two related claims.

## 3. Source and Scope

The source is Peng, Garg, and Kleinberg, *A No Free Lunch Theorem for Human-AI
Collaboration*, AAAI 2025. The public source is the
[AAAI proceedings article](https://ojs.aaai.org/index.php/AAAI/article/view/33574).
The selected scope contains the probability model and collaboration strategy,
Definitions 1--4, Proposition 6, Proposition 7, Lemma 8, Proposition 9, and
Theorem 1. The summary also covers the observation after Definition 5 and
the later restatement of Theorem 1. Other expository examples and
proof-local calculations remain visible in the source inventory.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 1](docs/SOURCE_CLARIFICATIONS.md#loss-correctness-and-calibration) | **Exact.** |
| [Proposition 6](docs/SOURCE_CLARIFICATIONS.md#mixtures-and-finite-partitions) | **Exact.** **Proof correction (very minor).** The sampling probability of component $m$ is its own mixture weight $\lambda_m$. |
| Proposition 7 | **Exact.** |
| [Lemma 8](docs/SOURCE_CLARIFICATIONS.md#mixtures-and-finite-partitions) | **Exact.** |
| [Proposition 9](docs/SOURCE_CLARIFICATIONS.md#proposition-9s-two-settings) | **Exact.** **Proof correction (very minor).** The second construction sums the odds over all components to normalize the probabilities. Weights $7/8$ and $1/8$ give the required example. [Empty cells](docs/SOURCE_CLARIFICATIONS.md#mixtures-and-finite-partitions). |
| [Strict-correctness observation after Definition 5](docs/SOURCE_CLARIFICATIONS.md#strict-correctness-and-half-ties) | **Exact under additional assumptions (very minor).** The two labels must have unequal probabilities. If each has probability one half, agents who disagree can be equally accurate. |
| [Later proof-section restatement](docs/SOURCE_CLARIFICATIONS.md#proof-section-restatement-and-boundary-predictions) | **Exact under additional assumptions (very minor).** The converse needs the rule to follow the same agent at predictions of 0 and 1 as well. Lean checks a counterexample when these endpoints are unrestricted. Theorem 1 states only the forward implication. |

## 5. Remaining Boundaries and Gaps

None in the selected named-theory scope.

## 6. Additional Assumptions Beyond Paper

The [strict comparison](docs/SOURCE_CLARIFICATIONS.md#strict-correctness-and-half-ties) excludes equal label probabilities. The [converse in the proof section](docs/SOURCE_CLARIFICATIONS.md#proof-section-restatement-and-boundary-predictions) needs the rule to follow the same agent at predictions of 0 and 1.

## 7. Proof-Strategy Deviations

In [Proposition 6](docs/SOURCE_CLARIFICATIONS.md#mixtures-and-finite-partitions),
the proof uses the same weight λ_m for sampling component m as for its term
in the mixture.

The proof's qualitative “sufficiently close to one” mixture in [Proposition 9](docs/SOURCE_CLARIFICATIONS.md#proposition-9s-two-settings)
is replaced by the explicit checked weights `7/8` and `1/8`. This strengthens
proof transparency without changing the proposition.

## 8. Proof Tricks Worth Reusing

- State calibration as a measurable-event identity on the joint law.
- Construct mixtures before projecting them to accuracy equations.
- Prove a finite partition's predictor realization pointwise, then reuse that
  equality for calibration and strict-gap calculations.
- Replace a qualitative close-enough parameter choice with one explicit
  rational witness when the inequalities permit it.

## 9. Generalizations, Conjectures, and Extensions

The joint-law mixture and finite-partition realization lemmas are reusable for
other calibrated-prediction impossibility arguments. Extending the generic
partition recipe beyond finite measurable cell maps would require separate
conditional-expectation infrastructure and is outside this paper's proof.

## 10. Source Clarifications and Exact Readings

The memo gives the [loss/accuracy correction](docs/SOURCE_CLARIFICATIONS.md#loss-correctness-and-calibration), [component-weight typo and null-cell completion](docs/SOURCE_CLARIFICATIONS.md#mixtures-and-finite-partitions), and [Proposition 9 parameter/denominator fixes](docs/SOURCE_CLARIFICATIONS.md#proposition-9s-two-settings).

## 11. Paper Issues or Caveats

The two boundary conditions in Section 4 leave the main theorem unchanged.

## 12. Detailed Formalization Evidence

The [final closure receipt](FINAL_CLOSURE_RECEIPT.md) covers seven
statements and their proofs. The [human review packet](docs/HUMAN_REVIEW_PACKET.pdf)
includes all seven statements and the 21 paper-local definitions they use.
The [statement map](audit/paper_statement_map.json) records 53 source passages.

## 13. Model and Assumption Provenance

The probability carrier, predictor range and measurability, event calibration,
strategy and individual accuracy, reliability, non-collaboration, correctness
vocabulary, finite mixture, and finite partition construction are reviewed
through their expanded paper-local Lean declarations. They are not accepted by
name, file location, or wrapper equivalence. The semantic prerequisite ledger
contains twenty-one current matches and the accepted graph binds their Lean-owned
recursive dependencies.

## 14. Checked Proof Route and Source Findings

The checked proof route contains four especially important construction steps:

1. Proposition 6's full-joint-law mixture preserves component event mass,
   predictor values, and both accuracy equations.
2. The exact finite cell maps for Lemma 8 and both Proposition 9 settings
   realize the displayed predictors.
3. Proposition 7's uniform mixture produces a strict gap against every agent.
4. Proposition 9's explicit `7/8`--`1/8` mixture produces its final strict
   gap.

The [memo](docs/SOURCE_CLARIFICATIONS.md) explains the two boundary conditions,
the accuracy convention, and the mixture and normalization formulas used in
the proof.

## 15. Library Review

No material shared-library declaration lies on this paper's semantic review
surface. The twenty-one material prerequisites are paper-local declarations.
Mathlib supplies foundational mathematics and measure theory; its ordinary
foundational primitives are terminal trust leaves rather than separate paper
claims.

## 16. DAG Audit

- Source: [DependencyDAG.tex](docs/DependencyDAG.tex)
- Rendered artifact: [DependencyDAG.pdf](docs/DependencyDAG.pdf)
- The graph shows the calibrated model, mixture and finite-partition
  constructions, Propositions 6, 7, and 9, Lemma 8, Theorem 1, and the source
  clarification lane without marking any result partial or caveated.
- The two additional statements sit outside the proof of Theorem 1.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

The [closure receipt](FINAL_CLOSURE_RECEIPT.md) records the build and checks of the seven statements, their proofs and the definitions they depend on.

## 18. Paper Definitions Checked

- Collaboration setting, calibrated predictor, collaboration strategy, agent
  classifier and accuracy, and collaboration classifier and accuracy.
- Reliability and non-collaboration, including off-half deferral and constant
  half-slice behavior.
- Correctness, incorrectness, agreement, and disagreement.
- Full-joint-law mixture and finite measurable partition predictors.
- The finite witness mass, label, predictor, and cell-map constructions used by
  Lemma 8 and Proposition 9.

## 19. Named Theorem Statements Checked

- Theorem 1: reliability implies non-collaboration.
- Proposition 6: finite convex mixtures preserve agent and strategy
  accuracies.
- Proposition 7: reliability forces one fixed off-half deferral agent.
- Lemma 8: a bad interior profile yields a calibrated setting with the stated
  weak and strict accuracy gaps.
- Proposition 9: reliability plus fixed off-half deferral forces a fixed
  half-slice label.

## 20. Semantic Review Ledgers

The direct semantic screening compares each exact byte-pinned source claim to
the expanded transparent Lean specification. The prerequisite screening
compares every material paper-local declaration used by those specifications.
The accepted graph separately proves each specification's proof endpoint,
recursive dependency closure, axiom boundary, and focused build. No legacy
statement, assumption, coverage, source-record, or wrapper sidecar is a live
acceptance authority for this paper.

## 21. Source-Coverage Ledger

The statement map lists 53 source passages. Seven have their own Lean
statements and proofs. The map also records the model definitions, repeated
statements, examples and supporting calculations.

# Final Validation Report: Designing Optimal Binary Rating Systems

Updated: 2026-10-27

The checked contracts cover ranking rates, optimization, adaptive runtime, learning and uniform-matching convergence. Source clarifications and remaining scope boundaries are stated below.

## 1. Human Verdict

Lean proves the selected ranking-rate, optimization, adaptive-runtime, learning and uniform-matching convergence contracts. The population rate uses the cross-bin welfare objective and essential cell coefficients. These are source clarifications. The displayed Bernoulli KL definition has a local sign typo.

## 2. Closeout Status

Completion status: **Formalized**.

The 31 selected result comparisons comprise 22 Exact, eight source clarifications and one typo. Three additional Lean results are documented separately as supplements. Human review remains 0 of 31. Result comparisons, source-proof relationships and human review have separate evidence.

## 3. Source and Scope

Garg and Johari, [*Designing Optimal Binary Rating Systems*](https://proceedings.mlr.press/v89/garg19a/garg19a.pdf),
AISTATS 2019 / PMLR 89, main paper and supplement. The scope includes the
named theoretical results and their governing definitions and algorithms.
Empirical plots and simulations are outside the formalization.

## 4. Researcher Summary of Checked Results

The table is generated from the current structured result comparisons. It does not classify source proof strategies or formalization process changes.

<!-- BEGIN RESULT CLASSIFICATION -->
| Result | Comparison with the paper |
| --- | --- |
| Appendix B.1: state update | **Exact with source clarification.** The set \(E_{k+1}\) identifies who gets a new rating. For each such seller, the update assigns probability mass to the two possible new scores. Both terms count only the queried qualities. See Section 10. |
| Corollary C.1 | **Exact.** |
| Corollary C.2 | **Exact.** |
| Corollary C.3 | **Exact.** |
| Corollary C.4 | **Exact.** |
| Adjacent-rate formula | **Exact.** |
| Lemma 3.1 (equalization) | **Exact.** |
| Lemma B.1 (matching-rate shift) | **Exact.** |
| Lemma B.2 proof: fixed-mesh learning | **Exact.** |
| Lemma B.2 (learning) | **Exact.** |
| Lemma B.3 (learning) | **Exact.** |
| Lemma C.10 | **Exact.** |
| Lemma C.11 | **Exact.** |
| Lemma C.12 | **Exact.** |
| Lemma C.1 | **Exact.** |
| Lemma C.2 | **Exact with typos.** The displayed Bernoulli KL formula reverses both likelihood ratios; the formal rate uses the standard nonnegative Bernoulli divergence. |
| Lemma C.3 | **Exact with source clarification.** The population-rate statement uses the source-supported cross-bin objective and essential cell coefficients, retaining the original floor-sampled matching function. |
| Lemma C.4 | **Exact with source clarification.** The positive-rate comparison uses the supplied cross-bin objective clarification. |
| Lemma C.5 | **Exact.** |
| Lemma C.6 | **Exact.** |
| Lemma C.7 | **Exact with source clarification.** Lemma C.7 uses the finite-rate domain with at least three endpoint levels (N>=2 in its dyadic display); the deterministic two-level endpoint design is treated separately. The one-fifth refinement bound holds throughout this domain, including all integer level counts. |
| Lemma C.8 | **Exact.** |
| Lemma C.9 | **Exact.** |
| Binary-response model | **Exact.** |
| Equation (5): L1 design | **Exact.** |
| Theorem 3.1: equation (3) | **Exact with source clarification.** The population-rate statement uses the source-supported cross-bin objective and essential cell coefficients, retaining the original floor-sampled matching function. |
| Theorem 3.1: cell coefficients | **Exact with source clarification.** The bin coefficient uses the supplied essential-infimum source clarification, represented by the monotone right-limit identity. |
| Theorem 3.1: optimal discretization | **Exact with source clarification.** The optimal-design comparison uses the supplied cross-bin objective and essential-cell coefficient clarifications. |
| Theorem 3.2 | **Exact with source clarification.** The population-rate statement uses the source-supported cross-bin objective and essential cell coefficients, retaining the original floor-sampled matching function. The approximation and comparison-count guarantee is for the supplied adaptive bisection routine with its disclosed local pseudocode repairs; archival code equivalence and a corrected named-theorem statement are not asserted. |
| Theorem B.1 | **Exact.** |
| Theorem C.1 | **Exact.** |
<!-- END RESULT CLASSIFICATION -->

## 5. Remaining Boundaries and Gaps

Corollary C.4 proves uniform convergence for the source's unshifted sequence $\beta_{2^N}$ under uniform matching. The conditional whole-sequence extension is described in Section 9. The conjecture for general nonuniform matching remains unproved.

Equation (5) specifies the empirical L1 objective and its minimizers over probability laws on a measurable question space. Optimizer existence, a solver and population guarantees are outside this contract.

Theorem 3.2 proves additive epsilon-optimality and an $O(M\log^2(M/\epsilon))$ search-comparison bound for $M\ge2$ and $0<\epsilon\le1$, with a constant depending on the fixed matching function. The [runtime note](docs/SOURCE_CLARIFICATIONS.md#theorem-32-an-explicit-grid-and-runtime-bound) identifies the excluded costs of searching for primary cuts, evaluating coefficients and writing the output.

## 6. Additional Assumptions Beyond Paper

No additional assumptions are recorded for the selected comparisons. Lemmas B.2–B.3 use finite question experiments. Their repeated-sampling laws, exposure and response means, representative-quality meshes and Lipschitz conditions come from the source setup and proof context. The [learning note](docs/SOURCE_CLARIFICATIONS.md#learning-and-measurable-question-scope) distinguishes measurable-question design and positive-atom extensions.

## 7. Proof-Strategy Deviations

The Lean proof of Corollary C.4 uses an explicit sine-square optimizer. Its relationship to the source proof has not been independently classified. The [source memo](docs/SOURCE_CLARIFICATIONS.md#local-formulas-and-proof-clarifications) explains local proof and formula issues separately from result-statement comparisons.

- The rate argument uses separated cross-bin cells or a weighted essential infimum. This replaces the full-square uniformity step, which fails near the diagonal; it does not change the selected result statements.

- The equalization argument uses strict coordinatewise separation, continuity and positivity off the diagonal. It does not use Remark C.2's joint strict-convexity claim, which is incompatible with the diagonal family of minima.

## 8. Proof Tricks Worth Reusing

- Separate finite Bernoulli-rate identities from continuum aggregation.
- Use endpoint-aware level vectors throughout equalization and optimization.
- Derive random conditional frequencies as a ratio of two Strong Law limits,
  then exploit finiteness for simultaneous convergence.
- Derive ranking stability from a strict limiting score gap.
- Prove an explicit source-optimizer gap lower bound before choosing the
  bisection grid, so runtime does not depend on an unknown optimum coordinate.

For the uniform-matching estimate below, $r_⋆>0$ is the rate of the reference design and $ρ>0$ is the relative error tolerance. Taking $0<ρ<1$ gives a positive guarantee.

- For the proof's uniform-matching bisection witness, substitute the additive tolerance ρ r⋆ to obtain a returned rate at least (1 − ρ) r⋆ with the same operation-count bound. This internal proof technique is not an independently compared source extension.

The [uniform witness note](docs/SOURCE_CLARIFICATIONS.md#uniform-matching-proof-witness) gives the scope of the rescaling argument.

## 9. Generalizations, Conjectures, and Extensions

The following claims have proved Lean endpoints and separately recorded comparisons with their selected source results. Their stated hypotheses and scopes remain explicit.

- For an arbitrary question space, at its at most countably many positive-mass questions, the recorded integrable independent identically distributed indicator and prescribed-mean hypotheses imply almost-sure empirical response convergence for each finite representative mesh. A vanishing quality mesh and the stated quality-Lipschitz bound give eventually in mesh size and then sample count uniform quality error for each positive-mass question. Thresholds may depend on the question; no uniform threshold over all questions or recovery on an atomless continuum is asserted. [Checked statement](PositiveAtomQualityMesh.lean).

- Under the exact repeated-sampling indicator law, quality-mesh tracking, quality-Lipschitz and strict aggregate-score identification hypotheses, positive-mass questions have almost-sure questionwise response learning and eventually strict empirical aggregate-score order at each fixed representative mesh. The same observations support both conclusions. Thresholds may depend on the question and mesh; this is not uniform all-question recovery or a proof of an unrelated ranking implementation. [Checked statement](PositiveAtomQualityMesh.lean).

- Under the positive, normalized weight hypotheses for the actual uniform matching primary cut family, uniform convergence of its own interval quantiles to q implies uniform convergence of its rating functions to sin²(π q(θ)/2) along all integer level counts on the quality interval. The quantile convergence premise is retained; no limit is transferred between different optimizer selections, and the general nonuniform matching conjecture is not proved. [Checked statement](docs/UNIFORM_QUANTILE_LIMIT.md).

The general nonuniform-matching conjecture remains unproved. The uniform-matching witness's multiplicative rescaling is a proof technique described in Section 8.

## 10. Source Clarifications and Exact Readings

The rate comparison uses pairs in distinct rating bins, the paper's intended
reading. The [memo](docs/SOURCE_CLARIFICATIONS.md#theorem-31-and-lemmas-c3c4-cross-bin-ranking-rates)
makes this domain explicit; it adds no matching-rate restriction.

The [memo](docs/SOURCE_CLARIFICATIONS.md#local-formulas-and-proof-clarifications) lists the endpoint, algorithm-variable, logarithm, and local lower-bound notation clarifications. Remark C.2 claims joint strict convexity, but every point on the diagonal minimizes the function. The proof instead uses strict separation in each coordinate.

The [state-law note](docs/STATE_EVOLUTION.md#appendix-b1-the-forward-state-law) states the corrected Appendix B.1
forward equation. It uses an atomic transition, the printed E_(k+1), the old
count n_k, and both quality restrictions. The state is the actual one-time
conditional-binomial mixture, with zero score before the first rating. Borel
measurability holds for the source's monotone and stepwise probability designs.
The archival formula is preserved; the repair makes no arbitrary-history,
multitime or continuum-path independence claim.

Lemma C.7 uses the finite-rate domain with at least three rating levels. The [refinement note](docs/SOURCE_CLARIFICATIONS.md#lemma-c7-finite-rate-refinement) distinguishes its deterministic two-level endpoint.

## 11. Paper Issues or Caveats

The displayed Bernoulli KL formula reverses both likelihood ratios. The formal rate uses the standard nonnegative divergence; this is a local definition typo.

Essential cell coefficients ignore measure-zero exceptions in the population integral. Together with the cross-bin objective, this is a source clarification. The [memo](docs/SOURCE_CLARIFICATIONS.md) gives the formulas, endpoint conventions and local procedure issues.

## 12. Detailed Formalization Evidence

The current mathematical statements and their proofs are in
[PaperInterface](PaperInterface.lean) and [ProofInterface](ProofInterface.lean).
The checked scope includes nonconstant and discontinuous matching functions
and the cross-bin ranking-rate objective.

The [cell coefficient](PaperInterface.lean#L327) is the right limit of the
matching function at the cell’s lower boundary. These essential infima enter
the [cross-bin population rate](ProofInterface.lean#L984),
[optimal design](ProofInterface.lean#L193) and
[adaptive search guarantee](ProofInterface.lean#L1164).

At a jump, ordinary infima can give the [wrong population rate](LiteralCellInfimumRefutation.lean#L226)
and a [suboptimal design](LiteralOptimizerPrescriptionRefutation.lean#L432).
With those inputs, the [numerical guarantee](AdaptiveNumericalTransport.lean#L1931)
holds even when the [population guarantee fails](LiteralTheorem32Recovery.lean#L383).

A separate result covers the original all-pairs objective under constant
positive matching, positive normalized weights and at least three levels.
It gives an [optimal design](SourceUniformLexicographicDesign.lean#L55) and
an [approximation bound](SourceUniformLexicographicDesign.lean#L139) among
designs tied on limiting value. The operation count covers level search only.
This result is outside the comparisons in Section 4.

## 13. Paper Assumption Provenance

Repeated sampling, exposure and response means, representative-quality meshes and Lipschitz continuity come from the learning experiment and its proof context. Finite-question learning, measurable-question optimization and positive-atom extensions have distinct scopes. Individual assumptions and their provenance are recorded in the [source map](audit/paper_statement_map.json).

## 14. Displayed Formula Provenance

The [source map](audit/paper_statement_map.json) binds archival formulas to
their exact source passages and Lean declarations. Section 10 records the
intended cross-bin reading of the rate objective.

## 15. Library Lift Pass

Reusable support covers Bernoulli large-deviation rates, finite optimization,
and nested bisection. The partition proof also establishes that changing cell
endpoint ownership preserves value integrals; rate infima use the actual cells.

## 16. DAG Audit

The [DAG source](docs/DependencyDAG.tex) and [rendered DAG](docs/DependencyDAG.pdf) reflect the selected ranking-rate, adaptive-runtime, finite-question learning and uniform-matching contracts. Visual inspection of the rendered DAG found no overlapping nodes or clipped labels. The [human review packet](docs/HUMAN_REVIEW_PACKET.pdf) is generated from the retained Lean graph and current source-review records; it does not imply human sign-off.

## 17. Validation Checks

The retained Lean evidence covers the selected state-law, learning, population-rate, adaptive-runtime, refinement and design contracts. Source/Spec correspondence and result comparisons cover 31 selected contracts. Supplementary positive-atom and uniform-quantile conclusions are recorded separately. Human approval is recorded separately and is not inferred from Lean verification.

## 18. Paper Definitions Checked

The source-facing definitions cover quality, matching, binary ratings,
pairwise ranking accuracy, the weighted objective, finite partitions, and
lexicographic optimization. The strict-partition and source-cell definitions
have passed independent source review.

## 19. Named Theorem Statements Checked

Section 4 gives the result-by-result comparison. A compiled statement is credited
only for its displayed scope; it does not establish an unresolved source claim.

## 20. Statement Review Evidence

The source, model and definition records bind the selected targets. Result comparisons, proof relationships and human review have distinct evidence. The current human review packet is available below.

- [Source statement inventory](audit/paper_statement_map.json)
- [Source-to-statement review](FINAL_CLOSURE_RECEIPT.md)
- [Model and definition review](FINAL_CLOSURE_RECEIPT.md)
- [Reusable definitions review](FINAL_CLOSURE_RECEIPT.md)
- [Closeout record](FINAL_CLOSURE_RECEIPT.md)
- [Human review packet](docs/HUMAN_REVIEW_PACKET.pdf)

## 21. Source-Coverage Audit Ledger

The [source inventory](audit/paper_statement_map.json) retains named results,
model definitions, and their supporting source passages. Empirical plots and
simulations are outside the named-theory scope.

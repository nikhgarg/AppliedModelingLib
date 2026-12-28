# Final Validation Report: Reconciling the accuracy-diversity trade-off in recommendations
Updated: 2026-12-27

## 1. Human Verdict

The selected accuracy–diversity results are proved in the formulations
reported below, including statement corrections and additional domain
conditions. Section 4 distinguishes these from typographical repairs and
source-model clarifications. Proposition 2 retains the exact square-root
share limit; its finite type-count term needs a factor-of-two correction.

## 2. Closeout Status

- Completion status: formalized
- One-sentence recap: The formalization proves the selected allocation and
  diversity results with the statement repairs and domain conditions recorded
  in Section 4.

## 3. Source and Scope

The source is [arXiv:2307.15142](https://arxiv.org/abs/2307.15142). The scope
includes Equation (4), Definitions 1--3, the named main-text results, and
Appendix Lemmas D.1--D.5. Example 1 remains supplemental illustrative material;
its continuous relaxation does not receive whole-example credit. Section 4
therefore displays 26 rows: 25 selected result targets and this one
supplemental Example 1 entry. The later counts of 25 refer only to the
selected result targets. Simulations, figures, captions, and other numerical
observations are outside this scope.

## 4. Researcher Summary of Checked Results

Section 4 contains 26 visible entries: 25 selected result targets and Example 1's supplemental continuous-relaxation check. Counts of 25 elsewhere refer only to the selected result targets.

<!-- BEGIN RESULT CLASSIFICATION -->
| Result | Comparison with the paper |
| --- | --- |
| Corollary 1 | **Exact under additional assumptions.** The checked construction is stated only for strictly positive preferred-type probabilities, whereas the archival model permits zero-probability types. |
| Corollary 3 | **Exact under additional assumptions; source clarification.** Shares become equal in the limit. Each type must have positive probability, and the success probability must lie strictly between 0 and 1. If success is certain, one item per type suffices and the rest can be split unevenly. |
| Proposition 4, Equation (18) | **Exact under additional assumptions; typos.** The target repairs Equation (18)'s malformed membership symbol, but it proves the minimization statement only with added density and continuity assumptions and through a supremum-functional formulation not printed in the source. |
| [Proposition 2](docs/SOURCE_CLARIFICATIONS.md#proposition-2-and-the-finite-uniform-model) | **Corrected result; source clarification.** The printed finite constant (m+1)/n is replaced by (2m+1)/n; the former fails for an eligible iid uniform instance. The bound and asymptotic convergence use the source-proof reading in which p_m is a least-likely type after relabeling; the source setup does not explicitly state this ordering. |
| Theorem 3 — logarithmic shares | **Corrected result.** The printed theorem omits q_t in (0,1) and positive preference support. Its logarithmic display is not finite at Bernoulli endpoints, and a zero-probability type yields an optimal zero share contrary to the displayed all-type share formula. |
| Example 1 (top-one calibration) | **Formalization gap.** The formal result verifies the continuous log-relaxation step, not the source's discrete stochastic calibration conclusion. |
| Lemma 1 | **Exact under additional assumptions.** The checked bounded-tail lemma adds an a.s. finite lower-support condition beyond the archival upper-bound hypothesis. |
| Lemma D.1(i) | **Corrected result.** The printed signs and zero-weight scope do not imply uniform shares. The checked target uses the sign-consistent saturation regime and strictly positive type weights. |
| Lemma D.1(ii) | **Exact under additional assumptions.** The checked power-tail result is stated on an all-positive-weight domain; it also does not need the archival A>0 restriction. |
| Lemma D.1(iii) | **Exact under additional assumptions.** The checked result is the all-positive-weight version of the source claim. |
| Lemma D.1(iv) | **Exact under additional assumptions.** The checked power-limit result assumes full-support type weights. |
| Lemma D.2 | **Exact under additional assumptions.** The checked bounded-tail integral result uses a finite-interval support assumption in addition to the source's upper-tail condition. |
| Lemma D.3 | **Corrected result.** For an exponential rate $\lambda$, center by $(\log q)/\lambda$ at sample size $q$. The limiting constant need not be positive. Marginal gains eventually decrease for valid ranks. |
| Lemma D.4 | **Corrected result.** The printed Pareto density is unnormalized and its concavity wording lacks a valid-rank qualification. The checked target uses the normalized law, rank-dependent asymptotic coefficient, and valid-rank marginal statement. |
| Lemma D.5 | **Corrected result.** The rounding theorem is checked under strict concavity rather than the source's strict-convexity maximization premise. |
| Proposition 5 | **Exact.** |
| Theorem 1(i) | **Exact under additional assumptions; source clarification.** Each user consumes a fixed positive number of items. The proof assumes that each type has positive probability and that item values are nonnegative. Values must have positive probability both at the maximum and below it. If all values coincide, optimal shares can be unequal. |
| Theorem 1(ii) | **Exact under additional assumptions.** The checked formula is restricted to positive type support and a nonnegative bounded value domain not stated in the archival bounded-tail clause. |
| Theorem 1(iii) | **Exact under additional assumptions.** The checked exponential endpoint is limited to a full-support preference law, a restriction not stated in the archival theorem clause. |
| Theorem 1(iv) | **Exact under additional assumptions.** The checked Pareto endpoint is limited to a full-support preference law, a restriction not stated in the archival theorem clause. |
| Theorem 1(v) | **Exact under additional assumptions; source clarification.** The common mean value must be nonnegative. Allocating everything to a most likely type is one optimum. Other allocations can tie. A negative mean reverses the ordering. |
| Theorem 2(i) | **Exact under additional assumptions; source clarification.** For decay below 1, every type must have positive probability. The first item’s success probability must lie strictly between 0 and 1. Items succeed independently, with probabilities given by rank. |
| Theorem 2(ii) | **Exact under additional assumptions; source clarification.** For decay equal to 1, items succeed independently, with probabilities given by rank. The first probability must lie strictly between 0 and 1. Lean assumes each type has positive probability. A type with zero probability has limiting share zero. |
| Theorem 2(iii) | **Exact under additional assumptions; source clarification.** For decay above 1, items succeed independently, with probabilities given by rank. The first probability must lie strictly between 0 and 1. Lean assumes each type has positive probability. A type with zero probability has limiting share zero. |
| Theorem 2(iv) | **Corrected result; additional assumptions.** Independent Bernoulli values can have different probabilities by rank. For $\alpha>0$, the power law uses positive type masses and scale $c>0$. The first probability may equal one. At $\alpha=0$, assigning every item to a most likely type is optimal. |
| Theorem 3 — all-consumed allocation | **Exact.** |
<!-- END RESULT CLASSIFICATION -->

## 5. Remaining Boundaries and Gaps

Example 1’s continuous relaxation does not establish the discrete stochastic calibration conclusion.

The selected theoretical results are checked under the readings in Section 6.
For Theorem 2(i)–(iii), Lean assumes that every type has positive
probability. The memo explains why the formulas in parts (ii) and (iii)
extend to types with zero probability. The top-one Bernoulli results
exclude deterministic success. Theorem 2(iv) allows
success with certainty on the first draw when every item is consumed.
Computational claims are outside this theoretical scope.

## 6. Clarified Regularity Conditions

The checked results use the following source readings and additional
conditions. Section 4 records their different roles for each result.

- Corollary 1 and Theorem 1(ii)--(iv) concern types with positive selection
  probability and fixed positive consumption `k`. The paper explicitly fixes
  `k` in Section 3 and Corollary 1, defines `S_{n,k}` as a selected maximizing
  set in Section 1.1, and selects a maximizing allocation in Appendix D.1.
  Strictly positive type probabilities are additional conditions in these
  checked all-coordinate results. Zero-probability coordinates are outside
  their checked domain; necessity of the restriction is not established.
- Theorem 1(ii) uses nonnegative conditional values almost surely on a finite
  interval with positive upper endpoint and width. This makes the nonnegative
  item-value reading explicit; it does not establish the result for every
  lower-unbounded or translated value law. Theorem 1(i)'s nondegeneracy
  condition is stated separately in the table.
- Lemma 1 and Lemma D.2 separately assume finite lower support on $[L,M]$,
  with $L<M$, beyond their archival bounded-above statements. Their explicit
  probability-density semantics use the standard meaning of a density. The source
  theorem's truth on the full lower-unbounded domain and the necessity of the
  finite lower endpoint remain unadjudicated.
- Proposition 4 additionally assumes that the preference measure is normalized
  sphere volume with
  an a.e.-measurable density that is positive almost everywhere, and the
  nonconstant radial kernel is continuous with values in `(0,1]`. The density
  need not be continuous: it aligns preference and volume null sets, while
  radial continuity rules out a pointwise Laplace maximum supported only on a
  null spike. Their necessity is not established by the supplied comparison
  evidence.

Theorem 1(v) requires a nonnegative common mean. Individual values can be
negative. If the mean is zero every allocation ties. If it is negative,
choosing the most probable type minimizes expected value.

For the top-one results in Theorem 2(i)–(iii), the first success probability
must be less than one. When every item is consumed, Theorem 2(iv) permits
that probability to equal one. The logarithmic formula in Theorem 3 and
the equal-share conclusion in Corollary 3 require success probabilities
strictly between zero and one. See the
[source clarification record](docs/SOURCE_CLARIFICATIONS.md).

## 7. Proof-Strategy Deviations

For Proposition 2, the source's relaxed allocation $Ns_t-1$ sums to $N-T$. The checked proof uses $(N+T)s_t-1$, which sums to $N$. The corrected bound applies for positive eligible $(N,k)$; the square-root limit applies when the schedule is eventually positive and eligible.
[Exact comparison](docs/SOURCE_CLARIFICATIONS.md#proposition-2-and-the-finite-uniform-model).

For Lemma D.1, the power branch compares deficits, while the logarithmic branch maximizes the weighted log objective; the latter and the sublinear-power branch use strict discrete concavity. [D.1’s deficit and maximization comparisons](docs/SOURCE_CLARIFICATIONS.md#theorem-1-and-appendix-lemma-d1-share-asymptotics).

Proposition 4 uses the preference-weighted measure in the Laplace integral. [Proposition 4’s measure correction](docs/SOURCE_CLARIFICATIONS.md#proposition-4).

## 8. Proof Tricks Worth Reusing

A positive probability-mass atom gives a direct positivity proof for the
finite normalizer in the gamma-share argument.

## 9. Generalizations, Conjectures, and Extensions

A supportwise treatment of zero-PMF coordinates could generalize the
all-coordinate share results, but it is not represented as an already-proved
extension. Any such extension should first specify whether coordinates with
zero selection probability are excluded or assigned a separate convention.

## 10. Source Clarifications and Exact Readings

Result-specific explanations appear in the source clarification memo:

- [Model readings, value supports and Lemma D.2’s finite lower endpoint](docs/SOURCE_CLARIFICATIONS.md#clarified-regularity-conditions).
- [Theorem 1(i)’s nondegenerate value domain](docs/SOURCE_CLARIFICATIONS.md#value-and-type-support-restrictions).
- [Proposition 2’s finite allocation and constant changes](docs/SOURCE_CLARIFICATIONS.md#proposition-2-and-the-finite-uniform-model). The least-likely-type reading is a very minor source clarification.
- [Theorem 2’s rank-dependent Bernoulli model](docs/SOURCE_CLARIFICATIONS.md#theorem-2-independent-rank-varying-bernoulli-values).
- [Theorem 1 and Lemma D.1’s share asymptotics](docs/SOURCE_CLARIFICATIONS.md#theorem-1-and-appendix-lemma-d1-share-asymptotics).
- [order-statistic and rounding domains](docs/SOURCE_CLARIFICATIONS.md#order-statistics-and-integer-rounding).
- [Proposition 4’s uniform allocation and measure convention](docs/SOURCE_CLARIFICATIONS.md#proposition-4).
- [All-consumed and Bernoulli endpoint domains](docs/SOURCE_CLARIFICATIONS.md#all-consumed-and-bernoulli-endpoints).

Lemma 1 and Lemma D.2’s finite lower support endpoint is an additional
condition, separate from their probability-density convention. Theorem
1(ii)'s nonnegative-value interpretation does not supply that condition to
Lemma 1.

## 11. Paper Issues or Caveats

Sections 4--6 state the result domains. Proposition 2's finite constant
correction is separate from its exact asymptotic conclusion.

## 12. Detailed Formalization Evidence

[PaperInterface.lean](PaperInterface.lean) gives the 25 result specifications
and their proof declarations. [ProofInterface.lean](ProofInterface.lean)
retains the larger theorem wrappers used by other proofs. The surface covers Equation (4),
Definitions 1--3, the named main-text results, and Appendix Lemmas D.1--D.5
within the domains and corrected statements summarized in Section 4.

The [statement map](audit/paper_statement_map.json) routes every selected
source item and clause to its exact source passage, specification and proof
endpoint. Representative declaration pairs in `PaperInterface` are:

| Source result | Specification | Proof declaration |
| --- | --- | --- |
| Theorem 1(i) | `theorem1_i_formulaSpec` | `theorem1_i_formulaSpec_proof` |
| Lemma D.2 | `lemmaD2_bounded_fixed_rank_integral_asymptotic_of_pdf_sourceSpec` | `lemmaD2_bounded_fixed_rank_integral_asymptotic_of_pdf_sourceSpec_proof` |
| Lemma D.5 | `lemmaD5Spec` | `lemmaD5Spec_proof` |

The remaining targets use the same explicit routes. Result-local conditions
and repairs are recorded in the [source clarification memo](docs/SOURCE_CLARIFICATIONS.md).

## 13. Paper Assumption Provenance

The seven reviewed [paper prerequisites](FINAL_CLOSURE_RECEIPT.md)
expose the model definitions and source conditions used by the selected results.
Their result-specific positivity, support, endpoint, and regularity conditions
are stated in Sections 4, 6, and 10 and the
[source clarification memo](docs/SOURCE_CLARIFICATIONS.md).

## 14. Displayed Formula Provenance

The [statement map](audit/paper_statement_map.json) lists 18 formulas,
including the density condition in Equation (7), and three equations,
(12), (16) and (19). It lists Equation (4) as a definition and the bound
in Equation (8) under Proposition 2. The
[source-to-Spec ledger](FINAL_CLOSURE_RECEIPT.md) records
selected result statuses, including the corrected Proposition 2 target.

## 15. Library Lift Pass

The [library semantic ledger](FINAL_CLOSURE_RECEIPT.md) selects no
material reusable-library prerequisite. The accuracy-diversity model,
allocation, order-statistic, and asymptotic constructions remain paper-local.

## 16. DAG Audit

The [dependency diagram](docs/DependencyDAG.pdf) shows how the order-statistic
lemmas enter Theorem 1 and which results use the rounding argument in
Lemma D.5. The rendered dependency DAG was visually inspected on 2026-12-26.
The labels and arrowheads are legible. The [source](docs/DependencyDAG.tex)
includes the revised arrow positions.

## 17. Validation Checks

Focused Lean elaboration checks the corrected Proposition 2 interface using
existing imports. The [import-closure receipt](FINAL_CLOSURE_RECEIPT.md)
and [closeout record](FINAL_CLOSURE_RECEIPT.md) apply to their pinned inputs.

The targeted terminal command is
`python3 scripts/run_paper_closeout.py --paper PRPKG24AccuracyDiversity`.

## 18. Paper Definitions Checked

The checked definitions are Equation (4)'s representation, Definition 1's
gamma homogeneity, Definition 2's sequence homogeneity, and Definition 3's
order-statistic mean. The source map also retains the model and formula
conditions used by their dependent results.

## 19. Named Theorem Statements Checked

The 25 selected result targets cover Theorems 1–3, Corollaries 1 and 3,
Propositions 2, 4, and 5, Lemma 1, and Appendix Lemmas D.1–D.5, with
separate clauses for multipart results. Equation (4) and Definitions 1–3 are
reviewed as governing definitions. Section 4 gives the source comparison.

## 20. Paper-Facing Statement Validator Ledger

The [source-to-Spec ledger](FINAL_CLOSURE_RECEIPT.md) records
selected judgments, including the corrected Proposition 2 target. Section 4
gives the mathematical comparison; the
[source clarification memo](docs/SOURCE_CLARIFICATIONS.md) gives its basis.

## 21. Source-Coverage Audit Ledger

The [statement map](audit/paper_statement_map.json) retains 70 source items,
including model definitions, formulas, examples, and named results. The selected
surface contains 25 result targets and seven paper-prerequisite judgments;
source context is not counted as a separate proved result.

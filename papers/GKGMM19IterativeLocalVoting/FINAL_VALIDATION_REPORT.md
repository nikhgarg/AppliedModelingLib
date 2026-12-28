# Final Validation Report: Iterative Local Voting for Collective Decision-making in Continuous Spaces
Updated: 2026-12-27

## 1. Human Verdict

The formalization establishes convergence of iterative local voting in the
paper’s utility models. Proposition 2 describes the limit when coordinates
can be chosen independently. Theorem 3 distinguishes what happens with and
without a boundary.

## 2. Closeout Status

Completion status: **formalized**.

The main results and appendix support are proved in the scopes summarized below.

## 3. Source and Scope
The source is Garg, Kamble, Goel, Marn, and Munagala, *Iterative Local Voting
for Collective Decision-making in Continuous Spaces*, JAIR 2019. The public
source is [the JAIR article](https://www.jair.org/index.php/jair/article/view/11358).
The checked probabilistic results concern finite-coordinate iid realizations
of the paper's models. For Theorem 3 the full-space proof allows a general voter
population and a limit that depends on the voter draws. The projected
alternative uses a finite population.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 1](docs/SOURCE_CLARIFICATIONS.md#appendix-c4-lemma-2-the-infinity-one-case) | **Exact.** Lemma 2’s proof must count steps that overshoot a voter’s ideal. Theorem 1 also needs convergence when several points minimize cost. [Lemma 2 proof](docs/APPENDIX_LEMMA2_LINF_L1_SOURCE_NOTE.md); [Theorem 5 extension](docs/APPENDIX_THEOREM5_MINIMIZER_SET_SOURCE_NOTE.md). |
| Theorem 2 | **Exact.** |
| [Proposition 1](docs/PROPOSITION1_WEIGHTED_EUCLIDEAN_SOURCE_NOTE.md#effect-on-proposition-1) | **Exact.** The proof of Lemma 4 needs a correction. Two points can be close in one block and far apart in another. Bounding each block separately gives the same probability bound. [Lemma 4 summary](docs/SOURCE_CLARIFICATIONS.md#proposition-1-and-appendix-c6-lemma-4); [Lemma 4 proof](docs/PROPOSITION1_WEIGHTED_EUCLIDEAN_SOURCE_NOTE.md#appendix-c6-lemma-4). |
| [Proposition 2, Model B response rule](docs/SOURCE_CLARIFICATIONS.md#proposition-2s-coordinatewise-model-b) | **Exact with source clarification.** The proof moves each coordinate by the full step toward the voter’s ideal before projecting back onto the feasible set. [Model B memo](docs/PROPOSITION2_MODEL_B_SOURCE_NOTE.md). |
| [Proposition 2, both models](docs/PROPOSITION2_C1_CORRECTION.md#convergence-under-c1) | **Exact under additional assumptions (substantive).** The median in each coordinate gives a feasible outcome if the coordinates can be chosen independently. When constraints couple them, the medians can be infeasible. The general result minimizes expected absolute distance over feasible outcomes. [Theorem 5 extension](docs/APPENDIX_THEOREM5_MINIMIZER_SET_SOURCE_NOTE.md). |
| [Theorem 3](docs/SOURCE_CLARIFICATIONS.md#theorem-3s-full-space-and-projected-readings) | **Corrected result (substantive).** The paper says that if voting converges, the voters’ average direction at the limit is zero. Lean proves this in full space. On a bounded domain with finitely many voters, either the average is zero or the boundary blocks a step in that direction as voting approaches the limit. [Original and revised statements](docs/THEOREM3_CONSTRAINED_SPACE_SOURCE_NOTE.md#original-and-revised-statements). |
| [Appendix Theorem 5](docs/SOURCE_CLARIFICATIONS.md#appendix-theorem-5-random-bias) | **Exact with source clarification.** The bias can depend on observations already made. The proof makes explicit which quantities are known at each step so that the conditional expectations are defined. [Theorem 5 extension](docs/APPENDIX_THEOREM5_MINIMIZER_SET_SOURCE_NOTE.md). |
| [Appendix Lemmas 1–4; Theorem 4](docs/APPENDIX_LEMMA2_LINF_L1_SOURCE_NOTE.md) | **Exact.** The proof corrections in Lemmas 2 and 4 preserve both probability bounds. [Lemma 4 proof](docs/PROPOSITION1_WEIGHTED_EUCLIDEAN_SOURCE_NOTE.md#appendix-c6-lemma-4). |

## 5. Remaining Boundaries and Gaps

The [bounded-domain alternative for Theorem 3](docs/THEOREM3_CONSTRAINED_SPACE_SOURCE_NOTE.md#constrained-space-alternative)
covers a finite voter population. Extending it to the paper’s voter distribution
remains open. We also do not know whether the paper’s assumptions rule out
the boundary case.
The original full-space target fixes the limit in advance. The
[supplementary proof in Section 12](#12-detailed-formalization-evidence)
allows the limit to depend on the voter draws.

## 6. Additional Assumptions Beyond Paper

The [coordinatewise median conclusion in Proposition 2](docs/PROPOSITION2_C1_CORRECTION.md#convergence-under-c1)
holds on product domains, where each coordinate can be chosen independently.
For coupled constraints the general result minimizes expected absolute
distance over feasible points.

## 7. Proof-Strategy Deviations

The probability estimates in Appendix Lemmas 2 and 4 use crossing-or-near-tie
events and unions of coordinate slabs, respectively. These give the stated
linear-in-radius bounds; the changes concern the proof rather than the
conclusions. See the [Lemma 2](docs/SOURCE_CLARIFICATIONS.md#appendix-c4-lemma-2-the-infinity-one-case)
and [Lemma 4](docs/SOURCE_CLARIFICATIONS.md#proposition-1-and-appendix-c6-lemma-4)
notes. The fuller explanations cover the
[active-coordinate crossing event](docs/APPENDIX_LEMMA2_LINF_L1_SOURCE_NOTE.md)
and [weighted-Euclidean response and event bound](docs/PROPOSITION1_WEIGHTED_EUCLIDEAN_SOURCE_NOTE.md).

Where the main proofs invoke Appendix Theorem 5 without a unique minimizer,
the formalization uses its [extension to nonunique minimizers](docs/APPENDIX_THEOREM5_MINIMIZER_SET_SOURCE_NOTE.md).

## 8. Proof Tricks Worth Reusing
None.

## 9. Generalizations, Conjectures, and Extensions

For Theorem 3, the [finite-voter constrained-domain alternative](docs/THEOREM3_CONSTRAINED_SPACE_SOURCE_NOTE.md#checked-cases)
states that the limiting aggregate field is zero or the tail feasibility
condition fails. This complements the zero-field result under that condition;
it does not assert a full boundary-equilibrium characterization.

The stochastic-convergence argument also proves convergence to a point in
the minimizer set when the minimizer is not unique. This covers the
nonunique median sets permitted by the paper's models.
[Minimizer-set argument](docs/APPENDIX_THEOREM5_MINIMIZER_SET_SOURCE_NOTE.md).

## 10. Source Clarifications and Exact Readings

Proposition 2 uses the
[coordinatewise Model B response from its proof](docs/SOURCE_CLARIFICATIONS.md#proposition-2s-coordinatewise-model-b).
The [response-rule explanation](docs/PROPOSITION2_MODEL_B_SOURCE_NOTE.md) compares it with the normalized-gradient rule.
Its [constrained-domain result](docs/PROPOSITION2_C1_CORRECTION.md#convergence-under-c1)
explains the constrained expected-distance target and when it equals the
coordinatewise median set.

The source memo also records the
[zero-gradient convention](docs/SOURCE_CLARIFICATIONS.md#algorithm-1s-query-and-projection)
and [stochastic-process conventions for Appendix Theorem 5](docs/SOURCE_CLARIFICATIONS.md#appendix-theorem-5-random-bias).
Section 5 describes the remaining question for Theorem 3. Section 7 describes the appendix proof changes.

## 11. Paper Issues or Caveats

Proposition 2 uses a product domain for the median conclusion (Section 6).
For Theorem 3 the [boundary can affect the conclusion](docs/THEOREM3_CONSTRAINED_SPACE_SOURCE_NOTE.md#relation-to-the-paper).
The appendix adds the voters’ proposed steps. When a step leaves the feasible
set, the algorithm projects it back, so the actual step can be shorter or
point in a different direction.

## 12. Detailed Formalization Evidence

The review surface contains 11 source-claim specifications and one separately
tracked source condition. Each claim is displayed from its expanded semantic
`Spec` and is paired with a Lean-checked proof endpoint. The
[human review packet](docs/HUMAN_REVIEW_PACKET.pdf) presents the same surface
in dependency order. The interactive dashboard is an optional alternative to
reviewing the PDF.

The [paper statement map](audit/paper_statement_map.json) identifies the
source claims and Lean statements. [Proposition 2’s response rule](docs/PROPOSITION2_MODEL_B_SOURCE_NOTE.md)
explains the convention used in Model B.

For Theorem 3, the [original full-space target](PaperInterface.lean#L3935)
fixes the limit in advance. The [supplementary proof](SupplementaryResults.lean#L605)
allows it to depend on the voter draws. For almost every sequence of independent
draws from the voter population, if the full-space Model B trajectory converges,
its limit is a directional equilibrium. The [finite-voter alternative](PaperInterface.lean#L3841) handles projection onto a bounded domain.

Additional proofs cover [Proposition 1 on the original voter population](SupplementaryResults.lean#L251),
[expected subgradients in Appendix Theorem 4](SupplementaryResults.lean#L317)
and [adapted bias in Appendix Theorem 5](SupplementaryResults.lean#L530).

## 13. Paper Assumption Provenance

The only paper-facing assumption declaration is the bundled C1--C3 source
condition: the solution space is nonempty, bounded, closed, and convex; voters
have unique ideal points; and ideal points are independently sampled from a
distribution with bounded measurable density. The explicit statement scopes
in Section 6 remain visible independently of this bundled declaration. The
proved adapted-bias endpoint for Appendix Theorem 5 includes the zero-bias
main-text executions as a specialization.

## 14. Displayed Formula Provenance

The checked formulas include Algorithm 1's radius, neighborhood, projection,
update, and stopping rules; the Model A and Model B response rules; Definitions
1--3; the finite Holder-dual calculation used by Lemma 3; and the displayed
conditions and conclusions of the selected main-text and appendix results in
the scopes stated in Section 4.
Their byte-pinned source locations and expanded Lean targets are recorded in
the [paper statement map](audit/paper_statement_map.json).

## 15. Library Lift Pass

The stochastic-convergence and finite-dimensional analytic components use
reusable AppliedModelingLib and Mathlib declarations. Material library
prerequisites are included in the source review. The recorded recursive
premise audit identifies no unresolved library or hidden-premise boundary
for the 11 selected source claims.

## 16. DAG Audit

- Source: [DependencyDAG.tex](docs/DependencyDAG.tex)
- Rendered artifact: [DependencyDAG.pdf](docs/DependencyDAG.pdf)
- Visual inspection: the rendered one-page DAG was inspected;
  the formalized status, Proposition 1 closure, constrained Proposition 2 C1
  branch, Appendix Theorem 5 endpoint, and two Theorem 3 endpoints are legible, and node
  labels and arrows do not overlap.

## 17. Validation Checks

The recorded closeout includes successful focused interface and paper builds,
repository checks, source/semantic review, and the final independent review.
The [closure receipt](FINAL_CLOSURE_RECEIPT.md) identifies the accepted graph
and supporting validation records.

The final reader pass checks report structure, result coverage, memo bindings,
and rendered links separately from the unchanged mathematical evidence.

## 18. Paper Definitions Checked

- C1--C3 and the Algorithm 1 execution model.
- Algorithm 1 radius, neighborhood, projection, update, and stop condition.
- Model A and finite-coordinate Model B response rules.
- Definition 1 `L^p`-normed utilities, Definition 2 weighted Euclidean
  utilities, Definition 3 decomposable utilities, and Definition 4's
  directional local collective-decision condition.

## 19. Named Theorem Statements Checked

- Lemma 3: the finite-dimensional Holder-dual gradient-candidate norm formula.
- Proposition 1: concrete Definition 2 Model A and Model B convergence.
- Proposition 2: Model A and the proof's coordinatewise-boundary Model B
  process converge to feasible expected-`L1` minimizers on C1; product domains
  recover the ordinary coordinatewise median set.
- Appendix Lemmas 1, 2, and 4 and Appendix Theorems 4 and 5.
- Theorem 1: all six finite-coordinate norm/model cases.
- Theorem 2: finite-exponent Model B Holder-dual cases.
- Theorem 3: the full-space zero-field result and the weaker finite-population
  projected alternative, with the source-domain gap described in Section 5.

## 20. Paper-Facing Statement Validator Ledger

The [historical closure receipt](FINAL_CLOSURE_RECEIPT.md) identifies the
original statements and proofs. The additional proofs in Section 12 leave
the bounded-domain question in Theorem 3 open.

## 21. Source-Coverage Audit Ledger

The complete source inventory is recorded in
[paper_statement_map.json](audit/paper_statement_map.json). The human review
denominator is the 11 selected source-claim `Spec` rows plus the separately
tracked C1--C3 condition; repeated appendix presentations and internal proof
support do not create duplicate human-review claims. Every selected claim has
an exact byte-pinned source anchor, expanded Lean semantic target, and checked
proof endpoint. This selected-target inventory does not establish complete
coverage of the source-domain conclusion in Theorem 3.

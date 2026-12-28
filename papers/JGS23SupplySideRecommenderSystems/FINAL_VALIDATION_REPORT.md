# Final Validation Report: Supply-Side Equilibria in Recommender Systems

Updated: 2026-12-27

## 1. Human Verdict

Lean proves when producers can specialize in one genre. In the infinite-producer model it constructs two genres for users whose preferences form a strictly acute angle, in any finite dimension. The table distinguishes the stronger appendix construction from the main text’s planar description.

## 2. Closeout Status

- Completion status: formalized, with the restrictions in Section 5.

## 3. Source and Scope

- Paper: Meena Jagadeesan, Nikhil Garg, and Jacob Steinhardt,
  *Supply-Side Equilibria in Recommender Systems*.
- Governing source: [arXiv:2206.13489, version 3](https://arxiv.org/abs/2206.13489v3).
- The comparison uses the numbered statements and supporting displays in that
  version. The [clarification memo](docs/SOURCE_CLARIFICATIONS.md) records each
  material change from the source statement to the formalized statement.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 1](docs/SOURCE_CLARIFICATIONS.md#theorem-1) | **Exact.** |
| [Theorem 2](docs/SOURCE_CLARIFICATIONS.md#theorem-2-and-proposition-9) | **Exact under additional assumptions (minor).** The proof requires smooth score distributions even at their endpoints. Above the threshold, it also uses smooth quality distributions within each genre. [Proof correction](docs/SOURCE_CLARIFICATIONS.md#theorem-2-reduction-to-the-two-user-plane). |
| [Theorem 3](docs/SOURCE_CLARIFICATIONS.md#theorem-3) | **Formalization gap (very minor); additional assumptions (very minor).** The construction works in any finite dimension for a strictly acute angle. Perpendicular users and the exact planar coordinates in the paper remain open. |
| [Proposition 1](docs/SOURCE_CLARIFICATIONS.md#propositions-1-to-3) | **Exact.** |
| [Proposition 2](docs/SOURCE_CLARIFICATIONS.md#propositions-1-to-3) | **Exact.** |
| [Proposition 3](docs/SOURCE_CLARIFICATIONS.md#propositions-1-to-3) | **Exact.** |
| [Corollary 1](docs/SOURCE_CLARIFICATIONS.md#corollary-1-and-lemma-3) | **Exact with typos (minor).** The printed formula for the probability of falling below a quality level can give a value other than one at the highest quality. The exponent must apply to the whole ratio. |
| [Example 1](docs/SOURCE_CLARIFICATIONS.md#example-1) | **Exact.** |
| [Lemma 1](docs/SOURCE_CLARIFICATIONS.md#lemmas-1-and-5-to-7) | **Exact.** |
| [Corollary 2](docs/SOURCE_CLARIFICATIONS.md#corollary-2) | **Exact.** |
| [Corollary 3](docs/SOURCE_CLARIFICATIONS.md#corollary-3) | **Formalization gap (minor); additional assumptions (very minor).** The equality example requires at least two users. With one user, a single genre works for every exponent. The case of the maximum norm remains unproved. |
| [Corollary 4](docs/SOURCE_CLARIFICATIONS.md#corollary-4) | **Exact.** |
| [Corollary 5](docs/SOURCE_CLARIFICATIONS.md#corollary-5) | **Exact with typos (very minor).** The maximization varies the content and fixes the user vector. At the endpoint where the denominator vanishes, the formula gives no finite bound. |
| [Corollary 6](docs/SOURCE_CLARIFICATIONS.md#corollary-6) | **Corrected result (minor).** The equilibrium genre maximizes welfare. Another genre can tie for the maximum without appearing in equilibrium. |
| [Proposition 4](docs/SOURCE_CLARIFICATIONS.md#proposition-4) | **Exact.** |
| Proposition 5 | **Exact.** |
| Proposition 6 | **Exact.** |
| Corollary 7 | **Exact.** |
| [Proposition 7](docs/SOURCE_CLARIFICATIONS.md#proposition-7) | **Corrected result (minor).** The printed test can predict positive profit when every producer earns zero. The corrected test scales each user’s score by the best score attainable at unit cost. |
| [Proposition 8](docs/SOURCE_CLARIFICATIONS.md#proposition-8) | **Exact.** |
| [Lemma 2](docs/SOURCE_CLARIFICATIONS.md#lemma-2) | **Corrected result (minor); additional assumptions (very minor).** The three score conditions alone can admit a profitable deviation. The characterization checks best responses and assumes zero probability of a score tie. |
| Claim 1 | **Exact.** |
| [Definition 1](docs/SOURCE_CLARIFICATIONS.md#definition-1) | **Exact under additional assumptions (very minor); typos (very minor).** The payoff formula indexes weights by genre and divides only by positive scores. |
| [Lemma 3](docs/SOURCE_CLARIFICATIONS.md#corollary-1-and-lemma-3) | **Exact.** |
| [Lemma 4](docs/SOURCE_CLARIFICATIONS.md#lemma-4) | **Corrected result (minor).** The genre gives each user a positive score but can lie outside the span of the user vectors. |
| [Lemma 5](docs/SOURCE_CLARIFICATIONS.md#lemmas-1-and-5-to-7) | **Exact.** |
| [Lemma 6](docs/SOURCE_CLARIFICATIONS.md#lemmas-1-and-5-to-7) | **Exact.** |
| [Lemma 7](docs/SOURCE_CLARIFICATIONS.md#lemmas-1-and-5-to-7) | **Exact.** |
| [Lemma 8](docs/SOURCE_CLARIFICATIONS.md#lemma-8) | **Corrected result (very minor); additional assumptions (very minor).** For arbitrary positive score sets, the product of scores need not attain its maximum. The proof requires attainment and establishes it for the market in the paper. |
| [Lemma 9](docs/SOURCE_CLARIFICATIONS.md#lemma-9) | **Corrected result (minor).** The cost formula holds in the two-dimensional model. In higher dimensions the cheapest solution can require negative content, which the model forbids. |
| [Proposition 9](docs/SOURCE_CLARIFICATIONS.md#theorem-2-and-proposition-9) | **Exact under additional assumptions (minor).** The proof needs the score distributions to remain twice continuously differentiable at the endpoints of their supports. |
| [Proposition 10](docs/SOURCE_CLARIFICATIONS.md#proposition-10) | **Formalization gap (minor); additional assumptions (minor).** The separate proof covers two dimensions. Theorem 2 handles higher dimensions for finite mixtures with positive weights and smooth quality distributions. It remains to derive those conditions from the paper’s assumptions. |
| [Lemma 10](docs/SOURCE_CLARIFICATIONS.md#lemma-10) | **Formalization gap (substantive); additional assumptions (minor).** The first-order equations assume differentiability and an interior optimum. The proof in higher dimensions remains open. |
| [Lemma 11](docs/SOURCE_CLARIFICATIONS.md#lemma-11) | **Formalization gap (minor); additional assumptions (very minor).** The proof factors the expression at positive radius. Identifying it as a mixed derivative and treating radius zero remain open. |
| [Lemma 12](docs/SOURCE_CLARIFICATIONS.md#lemma-12) | **Formalization gap (substantive); source clarification.** The slope bound is checked in two dimensions. The derivative is with respect to the first score. The angle only locates the point on the curve. |
| Lemma 13 | **Exact.** |
| [Theorem 4](docs/SOURCE_CLARIFICATIONS.md#theorem-4) | **Corrected result (minor); additional assumptions (very minor); typos (very minor).** For a strictly acute angle, the construction uses equal weights of one half. Equal payoffs require a different distribution constant and a corrected denominator. |

## 5. Remaining Boundaries and Gaps

Corollary 3 leaves out the maximum norm. Lemmas 10 and 12 use two dimensions. Lemma 11 still needs an identification of the mixed derivative.

For [Proposition 10](docs/SOURCE_CLARIFICATIONS.md#proposition-10), the remaining question is whether the paper’s regularity assumptions justify the precise conditions in Theorem 2. Both results allow perpendicular users. In the [infinite-producer model](docs/SOURCE_CLARIFICATIONS.md#infinite-producer-limit), the construction requires a strictly acute angle. Theorem 3’s coordinate display still needs to be related to the constructed directions.

## 6. Additional Assumptions Beyond Paper

The [equality example in Corollary 3](docs/SOURCE_CLARIFICATIONS.md#corollary-3) requires at least two basis users.

[Theorem 2 and Propositions 9 and 10](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit) require twice continuously differentiable score CDFs even at support endpoints. Above the threshold, the proof uses an explicit [mixture of conditional quality laws](MainTheorems.lean#L44388). Lemma 2 excludes score ties.

## 7. Proof-Strategy Deviations

The [proof of Theorem 2](docs/SOURCE_CLARIFICATIONS.md#theorem-2-reduction-to-the-two-user-plane) uses equilibrium conditions to reduce the problem to two dimensions. The reduction does not establish the corresponding calculus results for every possible score pair in higher dimensions.

For [Theorem 1](docs/SOURCE_CLARIFICATIONS.md#single-genre-optimization-and-thresholds), the proof finds a [product maximizer](FiniteDimensionalSourceNorm.lean#L1030) on the full feasible set and shows it gives every user a positive score. This puts it in the domain used in Lemma 8.

## 8. Proof Tricks Worth Reusing

- Keep uniform tie sharing until score-tie nullness justifies a strict-CDF
  expression.
- Normalize only nonzero support directions when a distribution may approach
  zero content.
- Replace an unrestricted ratio optimizer by a positive attained product
  maximizer, then derive the supporting inequality at that maximizer.

## 9. Generalizations, Conjectures, and Extensions

**Potential correction to Lemma 4 (not yet proved in Lean).** For a smooth
production cost $c$ and an interior equilibrium support action $p>0$, the
proposed statement is $\nabla c(p)\in\operatorname{cone}\{u_1,\ldots,u_N\}$,
the set of nonnegative combinations of user vectors. For
$c(p)=\lVert p\rVert_q^\beta$, $q>1$, this becomes
$p^{q-1}\in\operatorname{cone}\{u_1,\ldots,u_N\}$, with powers taken
coordinatewise. This would recover the span assertion for Euclidean costs
($q=2$) and any number of users. This proposal is outside the checked results
above.

## 10. Source Clarifications and Exact Readings

The [source notes](docs/SOURCE_CLARIFICATIONS.md#source-clarifications) distinguish the [genre convention](docs/SOURCE_CLARIFICATIONS.md#one-dimensional-law-and-genre-convention), [optimization conditions](docs/SOURCE_CLARIFICATIONS.md#single-genre-optimization-and-thresholds), [two-user calculations](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit) and [infinite-producer construction](docs/SOURCE_CLARIFICATIONS.md#infinite-producer-limit).

## 11. Paper Issues or Caveats

The [counterexample to Lemma 8](docs/SOURCE_CLARIFICATIONS.md#lemma-8) concerns the unrestricted statement. The paper’s application needs no additional attainment assumption.

## 12. Detailed Formalization Evidence

The [original targets](PaperInterface.lean) and [proofs](ProofInterface.lean) cover the selected statements. For Proposition 10, compare the [planar proof](ProofInterface.lean#L673) with [Theorem 2](ProofInterface.lean#L191) and its [upper regime in any dimension](MainTheorems.lean#L53262).

The [supplement](Supplement.lean) includes the [single-genre criterion](MinimaxSourceBridge.lean#L306), the [support restriction](SupportRestrictionSourceBridge.lean#L115) and the [corrected profit test](FiniteDimensionalSourceNorm.lean#L893). It also [constructs both genres](GeneralInfiniteGenreBridge.lean#L101) and [verifies the corrected Definition 1](InfiniteModelBridge.lean#L78).

## 13. Paper Assumption Provenance

Result-level hypotheses are visible in the interface specifications, and the
prerequisite ledger records the
source models and definitions on which they depend. Conditions already present
in the paper's norm and score-law models are stated as clarifications rather
than additional assumptions.

## 14. Displayed Formula Provenance

The [statement map](audit/paper_statement_map.json) binds each selected result
to its source presentation. The source-fidelity ledger
records the CDF, genre, optimization, score-cost, derivative, profit, and
infinite-producer corrections summarized in the public memo.

## 15. Library Lift Pass

The library semantic ledger selects no
paper prerequisite for a separate reusable-library review. The selected
results rely on repository probability, fixed-point, compactness, and
optimization foundations while retaining the paper-specific market and
equilibrium definitions in this paper.

## 16. DAG Audit

The [diagram](docs/DependencyDAG.pdf) separates the finite-producer phase transition from the infinite-producer construction, which still excludes perpendicular users.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

The [earlier checks](FINAL_CLOSURE_RECEIPT.md) and [review packet](docs/HUMAN_REVIEW_PACKET.pdf) cover the original targets. The additional proofs in Section 12 compile. Their source comparisons remain pending.

## 18. Paper Definitions Checked

The checked definitions cover the finite market, symmetric mixed equilibrium,
quality and nonzero genre, single- and multi-genre regimes, the powered-score
image, product condition and extended-valued threshold, the two-population and
reparameterized equilibrium models, producer payoff, and Definition 1's
finite-genre formulation of the infinite-producer limit. Exact source routes
appear in the [statement map](audit/paper_statement_map.json) and
prerequisite ledger.

## 19. Named Theorem Statements Checked

The table covers Theorems 1–4, Propositions 1–10, Lemmas 1–13, Corollaries 1–7, Claim 1 and Example 1.

## 20. Paper-Facing Statement Validator Ledger

The comparison record covers 36 earlier targets. Section 4 gives the current scope for each group.

## 21. Source-Coverage Audit Ledger

The [statement map](audit/paper_statement_map.json) inventories 47 source
items: 36 selected results and 11 prerequisite model or definition items. The
result and prerequisite comparisons account for this selected inventory; the
historical coverage record predates the gaps described in Sections 4–5.

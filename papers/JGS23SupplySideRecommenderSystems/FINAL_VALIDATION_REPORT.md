# Final Validation Report: Supply-Side Equilibria in Recommender Systems

Updated: 2026-09-09

## 1. Human Verdict

The checked results cover producer equilibria, specialization, and profits on
the domains listed below. Six source-relative formalization gaps remain, as
described in Sections 4–5.

## 2. Closeout Status

- Completion status: formalized, with the source-relative gaps below
- One-sentence recap: The formalization covers finite-market equilibria,
  specialization thresholds, two-user geometry, and the infinite-producer limit.

## 3. Source and Scope

- Paper: Meena Jagadeesan, Nikhil Garg, and Jacob Steinhardt,
  *Supply-Side Equilibria in Recommender Systems*.
- Governing source: [arXiv:2206.13489, version 3](https://arxiv.org/abs/2206.13489v3).
- The comparison uses the numbered statements and supporting displays in that
  version. The [clarification memo](docs/SOURCE_CLARIFICATIONS.md) records each
  material change from the source statement to the formalized statement.

## 4. Researcher Summary of Checked Results

| Paper results | Comparison with the paper |
| --- | --- |
| [Theorem 1](docs/SOURCE_CLARIFICATIONS.md#one-dimensional-law-and-genre-convention) | **Exact.** |
| [Theorem 2 and Proposition 9](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit) | **Exact with source clarification.** The phase transition holds in arbitrary dimension under the stated score-law and conditional radial-law regularity; Section 7 explains the dimension-reduction proof. |
| [Proposition 10](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit) | **Formalization gap.** The checked finite-genre exclusion uses a canonical two-dimensional market; general-user geometry remains unproved. |
| [Definition 1 and Theorem 4](docs/SOURCE_CLARIFICATIONS.md#infinite-producer-limit) | **Exact construction after formula corrections, on a restricted angle domain.** Genre weights and the quality cap are corrected; the checked two-genre construction uses canonical users with a strictly acute angle. |
| [Theorem 3](docs/SOURCE_CLARIFICATIONS.md#infinite-producer-limit) | **Formalization gap.** The checked infinite-producer construction uses canonical strictly acute users; general user geometries and the orthogonal endpoint remain unproved. |
| Propositions 1--3 | **Exact.** |
| [Corollary 1 and Lemma 3](docs/SOURCE_CLARIFICATIONS.md#one-dimensional-law-and-genre-convention) | **Exact after correcting the CDF typo.** |
| [Example 1](docs/SOURCE_CLARIFICATIONS.md#one-dimensional-law-and-genre-convention) | **Exact.** |
| [Lemma 4](docs/SOURCE_CLARIFICATIONS.md#one-dimensional-law-and-genre-convention) | **Positive-score conclusion exact; span assertion corrected.** The positive-score result used by the later argument is proved directly; a source-domain counterexample rules out the printed span assertion. See the [potential generalization](#9-generalizations-conjectures-and-extensions). |
| [Lemmas 1 and 5--8](docs/SOURCE_CLARIFICATIONS.md#single-genre-optimization-and-thresholds) | **Exact with regularity made explicit for the source score sets.** Ratios use positive coordinates and an attained product maximum. Lemma 8's arbitrary-set wording needs a boundedness qualification. |
| [Corollary 2](docs/SOURCE_CLARIFICATIONS.md#single-genre-optimization-and-thresholds) | **Exact.** |
| [Corollary 3](docs/SOURCE_CLARIFICATIONS.md#single-genre-optimization-and-thresholds) | **Formalization gap; dimension clarification.** The threshold is at least $q$, with the stated standard-basis equality for at least two users; the one-user threshold is unbounded. The source's infinity-norm endpoint remains unproved. |
| [Corollary 5](docs/SOURCE_CLARIFICATIONS.md#single-genre-optimization-and-thresholds) | **Exact on the finite-formula domain.** The bound and singleton-equilibrium exclusion hold for $Z=1$ and $1<Z<N$; $Z=N$ uses a separate extended-real convention. |
| [Corollary 4](docs/SOURCE_CLARIFICATIONS.md#single-genre-optimization-and-thresholds) | **Exact.** |
| [Corollary 6](docs/SOURCE_CLARIFICATIONS.md#single-genre-optimization-and-thresholds) | **Exact.** |
| Claim 1 and Proposition 4 | **Exact.** |
| Propositions 5--6, Corollary 7, and Lemma 13 | **Exact.** |
| [Lemma 2](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit) | **Exact with an atomless score-law clarification.** |
| [Lemma 9](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit) | **Exact on equilibrium support; global formula corrected.** The cost formula holds at equilibrium in any dimension, but can fail for other feasible score pairs. |
| [Lemma 10](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit) | **Formalization gap.** The checked first-order calculation is canonical and two-dimensional; its general-dimensional source bridge remains unproved. |
| Lemma 11 | **Formalization gap.** The target factors an algebraic expression but does not prove its equality with the source's induced-cost mixed derivative. |
| [Lemma 12](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit) | **Formalization gap.** The slope inequality is checked in canonical two-dimensional coordinates; its general-dimensional source scope remains unproved. |
| [Propositions 7--8](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit) | **Exact.** |

Theorem 3 is the main-text infinite-producer result; Theorem 4 is its formal
appendix version. Their checked scopes are stated separately above.

## 5. Remaining Boundaries and Gaps

Corollary 3's infinity-norm endpoint is unproved. Lemmas 10 and 12 retain
canonical two-dimensional scope; Lemma 11 lacks the source derivative bridge.
Proposition 10's general-user geometry is unproved. Theorem 3's general-user
and orthogonal-endpoint construction is unproved. Theorem 2's equilibrium
reduction does not by itself establish those standalone claims. The [reduction
in Section 7](#7-proof-strategy-deviations) covers its own phase result.

## 6. Additional Assumptions Beyond Paper

The source norm, score-law, and conditional-law regularity is made explicit in
the [clarification memo](docs/SOURCE_CLARIFICATIONS.md). For Lemma 2, the CDF
equivalence uses atomless score laws. Lemma 10's pointwise identities use a
smooth interior support domain. The table states the separate dimension and
angle restrictions; their necessity for broader results is not claimed.

## 7. Proof-Strategy Deviations

**Theorem 2 (and Proposition 9):** first reduce an arbitrary-dimensional
equilibrium to the canonical two-dimensional model, preserving scores, costs,
and the relevant genre conclusions. Apply Lemmas 9–12 there; this avoids
using Lemma 9's cost formula away from equilibrium in the original space.
The [reduction accounts for every feasible deviation](docs/SOURCE_CLARIFICATIONS.md#theorem-2-reduction-to-the-two-user-plane),
so Theorem 2 retains its arbitrary-dimensional scope and phase threshold.

The single-genre optimization arguments are discussed in
[their source note](docs/SOURCE_CLARIFICATIONS.md#single-genre-optimization-and-thresholds).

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

Genres are normalized at nonzero support points; the zero vector is left
unnormalized. This is the convention for Theorem 1 and Corollary 6, not a
change to their conclusions.

The [source clarification memo](docs/SOURCE_CLARIFICATIONS.md#source-clarifications) is the single
substantive account of the corrected CDF, nonzero genre convention,
optimization domain, threshold endpoints, tie handling, score-cost calculation,
profit interpretation, and infinite-producer construction.
The [one-dimensional formulas and genre convention](docs/SOURCE_CLARIFICATIONS.md#one-dimensional-law-and-genre-convention)
and [two-user formulas and regularity](docs/SOURCE_CLARIFICATIONS.md#two-user-characterization-phase-results-and-profit)
give the result-level details.

## 11. Paper Issues or Caveats

The source corrections and scope limitations are described in Sections 4–5.

## 12. Detailed Formalization Evidence

[PaperInterface.lean](PaperInterface.lean) exposes 36 source-facing result
specifications, and [ProofInterface.lean](ProofInterface.lean) supplies their
checked endpoints. The recorded source-to-Spec and prerequisite ledgers cover
the selected targets and model surface summarized in Sections 4 and 18--21;
their historical judgments predate the source-scope gaps in Sections 4--5.

## 13. Paper Assumption Provenance

Result-level hypotheses are visible in the interface specifications, and the
[prerequisite ledger](FINAL_CLOSURE_RECEIPT.md) records the
source models and definitions on which they depend. Conditions already present
in the paper's norm and score-law models are stated as clarifications rather
than additional assumptions.

## 14. Displayed Formula Provenance

The [statement map](audit/paper_statement_map.json) binds each selected result
to its source presentation. The [source-fidelity ledger](FINAL_CLOSURE_RECEIPT.md)
records the CDF, genre, optimization, score-cost, derivative, profit, and
infinite-producer corrections summarized in the public memo.

## 15. Library Lift Pass

The [library semantic ledger](FINAL_CLOSURE_RECEIPT.md) selects no
paper prerequisite for a separate reusable-library review. The selected
results rely on repository probability, fixed-point, compactness, and
optimization foundations while retaining the paper-specific market and
equilibrium definitions in this paper.

## 16. DAG Audit

[DependencyDAG.tex](docs/DependencyDAG.tex) now presents the numbered paper
models and results, their mathematical dependencies, and the result-level
distinction between exact and corrected source statements. The
[compiled diagram](docs/DependencyDAG.pdf) was visually checked for readable
labels, arrow direction, and node overlap.

## 17. Validation Checks

The refreshed [import-closure receipt](FINAL_CLOSURE_RECEIPT.md),
source-to-Spec review, prerequisite review, and focused proof check record
the historical checked surface. The later source-relative gap assessment is
described in Sections 4–5. The [review packet](docs/HUMAN_REVIEW_PACKET.pdf)
was regenerated and compiled from that surface. The retained report-to-memo
assessment predates this report and is not complete under the current closeout
checks.

## 18. Paper Definitions Checked

The checked definitions cover the finite market, symmetric mixed equilibrium,
quality and nonzero genre, single- and multi-genre regimes, the powered-score
image, product condition and extended-valued threshold, the two-population and
reparameterized equilibrium models, producer payoff, and Definition 1's
finite-genre formulation of the infinite-producer limit. Exact source routes
appear in the [statement map](audit/paper_statement_map.json) and
[prerequisite ledger](FINAL_CLOSURE_RECEIPT.md).

## 19. Named Theorem Statements Checked

The 36 selected results are Propositions 1--10; Theorems 1--4; Lemmas 1--13;
Corollaries 1--7; Claim 1; and Example 1. Section 4 gives the comparison label
for every group, and the [clarification memo](docs/SOURCE_CLARIFICATIONS.md)
states every material difference.

## 20. Paper-Facing Statement Validator Ledger

The [source-to-Spec ledger](FINAL_CLOSURE_RECEIPT.md) contains
historical source-to-Spec comparisons for the 36 selected results. Section 4
gives the current source-relative gap and comparison boundaries.

## 21. Source-Coverage Audit Ledger

The [statement map](audit/paper_statement_map.json) inventories 47 source
items: 36 selected results and 11 prerequisite model or definition items. The
result and prerequisite comparisons account for this selected inventory; the
historical coverage record predates the gaps described in Sections 4–5.

# Final Validation Report: How Many Features Can a Language Model Store Under the Linear Representation Hypothesis?

Updated: 2026-12-27

## 1. Human Verdict

Formalized. Lean proves the three lower bounds in Theorems 3 and 12 and Corollary 13 without assuming Alon’s rank theorem. Only the separate restatement of that cited theorem and Corollary 8 use it as a hypothesis.

## 2. Closeout Status

- Completion status: formalized.
- The result table gives the parameter ranges and identifies the two conditional statements.

## 3. Source and Scope

Garg, Kleinberg, and Peng, [*How Many Features Can a Language Model Store Under the Linear Representation Hypothesis?*](https://arxiv.org/abs/2602.11246), arXiv v1 (2026). Scope includes the named main results and their cited rank-lemma support.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 1 — Compressed sensing](docs/SOURCE_CLARIFICATIONS.md#nondegenerate-parameter-domains) | **Exact with source clarification.** The proof uses $1\le k$ and $2k\le m$. These hold for sufficiently large $m$ in the paper’s intended sparse regime $k=O(\log m)$. |
| Theorem 2 — Upper bound | **Exact.** |
| [Theorem 3 — Lower bound](docs/SOURCE_CLARIFICATIONS.md#nondegenerate-parameter-domains) | **Exact with source clarification.** The lower bound uses $0<\epsilon<1$, $k\ge2$ and $5k^3<\epsilon^2m$. It includes fixed $k$ in this range. [Independent proof](docs/ALON_RANK_COROLLARY_SOURCE_NOTE.md#main-lower-bounds). |
| Lemma 5 — Incoherence of random matrices, and its dimension consequence | **Exact.** |
| [Lemma 7 — Alon’s rank theorem](docs/ALON_RANK_COROLLARY_SOURCE_NOTE.md#lemma-7) | **Formalization gap (substantive).** Lean assumes the cited bound on the rank of a matrix close to the identity. This external result remains unproved. Theorems 3 and 12 and Corollary 13 have direct proofs that do not use it. |
| [Corollary 8 — Rank bound after row scaling](docs/ALON_RANK_COROLLARY_SOURCE_NOTE.md#corollary-8) | **Formalization gap (minor).** The row-scaling step is proved, but the conclusion still depends on the unproved rank bound in Lemma 7. |
| [Proposition 9 — Feature geometry construction](docs/SOURCE_CLARIFICATIONS.md#proposition-9-choosing-the-coherence-scale) | **Exact.** |
| [Proposition 11 — Norm-constrained feature geometry](docs/GEOMETRY2_DENOMINATOR_SOURCE_NOTE.md#proposition-11-normalized-correlation-bound) | **Exact with source clarification.** The printed range $\epsilon>0$ is read as $0<\epsilon<1$ with positive sparsity. Both bounds keep the printed denominator $1-\epsilon$. The unrestricted claim fails at $\epsilon=2$. [Parameter range](docs/SOURCE_CLARIFICATIONS.md#nondegenerate-parameter-domains). |
| [Theorem 12 — Threshold lower bound](docs/THRESHOLD_ACTIVATION_ASYMPTOTIC_SCOPE_MEMO.md#theorem-12) | **Exact.** |
| [Corollary 13 — Activation and bias](docs/THRESHOLD_ACTIVATION_ASYMPTOTIC_SCOPE_MEMO.md#corollary-13) | **Exact.** |

## 5. Remaining Boundaries and Gaps

[Lemma 7](docs/ALON_RANK_COROLLARY_SOURCE_NOTE.md) quotes a rank bound from Alon. Lean assumes that result and derives Corollary 8 by rescaling the rows of a matrix. Neither statement is needed for the three main lower bounds.

## 6. Additional Assumptions Beyond Paper

The [parameter ranges](docs/SOURCE_CLARIFICATIONS.md#nondegenerate-parameter-domains) follow the sparse, small-error interpretation of the paper. Only Lemma 7 and Corollary 8 depend on the cited rank theorem.

## 7. Proof-Strategy Deviations

[Theorem 3](docs/ALON_RANK_COROLLARY_SOURCE_NOTE.md#main-lower-bounds) combines two arguments that avoid the cited rank bound. [Proposition 9](docs/SOURCE_CLARIFICATIONS.md#proposition-9-choosing-the-coherence-scale) uses a smaller coherence parameter to achieve the claimed error without changing the dimension bound.

For [Theorem 12](docs/THRESHOLD_ACTIVATION_ASYMPTOTIC_SCOPE_MEMO.md#theorem-12), the paper’s submatrix can be too small for its rank argument. A second estimate covers the remaining range, proving the result for every $k\ge2$ with $k^2<m$. [Corollary 13](docs/THRESHOLD_ACTIVATION_ASYMPTOTIC_SCOPE_MEMO.md#corollary-13) reduces a monotone activation to a threshold.

## 8. Proof Tricks Worth Reusing

- Sign-split selection handles large negative as well as positive interference.
- Trace/Frobenius rank bounds can cover ranges missed by a submatrix argument.
- A finite Euclidean net and support-count union bound give restricted isometry.

## 9. Generalizations, Conjectures, and Extensions

None. The native proof of the cited rank theorem remains a formalization obligation, as recorded in Section 5.

## 10. Source Clarifications and Exact Readings

- [Proposition 9](docs/SOURCE_CLARIFICATIONS.md#proposition-9-choosing-the-coherence-scale) uses a smaller coherence parameter to obtain the same dimension bound.
- [Proposition 11](docs/GEOMETRY2_DENOMINATOR_SOURCE_NOTE.md#proposition-11-normalized-correlation-bound) uses the small-error range $0<\epsilon<1$. Both correlation bounds have the printed denominator $1-\epsilon$.
- The [parameter note](docs/SOURCE_CLARIFICATIONS.md#nondegenerate-parameter-domains) lists the accuracy and sparsity conventions.

## 11. Paper Issues and Source Notes

Proposition 11’s tolerance-domain qualification is explained in Section 10. The external proof boundary is listed in Section 5.

## 12. Detailed Formalization Evidence

The [lower bound in Theorem 3](SourceMainPointwiseBounds.lean#L314) and the bounds in [Theorem 12](SourceAllSparsityThresholdBounds.lean#L9) and [Corollary 13](SourceAllSparsityThresholdBounds.lean#L22) hold for each allowed pair $(m,k)$. The [feature bound](PaperInterface.lean#L2517) and the [probe bound](PaperInterface.lean#L2543) use the printed denominator in Proposition 11.

## 13. Paper Assumption Provenance

Lemma 7 states the cited Alon rank bound. Corollary 8 uses it after rescaling the rows. The original review matched all three paper-specific prerequisites.

## 14. Displayed Formula Provenance

The earlier estimates used the weaker denominator $(1-\epsilon)^2$. The [pairwise argument](docs/GEOMETRY2_DENOMINATOR_SOURCE_NOTE.md#proposition-11-normalized-correlation-bound) proves the printed denominator $1-\epsilon$ in both parts of Proposition 11.

## 15. Library Lift Pass

The reusable results cover finite Euclidean nets, concentration bounds, compressed sensing, rank normalization and trace inequalities. The original review recorded 19 direct matches and two matches to corrected targets.

## 16. DAG Audit

The [dependency diagram](docs/DependencyDAG.pdf) separates the two conditional rank statements from Theorems 3 and 12 and Corollary 13.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

The current paper interface has been checked against the public Lean dependencies. It includes the two printed denominators in Proposition 11 and the explicit Alon hypothesis in Lemma 7 and Corollary 8.

## 18. Paper Definitions Checked

The [statement map](audit/paper_statement_map.json) covers linear compressed-sensing dimension, linear recovery and incoherence.

## 19. Named Theorem Statements Checked

Section 4 lists the numbered results. The two statements conditional on the cited rank bound are Lemma 7 and Corollary 8.

## 20. Paper-Facing Statement Validator Ledger

The [historical closure receipt](FINAL_CLOSURE_RECEIPT.md) and [human review packet](docs/HUMAN_REVIEW_PACKET.pdf) cover the older bounds. Section 12 links the proofs of the current bounds.

## 21. Source-Coverage Audit Ledger

The [statement map](audit/paper_statement_map.json) contains 15 entries. The original review covered 11 directly, two through earlier corrected statements and two as supporting material.

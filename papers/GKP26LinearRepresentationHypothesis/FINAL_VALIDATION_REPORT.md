# Final Validation Report: How Many Features Can a Language Model Store Under the Linear Representation Hypothesis?

Updated: 2026-11-07

## 1. Human Verdict

Formalized. The cited Alon rank theorem remains an unproved external hypothesis for its Lean restatement and Corollary 8. The checked lower-bound, threshold, and activation endpoints do not use it; their source-scope comparisons remain pending.

## 2. Closeout Status

- Completion status: formalized, with the cited Alon-lemma limitation disclosed.
- The development covers compressed sensing, incoherence, and capacity bounds, with the remaining proof boundaries below; human review is pending.

## 3. Source and Scope

Garg, Kleinberg, and Peng, [*How Many Features Can a Language Model Store Under the Linear Representation Hypothesis?*](https://arxiv.org/abs/2602.11246), arXiv v1 (2026). Scope includes the named main results and their cited rank-lemma support.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 1 — Compressed sensing](docs/SOURCE_CLARIFICATIONS.md#nondegenerate-parameter-domains) | **Exact with source clarification.** The finite construction covers the paper’s intended $k=O(\log m)$ regime. |
| Theorem 2 — Upper bound | **Exact.** |
| [Theorem 3 — Lower bound](docs/ALON_RANK_COROLLARY_SOURCE_NOTE.md) | **Comparison pending.** The Lean endpoint is checked for $0<\epsilon<1$ without the cited Alon hypothesis; its asymptotic source scope remains under review. |
| Lemma 5 — Incoherence of random matrices, and its dimension consequence | **Exact.** |
| [Lemma 7 — Alon’s rank theorem](docs/ALON_RANK_COROLLARY_SOURCE_NOTE.md) | **Cited external theorem; an explicit hypothesis in Lean.** |
| [Corollary 8 — Rank bound after row scaling](docs/ALON_RANK_COROLLARY_SOURCE_NOTE.md) | **Exact conditional on Lemma 7.** |
| [Proposition 9 — Feature geometry construction](docs/SOURCE_CLARIFICATIONS.md#proposition-9-choosing-the-coherence-scale) | **Exact.** |
| [Proposition 11 — Norm-constrained feature geometry](docs/GEOMETRY2_DENOMINATOR_SOURCE_NOTE.md) | **Very minor source-domain qualification; comparison pending.** The printed denominator is proved for $1\le k$, $0<\epsilon<1$, and $\gamma\ge1$. The unrestricted printed tolerance has a checked counterexample. |
| [Theorem 12 — Threshold lower bound](docs/THRESHOLD_ACTIVATION_ASYMPTOTIC_SCOPE_MEMO.md) | **Comparison pending.** The checked endpoint does not use the cited Alon hypothesis; the asymptotic source scope remains under review. |
| [Corollary 13 — Activation and bias](docs/THRESHOLD_ACTIVATION_ASYMPTOTIC_SCOPE_MEMO.md) | **Comparison pending.** The checked endpoint does not use the cited Alon hypothesis; the asymptotic source scope remains under review. |

Theorem 3 retains its displayed lower restriction on $\epsilon$; the notes explain the nontrivial accuracy range and Proposition 11’s separate tolerance-domain qualification.

## 5. Remaining Boundaries and Gaps

[Lemma 7](docs/ALON_RANK_COROLLARY_SOURCE_NOTE.md), the cited Alon rank theorem, has not been proved in this Lean development. Corollary 8 and the separate restatement use it as an external assumption. The checked endpoints for Theorem 3, Theorem 12, and Corollary 13 do not; their source-scope comparisons remain pending.

## 6. Additional Assumptions Beyond Paper

The source-compatible accuracy conventions are explained in the [parameter-domain note](docs/SOURCE_CLARIFICATIONS.md#nondegenerate-parameter-domains).

## 7. Proof-Strategy Deviations

[Theorem 12 and Corollary 13](docs/THRESHOLD_ACTIVATION_ASYMPTOTIC_SCOPE_MEMO.md): use a symmetric-power submatrix argument and $k^2\leq42d$ from a trace/Frobenius bound on the intermediate range. The checked asymptotic filter’s correspondence to the source remains under review.

## 8. Proof Tricks Worth Reusing

- Sign-split selection handles large negative as well as positive interference.
- Trace/Frobenius rank bounds can cover ranges missed by a submatrix argument.
- A finite Euclidean net and support-count union bound give restricted isometry.

## 9. Generalizations, Conjectures, and Extensions

None. The native proof of the cited rank theorem remains a formalization obligation, as recorded in Section 5.

## 10. Source Clarifications and Exact Readings

- [Proposition 9](docs/SOURCE_CLARIFICATIONS.md#proposition-9-choosing-the-coherence-scale): a smaller auxiliary coherence scale establishes the stated construction.
- [Proposition 11](docs/GEOMETRY2_DENOMINATOR_SOURCE_NOTE.md): the printed denominator holds on the checked $0<\epsilon<1$ range. The unrestricted tolerance has a separate counterexample; the intended small-error range is a very minor wording qualification.
- [Parameter domains](docs/SOURCE_CLARIFICATIONS.md#nondegenerate-parameter-domains): the accuracy range and intended sparse regime for compressed sensing.

## 11. Paper Issues and Source Notes

Proposition 11’s tolerance-domain qualification is explained in Section 10. The external proof boundary is listed in Section 5.

## 12. Detailed Formalization Evidence

The source-facing interface presents each of the 11 selected paper claims once
as a transparent semantic target. The cited Alon rank theorem is an explicit
hypothesis of its separate restatement and scaling corollary. The corollary and
paper-local reductions from that hypothesis are checked Lean derivations. The
[final closure receipt](FINAL_CLOSURE_RECEIPT.md) records the partial
obligation graph.

## 13. Paper Assumption Provenance

The [assumption ledger](FINAL_CLOSURE_RECEIPT.md) classifies the cited
Alon normalized-rank theorem as a partial proof boundary, matching Section 5.
The historical [prerequisite ledger](FINAL_CLOSURE_RECEIPT.md) records matches for the three paper-local semantic prerequisites. No other
standalone paper-facing assumption is listed.

## 14. Displayed Formula Provenance

The [statement map](audit/paper_statement_map.json) routes the compressed
sensing, incoherence, geometry, rank, threshold, and activation formulas. The
historical [source-to-Spec ledger](FINAL_CLOSURE_RECEIPT.md) records the older weaker denominator targets. The newer printed-denominator proof is in the [source note](docs/GEOMETRY2_DENOMINATOR_SOURCE_NOTE.md); its source comparison remains pending. The
threshold and activation calculations are documented in the
[asymptotic-scope memo](docs/THRESHOLD_ACTIVATION_ASYMPTOTIC_SCOPE_MEMO.md).

## 15. Library Lift Pass

Reusable components include finite Euclidean nets, concentration bounds,
finite compressed-sensing recovery, rank normalization, and trace/Frobenius
rank inequalities. The [library ledger](FINAL_CLOSURE_RECEIPT.md)
records 19 direct matches and two corrected-target matches. A native
proof of the normalized Alon theorem remains future work.

## 16. DAG Audit

The [dependency DAG](docs/DependencyDAG.pdf) separates the cited rank theorem from the checked lower, threshold, and activation endpoints. Their source-scope comparisons remain pending. Its
[TeX source](docs/DependencyDAG.tex) and rendered PDF were inspected for
readability, arrow direction, and overlap.

## 17. Validation Checks

The [focused-build receipt](FINAL_CLOSURE_RECEIPT.md) records the earlier paper build. The current paper interface, including the printed-denominator targets and the explicit Alon hypothesis, has been checked against the public Lean dependencies.

## 18. Paper Definitions Checked

The checked source definitions are linear compressed-sensing dimension,
the linear recovery condition, and incoherence. Their paper-local and
reusable mathematical prerequisites are recorded in the
[statement map](audit/paper_statement_map.json),
[prerequisite ledger](FINAL_CLOSURE_RECEIPT.md), and
[library ledger](FINAL_CLOSURE_RECEIPT.md).

## 19. Named Theorem Statements Checked

The 11 selected targets cover the compressed-sensing construction, random
incoherence, the upper and lower bounds, Propositions 9 and 11, the
threshold theorem, the activation/bias corollary, and the cited-rank reduction
summarized in Section 4. The cited rank-theorem restatement remains conditional as described in Section 5; source-scope comparisons for the three lower-bound endpoints remain pending.

## 20. Paper-Facing Statement Validator Ledger

The [source-to-Spec ledger](FINAL_CLOSURE_RECEIPT.md) contains
11 historical judgments: nine matches and two corrected-target matches
for the older weaker Proposition 11 targets. The comparison with Proposition 11’s printed denominator remains under review. The [human-review packet](docs/HUMAN_REVIEW_PACKET.pdf) displays the historically reviewed weaker targets and identifies the newer printed-denominator proof. The [source audit](docs/AGENT_SOURCE_AUDIT.md) also predates those targets; use the current Proposition 11 source note for the new proof. [status.json](status.json) separately records that
human review remains 0 of 11 rows.

## 21. Source-Coverage Audit Ledger

The historical [coverage ledger](FINAL_CLOSURE_RECEIPT.md) contains 15 items: 11
covered, two support-only, and two covered by the older corrected targets. It does not adopt the new target comparisons. The
[statement map](audit/paper_statement_map.json) supplies the complete source
inventory and route assignments.

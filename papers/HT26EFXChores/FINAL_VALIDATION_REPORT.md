# Final Validation Report: EFX for Additive Chores: Nonexistence, Pareto Incompatibility, and Bi-Valued Existence

## 1. Human Verdict

When four people divide indivisible chores, they can always find an EFX allocation if each chore has one of two possible costs. With three possible costs, such an allocation can fail to exist.

An allocation is *envy-free up to any chore* (EFX) if each person, after removing any one chore from their own bundle, considers what remains no more costly than anyone else’s bundle. Even when EFX is possible, every EFX allocation can leave room to help someone without hurting anyone else.

## 2. Closeout Status

- Completion status: Formalized.

Lean proves all 18 selected results. Human review covers 3 of 18.

## 3. Source and Scope

Wentao He and Biaoshuai Tao, [*EFX for Additive Chores: Nonexistence, Pareto Incompatibility, and Bi-Valued Existence*](https://arxiv.org/abs/2606.08872v2), arXiv version 2, July 9, 2026.

- **Theorem 1.** For every group size $n \ge 4$, there is an example with three possible costs and no EFX allocation.
- **Theorem 2.** For every $n \ge 4$ and $r > \lceil n/2\rceil+1$, there is an example with costs $1$ and $r$ where EFX is possible but incompatible with Pareto optimality.
- **Theorem 3.** With four people and two possible costs, an EFX allocation always exists.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| Theorem 1 | **Exact.** |
| Theorem 2 | **Exact.** |
| Theorem 3 | **Exact.** |
| Proposition 1 | **Exact.** |
| Proposition 2 | **Exact.** |
| Proposition 3 | **Exact.** |
| Proposition 4 | **Exact.** |
| Lemma 1 | **Exact.** |
| Lemma 2 | **Exact.** |
| Lemma 3 | **Exact.** |
| Lemma 4 | **Exact.** |
| Lemma 5 | **Exact.** |
| Lemma 6 | **Exact.** |
| Lemma 7 | **Exact.** |
| Remark 3 | **Exact.** |
| EFX construction | **Exact.** |
| Proposition 5 | **Exact.** |
| Proposition 6 | **Exact.** |

## 5. Remaining Boundaries and Gaps

All selected statements are proved. Theorem 3 leaves open the corresponding existence question for five or more people.

## 6. Additional Assumptions Beyond Paper

None.

## 7. Proof-Strategy Deviations

No proof corrections are recorded.

## 8. Proof Structure Worth Reusing

For Theorem 3, draw an edge between two people for every chore that costs little to exactly those two. Giving the chore to one endpoint amounts to choosing a direction for that edge. A balanced choice of directions helps divide these chores fairly.

The proof combines that allocation with one for chores that cost little to at most one person. It then adds chores that cost little to at least three people, one at a time, preserving EFX.

## 9. Generalizations, Conjectures, and Extensions

Remark 3 extends the last insertion step to any number of people when each remaining chore has high cost for at most one person.

## 10. Source Clarifications and Exact Readings

All 18 statements match the selected version directly.

## 11. Paper Issues or Caveats

None identified for the selected statements.

## 12. Detailed Formalization Evidence

[Lean statements](PaperInterface.lean) and [proofs](ProofInterface.lean) cover the three theorems, their supporting results, and the explicit EFX allocation used in Theorem 2.

## 13. Paper Assumption Provenance

The model has finitely many chores and nonnegative costs. Each person’s cost for a bundle is the sum of their costs for its chores.

## 14. Displayed Formula Provenance

The EFX test uses the same person’s costs to compare both bundles. Only that person’s own bundle loses a chore in the comparison.

## 15. Library Lift Pass

The proofs use the library’s definitions of envy-freeness, EFX and Pareto optimality for chores.

## 16. DAG Audit

In Theorem 2, the explicit construction shows that EFX is feasible. Propositions 3 and 4 constrain the costs in any EFX allocation, allowing the authors to exhibit a Pareto improvement.

## 17. Validation Checks

Build with `lake build HT26EFXChores`.

## 18. Paper Definitions Checked

The six definitions cover envy-freeness, EFX, Pareto optimality, canonical allocations, short and long labels, and super-canonical allocations.

## 19. Named Theorem Statements Checked

Theorems 1–3, Propositions 1–6, Lemmas 1–7 and Remark 3. Propositions 5 and 6 appear in Appendix A.

## 20. Paper-Facing Statement Validator Ledger

| Result | Lean |
| --- | --- |
| Theorem 1 | [Statement](PaperInterface.lean#L72) · [Proof](ProofInterface.lean#L22) |
| Theorem 2 | [Statement](PaperInterface.lean#L131) · [Proof](ProofInterface.lean#L48) |
| Theorem 3 | [Statement](PaperInterface.lean#L215) · [Proof](ProofInterface.lean#L77) |
| Proposition 1 | [Statement](PaperInterface.lean#L95) · [Proof](ProofInterface.lean#L34) |
| Proposition 2 | [Statement](PaperInterface.lean#L113) · [Proof](ProofInterface.lean#L40) |
| Proposition 3 | [Statement](PaperInterface.lean#L179) · [Proof](ProofInterface.lean#L64) |
| Proposition 4 | [Statement](PaperInterface.lean#L197) · [Proof](ProofInterface.lean#L69) |
| Lemma 1 | [Statement](PaperInterface.lean#L238) · [Proof](ProofInterface.lean#L85) |
| Lemma 2 | [Statement](PaperInterface.lean#L302) · [Proof](ProofInterface.lean#L105) |
| Lemma 3 | [Statement](PaperInterface.lean#L360) · [Proof](ProofInterface.lean#L134) |
| Lemma 4 | [Statement](PaperInterface.lean#L380) · [Proof](ProofInterface.lean#L150) |
| Lemma 5 | [Statement](PaperInterface.lean#L416) · [Proof](ProofInterface.lean#L156) |
| Lemma 6 | [Statement](PaperInterface.lean#L436) · [Proof](ProofInterface.lean#L163) |
| Lemma 7 | [Statement](PaperInterface.lean#L552) · [Proof](ProofInterface.lean#L182) |
| Remark 3 | [Statement](PaperInterface.lean#L255) · [Proof](ProofInterface.lean#L91) |
| EFX construction | [Statement](PaperInterface.lean#L151) · [Proof](ProofInterface.lean#L58) |
| Proposition 5 | [Statement](PaperInterface.lean#L572) · [Proof](ProofInterface.lean#L193) |
| Proposition 6 | [Statement](PaperInterface.lean#L592) · [Proof](ProofInterface.lean#L204) |

## 21. Source-Coverage Audit Ledger

The source inventory has six definitions and 18 results. Sixteen results appear in the main text, including the unnumbered EFX construction in Theorem 2. The other two are in Appendix A.

# Final Validation Report: Axioms for Learning from Pairwise Comparisons

## 1. Summary

For the paper’s finite pairwise comparison model, maximum likelihood rankings satisfy Pareto efficiency and monotonicity. The paper also gives counterexamples to majority consistency and separability. All ten selected statements match their Lean formalizations.

## 2. Status

Formalized. Human review covers 0/10 selected items.

## 3. Source and scope

[Axioms for Learning from Pairwise Comparisons](https://proceedings.neurips.cc/paper_files/paper/2020/hash/cdaa9b682e10c291d3bbadca4c96f5de-Abstract.html) · Ritesh Noothigattu, Dominik Peters, and Ariel D. Procaccia (NeurIPS, 2020).

The source combines the proceedings paper and official supplement.

## 4. Checked results

<!-- BEGIN RESULT CLASSIFICATION -->
| Result | Comparison with the paper |
| --- | --- |
| Lemma 2.1 | **Exact.** |
| Lemma 2.2 | **Exact.** |
| Lemma 2.3 | **Exact.** |
| Lemma 2.4 | **Exact.** |
| Theorem 3.2 | **Exact.** |
| Theorem 4.2 | **Exact.** |
| Theorem 5.3 | **Exact.** |
| Theorem 6.3 | **Exact.** |
| Claim A.1 | **Exact.** |
| Claim C.1 | **Exact.** |
<!-- END RESULT CLASSIFICATION -->

## 5. Remaining Boundaries and Gaps

None within the selected scope.

## 6. Additional Assumptions Beyond Paper

None.

## 7. Proofs

The counterexample proofs replace continuity of the maximizer with a compact likelihood gap and an exact rational perturbation that preserves the strict score reversal. [Proof details](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#counterexample-proofs-for-theorems-53-and-63). The whole-proof strategy has not been reviewed.

## 8. Proof Tricks Worth Reusing

For monotonicity, finite concavity inequalities control likelihood increments in the source block-partition argument; count transposition and score negation give the loser inequality. [Details](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#finite-concavity-proof-for-monotonicity).

## 9. Generalizations, Conjectures, and Extensions

None.

## 10. Source conventions

In the source symmetric CDF-like model, strict increase and log-concavity imply ordinary differentiability. The [source memo](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#differentiability-under-the-source-link-assumptions) gives the argument. This is written mathematics; no separate Lean theorem is recorded for this implication.

Lemma 2.3 uses the source distinct-pair count domain. The [model clarification](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#lemma-23-distinct-alternatives) explains the zero diagonal and fixed-reference normalization.

## 11. Paper Issues or Caveats

None.

## 12. Lean statements and proofs

[PaperInterface.lean](PaperInterface.lean) supplies source-facing propositions for the ten results and four numbered axiom definitions. [ProofInterface.lean](ProofInterface.lean) supplies the ten result proof endpoints. The acquired roster also contains a supporting monotonicity endpoint.

## 13. Paper Assumption Provenance

The selected proof endpoints have axiom closure `Classical.choice`, `Quot.sound` and `propext`. Their mathematical hypotheses are the source finite-count/CDF model and each result’s printed analytic conditions.

## 14. Displayed Formula Provenance

The likelihood, perfect-fit inverse, score norm, graph conditions and axiom formulas follow Section 2 and Definitions 3.1, 4.1, 5.1 and 6.1. The source weak orders in Pareto efficiency and majority consistency and the strict order in separability are preserved.

## 15. Library Lift Pass

Reusable components include finite pairwise counts, graph reachability, CDF-like links, normalized likelihood maximization, inverse-image distances, finite concavity inequalities and score-order perturbation arguments. Paper numbering remains in the paper namespace.

## 16. Dependencies

The monotonicity result uses the likelihood increment comparison described in Section 8.

## 17. Build

Build with `lake build NoothigattuEtAl2020PairwiseComparisons`. See [Lean statements](PaperInterface.lean) and [proofs](ProofInterface.lean).

## 18. Paper Definitions Checked

The governing definitions are the pairwise-count/CDF likelihood and normalized maximum likelihood estimate, Definition 3.1 Pareto efficiency, Definition 4.1 monotonicity, Definition 5.1 pairwise majority consistency, and Definition 6.1 separability.

## 19. Named Theorem Statements Checked

Lemmas 2.1–2.4 give existence, one-neighbor perfect fit, a sup-norm bound, and strict concavity/uniqueness. Theorems 3.2 and 4.2 give Pareto efficiency and monotonicity. Theorems 5.3 and 6.3 give violations of majority consistency and separability. Claims A.1 and C.1 give the coin-flip likelihood and crossed-product facts.

## 20. Statement comparisons

| Source item | Lean target | Proof declaration |
| --- | --- | --- |
| `claimA_1` | `claimA1_coin_flip_likelihoodSpec` | `claimA1_coin_flip_likelihood_proof` |
| `claimC_1` | `claimC1_strict_crossed_productSpec` | `claimC1_strict_crossed_product_proof` |
| `lemma2_1` | `lemma2_1_mle_existsSpec` | `lemma2_1_mle_exists_proof` |
| `lemma2_2` | `lemma2_2_one_neighbor_perfect_fitSpec` | `lemma2_2_one_neighbor_perfect_fit_proof` |
| `lemma2_3` | `lemma2_3_mle_supNorm_boundSpec` | `lemma2_3_mle_supNorm_bound_proof` |
| `lemma2_4` | `lemma2_4_strictConcavity_and_unique_mleSpec` | `lemma2_4_strictConcavity_and_unique_mle_proof` |
| `theorem3_2` | `theorem3_2_mle_satisfies_pareto_efficiencySpec` | `theorem3_2_mle_satisfies_pareto_efficiency_proof` |
| `theorem4_2` | `theorem4_2_mle_satisfies_monotonicitySpec` | `theorem4_2_mle_satisfies_monotonicity_proof` |
| `theorem5_3` | `theorem5_3_mle_violates_pairwise_majority_consistencySpec` | `theorem5_3_mle_violates_pairwise_majority_consistency_proof` |
| `theorem6_3` | `theorem6_3_mle_violates_separabilitySpec` | `theorem6_3_mle_violates_separability_proof` |

## 21. Coverage

The acquired roster has eleven theorem candidates: ten selected source endpoints and one supporting monotonicity endpoint excluded from separate supplementary theorem credit. The four numbered definitions provide governing semantic context and are not extra result counts.

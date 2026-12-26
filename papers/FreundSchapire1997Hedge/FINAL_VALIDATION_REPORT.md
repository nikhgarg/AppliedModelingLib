# Final Validation Report: A Decision-Theoretic Generalization of On-Line Learning and an Application to Boosting

## 1. Summary

The fourteen selected targets have seven Exact comparisons and seven Exact with source clarification. The clarifications concern unspecified endpoint executions in the displayed algorithms.

## 2. Status

Formalized. Human review covers 0/14 selected items.

## 3. Source and scope

[A Decision-Theoretic Generalization of On-Line Learning and an Application to Boosting](https://doi.org/10.1006/jcss.1997.1504) · Yoav Freund and Robert E. Schapire (Journal of Computer and System Sciences 55(1):119–139, 1997).

The fourteen direct targets are Lemmas 1 and 4, Theorems 2, 3, 5, 6 and 8–12, and Equations (21)–(23). Theorems 7 and 13 are attributed to earlier work.

## 4. Checked results

Each row names one selected source target.

<!-- BEGIN RESULT CLASSIFICATION -->
| Result | Comparison with the paper |
| --- | --- |
| [Lemma 1](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#lemma-1-and-theorem-2-the-hedge-parameter-endpoints) | **Exact with source clarification.** Uses 0<beta≤1 for the normalized Hedge execution; the printed beta=0 execution remains unspecified. |
| [Theorem 2](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#lemma-1-and-theorem-2-the-hedge-parameter-endpoints) | **Exact.** |
| Theorem 3 | **Exact.** |
| [Lemma 4](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#lemma-4-and-theorem-5-tuning-domains-and-closed-formulas) | **Exact.** |
| [Theorem 5](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#lemma-4-and-theorem-5-tuning-domains-and-closed-formulas) | **Exact.** |
| [Theorem 6](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#theorem-6-and-equations-2122-endpoint-executions) | **Exact with source clarification.** Uses 0<epsilon_t<1; the source’s closed-error promise has no supplied endpoint execution convention. |
| [Equation (21)](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#theorem-6-and-equations-2122-endpoint-executions) | **Exact with source clarification.** Uses interior executions for the source bound chain; no final-hypothesis rule is supplied for its closed-error endpoints. |
| [Equation (22)](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#theorem-6-and-equations-2122-endpoint-executions) | **Exact with source clarification.** Uses -1/2<gamma<1/2 for the executable uniform-error bound; its closed-error endpoint prediction rule is unspecified. |
| Equation (23) | **Exact.** |
| Theorem 8 | **Exact.** |
| Theorem 9 | **Exact.** |
| [Theorem 10](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#theorems-1012-endpoints-in-the-variant-algorithms) | **Exact with source clarification.** Uses positive errors; Figure 3 leaves the zero-error return/voting convention unspecified. |
| [Theorem 11](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#theorems-1012-endpoints-in-the-variant-algorithms) | **Exact with source clarification.** Uses interior pseudo-losses; the source supplies no classifier/continuation convention at pseudo-loss 0 or 1. |
| [Theorem 12](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md#theorems-1012-endpoints-in-the-variant-algorithms) | **Exact with source clarification.** Uses positive reduced errors; Figure 5 leaves the zero-error weighted-median return convention unspecified. |
<!-- END RESULT CLASSIFICATION -->

## 5. Remaining Boundaries and Gaps

The checked algorithm executions use the domains described in the [formula-domain memo](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md). The source does not specify the closed-error endpoint return conventions. General endpoint executions are not established here.

## 6. Additional Assumptions Beyond Paper

None.

## 7. Proofs

Full proof-strategy fidelity is unreviewed.

## 8. Proof Techniques Worth Reusing

- Extended-real comparator bounds retain zero-prior strategies.
- Finite allocation-game constructions give the two-constant tradeoff.
- Probability-mixture identities preserve general decision and outcome spaces.
- Recursive admissibility records expose execution domains.
- Binary-KL identities connect exact products, exponential rates and integer iteration bounds.

## 9. Generalizations and Library Contributions

Reusable library statements cover Hedge weight evolution and comparator bounds, probability mixtures and expected losses, the boosting variants, binary-KL conversions and finite-trace VC dimension. These are library contributions rather than extra source-result rows.

## 10. Source conventions

The [formula-domain memo](docs/SOURCE_FORMULA_DOMAINS_AND_THEOREM9_CORRECTION.md) explains the endpoint executions for Lemma 1, Theorem 6, Equations (21)–(22) and Theorems 10–12. It also records ordinary formula domains and Lemma 4's stronger closed branch. Necessity of excluding endpoints from every extension of the mathematical guarantees is not established.

## 11. Paper Issues or Caveats

The source leaves the endpoint return conventions in Figures 1–5 unspecified. Their exact effect on the checked execution domains is described in the memo.

## 12. Lean statements and proofs

[PaperInterface.lean](PaperInterface.lean) supplies the fourteen transparent source-facing targets; [ProofInterface.lean](ProofInterface.lean) supplies their checked proof endpoints. The fourteen direct targets are Lemmas 1 and 4, Theorems 2, 3, 5, 6 and 8–12, and Equations (21)–(23).

## 13. Paper Assumption Provenance

The game and algorithm structures expose their distribution, loss and domain conditions. Twenty explicitly source-mapped reusable declarations have source/model judgments in the library ledger.

## 14. Displayed Formula Provenance

The statement map binds the potential, comparator, tuning, boosting, KL and VC formulas to their source passages. Equations (21)–(23) are displayed-formula targets rather than additional named theorems.

## 15. Library Lift Pass

Reusable models and inequalities reside in the shared library. Source-specific numbering and final theorem composition remain paper-local.

## 16. Dependencies

The bound in Theorem 6 enters the chain of Equations (21)–(23).

## 17. Build

Build with `lake build FreundSchapire1997Hedge`. See [Lean statements](PaperInterface.lean) and [proofs](ProofInterface.lean).

## 18. Paper Definitions Checked

Checked definitions include Hedge weights and mixture loss, the decision-prediction model, AdaBoost and its M1/M2/regression variants, binary-KL quantities, weighted thresholds and finite-trace VC dimension.

## 19. Named Theorem Statements Checked

Lemmas 1 and 4 and Theorems 2–3 bound Hedge’s loss and the tradeoff between the two constants in the bound. Theorem 5 compares decision prediction with the best expert. Theorem 6 bounds AdaBoost training error, and Equations (21)–(23) convert the error bound into a sufficient number of rounds. Theorems 8 and 9 bound VC dimension and soft-vote error. Theorems 10–12 cover the multiclass and regression variants.

## 20. Statement comparisons

| Source item | Lean target | Proof declaration |
| --- | --- | --- |
| `equation21_adaboost_binary_kl` | `equation21_adaBoost_binaryKLSpec` | `equation21_adaBoost_binaryKL` |
| `equation22_adaboost_uniform_edge` | `equation22_adaBoost_uniform_edgeSpec` | `equation22_adaBoost_uniform_edge` |
| `equation23_adaboost_iteration_budget` | `equation23_adaBoost_quadratic_iterationsSpec` | `equation23_adaBoost_quadratic_iterations` |
| `lemma1_weight_potential` | `lemma1_finite_weight_potentialSpec` | `lemma1_finite_weight_potential` |
| `lemma4_learning_rate_bound` | `lemma4_learning_rate_boundSpec` | `lemma4_learning_rate_bound` |
| `theorem10_adaboost_m1_error` | `theorem10_adaBoostM1_errorSpec` | `theorem10_adaBoostM1_error` |
| `theorem11_adaboost_m2_error` | `theorem11_adaBoostM2_errorSpec` | `theorem11_adaBoostM2_error` |
| `theorem12_adaboost_r_error` | `theorem12_adaBoostR_errorSpec` | `theorem12_adaBoostR_error` |
| `theorem2_hedge_comparator_bounds` | `theorem2_hedge_comparator_boundsSpec` | `theorem2_hedge_comparator_bounds` |
| `theorem3_global_allocation_lower_tradeoff` | `theorem3_global_allocation_lower_tradeoffSpec` | `theorem3_global_allocation_lower_tradeoff_checked` |
| `theorem5_decision_prediction_general` | `theorem5_decision_prediction_generalSpec` | `theorem5_decision_prediction_general` |
| `theorem6_adaboost_error` | `theorem6_adaBoost_finiteSpec` | `theorem6_adaBoost_finite` |
| `theorem8_weighted_threshold_vc` | `theorem8_weighted_threshold_vcSpec` | `theorem8_weighted_threshold_vc` |
| `theorem9_soft_adaboost_error` | `theorem9_soft_adaBoost_errorSpec` | `theorem9_soft_adaBoost_error` |

## 21. Coverage

The source inventory contains fourteen direct targets and two source-attributed support presentations. Figures and model prose supply context; they do not add result rows.

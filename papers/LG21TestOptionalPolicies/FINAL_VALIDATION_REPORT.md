# Final Validation Report: Test-optional Policies: Overcoming Strategic Behavior and Informational Gaps

Updated: 2026-12-27

## 1. Human Verdict

When the school cannot see who has access to testing, every equilibrium that meets the local entry condition violates all three fairness criteria. This holds under either reporting rule. When the school can see access, resampling achieves observable and demographic fairness. Theorem 3.2 is proved for a narrower class of estimates.

## 2. Closeout Status

- Completion status: formalized.
- Scope: fifteen selected theoretical claims.
- Human review: no annotations recorded.

## 3. Source and Scope

- Paper: *Test-optional Policies: Overcoming Strategic Behavior and Informational Gaps* (Liu and Garg, EAAMO 2021).
- Source version: [arXiv:2107.08922v1](https://arxiv.org/abs/2107.08922v1), July 19, 2021.
- Normal scope: named theoretical results and independently stated claim-level conditions they use. Simulations, examples, figures, proof narration, and standalone explanatory prose remain outside that scope.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 3.1](docs/SOURCE_CLARIFICATIONS.md#equilibrium-timing-population-laws-and-active-branches) | **Exact with source clarification.** The equilibrium rules out profitable local entry by a group of positive probability after the school updates its estimates. **Proof corrections.** Count students who withhold scores (very minor) and use the Gaussian tails to establish continuity and the endpoint signs (minor). [Proof corrections](docs/SOURCE_CLARIFICATIONS.md#theorem-31-nonreport-mixture-and-fixed-point). |
| [Theorem 3.2](docs/SOURCE_CLARIFICATIONS.md#theorem-32-policy-scope-and-operational-blankness) | **Formalization gap (substantive).** Lean checks deterministic estimates for reported scores and compares them only on inputs that occur in equilibrium. Randomized estimates and the appendix claim that the no-testing equilibrium is unique remain open. [Fairness condition](docs/SOURCE_CLARIFICATIONS.md#appendix-summary-of-theorem-32). |
| [Lemma 4.1](docs/SOURCE_CLARIFICATIONS.md#voluntary-participation) | **Exact with source clarification.** Among groups that can sustain participation once the school updates its estimates, the model takes a maximal group. Almost every student with access then tests and reports. **Proof correction (very minor).** To find the score cutoff, subtract the intercept and divide by the positive slope. [Cutoff calculation](docs/SOURCE_CLARIFICATIONS.md#lemma-41-and-proposition-43-calculations); [Access and skill](docs/SOURCE_CLARIFICATIONS.md#who-has-access). |
| [Proposition 4.2](docs/SOURCE_CLARIFICATIONS.md#proposition-42) | **Exact with source clarification.** With the same underlying skill and background distributions in both groups, the score changes the estimate for students with access. Latent-skill fairness fails. [Participation rule](docs/SOURCE_CLARIFICATIONS.md#voluntary-participation); [Access and skill](docs/SOURCE_CLARIFICATIONS.md#who-has-access). |
| [Proposition 4.3](docs/SOURCE_CLARIFICATIONS.md#lemma-41-and-proposition-43-calculations) | **Exact with source clarification.** The groups have the same underlying populations. Observable and demographic fairness fail. **Proof correction (minor).** Different conditional distributions may average to the same distribution. The proof compares population variances. [Participation rule](docs/SOURCE_CLARIFICATIONS.md#voluntary-participation); [Access and skill](docs/SOURCE_CLARIFICATIONS.md#who-has-access). |
| [Theorem 4.4](docs/SOURCE_CLARIFICATIONS.md#theorem-44-access-groups-and-variances) | **Exact with source clarification.** Resampling achieves observable and demographic fairness for students with and without access to testing. Both groups have positive probability, and the Gaussian model uses positive variances for skill and noise. [Participation rule](docs/SOURCE_CLARIFICATIONS.md#voluntary-participation); [Access and skill](docs/SOURCE_CLARIFICATIONS.md#who-has-access). |
| Thompson acceptance interpretation | **Exact.** |
| [Fairness implication chain](docs/SOURCE_CLARIFICATIONS.md#who-has-access) | **Exact with source clarification.** Access is independent of underlying skill and background. The fairness comparisons therefore average over the same distributions in both groups. |
| [Score-ignoring fairness claim](docs/SOURCE_CLARIFICATIONS.md#who-has-access) | **Exact with source clarification.** The school can use background alone because students with and without test access come from the same population. |
| Report-decision skill-independence claim | **Exact.** |
| [Reporting-conditioned fairness generalization](docs/SOURCE_CLARIFICATIONS.md#reporting-conditioned-results) | **Formalization gap (substantive).** A student with access may withhold a score. The proof for groups defined by access does not yet establish fairness for groups defined by whether a score is reported. |

## 5. Remaining Boundaries and Gaps

The [equilibrium interpretation](docs/SOURCE_CLARIFICATIONS.md#equilibrium-timing-population-laws-and-active-branches) and [corrected mixture](docs/SOURCE_CLARIFICATIONS.md#theorem-31-nonreport-mixture-and-fixed-point) explain the proof of Theorem 3.1. With reporting required, the constructed equilibrium satisfies the local entry condition. In the optional example, everyone with access tests and each student responds optimally to the score. Stability remains open for this example because students who already test could start reporting scores they had withheld.

[Theorem 3.2](docs/SOURCE_CLARIFICATIONS.md#theorem-32-policy-scope-and-operational-blankness) covers deterministic estimates for reported scores and compares them only on inputs that occur in equilibrium. Estimates for students who do not report may be random. Randomized estimates for reported scores and the appendix uniqueness claim remain open. The [discussion extension](docs/SOURCE_CLARIFICATIONS.md#reporting-conditioned-results) still needs a separate argument for grouping students by whether they report.

## 6. Additional Assumptions Beyond Paper

The expected values used in the [proof](docs/SOURCE_CLARIFICATIONS.md#theorem-32-policy-scope-and-operational-blankness) must exist.

## 7. Proof-Strategy Deviations

For Theorem 3.1 the [nonreporting calculation](docs/SOURCE_CLARIFICATIONS.md#theorem-31-nonreport-mixture-and-fixed-point) counts students who withhold scores. The Gaussian tail calculation supplies continuity and the endpoint signs for the cutoff argument. The [other proof repairs](docs/SOURCE_CLARIFICATIONS.md#lemma-41-and-proposition-43-calculations) solve for the raw score in Lemma 4.1 and compare population variances in Proposition 4.3.

## 8. Proof Tricks Worth Reusing

- Keep attained positive-mass branches separate from arbitrary conditional-law versions on null events.
- State each source claim once as a transparent specification, then prove that exact proposition through internal lemmas.
- Keep the pre-score taking choice distinct from the post-score reporting choice.

## 9. Generalizations, Conjectures, and Extensions

The [reporting extension](docs/SOURCE_CLARIFICATIONS.md#reporting-conditioned-results) in the discussion is a separate claim from Theorem 4.4.

## 10. Source Clarifications and Exact Readings

[Access](docs/SOURCE_CLARIFICATIONS.md#who-has-access) is independent of skill and background throughout. The [voluntary participation rule](docs/SOURCE_CLARIFICATIONS.md#voluntary-participation) applies in Section 4. The [calculation note](docs/SOURCE_CLARIFICATIONS.md#lemma-41-and-proposition-43-calculations) gives the cutoff in score units.

## 11. Paper Issues or Caveats

The [appendix summary](docs/SOURCE_CLARIFICATIONS.md#appendix-summary-of-theorem-32) uses a different fairness condition from the argument. The named Theorem 3.2 already uses the condition needed there.

## 12. Detailed Formalization Evidence

The [statements](PaperInterface.lean) and [proofs](ProofInterface.lean) cover 15 selected claims. The supplement derives the [optional reporting cutoff](SourceSupplement.lean#L98) and the [cutoff for taking a test when reporting is required](SourceSupplement.lean#L114) under the respective local entry conditions.

The [combined statement](HiddenAccessTheorem31OptionalEquilibriumExistence.lean#L669) and [proof](HiddenAccessTheorem31OptionalEquilibriumExistence.lean#L724) separate the general fairness result from two examples. The [required-reporting example](HiddenAccessTheorem31ReportRequiredEquilibriumExistence.lean#L619) includes local entry stability. The [optional-reporting example](HiddenAccessTheorem31OptionalEquilibriumExistence.lean#L611) establishes individual best responses and failure of all three fairness criteria.

## 13. Paper Assumption Provenance

The equilibrium and participation conventions are in the [model note](docs/SOURCE_CLARIFICATIONS.md#equilibrium-timing-population-laws-and-active-branches). Theorem 3.2 separately restricts estimates on reported scores.

## 14. Displayed Formula Provenance

The [statement map](audit/paper_statement_map.json) identifies the formulas for access, reporting, scores, fairness and cutoffs. The [policy note](docs/SOURCE_CLARIFICATIONS.md#theorem-32-policy-scope-and-operational-blankness) gives the scope of Theorem 3.2.

## 15. Library Lift Pass

The Gaussian signal model is reusable. The paper defines its own rules for access, reporting, equilibrium and fairness.

## 16. DAG Audit

The [diagram](docs/DependencyDAG.pdf) distinguishes Theorem 4.4 from the proposed extension to reporting groups. It marks the restricted scope of Theorem 3.2.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

The [historical closure receipt](FINAL_CLOSURE_RECEIPT.md) covers the original statements. The additional equilibrium proofs in Section 12 also passed Lean checks.

## 18. Paper Definitions Checked

The checked definitions cover access actions and observation regimes, the
hidden-access optional protocol, latent-skill, observable, demographic, and
test-blank fairness, the access estimator, distributional equality,
requirement policies, school information, the Gaussian student signal model,
and the cutoff and local-candidate models used by Theorems 3.1--3.2. Exact
routes are in the [statement map](audit/paper_statement_map.json).

## 19. Named Theorem Statements Checked

| Source presentation | Transparent specification | Proof endpoint |
| --- | --- | --- |
| Fairness implication chain | `fairness_implication_chainSpec` | `fairness_implication_chain_proof` |
| Lemma 4.1 | `lemma4_1_observed_access_strategy_proofness_source_coreSpec` | `lemma4_1_observed_access_strategy_proofness_source_core_proof` |
| Proposition 4.2 | `proposition4_2_all_observed_access_requirement_protocols_source_coreSpec` | `proposition4_2_all_observed_access_requirement_protocols_source_core_proof` |
| Proposition 4.3 | `proposition4_3_each_requirement_protocol_has_unfair_pbo_equilibriumSpec` | `proposition4_3_each_requirement_protocol_has_unfair_pbo_equilibrium_proof` |
| Reporting-conditioned generalization | `reporting_conditioned_generalizationSpec` | `reporting_conditioned_generalization_proof` |
| Theorem 3.1: fairness failure | `theorem3_1_hidden_access_pbo_fails_all_fairness_definitionsSpec` | `theorem3_1_hidden_access_pbo_fails_all_fairness_definitions_proof` |
| Theorem 3.1: optional reporting | `theorem3_1_optional_reporting_source_timedSpec` | `theorem3_1_optional_reporting_source_timed_proof` |
| Theorem 3.1: reporting required | `theorem3_1_report_required_source_timedSpec` | `theorem3_1_report_required_source_timed_proof` |
| Theorem 3.2: optional schedule | `theorem3_2_optional_reporting_clarified_modelSpec` | `theorem3_2_optional_reporting_clarified_model_proof` |
| Theorem 3.2: report-required schedule | `theorem3_2_report_required_clarified_modelSpec` | `theorem3_2_report_required_clarified_model_proof` |
| Theorem 4.4 | `theorem4_4_all_observed_access_requirement_protocolsSpec` | `theorem4_4_all_observed_access_requirement_protocols` |
| Thompson acceptance interpretation | `thompson_acceptance_interpretationSpec` | `thompson_acceptance_interpretation_proof` |
| Report-rule skill independence | `report_decision_skill_independenceSpec` | `report_decision_skill_independence_proof` |
| Ignoring-test-scores witness | `ignoring_test_scores_achieves_fairnessSpec` | `ignoring_test_scores_achieves_fairness_proof` |
| Theorem 3.2 observable summary | `theorem3_2_observable_summary_clarifiedSpec` | `theorem3_2_observable_summary_clarified_proof` |

## 20. Paper-Facing Statement Validator Ledger

The [review packet](docs/HUMAN_REVIEW_PACKET.pdf) covers the earlier set of 15 claims. Section 12 links the later equilibrium proofs.

## 21. Source-Coverage Audit Ledger

The [source map](audit/paper_statement_map.json) lists the selected claims and supporting definitions. The discussion extension remains open.

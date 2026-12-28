# Final Validation Report: Addressing Discretization-Induced Bias in Demographic Prediction

Updated: 2026-12-27

## 1. Human Verdict

Predicting the most likely class for each person maximizes expected accuracy with Bayes probabilities. The predicted class shares can still differ from the population shares. A joint rule can balance accuracy against how closely those shares match a reference distribution. The calibrated bias bound remains open. At full weight on accuracy, ties allow different choices of a most likely class.

## 2. Closeout Status

- Completion status: formalized.
- Section 5 identifies the remaining steps in Theorems 1(iii), 2(i) and 2(iii).

## 3. Source and Scope

- Paper: *Addressing Discretization-Induced Bias in Demographic Prediction*.
- Authors: Evan Dong, Aaron Schein, Yixin Wang, and Nikhil Garg.
- Source version: [arXiv:2405.16762v1](https://arxiv.org/abs/2405.16762v1), May 27, 2024.

The source inventory retains the main definitions, Equations (1)–(33),
Theorems 1–2, and Appendix B.1 proof support. Empirical results and
implementation code are not formal theorem targets.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| Theorem 1(i) | **Exact.** |
| Theorem 1(ii) | **Exact.** |
| [Theorem 1(iii) general bound](docs/SOURCE_CLARIFICATIONS.md#theorem-1iii-calibration-reading) | **Formalization gap (very minor); source clarification.** Calibration applies to every measurable range of scores, including when an individual score has zero probability. The proof still needs to equate the error calculated from scores with the average error on the true label. |
| [Theorem 1(iii), tightness](docs/SOURCE_CLARIFICATIONS.md#theorem-1iii-the-tightness-example) | **Formalization gap (very minor).** The example reaches the bound with a constant feature. The paper requires a feature that varies. |
| [Theorem 2(i)](docs/SOURCE_CLARIFICATIONS.md#theorem-2i-expectation-and-bayes-bridge) | **Formalization gap (very minor).** The proof constructs conditional class probabilities from the population. It remains to identify them, up to events of probability zero, with the classifier supplied in the paper. [Original population law](docs/SOURCE_CLARIFICATIONS.md#theorem-2i-expectation-and-bayes-bridge); [Which classifier is used](docs/SOURCE_CLARIFICATIONS.md#theorem-2i-expectation-and-bayes-bridge). |
| [Theorem 2(ii)](docs/SOURCE_CLARIFICATIONS.md#theorem-2ii-expected-accuracy) | **Exact with source clarification.** Competing rules may randomize and use every observation’s class probabilities. The reference distribution drops out when only accuracy matters. [Information available to competitors](docs/SOURCE_CLARIFICATIONS.md#theorem-2ii-expected-accuracy). |
| [Theorem 2(iii), independent rules](docs/SOURCE_CLARIFICATIONS.md#theorem-2iii-weighted-objective-wording) | **Formalization gap (very minor); corrected result (minor).** The paper says an independent rule can be optimal only at full weight on accuracy. Always picking the most likely class can be optimal below full weight too. When classes tie at full weight, uniqueness remains unresolved in Lean. [Three-observation example](docs/SOURCE_CLARIFICATIONS.md#theorem-2iii-weighted-objective-wording); [Criterion for optimality](docs/SOURCE_CLARIFICATIONS.md#theorem-2iii-weighted-objective-wording); [Ties at full weight](docs/SOURCE_CLARIFICATIONS.md#theorem-2iii-ties-at-full-accuracy-weight); [Pareto terminology](docs/SOURCE_CLARIFICATIONS.md#pareto-optimal-terminology). |

## 5. Remaining Boundaries and Gaps

For Theorem 1(iii), the proof still needs to equate the score-based error with the error on the true label and to attain the bound with a feature that varies.

For Theorem 2, the supplement constructs conditional probabilities from the population law. A separately supplied classifier still needs to agree with this version almost surely. In part (ii), competitors see the full set of class probabilities. In part (iii), the [full-weight tie](docs/SOURCE_CLARIFICATIONS.md#theorem-2iii-ties-at-full-accuracy-weight) leaves the printed uniqueness claim unresolved in Lean.

## 6. Additional Assumptions Beyond Paper

The supplementary proofs use independent observations, at least two classes and more observations than classes. The class probabilities and decision rules are measurable. In [part (i)](docs/SOURCE_CLARIFICATIONS.md#theorem-2i-expectation-and-bayes-bridge) the reference is a measurable probability distribution that may vary with the dataset. [Part (iii)](docs/SOURCE_CLARIFICATIONS.md#theorem-2iii-weighted-objective-wording) also uses the paper’s restriction on the reference.

## 7. Proof-Strategy Deviations

Theorem 1(iii) uses the [score-event form of calibration](docs/SOURCE_CLARIFICATIONS.md#theorem-1iii-calibration-reading). For Theorem 2, the supplement [reconstructs the distribution of the observations](FiniteLabelSourceLawBridge.lean#L280) and compares measurable decision rules directly.

## 8. Proof Tricks Worth Reusing

For a fixed dataset, compare the scores of the finitely many possible prediction vectors. A randomized rule averages these scores. It can tie the best score only by placing all its probability on maximizing vectors.

## 9. Generalizations, Conjectures, and Extensions

No additional generalization is claimed by this closeout.

## 10. Source Clarifications and Exact Readings

Theorem 1(iii) uses the [standard score-event calibration identity](docs/SOURCE_CLARIFICATIONS.md#theorem-1iii-calibration-reading)
intended by the source proof.

For Theorem 2(iii), an independent optimum at an accuracy weight below one must agree almost surely with the fixed most likely choice. The [example at weight 19/20](docs/SOURCE_CLARIFICATIONS.md#theorem-2iii-weighted-objective-wording) shows why full weight is unnecessary. The [criterion for optimality](SupplementaryResults.lean#L519) allows tied maximizers.

## 11. Paper Issues or Caveats

The [paper’s definition of Pareto optimality](docs/SOURCE_CLARIFICATIONS.md#pareto-optimal-terminology) uses a weighted score. Improving the match to the reference without reducing accuracy need not improve that score when accuracy has weight one.

## 12. Detailed Formalization Evidence

Canonical audit source:

- source: publication text
- line count: 2,379;
- SHA-256: `2370832850d19fc3e0b74c5471316b099bcab9f958c268ffcd9de9d38ef55295`.

A separate text extraction has SHA-256
`ab554d513936d2b898b72f87e2f70674ce12737065b04591a5a00c371a6fb5cf`
and a different line layout. The source locators refer to the first extraction.

The selected `PaperInterface.lean` surface contains nine source-facing
specifications: the dataset-dependent reference-family definition and eight
result endpoints. The source map also retains displayed equations and Appendix
B.1 support without counting them as current direct judgments.

## 13. Paper Assumption Provenance

The current paper-prerequisite ledger contains eleven checked source/model
bindings: `bayesOptimal`, `datasetMostLikelyClass`, `isArgmaxRule`,
`calibrated`, `formalIndependentRule`, `isIndependentRule`, `isThompsonSamplingRule`,
`isTieBrokenArgmaxRule`, `maximizesEquation1`, `posteriorSimplex`, and
`referenceDistribution`. The selected result Specs retain the source
probability, posterior, support, finite-domain, and iid premises explicitly.

## 14. Displayed Formula Provenance

The [source map](audit/paper_statement_map.json) inventories Equations (1)–(33),
including the positive-support bias identities and the dataset-dependent
reference family. Intermediate proof equations remain source support; their
presence does not create an additional theorem judgment.

## 15. Library Lift Pass

The current semantic-review ledger has eleven paper prerequisites and no separate
library-prerequisite judgment rows. Reusable finite-probability and iid-event
infrastructure remains shared, while the policy modification and exact
reference-family statements stay paper-local.

## 16. DAG Audit

The [diagram](docs/DependencyDAG.pdf) separates the results on bias from the results on joint decisions. Section 5 explains the open questions.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

The [earlier receipt](FINAL_CLOSURE_RECEIPT.md) covers eight theorem claims and the definition of the reference family. It predates the [supplementary proofs](SupplementaryResults.lean). Their comparison with the paper is pending.

## 18. Paper Definitions Checked

The selected direct definition is the source dataset-dependent augmented
reference family `P_N^q`. The eleven current prerequisite judgments cover the
classifier, decision-rule, posterior-simplex, reference-simplex, and objective
predicates used by the selected results. Other retained definitions and
formulas remain visible as source context or proof support.

## 19. Named Theorem Statements Checked

The current direct result surface consists of Theorem 1(i), Theorem 1(ii), the
Theorem 1(iii) general bound and tightness witness, Theorem 2(i), Theorem 2(ii),
and two independently checkable clauses of Theorem 2(iii).

## 20. Statement Review Evidence

The [source map](audit/paper_statement_map.json) links the original statements and proofs. The additional proofs cover Theorem [1(i)](SupplementaryResults.lean#L392) and [1(ii)](SupplementaryResults.lean#L402) for general populations. For Theorem 2, see the proofs on [joint decisions](SupplementaryResults.lean#L332), [expected accuracy](SupplementaryResults.lean#L377) and [weighted optimality](SupplementaryResults.lean#L519).

## 21. Source-Coverage Audit Ledger

The [source map](audit/paper_statement_map.json) contains 99 entries. Its nine selected contracts cover eight theorem clauses and the definition of the reference family.

# Final Validation Report: Wisdom and Foolishness of Noisy Matching Markets

Updated: 2026-12-27

## 1. Human Verdict

The four main theorem statements are proved. In the basic model, matching becomes almost deterministic under one noise condition. Under the other, a student’s probability of matching tends to the share of available seats. The main theorems do not depend on the finer rates in the appendix. In Propositions 10, 14 and 15, the link between the ordered cutoffs and the groups in the paper remains open.

## 2. Closeout Status

- Completion status: formalized.
- Scope: the four main theorems and the appendix results listed in Section 4.

## 3. Source and Scope

The source is [*Wisdom and Foolishness of Noisy Matching Markets*](https://arxiv.org/abs/2402.16771) by Kenny Peng and Nikhil Garg. The checked source surface includes the basic and extended-coalition economies; value-law and capacity regularity; beta-max-concentrating and long-tailed noise; cutoff stability and match probability; Theorems 1--4; and the named appendix propositions and lemmas supporting them. Simulations, figures, examples, and narrative interpretation are outside this mathematical scope.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 1](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections) | **Exact.** **Proof correction (minor).** The proof keeps the split between clustered cutoffs and a large gap. It repairs the probability bounds in the two cases. |
| [Theorem 2](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections) | **Exact.** **Proof correction (minor).** A tail bound extends the argument from a central interval to any fixed student value. |
| [Theorem 3](docs/SOURCE_CLARIFICATIONS.md#coalition-conditional-laws) | **Exact with source clarification.** The conditional noise law applies to almost every profile of student values. Changing it on profiles of probability zero leaves matching probabilities unchanged. |
| [Theorem 4](docs/SOURCE_CLARIFICATIONS.md#coalition-conditional-laws) | **Exact with source clarification.** The conditional noise law applies to almost every profile of student values. Changing it on profiles of probability zero leaves matching probabilities unchanged. |
| [Coalition conditional laws](docs/SOURCE_CLARIFICATIONS.md#coalition-conditional-laws) | **Exact with source clarification.** Conditioning on student values in Theorems 3 and 4 leaves the noise law unspecified only on sets of probability zero. |
| [Appendix Proposition 1](docs/SOURCE_CLARIFICATIONS.md#appendix-proposition-1-lower-tail-orientation-and-polynomial-rate) | **Exact under additional assumptions (minor); typos (very minor).** The integral should count matches below the cutoff, as the next sentence says. The printed integral counts matches above it. The rate uses a finite second moment for one noise draw. [Moment condition](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-7ii-and-8-one-draw-chebyshev-condition). |
| [Appendix Proposition 2](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections) | **Exact.** **Proof correction.** The capacity calculation uses the corrected sign. |
| [Appendix Proposition 3](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-3-and-4-the-high-cutoff-block-at-the-pivot) | **Exact with source clarification.** The higher-cutoff group starts at the pivot and includes ties. **Proof correction.** The probability bound counts equality on the appropriate side of the cutoff. [Proof correction](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections). |
| [Appendix Proposition 4](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-3-and-4-the-high-cutoff-block-at-the-pivot) | **Formalization gap (substantive); source clarification.** The group includes ties at the pivot. Lean proves the rate only when the upper bound on noise in the dense group eventually falls below the pivot minus the efficient cutoff. Whether this condition is needed remains open. The main theorems do not use this rate. [Proof correction](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections); [Pivot convention](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-3-and-4-the-high-cutoff-block-at-the-pivot). |
| [Appendix Proposition 5](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections) | **Exact.** **Proof correction.** The maximum-growth argument uses the triangle inequality and independent samples. |
| [Appendix Lemma 6](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections) | **Exact.** **Proof correction.** The maximum-growth argument uses the triangle inequality and independent samples. |
| Appendix Proposition 7(i) | **Exact.** |
| [Appendix Proposition 7(ii)](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-7ii-and-8-one-draw-chebyshev-condition) | **Exact under additional assumptions (minor).** Applying the probability bound to one noise draw requires its second moment to be finite. |
| [Appendix Proposition 8](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-7ii-and-8-one-draw-chebyshev-condition) | **Exact under additional assumptions (minor).** Integrating the bound from Proposition 7(ii) uses the same second moment. |
| [Appendix Proposition 9](docs/SOURCE_CLARIFICATIONS.md#appendix-proposition-9-epsilon-order-and-upper-endpoint) | **Exact with typos (very minor).** Choose the desired accuracy first. The required market size can depend on it. The upper-tail formula uses the upper endpoint. [Tail argument](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections). |
| [Appendix Proposition 10](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-10-14-and-15-actual-affordance-probabilities-and-local-inputs) | **Formalization gap.** The proof orders colleges by cutoff and bounds the share of students outside a given range. Identifying the same group and constants in the paper remains open. |
| [Appendix Lemmas 11--13](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections) | **Exact.** |
| [Appendix Proposition 14](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-10-14-and-15-actual-affordance-probabilities-and-local-inputs) | **Formalization gap (minor).** The bound is proved for colleges already ordered by cutoff. Relating the rounded group of colleges to the paper’s group for every stable matching remains open. **Proof correction.** Equality belongs in the complement of “strictly above.” [Equality at the cutoff](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-10-14-and-15-actual-affordance-probabilities-and-local-inputs). |
| [Appendix Proposition 15](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-10-14-and-15-actual-affordance-probabilities-and-local-inputs) | **Formalization gap.** The proof also needs enough students in a specified interval. It remains to check the choice of colleges and the constants against the paper. |

## 5. Remaining Boundaries and Gaps

The proof of the rate in [Appendix Proposition 4](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-3-and-4-the-high-cutoff-block-at-the-pivot) requires strict separation for large markets. Whether the rate holds without it is open.

[Appendix Proposition 14](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-10-14-and-15-actual-affordance-probabilities-and-local-inputs) assumes the cutoffs have already been sorted. The proof still needs to relate the rounded block to the one in the paper for every stable matching. For Propositions 10 and 15, the supplementary proofs derive intermediate bounds for ordered markets. The comparison with the paper’s choice of groups and constants remains open.

## 6. Additional Assumptions Beyond Paper

The rates in [Propositions 1, 7(ii) and 8](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-7ii-and-8-one-draw-chebyshev-condition) use a finite second moment for one noise draw. The main theorems do not use this extra moment condition.

## 7. Proof-Strategy Deviations

The [appendix proof repairs](docs/SOURCE_CLARIFICATIONS.md#other-appendix-proof-corrections) preserve the four main statements. For Proposition 14, the proof also counts values exactly at the cutoff on the correct side of the inequality.

## 8. Reusable Formal Infrastructure

The development uses reusable probability, finite-product, order-statistic, and cutoff-market infrastructure. It adds a reusable one-sided Chebyshev lower-tail bound for a real probability law with finite second moment; market-specific cutoff geometry and source corrections remain paper-local.

## 9. Generalizations, Conjectures, and Extensions

None.

## 10. Source Clarifications and Exact Readings

The [pivot convention](docs/SOURCE_CLARIFICATIONS.md#appendix-propositions-3-and-4-the-high-cutoff-block-at-the-pivot) matters when colleges tie. The [coalition convention](docs/SOURCE_CLARIFICATIONS.md#coalition-conditional-laws) specifies where the conditional noise law applies.

## 11. Paper Issues or Caveats

[Proposition 1](docs/SOURCE_CLARIFICATIONS.md#appendix-proposition-1-lower-tail-orientation-and-polynomial-rate) concerns the lower tail. [Proposition 9](docs/SOURCE_CLARIFICATIONS.md#appendix-proposition-9-epsilon-order-and-upper-endpoint) allows the market-size threshold to depend on the desired accuracy.

## 12. Detailed Formalization Evidence

The [original statements](PaperInterface.lean) and [proofs](ProofInterface.lean) cover all four main results. The [rate for Theorem 1](Theorem1FixedHolder.lean#L203) uses a fixed bound on the concentration of student values and a finite second moment for one noise draw. The [market proof of Theorem 2](Theorem2CanonicalSourceUniverse.lean#L640) starts with student preferences, capacities and the clearing rule.

For ordered cutoffs, see the bounds for the [larger group in Proposition 10](Theorem2LiteralSortedLargeFirmAdapter.lean#L168) and the [smaller group in Proposition 15](Theorem2LiteralSortedSmallFirmAdapter.lean#L149). For Proposition 14, the [probability bound](Theorem2TrueValueSourceTransport.lean#L80) and [failure probability ratio](Theorem2LiteralSortedFailureRatioBridge.lean#L20) both depend on the order of the cutoffs.

## 13. Paper Assumption Provenance

The basic and coalition market models, regularity conditions, noise conditions, cutoff characterization, and match-probability formula are checked directly against the source. The finite one-draw moment used by the three corrected appendix rates is described in Section 6.

## 14. Displayed Formula Provenance

The [source map](audit/paper_statement_map.json) records each selected result's source anchor and transparent paper-facing target. The [source clarifications](docs/SOURCE_CLARIFICATIONS.md) identify every material corrected formula.

## 15. Library Lift Pass

The reusable lower-tail Chebyshev inequality supports the paper's one-draw rate argument. Other probability and matching tools are ordinary reusable foundations; no external Lean formalization was imported.

## 16. DAG Audit

The [diagram](docs/DependencyDAG.pdf) distinguishes the main results from the narrower appendix bounds.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

The [earlier checks](FINAL_CLOSURE_RECEIPT.md) cover the original targets. The additional proofs in Section 12 compile. Comparison of those proofs with the paper remains pending.

## 18. Paper Definitions Checked

Checked definitions include the two market models, regularity and noise conditions, stable cutoffs, match probability, attenuation and amplification events, coalition value laws, and the finite rounding constructions used in the appendices.

## 19. Named Theorem Statements Checked

- Theorems 1--4: attenuation, amplification, and their coalition versions.
- Attenuation appendix: Proposition 1; Propositions 2--5; Lemma 6; and Propositions 7--8.
- Amplification appendix: Propositions 9--10; Lemmas 11--13; and Propositions 14--15.

## 20. Paper-Facing Statement Validator Ledger

The comparison record covers the earlier statements. The open proof obligations are in Section 5.

## 21. Source-Coverage Audit Ledger

The [source map](audit/paper_statement_map.json) retains the selected named result inventory, byte-pinned source anchors, and their transparent formalized targets.

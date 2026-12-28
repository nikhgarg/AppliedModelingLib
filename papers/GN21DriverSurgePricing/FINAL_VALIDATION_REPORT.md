# Final Validation Report: Driver Surge Pricing
Updated: 2026-12-27

## 1. Human Verdict

A driver can earn more by declining some trips under multiplicative pricing. Theorem 3 shows how the platform can set prices so that taking every surge trip is optimal. Its proof fixes prices before comparing driver policies. Three appendix lemmas still cover only a single interval of accepted trip lengths.

## 2. Closeout Status
- Completion status: `formalized`.
- Scope: the paper's named theoretical results.
- Human review: not yet recorded.

## 3. Source and Scope
- Paper: *Driver Surge Pricing*.
- Authors: Nikhil Garg and Hamid Nazerzadeh.
- Source version: *Management Science* (2022); arXiv v4 (2021).
- Public source: https://arxiv.org/abs/1905.07544

Scope: the paper's single-state and dynamic incentive-compatibility
definitions, threshold-policy and renewal-reward material, Lemmas 1--10,
the unnumbered Proposition in Section 3.1, and Theorems 1--4. Empirical and calibration material outside
those named theoretical claims is not part of this formalization.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 1](docs/SOURCE_CLARIFICATIONS.md#single-state-payouts) | **Exact with source clarification.** The single-state cutoff rule uses nonnegative trip payouts and finite expected payouts and durations. |
| [Theorem 2, multiplicative prices](docs/SOURCE_CLARIFICATIONS.md#two-optimal-cutoffs) | **Exact with source clarification.** One optimal policy rejects long trips outside surge hours and short trips during surge hours. The theorem does not require a separate gain from changing just one state at a time. [Affine prices (Theorem 4)](docs/SOURCE_CLARIFICATIONS.md#policies-in-the-two-states). |
| [Theorem 3](docs/SOURCE_CLARIFICATIONS.md#theorem-3-proof-route) | **Exact with source clarification.** The target earnings rate outside surge is nonnegative. The price schedule works against every alternative policy. [Proof correction](docs/THEOREM3_SOURCE_CLARIFICATION.md#printed-proof-route); [Direct proof](docs/THEOREM3_SOURCE_CLARIFICATION.md#direct-proof). |
| Proposition in Section 3.1 | **Exact.** |
| [Lemma 1](docs/SOURCE_CLARIFICATIONS.md#long-run-earnings-and-time-shares) | **Exact with source clarification.** If a driver accepts no trips in one state, that state contributes zero earnings. Expected payouts and trip lengths are finite. |
| Lemma 2 | **Exact.** |
| Lemma 3 | **Exact.** |
| [Theorem 4](docs/SOURCE_CLARIFICATIONS.md#policies-in-the-two-states) | **Exact under additional assumptions (minor); typos (very minor); source clarification.** The proof requires a listed price or derivative condition in each state. Whether both are necessary is open. The two surge formulas refer to the surge policy $\sigma_2$, and continuity applies one state at a time. |
| [Lemma 4](docs/SOURCE_CLARIFICATIONS.md#single-state-payouts) | **Exact with source clarification.** The threshold comparison uses nonnegative trip payouts and finite expected payouts and durations. |
| [Lemma 5](docs/SOURCE_CLARIFICATIONS.md#policy-domain-and-endpoint-regularity) | **Exact with source clarification.** Continuity applies to arbitrary sets of accepted trip lengths, including when an interval disappears. The response condition applies to every policy with near-optimal earnings. |
| [Lemma 6](docs/SOURCE_CLARIFICATIONS.md#endpoint-derivatives) | **Formalization gap (minor); additional assumptions (minor).** The derivative formula covers one interval of accepted trips and assumes continuity at the moving endpoint. The case of several disjoint intervals remains open. |
| Lemma 7 | **Exact.** |
| Lemma 8 | **Exact.** |
| [Lemma 9](docs/SOURCE_CLARIFICATIONS.md#surge-price-interval) | **Formalization gap (minor); additional assumptions (minor).** The surge calculation covers one interval and uses continuity at its endpoint. It takes a feasible price ratio and a nonnegative surge adjustment as given. Existence of such a ratio remains open. [Use in Theorem 3](docs/THEOREM3_SOURCE_CLARIFICATION.md#printed-proof-route). |
| [Lemma 10](docs/SOURCE_CLARIFICATIONS.md#non-surge-derivative) | **Formalization gap (minor); additional assumptions (minor); source clarification.** The non-surge derivative is positive for one interval at an endpoint with positive density. The proof assumes local continuity. Multiple intervals remain open. |
| Surge and incentive compatibility | **Exact.** |

## 5. Remaining Boundaries and Gaps

A driver may accept several disjoint ranges of trip lengths. The formalizations of [Lemma 6](docs/SOURCE_CLARIFICATIONS.md#endpoint-derivatives), [Lemma 9](docs/SOURCE_CLARIFICATIONS.md#surge-price-interval) and [Lemma 10](docs/SOURCE_CLARIFICATIONS.md#non-surge-derivative) vary a single interval. Lemma 9 also leaves open whether the required price range is nonempty. The proof of Theorem 3 avoids that step.

## 6. Additional Assumptions Beyond Paper

[Lemmas 6, 9 and 10](docs/SOURCE_CLARIFICATIONS.md#endpoint-derivatives) use continuity of the terms being integrated at the moving endpoint. [Lemma 9](docs/SOURCE_CLARIFICATIONS.md#surge-price-interval) assumes a nonnegative surge adjustment and bounds on time and switching. [Theorem 4](docs/SOURCE_CLARIFICATIONS.md#policies-in-the-two-states) requires a listed condition in both states. Whether the full set of assumptions is necessary remains open.

## 7. Proof-Strategy Deviations

[Theorem 3](docs/SOURCE_CLARIFICATIONS.md#theorem-3-proof-route) needs one price schedule that works against every alternative policy. In the [printed argument](docs/THEOREM3_SOURCE_CLARIFICATION.md#printed-proof-route), Lemma 9 can choose a different price for each policy. The [direct proof](docs/THEOREM3_SOURCE_CLARIFICATION.md#direct-proof) fixes the prices first.

## 8. Proof Tricks Worth Reusing
None.

## 9. Generalizations, Conjectures, and Extensions

In the [example for Theorem 2](docs/SOURCE_CLARIFICATIONS.md#two-optimal-cutoffs), a driver who accepts every trip can increase earnings by changing the policy in either state alone. The theorem only requires one optimal policy that rejects some trips in both states.

## 10. Source Clarifications and Exact Readings

The [earnings formula](docs/SOURCE_CLARIFICATIONS.md#long-run-earnings-and-time-shares) gives zero in a state where the driver accepts no trips. The single-state results use [nonnegative payouts](docs/SOURCE_CLARIFICATIONS.md#single-state-payouts). [Theorem 3](docs/SOURCE_CLARIFICATIONS.md#theorem-3-proof-route) allows a zero non-surge earnings target. [Lemma 5](docs/SOURCE_CLARIFICATIONS.md#policy-domain-and-endpoint-regularity) includes intervals that shrink to zero.

## 11. Paper Issues or Caveats

In [Theorem 4](docs/SOURCE_CLARIFICATIONS.md#policies-in-the-two-states), the two affine cases for the surge state print $\sigma_1$ where they describe $\sigma_2$.

## 12. Detailed Formalization Evidence

The [original statements](PaperInterface.lean) and [proofs](ProofInterface.lean) cover the selected claims. The additional proofs establish [long-run earnings](CalendarResults.lean#L184), [switching probabilities](CalendarResults.lean#L258), [time shares](CalendarResults.lean#L299), [optimal cutoffs in both states](CalendarResults.lean#L74) and [the pricing comparison over time](CalendarResults.lean#L448).

## 13. Paper Assumption Provenance

The original review matched 13 paper-specific prerequisites. No additional library prerequisites were selected.

## 14. Displayed Formula Provenance

[The source map](audit/paper_statement_map.json) binds earning rates, switching
probability, post-exit time fractions, threshold rewards, structured prices,
and derivative/response-shape formulas to their source spans. The
[clarification memo](docs/SOURCE_CLARIFICATIONS.md) records the Lemma 5
endpoint reading.

## 15. Library Lift Pass

The development separates generic renewal-reward and policy-comparison
arguments from paper-specific driver states, prices, and response functions.
No additional shared-library extraction is claimed by the accepted graph.

## 16. DAG Audit

The [diagram](docs/DependencyDAG.pdf) marks the three endpoint lemmas with limited coverage. The direct proof of Theorem 3 does not require Lemma 9.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

The [historical closure receipt](FINAL_CLOSURE_RECEIPT.md) covers the original statements. Section 12 links the later proofs of long-run earnings, state probabilities and optimal cutoffs.

## 18. Paper Definitions Checked

Checked definitions include surge states, single-state and dynamic incentive
compatibility, threshold policies, measured rewards, earning rates, switching
and exit times, structured prices, and the two-state feasible policy domain.

## 19. Named Theorem Statements Checked

Theorem 2’s [multiplicative pricing result](docs/SOURCE_CLARIFICATIONS.md#two-optimal-cutoffs) includes the example with two finite cutoffs. Its affine policy forms are covered under the [conditions in Theorem 4](docs/SOURCE_CLARIFICATIONS.md#policies-in-the-two-states).

## 20. Paper-Facing Statement Validator Ledger

The original review predates the additional proofs in Section 12. The result table distinguishes these additions from the assumptions still needed for the endpoint derivatives.

## 21. Source-Coverage Audit Ledger

The [source map](audit/paper_statement_map.json) lists the theoretical results. The empirical and calibration sections fall outside this review.

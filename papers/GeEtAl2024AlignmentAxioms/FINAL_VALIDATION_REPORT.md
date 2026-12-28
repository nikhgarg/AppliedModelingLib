# Final Validation Report: Axioms for AI Alignment from Human Feedback

## 1. Human Verdict

A rule that minimizes the paper’s standard comparison loss can violate both unanimity and pairwise majority consistency. The paper’s alternative, Leximax Copeland subject to Pareto optimality (LCPO), meets both requirements and preserves the winner when a voter raises that candidate. The checked rule uses the same priority order to break ties across profiles.

## 2. Closeout Status

- Completion status: Formalized.

The proofs cover all thirteen named results, the observations following Definition 2.2 and the example in Appendix B. The conventions for resolving ties matter for three of the rule-level guarantees.

## 3. Source and Scope

The source is the [NeurIPS 2024 version of *Axioms for AI Alignment from Human Feedback*](https://proceedings.neurips.cc/paper_files/paper/2024/hash/9328208f88ec69420031647e6ff97727-Abstract-Conference.html) by Luise Ge, Daniel Halpern, Evi Micha, Ariel D. Procaccia, Itai Shapira, Yevgeniy Vorobeychik, and Junlin Wu.

Each voter submits a ranking that some linear reward can realize. A pairwise majority consistent (PMC) ranking agrees with the strict majority on every pair. When such a ranking exists and is feasible, a rule satisfying PMC must return it. The results concern finite ranking problems.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| Theorem 3.1 | **Exact.** |
| Lemma 3.2 | **Exact with source clarification.** The separation argument uses the case where the loss at some negative input is below the loss at zero. |
| Lemma 3.3 | **Exact.** |
| Lemma 3.4 | **Exact.** |
| Lemma 3.5 | **Exact with source clarification.** The proof uses a strict inequality for every minimizer, derived from Lemma 3.3 in the six-candidate construction. |
| Theorem 3.6 | **Exact.** |
| Theorem 3.7 and its consequences | **Exact with source clarification.** The impossibility holds as stated. Appendix A.6 has no majority ranking, while Appendix B has one that no linear reward can realize. |
| Theorem 4.3 | **Exact with source clarification.** LCPO breaks ties in Copeland scores using a fixed candidate priority independent of the profile. |
| Observations after Definition 2.2 | **Exact.** |
| Appendix B (PMC example) | **Exact.** |
| Theorem C.2 | **Exact.** |
| Theorem C.3 | **Exact with source clarification.** If the set of tied Kemeny minimizers shrinks and the chosen ranking remains available, the rule keeps it. |
| Theorem C.4 | **Exact.** |
| Theorem C.5 | **Exact.** |
| Theorem C.6 | **Exact with source clarification.** Leximax Plurality uses one fixed candidate priority to break ties in first-place votes across profiles. |

## 5. Remaining Boundaries and Gaps

None within the stated scope.

## 6. Additional Assumptions Beyond Paper

Theorems 4.3 and C.6 fix one priority order across profiles. A rule that changes its tie choices with the ballots can lose winner monotonicity. The [Copeland example](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#copeland-ties) and the [plurality example](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#plurality-ties) establish that unrestricted tie-breaking can fail. Whether weaker conditions suffice remains open.

## 7. Proof-Strategy Deviations

- **Theorem 3.1 and Lemma 3.2.** The positive-input argument reverses the printed infimum comparison. The negative-input argument uses one-sided derivatives and a different parameter for the six-candidate ranking. See the [local calculations](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#local-proof-corrections).
- **Lemmas 3.4 and 3.5.** Equality at zero gives the weak comparison in Lemma 3.4. A [strict margin from Lemma 3.3](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#perturbing-the-copies) supplies the stability argument for Lemma 3.5.
- **Theorem 3.7.** The example cited in the following paragraph is in [Appendix B](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#majority-examples).
- **Theorem C.5.** The proof shows that exactly [six rankings can minimize disagreement](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#kemeny-ties) on the first profile and treats each case.

## 8. Proof Tricks Worth Reusing

To rule out every parameter that induces an unwanted order, bound the loss on the entire closed half-space where the order is reversed or tied. A strict gap between infima then works even if no parameter attains the unrestricted infimum.

## 9. Generalizations, Conjectures, and Extensions

Theorem C.6 also covers profiles that contain submitted rankings no linear reward can realize. This extension uses the same fixed priority as the result on feasible profiles.

## 10. Source Clarifications and Exact Readings

Theorem C.3 requires [consistency when the set of Kemeny minimizers shrinks](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#kemeny-ties). A fixed order over rankings implements this condition. Theorem C.2 explicitly invokes consistent tie-breaking in its proof.

## 11. Paper Issues or Caveats

The [two majority examples](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#majority-examples) distinguish nonexistence of a PMC ranking from failure of linear feasibility. The impossibility in Theorem 3.7 concerns rules that use only pairwise majority comparisons.

## 12. Detailed Formalization Evidence

[PaperInterface.lean](PaperInterface.lean) gives the statements. [ProofInterface.lean](ProofInterface.lean) supplies their proofs. Each of the 15 entries in the [checked result index](audit/checked_results.json) links a source item to one pair of declarations. Sections 14 and 19 give the individual links.

## 13. Paper Assumption Provenance

[Assumptions.lean](Assumptions.lean) introduces no paper-specific axiom. In Theorem 3.1 the loss is nonnegative and either nondecreasing and convex or strictly convex. Its infimum lies below its value at zero. The negative-input condition used in [Lemma 3.2](docs/SOURCE_CLARIFICATIONS_AND_CORRECTIONS.md#loss-assumptions) applies to one branch of that proof.

## 14. Displayed Formula Provenance

For each submitted preference $a\succ b$, the standard objective adds $\ell(r(b)-r(a))$, where $r$ is the linear reward. The [standard objective](PaperInterface.lean#L40) compares the infimum among parameters inducing the output ranking with the unrestricted infimum. The majority examples use the following two statements.

| Result | Statement | Proof |
| --- | --- | --- |
| Definition 2.2 (PMC rankings) | [Statement](PaperInterface.lean#L25) | [Proof](ProofInterface.lean#L31) |
| Appendix B (PMC example) | [Statement](PaperInterface.lean#L213) | [Proof](ProofInterface.lean#L149) |

## 15. Library Lift Pass

The reusable definitions cover rankings, linear rewards, feasibility, majority and Pareto conditions, and Kemeny disagreement. The explicit feature vectors and finite profiles for the counterexamples belong to this paper.

## 16. DAG Audit

The [proof interface](ProofInterface.lean) separates the loss argument in Lemmas 3.2–3.5 from the majority and voting-rule results. Appendix B supplies its own example. This report includes no separate dependency diagram.

## 17. Validation Checks

The [index](audit/checked_results.json) records a proof for each of the 15 statements. The statement and proof links in Sections 14 and 19 match the indexed declarations. These checks concern the records and declaration locations only.

## 18. Paper Definitions Checked

The definitions cover Pareto optimality, PMC, majority consistency, winner monotonicity and separability. The rule definitions cover standard and majority loss, majority-only rules, LCPO, linear Kemeny, Pareto-constrained Kemeny and Leximax Plurality.

## 19. Named Theorem Statements Checked

| Result | Statement | Proof |
| --- | --- | --- |
| Theorem 3.1 | [Statement](PaperInterface.lean#L71) | [Proof](ProofInterface.lean#L38) |
| Lemma 3.2 | [Statement](PaperInterface.lean#L103) | [Proof](ProofInterface.lean#L75) |
| Lemma 3.3 | [Statement](PaperInterface.lean#L118) | [Proof](ProofInterface.lean#L101) |
| Lemma 3.4 | [Statement](PaperInterface.lean#L132) | [Proof](ProofInterface.lean#L106) |
| Lemma 3.5 | [Statement](PaperInterface.lean#L150) | [Proof](ProofInterface.lean#L117) |
| Theorem 3.6 | [Statement](PaperInterface.lean#L172) | [Proof](ProofInterface.lean#L127) |
| Theorem 3.7 | [Statement](PaperInterface.lean#L182) | [Proof](ProofInterface.lean#L134) |
| Theorem 4.3 | [Statement](PaperInterface.lean#L204) | [Proof](ProofInterface.lean#L144) |
| Theorem C.2 | [Statement](PaperInterface.lean#L221) | [Proof](ProofInterface.lean#L153) |
| Theorem C.3 | [Statement](PaperInterface.lean#L238) | [Proof](ProofInterface.lean#L163) |
| Theorem C.4 | [Statement](PaperInterface.lean#L246) | [Proof](ProofInterface.lean#L169) |
| Theorem C.5 | [Statement](PaperInterface.lean#L258) | [Proof](ProofInterface.lean#L175) |
| Theorem C.6 | [Statement](PaperInterface.lean#L266) | [Proof](ProofInterface.lean#L181) |

## 20. Paper-Facing Statement Validator Ledger

The [index](audit/checked_results.json) pairs the main theorem with its original conclusion. Lemma 3.4 states the zero-perturbation comparison. Lemma 3.5 uses the stronger premise derived in the six-candidate construction. The remaining conventions appear with their rows in Section 4.

## 21. Source-Coverage Audit Ledger

Thirteen named results and two supporting entries account for the 15 source items. The consequences following Theorem 3.7 belong to that theorem’s entry. The separate Appendix B example concerns a different profile.

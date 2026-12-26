# Final Validation Report: The Economics of Matching: Stability and Incentives

## 1. Summary

Formalized for finite equal sides with complete strict preferences. The
checked results cover stable and side-optimal matching, proposing-side
truthfulness, manipulation impossibilities, and the efficient truthful
procedure. The broad extension to quotas is outside this named-result scope.

## 2. Status

Formalized. Human review covers 0/10 selected items.

## 3. Source and scope

[The Economics of Matching: Stability and Incentives](https://pubsonline.informs.org/doi/epdf/10.1287/moor.7.4.617) · Alvin E. Roth (Mathematics of Operations Research, 1982).

## 4. Checked results

<!-- BEGIN RESULT CLASSIFICATION -->
| Result | Comparison with the paper |
| --- | --- |
| Theorems 1–2 | **Exact.** |
| Theorems 3–5 | **Exact.** |
| Corollary 5.1 | **Exact.** |
| Lemmas 1–2 | **Exact.** |
| Theorems 6–7 | **Exact.** |
<!-- END RESULT CLASSIFICATION -->

## 5. Remaining Boundaries and Gaps

No mathematical obligation remains in the configured normal named-theory
scope. The broad unnumbered assertion that all arguments carry over virtually
unchanged to arbitrary individual quotas is not used as source credit for a
general many-to-many incentive theorem. The paper's quota-outcome definition
is formalized with explicit finiteness of every partner set and exact finite
cardinality equal to the corresponding quota. The one-to-one
deferred-acceptance machinery used by the named results is checked through the
matching library. The exact many-to-one waiting-list runner is auxiliary quota
support.

## 6. Additional Assumptions Beyond Paper

None.

## 7. Proofs

No source-proof deviation is recorded. For Theorem 3, the Lean proof checks
that the true profile and both altered reports are legal.

## 8. Proof Tricks Worth Reusing

- Check that all true and reported profiles, including replacement reports,
  are legal before applying stability or incentive conditions.
- When embedding a finite manipulation witness into a larger market, assign
  distinct positive fallback scores and force dummy self-matches through
  preference order. Do not use negative dummy scores when the source domain
  makes every pair feasible.
- State source definitions as closed equivalences and source theorems as closed
  propositions, then prove them separately. This exposes the full target even
  when the implementation uses many helper lemmas.
- Connect source algorithms to shared library implementations by a proved
  refinement theorem after establishing the source runner's own semantics.
- When a finite-cardinality API totalizes infinite sets, make finiteness an
  explicit conjunct before using its numeric result as a source quota.

## 9. Generalizations, Conjectures, and Extensions

Within the complete strict-preference model and legal reports, Lemma 1 also holds for unequal finite sides when the original report obtains the stated partner and the replacement ranks that partner first.

The direct batched waiting-list runner and its refinement to applicant
deferred acceptance can support future many-to-one matching papers. A genuine
many-to-many version of Roth's broad quota sentence would require a precise
outcome model, responsive preferences over partner sets, acceptability and
outside-option conventions, and a separately proved stability and incentive
theorem. It is not obtained merely by cloning seats or renaming agents.

## 10. Source conventions

None.

## 11. Paper Issues or Caveats

None for the selected results. The unproved broad quota extension is identified in Section 5.

## 12. Lean statements and proofs

The current direct review selects ten named-result specifications in `PaperInterface.lean`, with twelve separately reviewed paper prerequisites. `MainTheorems.lean` contains the three-by-three manipulation witness and its positive, strict-preference arbitrary-rank extension. `GeneralMatching.lean` proves refinement of the source waiting-list procedure to the shared deferred-acceptance runner.

## 13. Paper Assumption Provenance

The paper-facing conditions are the equal finite sides and complete strict
preference profiles of the source marriage model, plus the exact
first-ranked-partner condition used by the source's simple-misrepresentation
reduction. Every true profile and every reported profile used by a stability
or incentive theorem is required to be legal. No stable outcome,
side-optimality conclusion, manipulation witness, or runner invariant is
accepted as a theorem premise.

Corollary 5.1 and Theorem 6 refer to a particular participant, so each side of the market has at least one member.

## 14. Displayed Formula Provenance

The source has no separately selected displayed-equation item in the normal
inventory. Preference comparisons and blocking-pair clauses are audited inside
their complete definition or theorem proposition.

## 15. Library Lift Pass

The paper reuses the shared assignment, stability, proposer-optimality, and
deferred-acceptance infrastructure. The exact paper-facing model bridges and
finite counterexamples remain paper-local so their source semantics are
inspectable. The source waiting-list runner is connected to the shared runner
only by a proved refinement; shared declaration names supply no paper credit.

## 16. Dependencies

The incentive results use the one-to-one model. The quota extension is outside the selected theorems.

## 17. Build

Build with `lake build Roth82StableMatching`. See [Lean statements](PaperInterface.lean) and [proofs](ProofInterface.lean).

## 18. Paper Definitions Checked

| Normal-scope source item | Lean specification and proof | Status |
| --- | --- | --- |
| Preference profile | `preferenceProfile_eq_source_definitionSpec`, `preferenceProfile_eq_source_definition` | Formalized |
| Matching procedure | `matchingProcedure_eq_source_definitionSpec`, `matchingProcedure_eq_source_definition` | Formalized |
| Complete strict marriage model | `sourceMarriageModel_iff_source_definitionSpec`, `sourceMarriageModel_iff_source_definition` | Formalized |
| Complete marriage outcome | `completeMarriageOutcome_iff_source_definitionSpec`, `completeMarriageOutcome_iff_source_definition` | Formalized |
| Stable marriage | `sourceStableMarriage_iff_source_definitionSpec`, `sourceStableMarriage_iff_source_definition` | Formalized |
| Side-optimal stable outcome | `sideOptimalStableOutcome_iff_source_definitionSpec`, `sideOptimalStableOutcome_iff_source_definition` | Formalized |
| Outcome filling individual quotas | `fillsIndividualQuotas_iff_source_definitionSpec`, `fillsIndividualQuotas_iff_source_definition` | Formalized with explicit finite partner sets |
| Stable matching procedure | `sourceStableMatchingProcedure_iff_source_definitionSpec`, `sourceStableMatchingProcedure_iff_source_definition` | Formalized |
| Dominant truthfulness for all agents | `truthfulForAllAgents_iff_source_definitionSpec`, `truthfulForAllAgents_iff_source_definition` | Formalized on legal reports |
| Efficient matching procedure | `efficientMatchingProcedure_iff_source_definitionSpec`, `efficientMatchingProcedure_iff_source_definition` | Formalized on legal reports |
| Simple report ranking the obtained partner first | `manReportStrictlyRanksPartnerFirst_iff_source_definitionSpec`, `manReportStrictlyRanksPartnerFirst_iff_source_definition` | Formalized |

The general `Assignment` carrier, score-table aliases, operational stability,
and deferred-acceptance state machinery remain visible support vocabulary. They
do not create extra normal-scope source items.

## 19. Named Theorem Statements Checked

| Named source result | Lean specification and proof | Status |
| --- | --- | --- |
| Theorem 1: a stable marriage exists | `theorem1_stable_outcome_existsSpec`, `theorem1_stable_outcome_exists` | Formalized |
| Theorem 2: both side-optimal stable outcomes exist | `theorem2_side_optimal_stable_outcomesSpec`, `theorem2_side_optimal_stable_outcomes` | Formalized |
| Theorem 3: no stable procedure is truthful for all agents in the general matching problem | `theorem3_no_stable_truthful_procedureSpec`, `theorem3_no_stable_truthful_procedure` | Formalized with a three-by-three witness on legal true and reported profiles |
| Theorem 4: an efficient truthful procedure exists | `theorem4_efficient_truthful_procedure_existsSpec`, `theorem4_efficient_truthful_procedure_exists` | Formalized |
| Theorem 5: the optimal stable procedure is truthful for the proposing side | `theorem5_optimal_side_truthfulSpec`, `theorem5_optimal_side_truthful` | Formalized in both proposal directions |
| Corollary 5.1: under a side-optimal procedure, an agent on the other side can preserve its true first choice and weakly improve on any report | `corollary5_1_first_choice_need_not_be_misrepresentedSpec`, `corollary5_1_first_choice_need_not_be_misrepresented` | Formalized with legal initial and replacement reports |
| Lemma 1: under men-proposing deferred acceptance, the simple replacement report preserves the reporting man’s partner | `lemma1_simple_report_same_partnerSpec`, `lemma1_simple_report_same_partner` | Formalized |
| Lemma 2: under men-proposing deferred acceptance, a simple report that weakly benefits its author harms no man | `lemma2_simple_report_harms_no_manSpec`, `lemma2_simple_report_harms_no_man` | Formalized |
| Theorem 6: no feasible outcome is strictly better for every man than the men-optimal deferred-acceptance outcome | `theorem6_no_outcome_strictly_better_for_all_menSpec`, `theorem6_no_outcome_strictly_better_for_all_men` | Formalized |
| Theorem 7: for each rank after first, a finite market induces a profitable misreport of that choice under every stable procedure | `theorem7_later_choice_manipulation_unavoidableSpec`, `theorem7_later_choice_manipulation_unavoidable` | Formalized; the proof uses positive strict dummy padding |

## 20. Statement comparisons

| Source item | Lean target | Proof declaration |
| --- | --- | --- |
| `corollary5_1` | `corollary5_1_first_choice_need_not_be_misrepresentedSpec` | `corollary5_1_first_choice_need_not_be_misrepresented` |
| `lemma1` | `lemma1_simple_report_same_partnerSpec` | `lemma1_simple_report_same_partner` |
| `lemma2` | `lemma2_simple_report_harms_no_manSpec` | `lemma2_simple_report_harms_no_man` |
| `theorem1` | `theorem1_stable_outcome_existsSpec` | `theorem1_stable_outcome_exists` |
| `theorem2` | `theorem2_side_optimal_stable_outcomesSpec` | `theorem2_side_optimal_stable_outcomes` |
| `theorem3` | `theorem3_no_stable_truthful_procedureSpec` | `theorem3_no_stable_truthful_procedure` |
| `theorem4` | `theorem4_efficient_truthful_procedure_existsSpec` | `theorem4_efficient_truthful_procedure_exists` |
| `theorem5` | `theorem5_optimal_side_truthfulSpec` | `theorem5_optimal_side_truthful` |
| `theorem6` | `theorem6_no_outcome_strictly_better_for_all_menSpec` | `theorem6_no_outcome_strictly_better_for_all_men` |
| `theorem7` | `theorem7_later_choice_manipulation_unavoidableSpec` | `theorem7_later_choice_manipulation_unavoidable` |

## 21. Coverage

The source map retains the full source inventory and each item's disposition. The current selected direct results and their judgments are listed in Section 20; definitions and supporting source conditions are reviewed in the separate prerequisite ledger. Source inventory entries are not automatically counted as theorem proofs.

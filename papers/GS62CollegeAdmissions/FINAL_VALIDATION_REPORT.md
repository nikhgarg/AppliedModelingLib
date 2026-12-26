# Final Validation Report: College Admissions and the Stability of Marriage

## 1. Summary

The paper's selected named theoretical surface is formalized: the two printed
college-admissions definitions, the Section 3 marriage-instability definition,
and Theorems 1--2. The Section 4 conclusion that the waiting-list procedure
terminates in a stable assignment is also checked as the source result needed
to read Theorem 2.

## 2. Status

Formalized. Human review covers 0/6 selected items.

## 3. Source and scope

[College Admissions and the Stability of Marriage](https://www.jstor.org/stable/2312726) · D. Gale and L. S. Shapley (American Mathematical Monthly, 1962).

## 4. Checked results

<!-- BEGIN RESULT CLASSIFICATION -->
| Result | Comparison with the paper |
| --- | --- |
| Theorem 1 | **Exact.** |
| Theorem 2 | **Exact with source clarification.** Applicant optimality compares assignments that respect quotas and acceptability and admit no mutually beneficial change through a vacancy or replacement. [Stability reading](docs/SOURCE_CLARIFICATIONS.md#reading-used-for-theorem-2). |
| Section 4 | **Exact.** |
| Printed definitions | **Exact.** |
<!-- END RESULT CLASSIFICATION -->

## 5. Remaining Boundaries and Gaps

None within the selected named theoretical surface.

## 6. Additional Assumptions Beyond Paper

None.

## 7. Proofs

The Section 4 formalization uses a round-level top-q invariant: after each
round, a college's waiting list contains its top quota-many applicants among
prior holders and new applicants. The relationship between this proof and the
paper's proof has not yet been classified.

## 8. Proof Structure Worth Reusing

The source supplies two complementary reusable finite procedures. For Theorem
1, deferred acceptance maintains tentative partners while rejected applicants
continue proposing, and termination yields stability. For Theorem 2, define a
college to be possible for an applicant when some stable assignment sends the
applicant there, then use induction over the rejection steps to show that the
procedure never rejects an applicant from a possible college. This turns the
algorithmic trace into the applicant-optimality comparison.

## 9. Generalizations, Conjectures, and Extensions

This closeout makes no claim beyond the paper's stated marriage and
college-admissions results. In particular, it does not treat the paper's
unnumbered extensions or numerical examples as separately formalized theorems.

## 10. Source conventions

Theorem 2 uses the full operational stability of Sections 4–5, including
vacancy blocks and mutual acceptability. Page 10's replacement-pair definition
remains a separate literal claim. The [memo](docs/SOURCE_CLARIFICATIONS.md#reading-used-for-theorem-2)
explains the distinction.

## 11. Paper Issues or Caveats

None within the reviewed named theoretical surface. The distinct scope of the
page-10 definition and the completed Sections 4--5 reading is a clarification,
not a caveat on either theorem.

## 12. Lean statements and proofs

The checked surface comprises the page-10 definitions of unstable and optimal
college assignments, the Section 3 definition of an unstable marriage,
Theorem 1, the Section 4 terminal-stability conclusion used by Theorem 2, and
Theorem 2. [PaperInterface.lean](PaperInterface.lean) presents the six selected
claims, and [ProofInterface.lean](ProofInterface.lean) supplies the checked
proof endpoints.

## 13. Paper Assumption Provenance

The statement map anchors the college
definitions to the fixed-quota model and the marriage and waiting-list results
to their source sections. The two retained paper-local prerequisites match
their source connections in the
prerequisite ledger. No standalone
paper-facing assumption declaration is selected.

## 14. Displayed Formula Provenance

No displayed algebraic formula is selected as a separate result. The two
page-10 definitions and the Section 3 instability definition are preserved as
their own source-facing targets, with exact locations and Lean routes in the
statement map.

## 15. Library Lift Pass

The library semantic ledger selects no
material reusable-library prerequisite. The deferred-acceptance and
waiting-list models used for these results remain paper-local.

## 16. Dependencies

Theorem 2 uses the terminal stability conclusion from Section 4.

## 17. Build

Build with `lake build GS62CollegeAdmissions`. See [Lean statements](PaperInterface.lean) and [proofs](ProofInterface.lean).

## 18. Paper Definitions Checked

The checked definitions are unstable college assignment, optimal stable
college assignment in the fixed-quota domain, and unstable marriage. The
waiting-list procedure model is retained as the source context for the
terminal-stability result and Theorem 2.

## 19. Named Theorem Statements Checked

- Theorem 1: a stable complete marriage exists for finite equally sized
  sides with complete strict rankings.
- Section 4 terminal-stability conclusion: the waiting-list procedure ends in
  a stable college assignment.
- Theorem 2: every applicant is at least as well off in the waiting-list
  outcome as in any other stable assignment, under the [stability reading](docs/SOURCE_CLARIFICATIONS.md).

## 20. Statement comparisons

| Source item | Lean target | Proof declaration |
| --- | --- | --- |
| `displayed_optimal_assignment_definition` | `literalApplicantOptimalCollegeAssignment_iff_source_definitionSpec` | `literalApplicantOptimalCollegeAssignment_iff_source_definition` |
| `displayed_unstable_college_assignment_definition` | `unstableCollegeAssignment_iff_source_definitionSpec` | `unstableCollegeAssignment_iff_source_definition` |
| `section3_marriage_instability_definition` | `unstableMarriage_iff_source_definitionSpec` | `unstableMarriage_iff_source_definition` |
| `section4_waiting_list_terminal_stability` | `section4_waiting_list_terminal_stabilitySpec` | `section4_waiting_list_terminal_stability` |
| `theorem1_stable_marriage_exists` | `theorem1_stable_marriage_existsSpec` | `theorem1_stable_marriage_exists` |
| `theorem2_applicant_optimality` | `theorem2_applicant_optimalitySpec` | `theorem2_applicant_optimality` |

## 21. Coverage

The coverage ledger contains five covered
named-theory items: the three definitions and Theorems 1--2. The Section 4
terminal-stability conclusion is retained as a separate direct proof route for
Theorem 2 in the source-to-Spec ledger.
The full model and route inventory is in the
statement map.

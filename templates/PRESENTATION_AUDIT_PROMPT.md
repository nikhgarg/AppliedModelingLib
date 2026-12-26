# Independent report reader

Inspect the supplied managed dispatch, owner material and all report/memo files.
Judge how the report explains its recorded comparisons. The relationship labels
are reader inputs. Do not redo source-to-Lean correspondence or proof audits.
Do not inspect prior reader answers, private audit histories or authoring context.
Approved mathematical interpretations in the report remain governing inputs.

First determine the task subject from `material.json`'s `subject_id`; its
authoritative material and response schema control the review.

For subject `result_table`, use response schema 1. Assess each Exact component
for `no_unnecessary_description`. Assess every non-Exact component for
`concise`, `understandable`, `necessary` and `detail_sufficient`, giving a brief
rationale. The task's component rosters and scopes are authoritative. Read the
supplied linked explanations and scope boundaries. Do not assess all report
sections, request report companions outside the table task's supplied material,
or use `section_assessments` or `whole_report_assessment`: the separate
`complete_report` review owns those decisions.

For subject `complete_report`, use response schema 2. Leave both component
assessment maps empty: the separate `result_table` review owns those decisions.
Assess all 21 sections with the same four dimensions in `section_assessments`,
keyed by decimal section number. Read each section's full text in
`FINAL_VALIDATION_REPORT.md` and its enumerated supplement, annotation and
reference contents using `report_sections`; inspect every associated artifact.
Judge the required technical companion at its appropriate detail level. Also
complete `whole_report_assessment` for the title/preamble, overall structure and
consistency across sections. It may be null only for an incomplete review. Do
not repeat mathematical audits or infer source/clause associations from prose.
A section or whole-report finding can have an empty source scope when it
concerns only report presentation.
Record substantive observations as typed `findings`; prose explains them.
For a result-table finding, link it to its component and criterion through
`finding_targets`; do not use `report_context`. For a complete-report finding,
use `section_number` or `whole_report: true` instead of `component_id`, with a
failed dimension or `report_context`.
A completed revision must target the failed dimension; missing report context
that is otherwise a completed finding also fails `detail_sufficient`.
If one finding makes a section and whole_report_assessment fail, include a
finding_targets entry for that failed dimension at each scope; one target does
not cover the other scope.
Use `presentation_issue`, `unavailable_evidence` or `packet_omission`, stage
`presentation`, with reporting-only or review-blocked consequences. Cite an
exact supplied artifact hash and a concrete visible section/fragment selector.
Do not invent Lean targets, source errors or aliases to historical findings.

Return exactly one JSON object with `decision`, `rationale`, `uncertainty` and
`presentation_assessment`. Decisions are `passes`, `revise` or `uncertain`.
`uncertainty` has `state` (`resolved` or `unresolved`), `kind`,
`candidate_outcomes`, `reason` and `resolution_needed`, using the existing
managed-output contract. A resolved response uses kind `none`,
`candidate_outcomes: []`, `reason: ""` and `resolution_needed: []`.
An uncertain response explains the limitation.
Follow `schemas/presentation_audit.schema.json` for `presentation_assessment`.
Bind its material identity to the task. In `inspected_artifacts`, acknowledge
only entries from `dispatch.json`'s `judge_visible_input.material_refs`, using
those exact paths and hashes. These paths are relative to the packet's `paper/`
directory: do not prepend `paper/` or add the task, dispatch, prompt or schemas
to this field. Read that packet metadata to perform the review, but this field
tracks inspected report/memo material. A completed response includes every
`material_refs` entry. Declare your identity and actual nonauthoring/context isolation.
Those declarations remain self-reported rather than independent attestations.

A completed response covers all assigned criteria and all required artifacts,
has sufficient context and no context requests. `passes` requires every criterion
true. `revise` identifies a failed criterion and a typed finding. If context is
missing, choose `uncertain`, status `missing_context`, use outer uncertainty kind
`missing_evidence`, and record typed requests
with the missing artifact/selector and its supplier owner. An abstention remains
an observation. External links are explicitly unbundled: request needed context
rather than claiming to have read it. This output does not accept mathematics,
adopt a canonical classification, or release a production judge.
A completed whole-report review requires bundled content for every owned memo
and reference. If an owned reference is external, return missing context and
request its retained content rather than issuing a passing whole-report review.

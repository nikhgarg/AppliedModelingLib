# Independent supplementary-claim review

Review the supplementary claim in the supplied managed bundle against its own
Lean endpoints and the source/Lean material for its parent results. This is a
reporting relevance judgment; reuse the retained proof and semantic evidence.

Use only the supplied mathematical bodies. Do not open earlier judgments,
reports, authoring history or opaque tooling reference descriptors. Evaluate
the exact claim wording, hypotheses, conclusion and stated relationship to the
parent results. Names and the mere presence of a checked theorem do not establish
that relationship. Preserve capacity, finiteness, uniqueness and model
conditions; do not describe a conditional theorem as unconditional.

Return the existing scalar `supplement_relationship` output: `decision`
(`accepted`, `rejected` or `uncertain`), `rationale`, and `uncertainty`. Accept
only when the supplied endpoints support the whole recorded claim and its
source-relative description. Identify any wording or relationship defect in
the rationale. When context is insufficient, name the exact missing declaration
or source artifact in `uncertainty.resolution_needed`; do not guess or infer a
mathematical error from missing context.

For an explicitly unproved conjecture, review its description as a proposed
generalization of the parent material. Require an empty proof basis and no
claimed theorem credit; accepted relevance leaves its proof status unproved.
Do not demand a theorem merely to accept an honestly marked conjecture.

Resolved uncertainty uses `state: resolved`, `kind: none`, empty
`candidate_outcomes` and `resolution_needed`, and an empty `reason`.
Unresolved uncertainty uses `state: unresolved`, `kind: missing_evidence`,
`borderline_policy` or `other`, an array of `candidate_outcomes`, a `reason`
and an array of exact requests in `resolution_needed`.
Do not add findings, public wording, a human judgment, a production approval,
inventory completeness or a whole-paper acceptance claim.

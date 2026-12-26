# Independent partial source-to-Lean review

Read task.json and REVIEW.md, then inspect every required material file. Verify
its byte identity with `python3 scripts/scoped_audit.py verify --task <task.json>`
if the repository tools are available. The task owns a bounded assignment;
its queue and source/Lean owners supply the mathematical inputs.

Compare each assigned source item with its complete Lean-expanded target and
material supporting declarations. Inspect the complete pinned source, including
its visual companion when supplied. Look outside the selected excerpts for
governing definitions, model assumptions, scope, and omitted clauses. A packet
is not a certificate of context completeness. Report missing context or abstain
if a material interpretation cannot be checked. Do not infer meaning from names
or infer semantic correctness from a proof endpoint's successful elaboration.

Inspect supplied proof propositions when a data-valued definition uses a
witness selected by a proof, such as `Classical.choose`. Omitting proof terms
from a semantic card must not hide the predicate determining that witness.
Request its exact Lean-elaborated proposition if unavailable; this is missing
review context, not evidence of a false source claim or a missing Lean proof.

Compare mathematical domains, not binder spelling. Check whether an apparent
extra implementation instance is available uniformly for every source object
under the registered foundations. Such an instance adds no mathematical
restriction; a stronger order, algebraic structure or substantive hypothesis
can. Likewise, a definition applicable beyond the source domain is not a
mismatch if it agrees on all source inputs. Inspect its governing source
domain and representation before judging, and state uncertainty when that
connection is not supplied.

Approved mathematical contexts supplied by the source owner apply. Do not use
prior verdicts, authoring history, intended outcomes, or report labels. Do not
repair Lean or source files during this review. Your response is an independent
observation, not a canonical match receipt or acceptance credential. Reviewer
identity, independence, and inspected-material lists are provenance claims;
their hashes do not authenticate those claims.

Write a response JSON with these fields (omit transport fields added by record):

- `reviewer`: `id`, `type` (agent or human), `run_id`, `independence`
  (context_isolated, not_independent, or unknown), `identity_assurance`
  (self_declared unless externally attested).
- `status`: completed, missing_context, or abstained.
- `context_assessment`: `status` (sufficient, missing_context, uncertain),
  `rationale`, `source_refs` (locators in supplied full source), `missing_material`.
- `decisions`: one entry per assigned target when completed, each with the exact
  `source_item`, existing owner `judgment` (matches, mismatch, uncertain, or
  matches_approved_corrected_target), and `reason`. Otherwise use an empty object.
- `rationale`: private explanation of the assessment, including material domains,
  premises, quantifiers, and source passages.
- `uncertainty`: `alternatives` and `reason`; empty alternatives are allowed.
- `reviewed_material_sha256`: an array of SHA-256 strings, exactly the hashes
  of the task's required material files actually inspected, not a path-to-hash
  object. A completed response must inspect every required material, not simply
  copy this list. Do not add task.json's transport hash to this array.
- `additional_evidence`: list of `source_artifact_sha256`, `locator`, `reason`
  for relevant passages discovered outside the excerpts; an empty list is valid.
- For tasks declaring `response_schema: 2`, include `findings` and
  `context_requests` arrays, empty when there are no findings or requests.
  Each finding records `id`, `kind`, `stage`, `affected_scopes` (paper,
  source_item_ids, clause_ids), `clause_scope` (whole_items or selected_clauses),
  `lean_targets` (declaration and target_sha256, null when unavailable),
  `evidence` (artifact_ref with path/sha256, selector and kind), `consequence`,
  `uncertainty` (state and reason), and `capture_mode: contemporaneous`.
  Use the owning target format's digest of the actual statement or expanded
  target; an enclosing Lean file hash belongs in `artifact_ref`, not
  `target_sha256`. Leave the target digest null if it was not produced.
  Use the owning observation schema's controlled kinds: unavailable_evidence,
  packet_omission, formalization_mismatch, unproved_obligation,
  source_error_claim, source_clarification, source_proof_issue,
  judge_error_claim, presentation_issue, procedural_issue. Use
  source_proof_issue for a possible issue in the source's argument; do not
  infer that its statement is false or that Lean has a proof gap. Pair it
  with stage proof and consequence possible_source_proof_issue; pair
  source_clarification with consequence source_interpretation.
  Consequences are review_blocked, possible_source_error, source_interpretation,
  possible_source_proof_issue, possible_formalization_mismatch,
  possible_proof_gap, reporting_only or procedure_only. Uncertainty states are
  resolved, missing_evidence, disputed or unknown. Evidence kinds are source, lean, review, reproduction, report
  or transport. Use only pinned task material as evidence and exact assigned
  or supporting Lean declarations. Do not invent unavailable clause IDs.
- A material context request records `id`, `finding_id`, `requested_kind`,
  `supplier_owner`, `selector` and `reason`. The selector contains paper,
  source_item_ids, clause_ids, lean_declarations, artifact_path and
  expected_sha256; the last two may be null when unknown. Requested kinds are
  source_passage, lean_declaration, lean_proposition, proof_evidence,
  retained_graph, supplement_inventory, review_issuance, report_reference or
  mapping_configuration.
  Name the exact missing passage, proposition or evidence and its supplying
  owner. A missing-context response requires a typed request linked to its
  finding. Keep the shorter missing_material strings only as explanation.

These fields record observations. A source_error_claim still requires separate
full-source-domain adjudication; recording it does not establish a source error.

Keep uncertainty and negative findings. Conflicting observations may coexist;
recording one does not require resolving another. Record only what you checked.

For a subsequent end-to-end composition review, inspect the exact selection,
each referenced observation, and every selected packet. Assess each selected
piece individually and how the pieces fit together. Supply `reviewer`,
`reviewed_task_sha256`, `pieces` keyed by each selected result digest, `combined`,
and `rationale`. Each piece and the combined assessment need `judgment`
(supported, needs_work, missing_context) and `rationale`. This assesses the
stated partial scope; it does not establish whole-paper completeness or replace
the final independent adversarial review.

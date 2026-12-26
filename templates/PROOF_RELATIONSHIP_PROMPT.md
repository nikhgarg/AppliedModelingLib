# Independent partial-proof comparison

Review only the source/Lean argument pair and scope in `bundle.json`. You did
not author this material. This is a development observation, not an acceptance
credential or a statement-semantic re-review. Do not inspect previous comparison
labels, reports, canonical judgment records, or the authoring conversation.

Read the pinned source argument and its governing source context. Read the
selected Lean proof and the relevant declarations in `declaration_sources`.
Verify the SHA-256 of each supplied artifact against its retained reference.
Read only artifacts in `material_refs`. `owner_ref` and `argument_inputs_ref`
are identity descriptors checked by the tooling; do not open their preimages.
The native material references identify the compiled argument and dependency
closure. They do not establish source-to-Lean proof-method similarity. Do not
look for build caches. A module-only source boundary stays explicit; request
missing context if it prevents the comparison.

Compare substantive argument steps, invariants, constructions and dependencies.
Different tactics, notation, bookkeeping or witness size alone need not change
the substantive argument. Distinguish repair of an erroneous source argument,
completion of an omitted step, and a genuinely different argument. These facts
do not change the paper's statement classification. A partial-proof finding
does not classify the whole proof, other results, or a complete paper roster.

Return one JSON object with `decision`, `rationale`, `uncertainty` and
`proof_relationship_assessment`. The assessment uses
`config/result_classification_v3.schema.json#/definitions/proof_relationship_assessment`.
Its material hash must equal the bundle's assessment binding. Use exact pinned
artifact references and byte selectors in `evidence_refs`. Structured findings
and context requests use the existing audit observation definitions.

For a resolved comparison, `decision` is the native relationship:
`substantively_similar`, `repaired_source_argument`, `completed_source_argument`,
`alternative_argument`, or `mixed`. Set `classification_state=classified`,
`relationship_basis=explicit_comparison`, assessment uncertainty to resolved,
and resolve all four substantive change dispositions. Similarity requires
explicit absence of repair, completion, alternative and mixed changes. Mixed
comparisons need disjoint typed source-proof components. No residual from an
Exact statement or an empty change list is allowed.

If the comparison cannot be established, use `decision=uncertain`, native
`relationship=unknown`, `classification_state=unclassified`, and explicit
assessment uncertainty with the missing material and reason. Record precisely
what is missing in structured findings/context requests. Request a concrete
artifact or declaration and supplier owner; do not request approval.

Outer resolved uncertainty is `{"state":"resolved","kind":"none",
"candidate_outcomes":[],"reason":"","resolution_needed":[]}`. Outer uncertain
output uses `state=unresolved`, kind `missing_evidence`, `borderline_policy` or
`other`, nonempty native candidate outcomes, a reason and resolution requests.
Preserve zeros, absent, unknown and unassessed as distinct states. Supply no
review decision, human identity, production-release claim, complete roster or
whole-proof outcome.

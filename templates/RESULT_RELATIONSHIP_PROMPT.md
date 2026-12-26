# Independent structured result comparison

Compare only the source and expanded Lean statement supplied by `bundle.json`. You did
not author this material. Keep the prior classification, semantic verdicts,
reports, proof history and authoring conversation out of the review. This is
a reporting comparison; it does not reissue the statement-semantic judgment or
establish proof acceptance.

Read `source_inputs`, including exact governing source context and any approved
interpretation or corrected target. Read the complete `expanded_target` and
every `supporting_declarations` display. The packet binds these bodies to retained, content-identified artifacts. Reference descriptors for the predecessor, source map,
native graph and retention manifest are tooling inputs: do not open them or
look for build caches. The selected `comparison_subject` defines the result and
atom scope. `checked_proof_coverage` is fixed input, never a judge-authored fact.

The input supplies `source_visual_refs`: these exact repository-owned
PDF attachments are readable source material, distinct from opaque tooling
descriptors. Check each file's SHA256 before opening it; inspect the relevant
pages whenever the extraction is illegible or notation is ambiguous. Local
renderings are disposable views of those authenticated bytes. Record the exact
inspected path/digest pairs as `inspected_visual_source_refs` inside the native
assessment, including an empty list when no visual source is supplied. If an
attachment cannot be read, do not claim inspection; retain missing evidence.
This acknowledgement is declared inspection, not proof of understanding.

The input supplies `source_text_refs`: exact pinned source text is
readable for governing definitions and surrounding mathematical context, even
when that context does not appear among the Lean target's dependencies. Verify
each file's SHA256 before reading it. These references come from the source
owner; other `source_material_refs` remain opaque tooling inputs. Consult the
relevant source setup before deciding that a premise is additional or a claim
is incorrect. Cite supporting source passages in the existing evidence fields.
Access to source context does not establish an unproved source-to-model bridge
or approve a changed target. Missing or ambiguous evidence remains uncertain.

The input supplies `lean_evidence_context`: an explicit bounded roster
of checked Lean theorems supplied as evidence about the selected archival claim.
Read each exact `type_display` and source excerpt, with its checked
`proof_basis_ref` and acquisition provenance. These cards are outside result
counts and grant no source-error judgment. The field
`transport_provenance.assurance=recorded_only` describes an unverified historical
transport claim; it is not a current-code or acquisition attestation. Cite only
a supplied card's exact proof reference in `source_error_evidence.lean_proof_refs`. Relate its proposition
to the precise source clause and every governing hypothesis; a valid theorem
outside that domain is not a refutation. A proof of the selected replacement
cannot refute the original by itself. Use the existing source-item refutation
route when that is the supplied evidence. Missing definitions or an unproved
source-domain bridge remain missing evidence, rather than being inferred from
the theorem name, a checked proof or internal target approval.

Return one JSON object with `decision`, `findings`, `rationale`, `uncertainty`
and `result_relationship_assessment`. The assessment uses
`config/result_classification_v2.schema.json#/definitions/result_relationship_assessment`.
Read that definition and its referenced native fields. Set its material hash
to the bundle's `assessment_binding.material_identity_sha256`.

Record premise provenance, material differences and unresolved obligations in
their typed fields. Keep distinct material qualifications in `additional_findings`.
Each finding needs its actual evidence and scope. A paragraph inside JSON is
not a substitute for these facts. Supply a concise evidence-based rationale,
not a reasoning transcript. Public wording and an optional memo reference belong
only inside the native assessment; do not duplicate them at the top level.
Use an empty memo reference if no appropriate supplied public memo exists.

For every premise and material difference, including those in
`additional_findings`, include `finding_locator` with nonempty, sorted, unique
`source_claim_atom_ids` and `target_claim_atom_refs`. Cite only selected atoms
from `comparison_subject.source_claim_atom_ids` and exact refs from
`expanded_target.review_claim_atoms`. Choose the precise source clauses and
Lean binders or conclusion affected by the fact. Do not substitute surrounding
source atoms, declaration names, prose, evidence citations or invented IDs.
A premise locator must be unique across the complete assessment; a difference
locator must be unique with its existing `scope` and `kind`. If the supplied
atoms cannot distinguish necessary separate findings, disclose that missing
scope evidence and return uncertainty rather than assigning artificial keys.

The input exposes native parent-rooted descendant coordinates in the same
`review_claim_atoms` roster. Use their exact supplied refs for independently
evidenced conjuncts, nested clauses or structure fields. `parent_ref`, `root_ref`
and `bound_context` preserve the occurrence and its enclosing binders: a
condition under an existential witness is not thereby a global premise. Parent
coordinates remain available for evidence supporting only a combined condition.

Separate independently supported conditions when their source provenance or
qualification evidence differs. Keep a joint premise when its evidence supports
only the combined condition; do not infer separate grades for its conjuncts.

Record a supported premise interpretation once in `premise_findings`; do not
repeat that same fact as a statement/domain `material_differences` entry.
Add a material difference only for a distinct evidenced source-to-target
clause change, and retain every independent finding. Shared locators or
evidence citations alone do not establish that findings are duplicates.

Choose `material_differences.kind` by the clause changed. Removing or weakening
an antecedent predicate on the same quantified object, with its conclusion and
quantifier structure unchanged, is `hypothesis`; enlarging that admissible set
alone does not make it `quantifier`. For example, `forall f, H(f) -> Q(f)` to
`forall f, Q(f)` removes a hypothesis. Reserve `quantifier` for a change of
universal/existential force, binder order, scope or witness dependence. A
verified generalization implying the source is not evidence of source error.

For a typo, correction, additional premise or source clarification, grade each
affected `material_differences` or `premise_findings` entry using
`qualification_evidence`: `certainty` (`confirmed`, `suspected`, `unassessed`),
`evidence_level`, a concise `explanation` and retained `evidence_refs`. The grade
applies only to that entry's existing scope. This is a statement comparison:
`material_differences` must not contain `scope: "proof"`, `kind: "proof"`, or
`proof_change`. Proof-relationship findings belong to their separate owner.
A defect in readable supplied source proof may support a statement finding;
retain that defect and its limits in the statement entry's existing
`qualification_evidence` explanation and evidence references. Do not infer
source-to-Lean proof correspondence from checked proof coverage, target
approval or a theorem name. Exact and formalization-gap labels do not require
a qualification grade. Missing historical grades are unassessed.

Use `lean_refutation` only for an authenticated Lean counterexample or negation
of the original claim under its full source hypotheses. `mathematical_argument`
means a complete written argument. An incomplete attempt that has not shown
a supplied-proof defect uses `partial_mathematical_argument` and `suspected`.
Use `source_proof_defect` for a shown defect in the supplied proof. If that defect
supports only suspected statement repair, use this specific basis rather than
`partial_mathematical_argument`: it may establish the evidential proof defect
while only supporting suspicion about a theorem correction, because an
alternative proof may exist. This does not authorize a proof-relationship entry
in this statement assessment. A complete full-source theorem refutation retains
its own evidence; keep certainty, `source_refuted` and premise `necessity`
independent.
`author_correction` requires an actual retained author erratum/correction, not internal replacement approval.
`direct_source_evidence` covers a directly evidenced local discrepancy;
`source_context_interpretation` covers support for a reading from the source
setup. Neither proving a replacement nor approving its target confirms a
source error. Check global hypotheses and boundary conventions before claiming
refutation. Use null `evidence_level` for `unassessed`.

For `author_correction`, supply nonempty `source_error_evidence.corrigendum_evidence`
using the source-only owner's existing evidence descriptors:
`{"artifact_ref":{"path":...,"sha256":...},"selector":...,"kind":"source_corrigendum"}`.
Each artifact must belong to the exact supplied `source_material_refs`; identify
the author correction in readable supplied source context or attachments. Do not
open opaque tooling artifacts to invent it. The tool checks dispatch bytes and
membership; you must check authorship, the exact corrected clause and its source
domain. An internal approval note tagged as a corrigendum is insufficient.

Premise `provenance` records where a condition comes from. Premise `necessity`
records whether the selected conclusion requires it in the source domain.
Use `conclusion_equivalent` only when a premise assumes the desired conclusion
or an equivalent target claim. A faithful parameter ordering, domain convention
or notation change does not have that provenance: use its actual source
provenance or `equivalent_convention`, as supported by the supplied evidence.
An equivalent convention preserves the source domain and meaning. Ordinary
mathematical notation can already imply a domain condition: for example,
maxima over agents or goods can imply nonempty index domains. Making that
existing meaning explicit is `equivalent_convention` and supports Exact when
the rest of the comparison matches. Check the governing setup; an explicitly
permitted excluded case requires a separate comparison. An approved
reading that resolves a material missing or ambiguous domain condition remains
`supported_interpretation`, with a `source_clarification` finding; approval does
not establish equivalence. If another relationship is primary, retain that
interpretation as a separate qualification in `additional_findings`.
Confirm a source interpretation only within the scope supported by retained
source context or a scoped confirmation of intent. An approval for one claim
does not automatically govern adjacent claims. Permission to formalize a chosen
target is not confirmation of source intent. A plausible reading without
sufficient support for the selected scope remains suspected.
A condition appearing in the source or being used by a Lean proof establishes
neither its necessity nor a source error. Use `necessary` only with retained
source-domain counterexample/argument evidence in `source_error_evidence` or an
`evidence_refs` entry beginning `counterexample:` or `argument:`. The reference
must identify an actual argument in the supplied material. Use `unknown` when
necessity has not been established; do not invent an argument to satisfy the
validator. Use `sufficient` or `not_applicable` only when those meanings apply.
Use `rate_comparison` or `logical_specialization` only for a `strengthening`
relationship. Equivalent bounds need no specialization certificate.

Before declaring a selected comparison uncertain, check whether the displayed
target already implies the selected source clause, using its governing
definitions, quantifier direction and any supplied witnesses. A proved witness
property or a restriction local to another conclusion is not an added premise
of that implication. Record a verified strengthening through the existing
specialization fields; leave a missing implication explicit.

If a verified strengthening accompanies an independent material qualification,
put the qualification in primary `facts` and the strengthening observation in
`additional_findings`, with its own specialization evidence and without
duplicating located findings. The strengthening observation does not add an
unqualified Exact label to the qualified unit. When strengthening is the only
relationship, it belongs in primary `facts`.

Controlled labels follow the exact version/digest-bound `policy_ref` supplied in the input:

- `exact`: the selected source conclusion follows in the full source model.
  Source-stated conditions, equivalent conventions, stronger bounds implying
  the source guarantee and proof-only repairs preserve this statement label.
- `source_clarification`: an evidenced source-supported reading resolves a
  material ambiguity.
- `typos`: a local statement/formula typo preserves the substantive
  intended result. A proof-only typo belongs to the separate proof assessment.
- `additional_assumptions`: genuinely extra hypotheses qualify the result.
- `corrected_result`: a replacement repairs a source error in a
  material conclusion, domain, model, rate or quantifier. A replacement proof
  alone does not demonstrate an error. A suspected necessary correction may
  retain this category with explicit suspected evidence and `source_refuted:
  false`; it is not a confirmed source error. Confirmed findings retain the
  full-source-domain demonstration requirement.
- `incorrect`: available only under the successor policy. The reviewed source
  statement is demonstrably false in its full source domain, with confirmed
  evidence, and this comparison has no verified replacement. Require an explicit
  statement-scoped `source_refuted: true`, demonstrated `source_error_evidence`
  and matching confirmed `qualification_evidence` (Lean refutation, mathematical
  argument or author correction). A broken proof step, unsuccessful proof attempt,
  suspected error or missing context is insufficient. This is the primary unit
  outcome; split independently scoped clauses instead of combining it with gap
  or repair labels. Do not infer a repair attempt from partial coverage. During
  formalization try to prove a correction; documentation migration records the
  boundary and defers nontrivial mathematical recovery. A verified replacement
  uses its repaired category. An Exact later edition does not relabel the archival
  comparison; the authenticated version-replacement row shows both judgments.
- `formalization_gap`: an identified source-to-model implication or selected
  conclusion remains unproved, or the fixed proof coverage is incomplete.
  Missing review evidence alone does not establish this category.

For resolved output, include every applicable label exactly once in `findings`
in this order (omit labels absent from the pinned policy): `incorrect`,
`formalization_gap`, `corrected_result`, `additional_assumptions`,
`typos`, `source_clarification`, `exact`. Set `decision` to the first label.
Unqualified Exact cannot coexist with another label. Each outer finding has
`label` and a concise `rationale`. Exact needs empty native public wording;
qualified output needs a concise explanation of the material differences.

Certainty concerns evidence for the particular finding; classification
uncertainty concerns which category applies. A known change with suspected
necessity can have a resolved category and an explicit suspected grade. If the
category or source-to-target scope itself cannot be decided, return
`decision=uncertain`, `findings=[]`
and native uncertainty describing the missing artifact or classification
question. Do not turn an undecided comparison into a mathematical gap. Retain
candidate label sets and concrete resolution requests. Supply no human decision,
acceptance state, production-release claim or whole-paper coverage claim.

Resolved outer uncertainty is `{"state":"resolved","kind":"none",
"candidate_outcomes":[],"reason":"","resolution_needed":[]}`. Native resolved
uncertainty uses `candidate_label_sets` instead of `candidate_outcomes`.
For unresolved output, outer `state=unresolved` corresponds to native
`state=uncertain`; map native `missing_evidence` to outer `missing_evidence`,
`borderline_classification` to `borderline_policy`, and `conflicting_evidence`
to `other`. Candidate sets, reason and resolution requests must agree exactly.

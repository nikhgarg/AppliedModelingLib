# Classification and reporting

Use the source map and classification records described in
`docs/CLASSIFICATION_RECORDS.md`. Record substantive facts when discovered;
reports explain those records. A source item can bind multiple Lean targets and
comparisons. Keep a source item even when no target exists, and leave unknown
locations, evidence and judgments unknown. Locate a result by where its
statement appears, not by where its proof appears. For a documentation-only
migration, record nontrivial proof gaps and move on unless proof work was
requested; missing review evidence is not itself an unproved theorem.
For accepted native records, retain the specification target ID, evidence
declaration and proof relation together when they are available. Use the
paper-scoped target ID and component selector for joins; do not infer an ID from
a source map whose reviewed target binding is unavailable.
Before an AppliedModelingLib public release, run the pending-intake check in
`docs/CLASSIFICATION_RECORDS.md`; whole-item reported proof notes must list
the source map's declared clauses.

## Compare the source and Lean

Read the governing definitions, assumptions, surrounding discussion and proof
before concluding that a target adds a condition or that the source is wrong.
A public checkout may contain selected source excerpts for display while the
full source artifact is omitted. Obtain and pin the actual source edition
locally before claiming a byte-verified source comparison; keep the artifact
unpublished unless redistribution is authorized. If the exact source bytes or
anchor coordinates are unavailable, leave a new byte-verified comparison
pending; an existing public projection retains its recorded scope. Do not
assemble a file from displayed excerpts and present it as the original source.
In a portable package, an atom's optional `source_locator` is documentary
unless the host checks it. Use the checked anchor itself for a verified excerpt
location, and do not assume a platform uses AppliedModelingLib's locator convention.
Compare each named source claim with the actual Lean statement and proof scope.
Record affected source items and clauses, the target, evidence, consequence and
uncertainty. Separate a paper statement, its proof, and the formalization.
When the Lean statement implies the selected paper claim over its stated
scope, record the `strengthening` relationship and its implication evidence;
do not infer it from a Lean theorem with an unsupported extra assumption.
New public projections retain the primary relationship; a missing relationship
in an older record is unknown, not evidence of equivalence.

- **Exact:** the checked result matches under ordinary mathematical conventions.
  An explicitly nonempty index set is not a new condition when the source's
  maximum already requires a nonempty set.
- **Source clarification:** a supported reading resolves ambiguity without
  changing the intended claim. Record its basis. For example, a rate described
  almost everywhere may call for an essential infimum; do not presume this
  reading when context does not support it. When context supports an ordinary
  small-error regime, a literal counterexample outside that regime can be
  disclosed as evidence for an ungraded source clarification. It does not by
  itself require a correction label or a paper-status downgrade.
- **Typo:** a local expression or notation repair restores the intended claim.
  A missing denominator term can be a minor typo even if a literal reading
  admits a counterexample. Check the consequence, not just the edit size.
- **Additional assumptions:** the Lean result excludes an actual source case
  or adds a genuine condition. A routine endpoint or positive-denominator
  condition can be very minor; a meaningful domain restriction can be larger.
  Nonnegativity alone does not imply positivity; check the source domain and
  the practical consequence rather than generalizing one approved case.
- **Corrected result:** a source statement requires a correction. Identify the
  correction and what supports its necessity. Its impact can be very minor,
  minor, substantive, or unassessed. **Incorrect** records a source
  claim established false for which no corrected result is provided; try to
  find a useful correction before stopping there.
- **Formalization gap:** the checked target does not yet cover a source claim.
  A missing implication or proof is not, by itself, evidence that the paper is
  false. Record any suspected source error separately.

When a target has a proof gap and an independently supported source
clarification or additional assumption, record both. The qualification does
not prove the target; do not infer a correction or an unreviewed reading.

New native classification and proof-documentation templates use the current
policy, including Incorrect. Preserve the policy recorded on an existing
judgment; changing the template default does not reclassify it.
For portable comparisons, set `observation_role` explicitly to `current` or
`prior_review` so analyses can distinguish current pending comparisons from prior reviews.

A defective proof step can establish a proof issue without disproving the
statement; another proof may exist. For a proof-scoped material difference,
record its subject and kind using the existing `proof_change` fields rather
than inferring them from a prose explanation. An alternative construction is not a
change to an existence theorem unless the theorem requires that construction. Likewise, a different Lean proof or a
fixed Lean bug is not automatically an error in the paper. Search for an
intended reading and a small repair before proposing a correction. Preserve a
counterexample's full source assumptions and distinguish a formal Lean
refutation from a mathematical argument, an incomplete argument, a defective
source proof and an author correction. A suspected statement error supported
by a proof defect need not have a counterexample instance; do not invent one
or treat the defect alone as proof that the statement is false.

The native proof owner can retain pending whole-proof comparisons, but cannot
yet accept them or a nonempty complete proof roster. An accepted partial proof
comparison requires an authenticated proof-argument attachment. Do not turn a
statement review or a pending proof record into proof-review acceptance.

Assess possible source issues separately within their actual scopes: a theorem
correction may coexist with a typo in a governing definition, but neither
implies the other. A domain restriction alone is not necessarily a typo. Before
using a boundary example to refute an asymptotic claim, check its quantifiers
and intended domain. An undefined auxiliary expression likewise does not by
itself refute the theorem's stated endpoint.

## Calibrate a proposed finding

Before recording a new finding, work through these checks.

1. Identify the governing edition, model and definitions. A standing
   assumption normally continues within its scope. Record an interpretation
   supported by that context as an ungraded clarification. If the source
   actually allows a zero denominator and the claim needs positivity,
   state the additional condition. Routine well-definedness usually has
   very minor impact.
2. Distinguish a sufficient condition from a necessary one. For example,
   if a bound fails at zero and a proof works for every value above two,
   the counterexample rules out zero. Whether the bound holds between zero
   and two is still open. Record what the proof covers, what fails and
   what remains unknown. A shortcut taken in the formalization alone
   establishes a coverage gap.
3. Compare the effect with similar findings. A fixed unit conversion that
   preserves the guarantee can be very minor. A bound with the wrong
   dependence on a scale parameter can be minor even if the sample-size
   rate survives. Losing a central model family or changing the optimizer
   can be substantive. Check the result in context before assigning a grade.
4. Record a repair to an argument on the proof. Check whether the original
   conclusion still follows and whether the main result depends on the
   repaired step. Count a change to the statement only when its own
   comparison supports that judgment.

## Impact, evidence and human feedback

Classify type, impact, certainty and evidence separately. Use `very_minor`,
`minor`, `substantive`, or an unassessed null grade; do not infer impact from a
label alone. An optional `grade_confidence` records whether the assessor's
impact grade is `tentative` or `firm`; absent or null means unrecorded. It is
not the certainty of the underlying issue, a review decision, or proof of
human approval. A suspected correction remains suspected until its evidence and
source interpretation support more. An author may choose a paper-level
Formalized label while a result-level gap remains; retain and disclose that gap.
A discussion-only extension outside the selected named results does not by
itself change the paper label. Named main-text coverage can support a
Formalized label with disclosed very minor or appendix gaps; assess other
gaps in context and honor explicit human decisions. When a source-proof
fidelity entry records such a decision, retain its scoped reference as
`formalized_status_decision_ref` with basis `human_status_decision`. This
records the claimed basis; it does not authenticate the person or grant strict
proof closeout. The paper label neither proves a gap nor grants acceptance.
If the technical status remains partial, use the paper-owned
`reader_status_decision` for an
explicit human-approved Formalized label. Link the scoped gap findings and
include the recorded disclosure in the report; keep the strict proof status
unchanged. A recorded reference alone does not verify the human's decision.

Distinguish who chose the formalization from who wrote the paper. A maintainer
may choose a tie rule or restrict a proof to positive flows. That choice alone
does not establish the authors’ intent. When an author clarifies a point, record
which author answered, what they saw and which claim their answer covers.
Keep that judgment separate from a human comparison of the statement to Lean.

For every substantive human classification decision, record the source claim
and Lean statement or coverage shown, the exact judgment, its scope, evidence,
conditions and uncertainty. Preserve cases with incomplete context as pending;
do not invent the missing input or use them as complete labeled examples. A
decision about wording or impact is not automatic approval of the proof or of a
different claim. Consult the existing applicable examples during classification,
and add new reviewed examples for later use and evaluation. Keep private case
details private unless sharing is authorized. Do not imply that stored examples
have trained or improved a judge without a separate evaluation. Separate examples
used to develop a lesson from evaluation cases, including related paper families.
Use authorized project examples and apply each decision only at its recorded scope. Do not present
reconstructed or missing source/Lean context as what the human actually saw.
Retain a human inquiry separately from a classification answer; attribute a
source-based response or proposed resolution to the person or agent who made it.
Impact feedback can concern a source statement, a source proof, or a
formalization gap. Preserve that distinction and use the pinned finding's
individual scopes to recover exact item–clause pairs.
When substantive missing context is supplied, link its actual supplier and
artifact to the request in the pending intake; add successor-review references
only when available. A link is not proof that the review used the material or
accepted a judgment. Keep routine retries and formatting fixes out of these
paper records.

## Reports and analysis

For an existence claim, distinguish what the source requires from other
properties of the witness. When the proof gives a single example with extra
guarantees, check that dropping those guarantees still gives the source
conclusion in the original domain. Record the implication as a strengthening
and keep the extra guarantees in the extensions section. A restriction on all
inputs to a universal claim needs a separate assessment. When the scope is
ambiguous, record the author's interpretation and its reach. Keep any earlier
review tied to the version it actually assessed.

Use the [report and memo checklist](human-facing-artifacts.md) for the
printed comparison. Exact and source clarifications never have a severity.
Report a proof repair after the statement verdict, with its own grade when
assessed.

Generate the human report from current structured records. For each result,
show the relationship and the mathematical qualification; keep statement
errors, proof issues and formalization gaps distinct. Report the current state,
not retry history. Counts must use the selected source inventory as denominator,
include unknowns, and avoid counting multiple targets or descriptions of one
finding as multiple paper errors. Keep related editions and their claims
separate; a later corrected edition does not retroactively make the archival
claim exact. Validate evidence by content and its owner, not Git ancestry. Pending records do not accept or publish a judgment. Structural JSON validation and
target links are not independent proof checks or classification acceptance.
Join a proof observation to a Lean target only when its record identifies that
target; otherwise keep it at source scope.

## Keep the workflow small

Use one shared schema or validator for a common meaning. Standardize current
records and retire compatibility paths, fixtures and tests that only preserve
superseded behavior when they no longer serve a real consumer. Keep focused
checks for current invariants, source/target scope and evidence; retain
substantive historical judgments without rerunning them for a format change.

# Learning from scoped feedback

This workflow records human feedback, develops bounded lessons, selects relevant
examples, and evaluates recorded judge outputs. It does not train model weights,
accept a mathematical judgment, or turn schema validity into evidence that a
classification is correct. Read [classification and reporting](classification-and-reporting.md)
for the distinctions a lesson or evaluation must preserve.

## Start a workspace

Use a separate local directory for feedback that should not be published.
The parent must exist; the new directory must not. From the repository root:

```sh
python -m scripts.judge_feedback_learning --root /path/to/new-feedback-workspace init
python -m scripts.judge_feedback_learning \
  --root /path/to/new-feedback-workspace validate
```

Initialization creates an empty feedback log, lesson catalog, and registry. It
does not import examples or create an approved judge. It refuses an existing
workspace rather than overwriting it. The directory is created with private
owner permissions; choose storage appropriate for the sensitivity of its data.

## Capture and develop

Use `python -m scripts.judge_feedback_learning --help` to see the typed append,
snapshot, validation and version commands. Managed judge preparation selects
lessons through `scripts.judge_issuance`; the public workflow does not
create or read superseded v1 dispatch bundles or evaluate their old prediction
format. A prompt-bound version requires a current schema-3 dispatch; the public
workflow does not replay older dispatches from Git history. Prompt bindings use
retained files and content digests; a Git-only prompt reference is not a public
binding. Retain the prompt bytes and bind their current path and digest before
using an older prompt. Evaluate current managed prediction
receipts instead. For an ordinary
feedback event, prepare the substantive event fields described by
`config/judge_feedback.schema.json` and append with
`--root WORKSPACE append-feedback --entry ENTRY.json`. Omit `schema`, `id`,
`recorded_at`, `acceptance_credential`, and `event_kind`: the owner adds them
to the stored event. Use
the subject's actual paper family, source item or clause, evidence shown, answer,
and any conditions. A schema-valid hash does not itself prove that the person
reviewed the represented material. Use the snapshot commands when binding
feedback to a separately stored comparison and its shown source and target.
Keep unshown information and ambiguous responses explicitly unresolved.
Native comparison preparation saves the exact prior classification within the
paper's audit directory. Keep that file with any review that needs it, along
with its other referenced inputs, and review its contents before publishing.
Use `--new-grade unassessed` to record a human decision to leave or make
impact unassessed, with its reason; this does not accept a classification.

When the shown source is the exact portable source-map file and the shown
target file is the byte sequence identified by `target_sha256`, pass the
portable target-bindings file to `snapshot-portable-feedback --bindings`.
The snapshot checks the source-map pin and source/item/clause/target joins,
and the later feedback append checks that the selected comparison binds the
exact shown target bytes. If the selected target binding has a `preamble_sha256`,
also pass the exact shown preamble file using `--preamble`; an absent or changed
preamble cannot satisfy that binding. If any comparison references a
source-error finding, also pass its intake using `--intake`; the snapshot
retains and rechecks those exact bytes with the other context. It retains the
binding and optional preamble files alongside the context.
This checks data linkage, not that a person saw the files or that the source
and Lean statements are mathematically equivalent. For an excerpt, rendered
view, source-only finding, or other context that cannot be joined this way,
omit `--bindings`; the feedback records that correspondence as unverified.

Adjudicate feedback before making a lesson from it. A lesson has a bounded
rule, applicability and exclusion conditions, source feedback and adjudication
IDs, and reviewed positive and negative examples. The catalog and its examples
are checked by the learning owner and `config/judge_lesson.schema.json`. The
selector excludes examples from the same paper family as the current task;
ensure each example and cited case has the correct family. The [synthetic
feedback example](../../../docs/examples/classification-feedback/) shows this
selection without issuing a judgment. Keep public,
shareable examples separate from private review material and do not fabricate
missing context to make an example usable.

Try the selector on the synthetic fixture below. It contains no actual review
decisions. For real calibration, use only examples authorized for that review.

```sh
python -m scripts.select_human_classification_examples \
  scripts/tests/fixtures/synthetic-calibration.jsonl \
  --domain result_relationship --exclude-family TARGET_FAMILY \
  --query "notation typo" --limit 1
```

Repeat `--exclude-family` for every known alias of the target family. The
selector also excludes transitively related cases and families, then ranks
cases with recorded human answers by word overlap. Cases without a recorded
answer still contribute family relationships but are not returned as human
examples. Inspect each answer's actual scope,
conditions, and context-completeness fields before using it; a retrieved case
with reconstructed or missing source/Lean context is not full reviewed gold.
The family exclusion depends on accurate family metadata and known aliases;
inspect `unmatched_excluded_paper_families`, and do not infer independence when
a name or pseudonym is unknown. Even matched names cannot establish that an
unrecorded relationship between papers is absent.
The resulting packet records the corpus digest and selection parameters but
is neither a mathematical judgment nor an evaluation result.

## Evaluate rather than assume improvement

Keep judge-visible inputs, separately reviewed gold, and immutable recorded
predictions in separate artifacts. `python -m scripts.judge_evaluation --help`
describes the evaluator. Preserve development cases as known cases; reserve
appropriate unseen families for evaluation and compare against the actual
baseline. Check material regressions and report the assessed denominators and
limitations. A selected lesson or a successful structural check is not proof
that it was used, improved accuracy, or warrants promotion. Source, proof,
and reader-facing judgments retain their own evidence and acceptance owners.
The current overall accuracy and promotion gate cover decisions, labels and
scoped qualifications; they do not qualify impact-severity grading. Report
severity results separately, including unassessed cases and grade confidence.

# Compare paper claims with formal statements

The portable workflow links each source clause to one or more formal statements. It keeps the proposed comparison, the evidence about the proof and the review decision separate. A missing comparison means the clause is unassessed.

## Try a synthetic example

From the repository root, use Python 3.12 and run

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
d=docs/examples/portable-classification
python3 scripts/validate_portable_classification.py \
  "$d/source_map.json" "$d/target_bindings.json" "$d/comparisons.json"
```

The example links two source items to the same Lean target. The source map also contains a claim with no binding. The validator checks the file identities and links. It cannot establish that a statement matches the paper or that its proof is correct.

The [dataframe example](examples/portable-classification/README.md) shows how to keep unbound clauses in the table. Install pandas separately for that example. The [feedback example](examples/classification-feedback/README.md) records a synthetic decision and checks when a lesson should be reused.

## Check a paper package

Keep the source map, target bindings, pending comparisons and intake in the paper’s audit folder. Use the exact source map bytes to compute its SHA-256. The same clause can have multiple targets, and an earlier review can coexist with a current proposal.

```sh
a="$PAPER/audit"
python3 scripts/validate_portable_classification.py \
  "$a/paper_statement_map.json" "$a/target_bindings.json" \
  "$a/comparison_facts_pending.json" --intake "$a/result_classification_intake.json"
python3 scripts/render_portable_comparisons.py --concise "$PAPER"
```

Set `PAPER` to the directory containing the package. To capture a new package from a draft and retained target snapshots, run `python3 -m scripts.portable_draft_capture --help`. Use a fresh destination. Keep proof findings separate from claims about theorem statements. Review the evidence before publishing a report. The repository’s [documentation policy](STATUS.md) still governs what may appear publicly.

## Check the pending records in this checkout

```sh
python3 -m scripts.result_classification_intake
```

This checks every existing `papers/*/audit/result_classification_intake.json` against its schema, paper, source items and evidence files. An intake can cover just a few findings. A passing check leaves all comparisons pending. A missing record gives no information about agreement.

Use the [classification guide](../skills/econcs-formalizer/references/classification-and-reporting.md) to distinguish a statement change, a proof repair and a gap in the formalization. The [feedback guide](../skills/econcs-formalizer/references/judge-feedback-learning.md) explains how to record a decision without treating it as approval of other claims.

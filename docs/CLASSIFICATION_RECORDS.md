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

## Join the reviewed public reports

Install pandas for this example. Each report selected in `config/public_documentation.json`
has a public comparison record. Section 4 may group several results in one row.
The following builds one row per comparison component and keeps proof notes
in a separate table. Its primary key includes the version of the comparison record.

```python
import json
from pathlib import Path
import pandas as pd
from scripts.result_classification import public_record_errors

components, evidence, notes = [], [], []
policy = json.loads(Path("config/public_documentation.json").read_text())
for paper, mode in policy.items():
    if mode != "report":
        continue
    path = Path("papers") / paper / "audit/result_classification.json"
    record = json.loads(path.read_text())
    errors = public_record_errors(record)
    if errors or record["paper"] != paper:
        raise ValueError((path, errors))
    version = {"paper": paper, "record_version": record["public_content_sha256"]}
    for row in record["display_rows"]:
        for cid in row["component_ids"]:
            component = record["components"][cid]
            components.append(dict(version, component_id=cid, result=row["result"], **component))
    for item, proof in record["evidence_items"].items():
        evidence.append(dict(version, source_item_id=item, **proof))
    for note_id, note in record["annotations"].items():
        for cid in note["parent_components"]:
            notes.append(dict(version, component_id=cid, note_id=note_id,
                              section=note["report_home"], note=note["summary"]))

component_key = ["paper", "record_version", "component_id"]
item_key = ["paper", "record_version", "source_item_id"]
joined = pd.DataFrame(components).merge(pd.DataFrame(evidence), on=item_key,
                                        how="left", validate="many_to_one", indicator=True)
assert joined["_merge"].eq("both").all() and not joined.duplicated(component_key).any()
proof_notes = pd.DataFrame(notes, columns=component_key + ["note_id", "section", "note"])
print(joined.groupby(["paper", "label", "proof_relation"]).size())
```

Use `source_bundle_sha256` for the source evidence identity and
`expanded_target_sha256` for the formal target. A proof endpoint can realize a
definition. A checked endpoint does not establish that anyone reviewed the
paper’s proof strategy. An empty note table leaves that question open.
Pending intakes and papers with only a numbered list are outside this query.

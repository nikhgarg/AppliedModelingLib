# Compare paper claims with formal statements

AppliedModelingLib’s portable workflow links each source clause to one or more formal statements. It keeps the proposed comparison, the evidence about the proof and the review decision separate. A missing comparison means the clause is unassessed.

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

## Join report rows, proofs and memo links

To inspect one result directly, run
`python3 scripts/report_lookup.py LG21TestOptionalPolicies "Theorem 3.1"`.
The lookup resolves shared memo links to their local Markdown lines.
For the dataframe example, activate the virtual environment above and run
`python3 -m pip install -r requirements.txt pandas`.

Each local public report has a JSON file in `config/report_links/`. It connects each printed result to its source items, checked proofs and notes in the **More information** column. From the public checkout, run

```sh
python3 -m scripts.public_release_report_rows --check
mkdir -p .scratch
python3 -m scripts.public_release_report_rows --export > .scratch/report-tables.json
```

The export has three linked tables and a separate `excluded_sources` list.
The combination of paper, report digest and row digest identifies one row.
Keep the source and memo joins separate. Joining them together can count
each source claim once for every memo. A left join preserves rows with no memo.

```python
import json
from pathlib import Path
import pandas as pd

tables = json.loads(Path(".scratch/report-tables.json").read_text())
rows, sources, links = (pd.DataFrame(tables[k]) for k in ("rows", "sources", "links"))
key = ["paper", "report_sha256", "row_sha256"]
sources["source_id"] = sources["source_item_id"]
if "source_presentation_id" in sources:
    sources["source_id"] = sources["source_id"].fillna(sources["source_presentation_id"])
claims = rows.merge(sources, how="left", on=key, validate="one_to_many")
notes = rows.merge(links, how="left", on=key, validate="one_to_many")
assert len(claims.drop_duplicates(key)) == len(rows)
assert len(notes.drop_duplicates(key)) == len(rows)
print(claims[["paper", "result", "origin", "source_id", "proof_relation", "proof_status"]].head())
print(notes[["paper", "result", "label", "destination"]].head())
```

`source_id` is for display. When `origin` is `presentation`, the ID identifies
a passage in the paper. Keep it separate from source item IDs in your joins.
`destination` is relative to the paper folder. Some paragraph anchors
exist only in the rendered HTML. Use the lookup above for offline navigation.

Use `reader_comparison` for the displayed text and `categories` for analysis.
For example, `{"corrected_result": "very_minor"}` gives the category and its
impact. A row can have several categories. A null value means no grade is
recorded for that category. Exact and source clarifications have no grade.
Keep the source-level denominator when counting results. Inspect
`excluded_sources` when present for material outside the report's scope.

A proof link tells you which proof realizes a statement. It does not say whether the paper’s argument needed a repair. A blank proof entry can identify supporting material such as a definition. The `result_index` format lists checked statements and proofs and leaves the comparison field empty. A `checked_report` also maps its report rows to that list. Reader labels describe the report. Check the underlying review state before counting any judgment as accepted.

### Prepare a row file

Generate a draft with `python3 -m scripts.public_release_report_rows --template PAPER`. Match each result to its source identifiers. A full report row starts with a standard statement label. Use `scripts.report_statement_labels.format_heading` to render it. The `categories` keys match those labels. A recorded impact follows the category in parentheses. Check the proof note separately. The optional `display_order` must contain each row digest exactly once. Put main-text results first. Use the memo’s exact section anchor and a short label such as “Endpoint case” or “Proof of Proposition 2”. For a shared section, pin the line that explains this result with `paragraph_sha256`. Keep the section anchor as a fallback.

Check the export against the reviewed records before updating a release registry. A digest generated from the proposed files alone cannot establish review. Build the site with `--preview` to inspect drafts locally. Then run the normal site build on the registered version and follow the links in the rendered table.

## Join the reviewed public reports

This example selects papers with the `report` setting in
`config/public_documentation.json`. To include accepted classifications from
papers with the `full` setting too, use the
[clause-level join](examples/portable-classification/README.md#join-accepted-public-classifications).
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

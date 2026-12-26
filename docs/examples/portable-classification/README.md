# Join the portable records

Install `pandas` separately for analysis. From the repository root, the
following uses the ordinary paper, source-map, item, clause and target keys.
It keeps source claims without a target and allows multiple targets and
comparisons. A downstream analysis can choose a primary comparison explicitly;
the join does not silently pick one or fill in missing judgments.
Filter `observation_role` to `current` when counting current comparisons;
`prior_review` rows remain available separately. A comparison covering several
clauses appears once per clause: deduplicate by paper, source-map hash and
`comparison_id` when counting comparisons, or choose another explicit unit.

```python
import hashlib
import json
from pathlib import Path
import pandas as pd

folder = Path("docs/examples/portable-classification")
raw = (folder / "source_map.json").read_bytes()
source = json.loads(raw)
map_sha = hashlib.sha256(raw).hexdigest()
items = pd.DataFrame([
    {"paper": source["paper"], "source_map_sha256": map_sha,
     "source_item_id": item_id, "source_claim_atom_id": atom.get("id"),
     "statement": item.get("statement"), "source_kind": item.get("source_kind"),
     "statement_placement": item.get("statement_placement")}
    for item_id, item in source["items"].items()
    for atom in item.get("source_claim_atoms", []) or [{}]
], columns=["paper", "source_map_sha256", "source_item_id", "source_claim_atom_id",
            "statement", "source_kind", "statement_placement"])

source_key = ["paper", "source_map_sha256", "source_item_id", "source_claim_atom_id"]
raw_key = ["paper", "source_map_sha256", "source_item_id", "source_claim_atom_ids", "target_id"]
bindings = pd.DataFrame(json.loads((folder / "target_bindings.json").read_text()))
comparisons = pd.DataFrame(json.loads((folder / "comparisons.json").read_text()))
if bindings.empty:
    bindings = pd.DataFrame(columns=raw_key + ["lean_declaration", "target_sha256"])
if comparisons.empty:
    comparisons = pd.DataFrame(columns=raw_key + ["comparison_id", "observation_role"])
bindings = bindings.explode("source_claim_atom_ids").rename(columns={"source_claim_atom_ids": "source_claim_atom_id"})
comparisons = comparisons.explode("source_claim_atom_ids").rename(columns={"source_claim_atom_ids": "source_claim_atom_id"})
master = items.merge(bindings, on=source_key, how="left")
master = master.merge(comparisons, on=source_key + ["target_id"], how="left")
print(master[["source_item_id", "source_claim_atom_id", "target_id", "comparison_id", "observation_role"]])
```

Validate the records first as described in [Classification records](../../CLASSIFICATION_RECORDS.md).
A row with no target or comparison remains unassessed. This table describes
only the selected source-map inventory; it is not automatically the full paper.

## Inspect the pending findings

Run `python3 -m scripts.result_classification_intake` first. Each row below describes
one finding on one source item. A proof issue and a statement change can refer
to the same item. Count distinct findings by paper and finding ID. The records
cover selected issues, so this table cannot estimate an error rate.

```python
import json
from pathlib import Path
import pandas as pd

rows = []
for path in sorted(Path("papers").glob("*/audit/result_classification_intake.json")):
    intake = json.loads(path.read_bytes())
    source = json.loads((path.parent / "paper_statement_map.json").read_bytes())
    for finding in intake["findings"]:
        for scope in finding["affected_scopes"]:
            for item_id in scope["source_item_ids"]:
                item = source["items"][item_id]
                rows.append({
                    "paper": scope["paper"], "source_item": item_id,
                    "statement": item.get("statement"), "finding_id": finding["id"],
                    "kind": finding["kind"], "state": intake["state"],
                    "source_impact": finding.get("source_impact", {}).get("grade"),
                    "gap_impact": finding.get("gap_impact", {}).get("grade"),
                })
findings = pd.DataFrame(rows)
if not findings.empty:
    print(findings.drop_duplicates(["paper", "finding_id"]).groupby("kind").size())
```

## Join accepted public classifications

Use this last example in a checkout that contains accepted classification
files. It returns an empty table when only pending records are available.

The accepted public files have `components` and `evidence_items`, rather than
the portable format's `target_bindings` and `comparisons`. The same clause key
works for these files. This example reads every paper that currently has an
accepted public classification, preserving source items with no classified
clause. Install `pandas` separately and run from the repository root:

```python
import hashlib
import json
from pathlib import Path
import pandas as pd

source_rows, comparison_rows = [], []
for path in sorted(Path("papers").glob("*/audit/result_classification.json")):
    classification = json.loads(path.read_text())
    source_bytes = (path.parent / "paper_statement_map.json").read_bytes()
    source = json.loads(source_bytes)
    source_map_sha256 = hashlib.sha256(source_bytes).hexdigest()
    assert classification["paper"] == source["paper"]
    for item_id, item in source["items"].items():
        for atom in item.get("source_claim_atoms", []) or [{}]:
            source_rows.append({
                "paper": source["paper"], "source_map_sha256": source_map_sha256,
                "source_item_id": item_id,
                "source_claim_atom_id": atom.get("id"), "statement": item.get("statement"),
                "source_kind": item.get("source_kind"),
                "statement_placement": item.get("statement_placement"),
                "mapped_lean_route": atom.get("reviewed_lean_route"),
            })
    for component_id, component in classification["components"].items():
        evidence = classification["evidence_items"][component["source_item_id"]]
        target = evidence["target_projections"][component["scope"]["target_selector"]]
        for clause_id in component["source_claim_atom_ids"]:
            comparison_rows.append({
                "paper": classification["paper"], "source_item_id": component["source_item_id"],
                "source_claim_atom_id": clause_id, "comparison_id": component_id,
                "label": component["label"], "labels": component["labels"],
                "relationship": component.get("relationship"),
                "target_id": evidence.get("target_id"),
                "lean_declaration": evidence.get("lean_declaration"),
                "proof_relation": evidence.get("proof_relation"),
                "target_selector": component["scope"]["target_selector"],
                "expanded_target_sha256": target["expanded_target_sha256"],
            })
key = ["paper", "source_item_id", "source_claim_atom_id"]
sources = pd.DataFrame(source_rows, columns=key + [
    "source_map_sha256", "statement", "source_kind", "statement_placement", "mapped_lean_route"])
comparisons = pd.DataFrame(comparison_rows, columns=key + [
    "comparison_id", "label", "labels", "relationship", "target_id", "lean_declaration",
    "proof_relation", "target_selector", "expanded_target_sha256"])
master = sources.merge(comparisons, on=key, how="left")
unmatched = comparisons.merge(sources[key].drop_duplicates(), on=key, how="left", indicator=True)
unmatched = unmatched[unmatched["_merge"] == "left_only"].drop(columns="_merge")
print(master[[*key, "comparison_id", "target_id", "label"]].to_string(index=False))
print("Classifications with no matching source clause:", len(unmatched))
```

A missing label means no accepted component was joined; it is not an Exact
judgment. `unmatched` retains accepted components without a matching source
clause for inspection. Several components can match one clause. `mapped_lean_route` comes
from the source map, while the expanded-target digest comes from the accepted
component's selected target projection. `target_id` identifies the native Lean
specification; `lean_declaration` names its evidence endpoint, and
`proof_relation` distinguishes proof from refutation. The target ID is scoped
by paper and may use a different host's identifier in a portable package. These
IDs are join coordinates, not
proof that the source map is the exact version reviewed. `source_map_sha256`
identifies the map used for this table; it is not an asserted review binding.
Check retained source and target identities before combining different snapshots. The source maps
currently do not all provide structured statement placement.

The optional public component `relationship` is absent in older projections; its
absence does not mean `equivalent`.

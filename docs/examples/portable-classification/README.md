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

Run this example from the repository root with pandas installed. It keeps
every accepted comparison and every clause in the corresponding public source
maps. Some papers publish comparisons without a separate source map.
An outer join keeps those comparisons available for analysis.

```python
import hashlib
import json
from pathlib import Path
import pandas as pd
from scripts.result_classification import public_record_errors

source_rows, comparison_rows = [], []
for path in sorted(Path("papers").glob("*/audit/result_classification.json")):
    classification = json.loads(path.read_text())
    errors = public_record_errors(classification)
    paper = classification["paper"]
    if errors or paper != path.parents[1].name:
        raise ValueError((path, errors))
    version = {"paper": paper, "record_version": classification["public_content_sha256"]}
    map_path = path.with_name("paper_statement_map.json")
    if map_path.is_file():
        source_bytes = map_path.read_bytes()
        source = json.loads(source_bytes)
        source_map_sha256 = hashlib.sha256(source_bytes).hexdigest()
        assert source["paper"] == path.parents[1].name
        for item_id, item in source["items"].items():
            for atom in item.get("source_claim_atoms", []) or [{}]:
                source_rows.append({
                    **version, "source_map_sha256": source_map_sha256,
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
                **version, "map_available": map_path.is_file(),
                "source_item_id": component["source_item_id"],
                "source_claim_atom_id": clause_id, "comparison_id": component_id,
                "label": component["label"], "labels": component["labels"],
                "relationship": component.get("relationship"),
                "target_id": evidence.get("target_id"),
                "lean_declaration": evidence.get("lean_declaration"),
                "proof_relation": evidence.get("proof_relation"),
                "target_selector": component["scope"]["target_selector"],
                "expanded_target_sha256": target["expanded_target_sha256"],
            })
key = ["paper", "record_version", "source_item_id", "source_claim_atom_id"]
sources = pd.DataFrame(source_rows, columns=key + [
    "source_map_sha256", "statement", "source_kind", "statement_placement", "mapped_lean_route"])
comparisons = pd.DataFrame(comparison_rows, columns=key + [
    "map_available", "comparison_id", "label", "labels", "relationship", "target_id", "lean_declaration",
    "proof_relation", "target_selector", "expanded_target_sha256"])
master = sources.merge(comparisons, on=key, how="outer", validate="one_to_many",
                       indicator=True)
missing_map = master["_merge"].eq("right_only") & master["map_available"].eq(False)
master["join_status"] = master["_merge"].map({
    "both": "matched", "left_only": "unclassified", "right_only": "unmatched_clause"
}).astype(object)
master.loc[missing_map, "join_status"] = "map_unavailable"
print(master.groupby(["paper", "join_status"]).size())
```

`map_unavailable` means there is no separate map in this checkout.
`unmatched_clause` means the map exists but lacks the comparison's clause.
An `unclassified` clause has no accepted comparison in this join. Leave its
label blank.

Each comparison can span several clauses. To count comparisons, drop rows
without `comparison_id` and count distinct combinations of `paper`,
`record_version` and `comparison_id`. An empty table is expected when the
checkout contains only pending records.

`target_id` identifies the formal specification in that paper.
`lean_declaration` and `proof_relation` identify the evidence endpoint and
its role. A missing `relationship` in an older record leaves equivalence open.
`source_map_sha256` identifies the map read here. Verify the source and
target versions before combining snapshots.

## Keep a proof repair separate from the statement

Suppose a paper claims that zero equals zero. Its proof says that every
natural number equals zero, then substitutes zero. The argument fails at
one. The statement still holds by reflexivity.

This example uses the [synthetic target](target.lean) as if another repository
maintained the proof. Run it from a clean Git checkout with the
[Python dependencies](../../CLASSIFICATION_RECORDS.md#try-a-synthetic-example).
It reads the committed files and changes one comparison in memory.

```python
import hashlib
from pathlib import Path
from subprocess import check_output
from scripts.validate_portable_classification import parse_json, validate

repo = Path(".")
folder = "docs/examples/portable-classification"
revision = check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()

def read(name):
    return check_output(["git", "-C", repo, "show", f"{revision}:{folder}/{name}"])

source = read("source_map.json")
bindings = parse_json(read("target_bindings.json"))
target = hashlib.sha256(read("target.lean")).hexdigest()
assert all(b["target_sha256"] == target for b in bindings)
example = next(c for c in parse_json(read("comparisons.json")) if c["comparison_id"] == "first")
example["facts"]["material_differences"].append({
    "kind": "proof", "scope": "proof", "source_refuted": False,
    "source": "The example argument assumes every natural number equals zero.",
    "formalized": "Reflexivity proves zero equals zero directly.",
    "evidence_refs": ["README.md#keep-a-proof-repair-separate-from-the-statement", "target.lean"],
    "proof_change": {"subject": "source_proof", "kind": "defect_repair",
                     "origin_record_ref": None, "origin_pointer": None},
})
errors = validate(source, bindings, [example])
if errors:
    raise ValueError(errors)
print(revision, example["source_item_id"], example["proposed_classification"], example["state"])
```

The output ends in `theorem_1 exact pending`. The proposed statement label
stays exact. The proof change belongs to that comparison alone, even though
a second result uses the same Lean declaration. The origin fields are empty
because this exercise has no earlier proof review.

For a package in another repository, record its URL and commit alongside
the exported rows. Read the map, target and comparison at that commit.
Here the entire target is one file. For a real package, check the exact target
and dependencies specified by its binding. The validator checks the schema and
links. Compiling the proof and reviewing the source are separate steps.

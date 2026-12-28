"""A reader exclusion preserves the source inventory and proof accountability."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import public_release_report_links as links
from scripts import public_release_report_rows as rows
from scripts import report_memo_coverage as owner


class ReaderExclusion(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name) / "Fixture"
        (self.folder / "audit").mkdir(parents=True)
        self.text = "## 4. Results\n\n| Result | Comparison |\n| --- | --- |\n| Theorem 1 | **Exact.** |\n"
        row, = links.table_rows(self.text)
        self.record = dict(schema=2, paper="Fixture", report_sha256=rows.digest(self.text.encode()),
                           rows=[dict(result=row.result, row_sha256=row.sha256, links=[], categories={"exact": None})])
        self.items = {
            "main": dict(source_kind="theorem", source_status="direct_source_statement",
                         claim_bearing=True, semantic_contract={"spec_declaration": "Fixture.main"}),
            "case": dict(source_kind="example", source_status="empirical_support_example",
                         claim_bearing=True, semantic_contract={"spec_declaration": "Fixture.case"}),
        }
        self.inventory = dict(schema=1, source_format="tex", source_artifact_sha256="a"*64,
                              discovered_named_result_sha256="b"*64, results={
            sid: dict(kind=data["source_kind"], presentations=[], source_item_ids=[sid])
            for sid, data in self.items.items()})
        self.example = dict(numbering="unnumbered", printed_label="Numerical illustration",
                            printed_label_basis="reviewed_rendered_source", row_mappings=[],
                            reader_exclusion={"reason": "The empirical illustration is outside the theorem table."})
        self.theorem = dict(numbering="numbered", printed_label="Theorem 1",
                            printed_label_basis="reviewed_rendered_source",
                            row_mappings=[dict(report_label=row.result, row_sha256=row.sha256)])
        self.table = dict(schema=1, complete=True, source_inventory=self.inventory,
                          source_inventory_sha256=owner._canonical_sha256(self.inventory),
                          results=dict(main=self.theorem, case=self.example),
                          rows={row.sha256: dict(explanation_keys=[])})
        self.coverage = dict(paper="Fixture", schema=2, report_inventory_complete=True,
                             result_table=self.table, report_sha256=owner.report_content_sha256(self.text))
        self.graph = {sid: dict(graph_sha256="c"*64, proof_endpoint_sha256=endpoint*64,
                                proof_realization_sha256=proof*64, proof_status="proved",
                                proof_relation="proves")
                      for sid, endpoint, proof in (("main", "d", "e"), ("case", "f", "1"))}

    def inputs(self):
        source = dict(paper="Fixture", source_artifact_sha256="a"*64, items=self.items,
                      source_named_result_inventory_review=dict(complete=True,
                          source_artifact_sha256="a"*64, discovered_named_result_sha256="b"*64))
        raw = json.dumps(source).encode()
        (self.folder / rows.SOURCE).write_bytes(raw)
        files = {rows.SOURCE: raw, rows.COVERAGE: json.dumps(self.coverage).encode()}
        self.record["source_files"] = {path: rows.digest(data) for path, data in files.items()}
        files[links.REPORT] = self.text.encode()
        return {"papers/Fixture/" + name: data for name, data in files.items()}

    def errors(self, items=None):
        self.inputs()
        return owner._result_table_errors(self.folder, self.text, self.coverage, items or {})

    def export(self):
        files = self.inputs()
        with patch.object(rows, "_graph_sources", return_value=self.graph):
            return rows.export_tables({"Fixture": self.record}, files.__getitem__, set(files))

    def test_off_table_example_preserves_proof_but_earns_no_reader_row(self):
        before = copy.deepcopy(self.inventory)
        self.assertEqual(self.errors(), ())
        data = self.export()
        self.assertEqual(self.inventory, before)
        self.assertEqual([item["source_item_id"] for item in data["sources"]], ["main"])
        self.assertEqual(len(data["rows"]), 1)
        item, = data["excluded_sources"]
        self.assertEqual(item["source_item_id"], "case")
        self.assertEqual(item["reason"], self.example["reader_exclusion"]["reason"])
        self.assertEqual(item["coverage_sha256"], self.record["source_files"][rows.COVERAGE])
        for key, value in self.graph["case"].items():
            self.assertEqual(item[key], value)
        self.assertNotIn("row_sha256", item)
        self.assertNotIn("label", item)

    def test_refuse_numbered_or_unreviewed_items_and_inconsistent_mappings(self):
        for change in (dict(numbering="numbered"), dict(printed_label=""),
                       dict(printed_label_basis="needs_review"), dict(reader_exclusion=None),
                       dict(reader_exclusion={"reason": " "}), dict(reader_exclusion={"reason": True}),
                       dict(reader_exclusion={"reason": "Outside scope.", "label": "exact"}),
                       dict(row_mappings=self.theorem["row_mappings"]),
                       dict(grouping_reason="Joint row.")):
            with self.subTest(change=change), patch.dict(self.example, change):
                self.assertTrue(self.errors())
                with self.assertRaisesRegex(ValueError, "Invalid reader exclusion"):
                    self.export()
        for obj, change in ((self.coverage, dict(schema=3)), (self.table, dict(complete=False)),
                            (self.coverage, dict(report_sha256="a"*64)),
                            (self.table, dict(source_inventory_sha256="a"*64)),
                            (self.items["case"], dict(source_status="proof_support_example")),
                            (self.items["case"], dict(source_kind="claim"))):
            with self.subTest(change=change), patch.dict(obj, change):
                self.assertTrue(self.errors())
                with self.assertRaisesRegex(ValueError, "Invalid reader exclusion"):
                    self.export()

    def test_rehashed_inventory_cannot_hide_a_theorem_or_numbered_presentation(self):
        self.table["results"]["main"] = copy.deepcopy(self.example)
        self.inventory["results"]["main"]["kind"] = "example"
        self.table["source_inventory_sha256"] = owner._canonical_sha256(self.inventory)
        self.assertTrue(any("Invalid reader exclusion" in e for e in self.errors()))
        with self.assertRaisesRegex(ValueError, "Invalid reader exclusion"):
            self.export()
        self.table["results"]["main"] = self.theorem
        self.inventory["results"]["main"]["kind"] = "theorem"
        self.inventory["results"]["case"]["presentations"] = [{"source_label": "Example 9"}]
        self.table["source_inventory_sha256"] = owner._canonical_sha256(self.inventory)
        with self.assertRaisesRegex(ValueError, "Invalid reader exclusion"):
            self.export()

    def test_no_missing_duplicate_or_unproved_proof_credit(self):
        with patch.dict(self.graph["case"], proof_status=None):
            with self.assertRaisesRegex(ValueError, "requires a checked proof"):
                self.export()
        with patch.dict(self.graph, omitted=self.graph["main"]):
            with self.assertRaisesRegex(ValueError, "without a report row"):
                self.export()
        with patch.dict(self.record["rows"][0], proof_item_ids=["main", "case"]):
            with self.assertRaisesRegex(ValueError, "also has a reader row"):
                self.export()
        self.example.pop("reader_exclusion")
        self.assertTrue(any("one or more distinct" in e for e in self.errors()))
        with self.assertRaisesRegex(ValueError, "without a report row"):
            self.export()

    def test_exclusion_does_not_waive_a_required_memo(self):
        self.items["case"]["source_defect_ids"] = ["formula"]
        errors = self.errors({"defect/formula": {"disposition": "memo"}})
        self.assertTrue(any("has no exact Section 4 memo mapping" in e for e in errors))

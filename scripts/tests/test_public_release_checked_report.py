"""Checked reports preserve source and proof identity across grouped rows."""
from copy import deepcopy
from hashlib import sha256
import json
import unittest
from unittest.mock import patch

from scripts import public_release_documentation as docs
from scripts import public_release_report_links as links
from scripts import public_release_report_rows as rows
from scripts import public_release_result_index as index
from scripts.classification_rules import digest
from scripts.tests import test_public_result_index as fixtures


def raw(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2) + "\n").encode()


class CheckedReportTest(unittest.TestCase):
    prefix = "papers/Example/"
    memo = "docs/SOURCE_CLARIFICATIONS.md"
    config = "config/report_links/Example.json"

    def setUp(self):
        base = fixtures.CheckedIndexTest()
        base.setUp()
        self.files = base.files
        self.files[self.prefix + "PaperInterface.lean"] += b"def second : Prop := True\n"
        self.files[self.prefix + "ProofInterface.lean"] += b"theorem next_checked : second := trivial\n"
        self.scope = base.scope
        self.index = base.record
        self.index["results"].append(dict(base.item, component_id="c2", source_item_id="t2",
            result="Theorem 2", statement_line=3, proof_line=3,
            journal_url="https://doi.org/10.1234/b",
            statement_name_sha256=sha256(b"second").hexdigest(),
            proof_name_sha256=sha256(b"next_checked").hexdigest()))
        self.scope["lean_sha256"] = self.index["lean_sha256"] = docs.lean_digest(
            set(self.files), self.files.__getitem__)
        self.scope["human_review"] = "0/2"
        self.scope["results"] = "Theorems 1 and 2."
        base.prepare()
        original = dict(self.scope, report_files={k: self.scope["report_files"][k]
                                                 for k in (docs.REPORT, index.INDEX)})
        approval = dict(content=self.index["public_content_sha256"], scope=rows.digest(raw(original)),
                        files=digest(original["report_files"]))
        reviews = patch.object(docs.review, "reviewed_reports", return_value={"Example": approval})
        reviews.start()
        self.addCleanup(reviews.stop)
        self.files[docs.POLICY] = raw({"Example":"checked_report"})
        self.scope["public_documentation"] = "checked_report"
        self.files[self.prefix + self.memo] = b"# Notes\n\n## Bid range\n\nAssume positive bids.\n"
        self.text = "# Final Validation Report: Paper\n\n"
        for n in range(1, 22):
            self.text += f"## {n}. " + ("Closeout Status" if n == 21 else "Section") + "\n\n"
            if n == 3:
                self.text += "[Source](https://example.org/paper)\n\n"
            elif n == 4:
                self.text += ("| Result | Comparison with the paper |\n| --- | --- |\n"
                              "| Theorems 1 and 2 | **Exact with typos (very minor).** A subscript is missing. |\n\n")
            elif n == 20:
                self.text += "| Result | Lean |\n| --- | --- |\n"
                for item in self.index["results"]:
                    self.text += f"| {item['result']} | {index._links(item)} |\n"
                self.text += "\n"
            elif n == 21:
                self.text += "Completion status: formalized\n"
        cell, = links.table_rows(self.text)
        self.row = dict(result=cell.result,row_sha256=cell.sha256,categories={"typos":"very_minor"},
                        source_item_ids=["t1","t2"],component_ids=["c1","c2"],
                        links=[dict(label="Bids",href=self.memo+"#bid-range")])
        self.mapping = dict(schema=3, paper="Example", rows=[self.row])
        self.refresh()

    def refresh(self):
        self.files[self.prefix + docs.REPORT] = self.text.encode()
        pins = {k:rows.digest(self.files[self.prefix+k]) for k in (docs.REPORT,index.INDEX,self.memo)}
        self.scope["report_files"] = pins
        self.files[self.prefix + "scope.json"] = raw(self.scope)
        self.mapping.update(scope_sha256=rows.digest(raw(self.scope)),report_sha256=pins[docs.REPORT],
                            source_files={index.INDEX:pins[index.INDEX]},documents={self.memo:pins[self.memo]})
        self.files[self.config] = raw(self.mapping)

    def check(self, trusted=False):
        return docs.validate_folder("Example", set(self.files), self.files.__getitem__,
                                    "checked_report", trusted=trusted)

    def test_grouped_row_preserves_each_proof_and_edition(self):
        scope = self.check()
        get = self.files.__getitem__
        records, projected = rows.check_release(set(self.files),get,{"Example":scope},required=True)
        self.assertIn("More information", projected["Example"])
        self.assertIn("#bid-range",projected["Example"])
        self.assertNotIn("More information", self.text)
        self.assertEqual(rows.make_template("Example",set(self.files),get,{"Example":scope}),self.mapping)
        tables = rows.export_tables(records,get,set(self.files))
        self.assertEqual(tables["rows"][0]["categories"],{"typos":"very_minor"})
        self.assertTrue(tables["rows"][0]["comparison"].startswith("**Exact with typos"))
        for source,item in zip(tables["sources"],self.index["results"],strict=True):
            self.assertEqual(source["checked_result"],item["result"])
            self.assertEqual(source["source_url"],item.get("journal_url",self.index["source_url"]))
            for field in (*index.PROOF_FIELDS,*index.FILE_FIELDS):
                self.assertEqual(source[field],item[field])

    def test_exactly_one_row_per_original_item(self):
        for update in (dict(component_ids=["c1"],source_item_ids=["t1"]),
                       dict(source_item_ids=["t2","t1"]),
                       dict(component_ids=["c1","c1"],source_item_ids=["t1","t1"]),
                       dict(component_ids=["c1","c2","c3"]),
                       dict(component_ids=["c1","missing"]),dict(source_item_ids=[]),
                       dict(component_ids=[]),dict(source_presentation_id="instead"),
                       dict(context="Unsupported"),dict(categories={"exact":None}),
                       dict(categories={"typos":"minor"}),dict(categories={"typos":None})):
            with self.subTest(update=update),self.assertRaises(ValueError):
                self.mapping["rows"] = [dict(self.row,**update)]
                self.refresh()
                self.check()

    def test_recomputed_pins_cannot_change_status_ledger_or_edition(self):
        original = self.text
        for before,after in (("status: formalized","status: partially formalized"),
                             ("## 12.","## 13."),("#L2","#L3"),("[Proof]","[Statement]"),
                             ("Theorem 2 |","Theorem 3 |"),("/10.1234/b","/10.1234/x"),
                             ("https://example.org/paper","https://example.org/draft")):
            with self.subTest(before=before),self.assertRaises(ValueError):
                self.text = original.replace(before,after)
                self.refresh()
                self.check()

    def test_recomputed_source_pin_cannot_change_checked_facts(self):
        for field,value in (("proof_realization_sha256","9"*64),("expanded_target_sha256","8"*64),
                            ("source_item_id","t3"),("journal_url","https://doi.org/10.1234/z")):
            with self.subTest(field=field),self.assertRaisesRegex(ValueError,"independently reviewed"):
                changed = deepcopy(self.index)
                changed["results"][1][field] = value
                del changed["public_content_sha256"]
                changed["public_content_sha256"] = digest(changed)
                self.files[self.prefix+index.INDEX] = raw(changed)
                self.refresh()
                self.check()

    def test_ledger_cannot_be_a_fenced_example(self):
        self.text = self.text.replace("| Result | Lean |","~~~\n| Result | Lean |").replace("## 21.","~~~\n## 21.")
        self.refresh()
        with self.assertRaisesRegex(ValueError,"ledger"):
            self.check()

    def test_memo_and_scope_pins(self):
        self.files[self.prefix+self.memo] += b"\n## Bid range\n"
        with self.assertRaisesRegex(ValueError,"stale"):
            self.check()
        self.refresh()
        with self.assertRaisesRegex(ValueError,"ambiguous"):
            self.check()
        self.files[self.prefix+self.memo] = b"# Changed heading\n"
        self.refresh()
        with self.assertRaisesRegex(ValueError,"missing"):
            self.check()
        self.scope["human_review"] = "1/2"
        self.refresh()
        with self.assertRaisesRegex(ValueError,"independently reviewed"):
            self.check()

    def test_trusted_selection_rejects_resealed_text(self):
        pins = {"reports":{"Example":rows.digest(self.files[self.config])}}
        with patch.object(links,"load",return_value=pins):
            self.check(trusted=True)
            self.text += "\nUnselected note.\n"
            self.refresh()
            with self.assertRaisesRegex(ValueError,"trusted reader"):
                self.check(trusted=True)

    def test_export_rejects_untracked_memberships(self):
        changed = deepcopy(self.mapping)
        changed["rows"][0]["component_ids"].reverse()
        with self.assertRaises(ValueError):
            rows.export_tables({"Example":changed},self.files.__getitem__,set(self.files))
        del self.files[self.config]
        with self.assertRaises(ValueError):
            self.check()

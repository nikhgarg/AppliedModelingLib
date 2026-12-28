"""Regression tests for navigation of released report records."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import report_lookup as lookup


class ReportLookupTests(unittest.TestCase):
    def setUp(self):
        self.prefix = "papers/P/"
        self.files = {
            self.prefix + "PaperInterface.lean": b"def statement := True",
            self.prefix + "ProofInterface.lean": b"\ntheorem proof : True := trivial",
            self.prefix + "docs/Notes.md": b"## Topic\n\nFirst.\n\nSecond.\n\n<a id=\"end\"></a>\n",
        }
        self.key = dict(paper="P", report_sha256="report", row_sha256="row")
        self.row = dict(self.key, row_number=1, result="Theorem 1", reader_comparison="**Exact.**")
        self.record = {"rows": [dict(row_sha256="row", links=[])]}
        self.tables = {"rows": [self.row], "sources": []}
        self.data = set(self.files), self.files.__getitem__, {}, {"P": self.record}

    def lookup(self, *args, **kwargs):
        with patch.object(lookup.rows, "export_tables", return_value=self.tables):
            return lookup.lookup(self.data, "P", *args, **kwargs)

    def test_head_reader_keeps_one_version_and_ignores_local_edits(self):
        from scripts.tests.test_paper_contribution import GitFixture
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            repo = GitFixture(root)
            paths = ("papers/A/scope.json", "papers/A/ProofInterface.lean", "a.md")
            for name in paths:
                path = root / name
                path.parent.mkdir(exist_ok=True, parents=True)
                path.write_bytes(b"earlier")
            (root / "linked.md").symlink_to("a.md")
            repo.commit("published files")
            for name in paths:
                (root / name).write_bytes(b"draft")
            sha, tracked, read = lookup._head_files(root)
            self.assertEqual(sha, repo.git("rev-parse", "HEAD"))
            repo.commit("changed since query started")
            for name in paths:
                self.assertIn(name, tracked)
                self.assertEqual(read(name), b"earlier")
            for name in ("linked.md", "absent"):
                with self.assertRaises(ValueError):
                    read(name)

    def test_head_requires_matching_trusted_registry(self):
        with patch.object(lookup, "_head_files", return_value=("tag", set(), lambda _: b"committed")), \
                patch.object(lookup.links, "regular", return_value=b"different"):
            with self.assertRaisesRegex(ValueError, "registry differs"):
                lookup.committed_checkout(None)
        with patch.object(lookup.rows, "export_tables", return_value=self.tables):
            self.assertNotIn("lake build", lookup.lookup(self.data, "P", show_build=False))

    def test_label_or_display_number_never_partial_or_ambiguous(self):
        self.tables["rows"].append(dict(self.row, row_number=2, row_sha256="other"))
        self.assertIn("1. Theorem 1\n2. Theorem 1", self.lookup())
        with self.assertRaisesRegex(ValueError, "Ambiguous.*1, 2"):
            self.lookup("THEOREM   1")
        for result in ("Theorem", "Theorem 10"):
            with self.assertRaisesRegex(ValueError, "No exact"):
                self.lookup(result)
        self.assertIn("1. Theorem 1", self.lookup(number=1))

    def test_group_keeps_support_separate_and_excludes_unrelated_sources(self):
        contract = dict(spec_declaration="P.spec", evidence_declaration="P.checked", evidence_mode="proves")
        items = {"clause": dict(semantic_contract=contract)}
        self.files[self.prefix + lookup.rows.SOURCE] = json.dumps(dict(paper="P", items=items)).encode()
        clause = dict(self.key, source_item_id="clause", origin="proof_item",
                      proof_endpoint_sha256="pin", proof_relation="proves")
        self.tables["sources"] = [
            clause, dict(self.key, source_item_id="support", origin="statement_map"),
            dict(clause, paper="Q"), dict(clause, report_sha256="old"), dict(clause, row_sha256="other")]
        output = self.lookup("theorem  1")
        self.assertIn("Linked records (2)", output)
        self.assertIn("P.spec", output)
        self.assertEqual(output.count("P.checked"), 1)
        self.assertIn("support\n    No proof endpoint recorded", output)
        self.assertIn("No memo links recorded", output)
        self.assertIn("lake build +P.PaperInterface +P.ProofInterface", output)
        clause["proof_relation"] = "definitionally_realizes"
        with self.assertRaisesRegex(ValueError, "Inconsistent"):
            self.lookup(number=1)

    def test_checked_destinations_and_comparison_names_stay_distinct(self):
        source = dict(self.key, source_item_id="key", origin="checked_result",
                      source_url="https://example.org/edition", proof_endpoint_sha256="pin",
                      statement_file="PaperInterface.lean", statement_line=1,
                      proof_file="ProofInterface.lean", proof_line=2)
        self.tables["sources"] = [source]
        output = self.lookup("Theorem 1")
        self.assertIn("papers/P/PaperInterface.lean:1  statement", output)
        self.assertIn("papers/P/ProofInterface.lean:2  proof", output)
        self.assertIn(source["source_url"], output)
        source.update(origin="comparison", target_id="P.statement", lean_declaration="P.realization",
                      proof_relation="definitionally_realizes")
        output = self.lookup(number=1)
        self.assertIn("P.realization (definitionally_realizes)", output)
        self.assertNotIn(".lean:2", output)

    def test_memo_pin_takes_priority_over_shared_heading(self):
        link = dict(label="Notes", href="docs/Notes.md#topic")
        self.record["rows"][0]["links"].append(link)
        self.assertIn("Notes.md:1", self.lookup(number=1))
        link["paragraph_sha256"] = lookup.rows.digest(b"Second.")
        self.assertIn("Notes.md:5", self.lookup(number=1))
        link["paragraph_sha256"] = lookup.rows.digest(b"Absent.")
        with self.assertRaisesRegex(ValueError, "paragraph"):
            self.lookup(number=1)
        link.pop("paragraph_sha256")
        link["href"] = "docs/Notes.md#end"
        self.assertIn("Notes.md:7", self.lookup(number=1))

    def test_search_accepts_author_names_and_title_fragments_in_any_order(self):
        name = self.prefix + "scope.json"
        self.data[0].add(name)
        self.files[name] = json.dumps(dict(
            title="Test–Optional Policies", authors="J. René",
            id="P", repository_visibility="public",
        )).encode()
        for query in ("test optional", "test-optional", "rene", "Rene policies", "policies TEST"):
            self.assertEqual(list(lookup.catalogue(self.data, query)), ["P [report]  Test–Optional Policies"])
        self.assertEqual(list(lookup.catalogue(self.data, "Unknown policies")), [])
        with self.assertRaisesRegex(ValueError, "title"):
            list(lookup.catalogue(self.data, "   "))

    def test_search_titles_and_route_external_work_to_its_owner(self):
        from scripts.tests.test_public_release_external_references import fixture_reference
        ref = fixture_reference()
        name = "papers/ExampleExternal/external.json"
        self.files[name] = json.dumps(ref).encode()
        data = set(self.files), self.files.__getitem__, {}, {}
        self.assertEqual(list(lookup.catalogue(data, "EXTERNAL paper")),
                         ["ExampleExternal [external]  External Paper"])
        result = lookup.lookup(data, "ExampleExternal")
        self.assertIn(ref["links"]["report"], result)
        self.assertNotIn("lake build", result)
        ref["links"]["report"] = "https://example.org/elsewhere"
        self.files[name] = json.dumps(ref).encode()
        with self.assertRaises(ValueError):
            lookup.lookup(data, "ExampleExternal")

    def test_scope_list_never_creates_rows_or_missing_interfaces(self):
        data = {self.prefix + "PaperInterface.lean"}, None, {"P": {"results": "Lemma 2"}}, {}
        output = lookup.lookup(data, "P")
        self.assertIn("Lemma 2", output)
        self.assertNotIn("ProofInterface", output)
        with self.assertRaisesRegex(ValueError, "No local report"):
            lookup.lookup(data, "P", "Lemma 2")
        with self.assertRaisesRegex(ValueError, "Unknown public paper"):
            lookup.lookup(data, "Q")


if __name__ == "__main__":
    unittest.main()

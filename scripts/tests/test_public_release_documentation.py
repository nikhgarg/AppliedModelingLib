"""Paper documentation is selected independently of formalization status."""
import json
import unittest

from scripts import public_release_documentation as docs
from scripts.public_release_external_references import render_rows, validate_reference
from scripts.tests.test_public_release_external_references import fixture_reference


class ResultListTests(unittest.TestCase):
    def setUp(self):
        self.files = {
            "papers/Example.lean": b"import Example.PaperInterface\n",
            "papers/Example/PaperInterface.lean": b"theorem example : True := trivial\n",
        }
        self.row = {
            "schema": 1, "id": "Example", "repository_visibility": "public",
            "public_documentation": "scope_only", "title": "Paper", "authors": "Example Author",
            "publication": "Journal, 2026", "publication_year": 2026,
            "source_url": "https://example.org", "status": "partially formalized",
            "human_review": "0/4", "results": "Lemma 2. Parts of Theorems 3–5.",
            "lean_sha256": docs.lean_digest(set(self.files), self.files.__getitem__),
        }
        self.files["papers/Example/README.md"] = docs.render_readme(self.row).encode()
        self.files["papers/Example/scope.json"] = json.dumps(self.row).encode()

    def check(self):
        return docs.check_projection(set(self.files), self.files.__getitem__, public_tree=True)

    def test_result_list_is_default_and_exact(self):
        self.assertEqual(self.check()["Example"], self.row)
        for extra in ("docs/packet.pdf", "audit/log.json", "status.json", "Report.md"):
            name = "papers/Example/" + extra
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                self.files[name] = b"{}"
                self.check()
            self.files.pop(name)
        for key in ("papers/Example/README.md", "papers/Example/PaperInterface.lean"):
            self.files[key] += b" "
            with self.assertRaises(ValueError):
                self.check()
            self.files[key] = self.files[key][:-1]

    def test_prose_and_extra_fields_are_rejected(self):
        for change in ({"results": "Theorem 2 has an error."}, {"audit": "text"},
                       {"human_review": "10/1"}, {"repository_visibility": "private_only"}):
            row = dict(self.row, **change)
            self.files["papers/Example/scope.json"] = json.dumps(row).encode()
            self.files["papers/Example/README.md"] = docs.render_readme(row).encode()
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check()

    def test_full_report_requires_opt_in(self):
        self.files = {"papers/Test/status.json": b'{"repository_visibility":"public"}'}
        with self.assertRaises(ValueError):
            self.check()
        self.files[docs.POLICY] = b'{"Test":"full"}'
        self.assertEqual(self.check(), {})

    def test_external_results_exclude_detail_links(self):
        row = fixture_reference()
        row.pop("public_documentation")
        row["results"] = "Theorems 1–2."
        with self.assertRaises(ValueError):
            validate_reference(row, row["id"])
        for key in ("report", "theorem_index"):
            row["links"].pop(key)
        output = render_rows([validate_reference(row, row["id"])])
        self.assertIn(row["results"], output)
        self.assertNotIn("Report", output)
        self.assertNotIn("Theorem index", output)

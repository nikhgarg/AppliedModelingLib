"""A checked result list cannot silently become an author-facing finding."""
from copy import deepcopy
import hashlib
import json
import unittest
from unittest.mock import patch

from scripts import public_release_documentation as docs, public_release_result_index as index
from scripts import public_release_report_rows as rows
from scripts.classification_rules import digest


def enc(obj):
    return json.dumps(obj, sort_keys=True).encode()


class CheckedIndexTest(unittest.TestCase):
    def setUp(self):
        self.prefix = "papers/Example/"
        self.files = {
            "papers/Example.lean": b"import Example.ProofInterface\n",
            self.prefix + "PaperInterface.lean": b"namespace Example\ndef claim : Prop := True\n",
            self.prefix + "ProofInterface.lean": b"namespace Example\ntheorem checked : claim := trivial\n",
        }
        self.scope = dict(schema=1, id="Example", repository_visibility="public",
                          public_documentation="result_index", title="Paper", authors="Authors",
                          publication="Journal", publication_year=2020, status="formalized",
                          source_url="https://example.org/paper", human_review="0/1",
                          results="Theorem 1.", lean_sha256=docs.lean_digest(set(self.files), self.files.__getitem__))
        item = dict(result="Theorem 1", component_id="c1", source_item_id="t1",
                    statement_file="PaperInterface.lean", statement_line=2,
                    proof_file="ProofInterface.lean", proof_line=2,
                    source_bundle_sha256="1"*64, proof_endpoint_sha256="2"*64,
                    proof_realization_sha256="3"*64, expanded_target_sha256="4"*64,
                    statement_name_sha256=hashlib.sha256(b"claim").hexdigest(),
                    proof_name_sha256=hashlib.sha256(b"checked").hexdigest(),
                    proof_relation="proves", proof_status="proved")
        self.item = item
        self.record = dict(schema=1, paper="Example", results=[item],
                           source_url=self.scope["source_url"], lean_sha256=self.scope["lean_sha256"])
        self.files[docs.POLICY] = enc({"Example": "result_index"})
        self.prepare()
        self.trusted = {"Example": dict(content=self.record["public_content_sha256"],
            scope=hashlib.sha256(self.files[self.prefix + "scope.json"]).hexdigest(),
            files=digest(self.scope["report_files"]))}

    def prepare(self):
        self.record.pop("public_content_sha256", None)
        self.record["public_content_sha256"] = digest(self.record)
        self.files[self.prefix + index.INDEX] = enc(self.record)
        self.files[self.prefix + docs.REPORT] = index.render(self.scope, self.record).encode()
        self.scope["report_files"] = {p: rows.digest(self.files[self.prefix + p])
                                      for p in (index.INDEX, docs.REPORT)}
        self.files[self.prefix + "scope.json"] = enc(self.scope)
        self.files[self.prefix + "README.md"] = docs.render_readme(self.scope).encode()

    def check(self, trusted=False):
        return docs.validate_folder("Example", set(self.files), self.files.__getitem__,
                                    "result_index", trusted=trusted)

    def checked_artifacts(self):
        from pathlib import Path
        from scripts import public_release_candidate_guard as guard

        def read(_repo, args):
            self.assertEqual(args[0], "show")
            self.assertTrue(args[1].startswith("pinned:"))
            return self.files[args[1].split(":", 1)[1]]

        with patch.object(guard, "_git_bytes", side_effect=read), \
                patch.object(docs.review, "reviewed_reports", return_value=self.trusted):
            return guard._checked_index_artifacts(Path("."), "pinned", set(self.files))

    def test_guard_only_admits_a_reviewed_index(self):
        name = self.prefix + index.INDEX
        self.assertEqual(self.checked_artifacts(), ({name}, []))
        self.item["result"] = "Theorem 2"
        self.prepare()
        accepted, issues = self.checked_artifacts()
        self.assertFalse(accepted)
        self.assertIn("independently reviewed", str(issues))

    def test_guard_rejects_unselected_or_misplaced_index(self):
        for policy in ("scope_only", "report", "full"):
            with self.subTest(policy=policy):
                self.files[docs.POLICY] = enc({"Example": policy})
                accepted, issues = self.checked_artifacts()
                self.assertFalse(accepted)
                self.assertIn("not selected", str(issues))
        self.files[docs.POLICY] = enc({"Example": "result_index"})
        self.files[self.prefix + "other/" + index.INDEX] = self.files.pop(self.prefix + index.INDEX)
        accepted, issues = self.checked_artifacts()
        self.assertFalse(accepted)
        self.assertIn("not selected", str(issues))

    def test_guard_rejects_missing_policy_and_modified_lean(self):
        del self.files[docs.POLICY]
        accepted, issues = self.checked_artifacts()
        self.assertFalse(accepted)
        self.assertIn("missing candidate file", str(issues))
        self.files[docs.POLICY] = enc({"Example": "result_index"})
        self.files[self.prefix + "ProofInterface.lean"] += b"-- modified\n"
        accepted, issues = self.checked_artifacts()
        self.assertFalse(accepted)
        self.assertIn("changed Lean sources", str(issues))

    def test_checked_index_does_not_infer_a_comparison(self):
        self.item["journal_url"] = "https://doi.org/10.1234/x"
        self.prepare()
        scope = self.check()
        self.assertIn(b"[Uses journal version]", self.files[self.prefix + docs.REPORT])
        data = rows.make_template("Example", set(self.files), self.files.__getitem__, {"Example":scope})
        self.assertEqual(data["rows"][0]["links"], [])
        self.files["config/report_links/Example.json"] = enc(data)
        records, _ = rows.check_release(set(self.files), self.files.__getitem__, {"Example":scope}, required=True)
        tables = rows.export_tables(records, self.files.__getitem__, set(self.files))
        self.assertIsNone(tables["rows"][0]["comparison"])
        self.assertEqual(tables["sources"][0]["source_url"], self.item["journal_url"])
        self.assertEqual(tables["sources"][0]["proof_realization_sha256"], "3"*64)
        data["rows"][0]["context"] = "Unreviewed text."
        self.files["config/report_links/Example.json"] = enc(data)
        with self.assertRaisesRegex(ValueError, "commentary"):
            rows.check_release(set(self.files), self.files.__getitem__, {"Example":scope}, required=True)

    def test_recomputed_file_pins_do_not_grant_review_credit(self):
        with patch.object(docs.review, "reviewed_reports", return_value=self.trusted):
            self.check(trusted=True)
            self.item.update(result="Theorem 2")
            self.prepare()
            self.check()
            with self.assertRaisesRegex(ValueError, "independently reviewed"):
                self.check(trusted=True)

    def test_unsupported_inputs_and_unverified_links_are_rejected(self):
        for change in (dict(proof_line=True), dict(proof_line=1), dict(proof_line=3),
                       dict(statement_file="../PaperInterface.lean"), dict(statement_line=1),
                       dict(lean_declaration="Other.checked"), dict(target_id="Example.checked"),
                       dict(statement_name_sha256=hashlib.sha256(b"checked").hexdigest()),
                       dict(proof_name_sha256="0"*64),
                       dict(public_explanation="Not selected"), dict(proof_status="pending"),
                       dict(proof_realization_sha256="old"), dict(journal_url="https://example.org"),
                       dict(result="Theorem 1 | undocumented")):
            with self.subTest(change=change):
                r = deepcopy(self.record)
                r["results"][0].update(change)
                r.pop("public_content_sha256")
                r["public_content_sha256"] = digest(r)
                with self.assertRaises(ValueError):
                    index.validate(self.scope, r, self.files.__getitem__)

    def test_no_added_prose_or_private_sidecar(self):
        self.files[self.prefix + docs.REPORT] += b"\nAdditional prose\n"
        self.scope["report_files"][docs.REPORT] = rows.digest(self.files[self.prefix + docs.REPORT])
        self.files[self.prefix + "scope.json"] = enc(self.scope)
        with self.assertRaisesRegex(ValueError, "differs"):
            self.check()
        self.prepare()
        self.files[self.prefix + "audit/result_classification.json"] = b"{}"
        with self.assertRaisesRegex(ValueError, "unexpected"):
            self.check()

    def test_duplicate_component_or_result_is_rejected(self):
        self.record["results"].append(dict(self.item))
        self.prepare()
        with self.assertRaisesRegex(ValueError, "repeated"):
            self.check()

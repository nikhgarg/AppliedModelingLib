"""Paper documentation is selected independently of formalization status."""
import json
import unittest

from scripts import public_release_documentation as docs
from scripts.public_release_external_references import render_rows, validate_reference
from scripts.tests.test_public_release_external_references import fixture_reference


class ResultListTests(unittest.TestCase):
    def setUp(self):
        # Validate these miniature repository fixtures against their own
        # independent row inventory. No live release records are part of them.
        from pathlib import Path
        import tempfile
        from unittest.mock import patch
        from scripts import public_release_report_rows as records

        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        validator = Path(directory.name)
        (validator / Path(records.REGISTRY).name).write_text(json.dumps({"schema": 1, "reports": {}}))
        source = patch.object(records, "__file__", str(validator / Path(records.__file__).name))
        source.start()
        self.addCleanup(source.stop)
        self.pins = {name: json.dumps({"schema": 1, "reports": {}}).encode()
                     for name in (docs.review.BINDINGS, records.REGISTRY)}
        self.registry = validator / Path(docs.review.BINDINGS).name
        self.registry.write_bytes(self.pins[docs.review.BINDINGS])
        module = patch.object(docs.review, "__file__", str(self.registry.with_suffix(".py")))
        module.start()
        self.addCleanup(module.stop)
        self.files = {
            **self.pins,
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

    def test_scope_prose_describes_conditions_without_implying_endorsement(self):
        name = "papers/Example/PaperInterface.lean"
        for label in ("author-approved", "owner-approved", "project-approved",
                      "the authors have explicitly approved", "endorsed by the paper authors"):
            with self.subTest(label=label):
                self.files[name] = f"/-- {label} tie rule -/\n".encode()
                self.row["lean_sha256"] = docs.lean_digest(set(self.files), self.files.__getitem__)
                self.files["papers/Example/scope.json"] = json.dumps(self.row).encode()
                with self.assertRaisesRegex(ValueError, r"PaperInterface\.lean:1: .*approval label"):
                    self.check()
        self.files[name] = (b"/-- Approval voting. Each voter approved a candidate. -/\n"
                            b"def author_approved_corrected_model := True\n")
        self.row["lean_sha256"] = docs.lean_digest(set(self.files), self.files.__getitem__)
        self.files["papers/Example/scope.json"] = json.dumps(self.row).encode()
        self.check()

    def test_pinned_support_also_checks_approval_language(self):
        import hashlib
        name = "papers/Support/PaperInterface.lean"
        self.files[name] = b"/-!\nThe author-approved tie rule.\n-/\n"
        self.files[docs.SUPPORT] = json.dumps({
            "Example": {name: hashlib.sha256(self.files[name]).hexdigest()}
        }).encode()
        with self.assertRaisesRegex(ValueError, r"Support/PaperInterface\.lean:2: .*approval label"):
            self.check()

    def test_missing_and_forged_review_registry_are_rejected(self):
        self.check()
        self.files.pop(docs.review.BINDINGS)
        with self.assertRaisesRegex(ValueError, "omits"):
            self.check()
        self.files[docs.review.BINDINGS] = b'{"schema":1,"reports":{"extra":{}}}'
        with self.assertRaisesRegex(ValueError, "replace"):
            self.check()

    def test_full_guard_uses_the_same_reader_for_records_and_memos(self):
        from unittest.mock import patch
        from scripts import public_release_memo_coverage as coverage

        read, paths = self.files.__getitem__, set(self.files)
        expected = self.check()
        with patch.object(coverage, "check_all", side_effect=ValueError("stale memo")) as check:
            with self.assertRaisesRegex(ValueError, "stale memo"):
                docs.check_candidate(paths, read)
        check.assert_called_once_with({}, paths, read, expected)

    def test_prose_and_extra_fields_are_rejected(self):
        for change in ({"results": "Theorem 2 has an error."}, {"audit": "text"},
                       {"human_review": "10/1"}, {"repository_visibility": "private_only"}):
            row = dict(self.row, **change)
            self.files["papers/Example/scope.json"] = json.dumps(row).encode()
            self.files["papers/Example/README.md"] = docs.render_readme(row).encode()
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check()

    def test_full_report_requires_opt_in(self):
        self.files = {**self.pins, "papers/Test/status.json": b'{"repository_visibility":"public"}'}
        with self.assertRaises(ValueError):
            self.check()
        self.files[docs.POLICY] = b'{"Test":"full"}'
        self.assertEqual(self.check(), {})

    def test_full_paper_maintainer_choice_is_not_author_evidence(self):
        name = "papers/Test/status.json"
        memo = "docs/Scope.md"
        self.files = {**self.pins, docs.POLICY: b'{"Test":"full"}',
                      "papers/Test/PaperInterface.lean": b"/-- The authors approved the change. -/",
                      "papers/Test/" + memo: b"Scope decision"}
        record = {"kind": "repository-user-approved-clarified-model",
                  "statement": "Adopt this domain.", "artifact_path": memo}
        scope = {"kind": "author_approved_corrected_model", "approval": record}
        status = {"repository_visibility": "public", "formalization_scope": scope}
        self.files[name] = json.dumps(status).encode()
        with self.assertRaisesRegex(ValueError, "approval label"):
            self.check()
        record["kind"] = "repository-user-author-approval"
        self.files[name] = json.dumps(status).encode()
        self.check()
        del self.files["papers/Test/" + memo]
        with self.assertRaisesRegex(ValueError, "approval label"):
            self.check()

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

    def test_report_needs_opt_in_pins_and_identical_rows(self):
        import hashlib
        from scripts.result_classification import BEGIN, END, markdown_table
        prefix = "papers/Example/"
        rows = [{"result": "Lemma 2", "comparison": "**Exact.**", "component_ids": ["a"]}]
        comparison = {"paper": "Example", "projection": "public_result_classification_v2",
                      "state": "accepted", "display_rows": rows}
        comparison.update(components={"a": {"source_item_id": "item"}},
                          evidence_items={"item": {"source_bundle_sha256": "a"*64, "target_id": "target",
                              "lean_declaration": "proof", "proof_relation": "proves",
                              "proof_status": "proved", "proof_endpoint_sha256": "b"*64}})
        table = f"{BEGIN}\n{markdown_table(rows)}\n{END}\n"
        report = "".join(f"## {i}. Heading\n\n" + (table if i == 4 else "Body\n") for i in range(1, 22))
        self.files[prefix + docs.REPORT] = report.encode()
        self.files[prefix + docs.COMPARISON] = json.dumps(comparison).encode()
        memo = "docs/SOURCE_EXAMPLE.md"
        self.files[prefix + memo] = b"Example"

        def pin_files():
            pins = {key: hashlib.sha256(self.files[prefix + key]).hexdigest()
                    for key in (docs.REPORT, docs.COMPARISON, memo)}
            row = dict(self.row, public_documentation="report", report_files=pins)
            self.files[prefix + "README.md"] = docs.render_readme(row).encode()
            self.files[prefix + "scope.json"] = json.dumps(row).encode()

        from scripts.classification_rules import digest
        comparison["public_content_sha256"] = digest(comparison)
        self.files[prefix + docs.COMPARISON] = json.dumps(comparison).encode()
        pin_files()
        scope = self.files[prefix + "scope.json"]
        approved = {"Example": dict(scope=hashlib.sha256(scope).hexdigest(),
                                     files=digest(json.loads(scope)["report_files"]),
                                     content=comparison["public_content_sha256"])}
        self.files[docs.review.BINDINGS] = json.dumps({"schema": 1, "reports": approved}).encode()
        self.registry.write_bytes(self.files[docs.review.BINDINGS])
        with self.assertRaises(ValueError):
            self.check()
        self.files[docs.POLICY] = b'{"Example":"report"}'
        self.assertEqual(self.check()["Example"]["public_documentation"], "report")
        # Even a matching report table, new file pins and a fresh inner
        # digest cannot confer a review of a different proof endpoint.
        import copy
        swapped = copy.deepcopy(comparison)
        swapped["evidence_items"]["item"]["proof_endpoint_sha256"] = "c" * 64
        swapped.pop("public_content_sha256")
        swapped["public_content_sha256"] = digest(swapped)
        self.files[prefix + docs.COMPARISON] = json.dumps(swapped).encode()
        pin_files()
        with self.assertRaisesRegex(ValueError, "independently reviewed content"):
            self.check()
        self.files[prefix + docs.COMPARISON] = json.dumps(comparison).encode()
        self.files[prefix + memo] = b"Replacement"
        pin_files()
        with self.assertRaisesRegex(ValueError, "independently reviewed report"):
            self.check()
        self.files[prefix + memo] = b"Example"
        pin_files()
        for file in (docs.REPORT, docs.COMPARISON, memo):
            self.files[prefix + file] += b" "
            with self.assertRaises(ValueError):
                self.check()
            self.files[prefix + file] = self.files[prefix + file][:-1]
        for file in ("audit/receipt.json", "docs/SOURCE_PRIVATE.md", "docs/diagram.pdf"):
            self.files[prefix + file] = b"{}"
            with self.assertRaises(ValueError):
                self.check()
            self.files.pop(prefix + file)
        for changed in (report.replace(table, "```\n" + table + "```\n"),
                        report.replace("## 4. Heading", "## 3. Heading"),
                        report.replace(table, table + "\n" + markdown_table(rows) + "\n")):
            self.files[prefix + docs.REPORT] = changed.encode()
            pin_files()
            with self.assertRaises(ValueError):
                self.check()
        self.files[prefix + docs.REPORT] = report.encode()
        self.files[prefix + docs.COMPARISON] = ('{"state":"pending",' + json.dumps(comparison)[1:]).encode()
        pin_files()
        with self.assertRaises(ValueError):
            self.check()
        for change in ({"evidence_items": {}}, {"evidence_items": {"item": {}}},
                       {"components": {"x": {"source_item_id": "item"}}}, {"paper": "Other"}, {"projection": None}, {"state": "pending"},
                       {"display_rows": [{"result": "Lemma 3", "comparison": "**Exact.**"}]}):
            self.files[prefix + docs.COMPARISON] = json.dumps(dict(comparison, **change)).encode()
            pin_files()
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check()

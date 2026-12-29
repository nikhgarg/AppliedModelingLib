"""The report is a view of reviewed rows. Link data cannot alter their identities."""
from __future__ import annotations

import copy
import json
from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch

from scripts import public_release_report_links as links
from scripts import public_release_report_rows as rows
from scripts import public_release_documentation as docs


def encode(value):
    return (json.dumps(value, sort_keys=True) + "\n").encode()


class LinkTests(unittest.TestCase):
    def setUp(self):
        self.paper = "Example"
        self.prefix = "papers/Example/"
        self.memo = "docs/SOURCE_CLARIFICATIONS.md"
        self.path = "config/report_links/Example.json"
        self.ref = self.memo + "#boundary"
        self.text = f"""# Example

## 4. Results

| Result | Comparison |
| --- | --- |
| [Theorem 1]({self.ref}) | **Exact with source clarification.** Holds at zero. See [more]({self.ref}). |
| Theorem 2 | **Exact.** |

## 5. Proofs

See the first condition.
"""
        self.prose = "# Details\n\n## Boundary\n\n- The zero case follows by continuity.\n\n## Model\n\nOther details.\n"
        self.files = {
            docs.POLICY: encode({"Example": "full"}),
            self.prefix + "status.json": encode(dict(repository_visibility="public")),
            self.prefix + links.REPORT: self.text.encode(),
            self.prefix + self.memo: self.prose.encode(),
            self.prefix + rows.SOURCE: encode(dict(paper=self.paper, items={"one": {}, "two": {}})),
        }
        self.template = rows.make_template(self.paper, set(self.files), self.files.__getitem__, {})
        self.record = copy.deepcopy(self.template)
        for entry, key in zip(self.record["rows"], ("one", "two")):
            entry["source_item_ids"] = [key]
        self.row = self.record["rows"][0]
        self.row["context"] = "The source uses right continuity."
        self.link = self.row["links"][0]
        self.pin = rows.digest(b"- The zero case follows by continuity.")
        self.link.update(label="Source clarifications", paragraph_sha256=self.pin)

    def check(self, record=None, *, trusted=False):
        self.files[self.path] = encode(self.record if record is None else record)
        return rows.check_release(set(self.files), self.files.__getitem__, {},
                                  public_tree=trusted, required=True)

    def test_graph_requires_an_authenticated_pack_and_integer_selector(self):
        path = self.prefix + rows.SELECTOR
        for version, reason in [(2.0, "invalid current graph selector"), (2, "missing selected proof graph")]:
            self.files[path] = encode(dict(schema=version, graph_sha256="a" * 64))
            with self.assertRaisesRegex(ValueError, reason):
                self.check()

    def test_selected_proof_edges_and_absent_proofs_stay_separate(self):
        graph, endpoint, proof, spec = (letter * 64 for letter in "abcd")
        selector = self.prefix + rows.SELECTOR
        pack = self.prefix + f"audit/obligation_evidence/accepted_graphs/sha256/aa/{graph}.json"
        self.files[selector] = encode(dict(schema=2, graph_sha256=graph))
        self.files[pack] = b"owner-validated graph"
        endpoint_data = dict(spec_declaration_sha256=spec, relation="proves")
        proof_data = dict(**endpoint_data, proof_endpoint_sha256=endpoint)
        leaves = {endpoint: SimpleNamespace(semantic_payload=endpoint_data),
                  proof: SimpleNamespace(semantic_payload=proof_data)}
        route = dict(spec=[spec], proof_endpoint=[endpoint], proof_realization=[proof])
        routes = {"one": route, "two": {}}
        result = SimpleNamespace(leaves=leaves), dict(route_leaf_sha256s_by_source_item=routes)
        with patch("scripts.obligation_evidence_store.validate_packed_accepted_graph_material",
                   return_value=result) as owner:
            def get():
                return rows._graph_sources(self.paper, self.prefix, set(self.files), self.files.__getitem__, {})
            data = get()
            owner.assert_called_once_with(self.files[pack], self.paper, graph)
            self.assertEqual(data["one"]["proof_status"], "proved")
            self.assertEqual(data["one"]["proof_realization_sha256"], proof)
            self.assertIsNone(data["two"]["proof_status"])
            self.assertIsNone(data["two"]["proof_endpoint_sha256"])
            for key, replacement in [("proof_realization", []), ("proof_realization", [proof, proof]),
                                     ("proof_endpoint", []), ("spec", [])]:
                with patch.dict(route, {key: replacement}), self.assertRaisesRegex(ValueError, "proof edges"):
                    get()
            for key in ("relation", "proof_endpoint_sha256", "spec_declaration_sha256"):
                with patch.dict(proof_data, {key: "f" * 64}), self.assertRaisesRegex(ValueError, "proof edges"):
                    get()
            with patch.dict(routes, {"one": route}, clear=True):
                idx = list(rows._source_index(self.paper, self.text, set(self.files), self.files.__getitem__))
                with self.assertRaisesRegex(ValueError, "missing from selected graph"):
                    rows._resolve_sources(self.paper, self.record["rows"], idx)

    def test_split_rows_keep_the_printed_number_and_distinct_proofs(self):
        items = {k: {} for k in ("one", "two", "three")}
        self.files[self.prefix + rows.SOURCE] = encode(dict(paper=self.paper, items=items))
        self.record["source_files"][rows.SOURCE] = rows.digest(self.files[self.prefix + rows.SOURCE])
        key = self.row["row_sha256"]
        coverage = dict(paper=self.paper, result_table=dict(
            results={"one": dict(row_mappings=[dict(row_sha256=key)])}))
        raw = encode(coverage)
        self.files[self.prefix + rows.COVERAGE] = raw
        self.record["source_files"][rows.COVERAGE] = rows.digest(raw)
        self.row.pop("source_item_ids")
        graph = {sid: dict(proof_endpoint_sha256=char*64)
                 for sid, char in zip(items, "abc")}
        with patch.object(rows, "_graph_sources", return_value=graph):
            with self.assertRaisesRegex(ValueError, "without a report row"):
                self.check()
            for ids in ([], ["one", "three", "three"], ["unknown"], ["one", []]):
                self.row["proof_item_ids"] = ids
                with self.assertRaisesRegex(ValueError, "distinct proof items"):
                    self.check()
            self.row["proof_item_ids"] = ["one", "three"]
            records, _ = self.check()
            data = rows.export_tables(records, self.files.__getitem__, set(self.files))
            self.assertEqual([i["source_item_id"] for i in data["sources"]], ["one", "three", "two"])
            self.assertEqual(data["sources"][1]["coverage_result_ids"], ["one"])
            self.assertEqual(data["sources"][1]["proof_endpoint_sha256"], "c"*64)
            self.record["rows"][1]["proof_item_ids"] = ["two"]
            with self.assertRaisesRegex(ValueError, "distinct proof items"):
                self.check()

    def test_grouped_support_keeps_null_proof_without_displacing_the_theorem(self):
        items = {sid: {} for sid in ("one", "two", "model")}
        key = self.row["row_sha256"]
        for name, value in ((rows.SOURCE, dict(paper=self.paper, items=items)),
                            (rows.COVERAGE, dict(paper=self.paper, result_table=dict(
                                results={"one": dict(row_mappings=[dict(row_sha256=key)])})))):
            self.files[self.prefix + name] = encode(value)
            self.record["source_files"][name] = rows.digest(self.files[self.prefix + name])
        self.row.pop("source_item_ids")
        graph = {sid: dict(proof_endpoint_sha256=h) for sid, h in
                 (("one", "a"*64), ("two", "b"*64), ("model", None))}
        with patch.object(rows, "_graph_sources", return_value=graph):
            for value in ([], ["model", "model"], ["two"], ["bad"], [[]], "one", ["one"]):
                self.row["supporting_item_ids"] = value
                with self.assertRaisesRegex(ValueError, "distinct supporting items"):
                    self.check()
            self.row["supporting_item_ids"] = ["model"]
            records, _ = self.check()
            result = rows.export_tables(records, self.files.__getitem__, set(self.files))
            self.assertEqual([r["source_item_id"] for r in result["sources"]], ["one", "model", "two"])
            self.assertEqual(result["sources"][0]["proof_endpoint_sha256"], "a"*64)
            self.assertIsNone(result["sources"][1]["proof_endpoint_sha256"])
            self.assertEqual(result["sources"][1]["coverage_result_ids"], ["one"])
            self.record["rows"][1]["supporting_item_ids"] = ["model"]
            with self.assertRaisesRegex(ValueError, "distinct supporting items"):
                self.check()

    def test_index_table_needs_the_checked_index_file(self):
        text = "# Example\n\nAuthor\n\n| Result | Lean |\n| --- | --- |\n| Theorem 1 | Statement |\n"
        with self.assertRaisesRegex(ValueError, "index and source"):
            rows._source_index(self.paper, text, set(self.files), self.files.__getitem__)

    def test_template_deduplicates_inline_links_and_needs_real_source_ids(self):
        self.assertEqual(self.template["rows"][0]["links"], [{"label": "Theorem 1", "href": self.ref}])
        self.assertEqual(self.template["rows"][1]["links"], [])
        with self.assertRaisesRegex(ValueError, "source ids"):
            self.check(self.template)

    def test_approved_statement_categories_cannot_be_missing_or_relabelled(self):
        for alternate in (None, {}, {"exact": None}, {"source_clarification": "very_minor"},
                          {"source_clarification": None, "typos": "minor"}):
            record = copy.deepcopy(self.record)
            if alternate is None:
                del record["rows"][0]["categories"]
            else:
                record["rows"][0]["categories"] = alternate
            with self.subTest(categories=alternate), self.assertRaises(ValueError):
                self.check(record)

    def test_graded_view_adds_only_missing_grade_and_keeps_proof_separate(self):
        old = "**Corrected result.** Strict increase fails at zero. **Proof correction (minor).** Use a weak bound."
        graded = old.replace("Corrected result.", "Corrected result (very minor).")
        data = {"categories": {"corrected_result": "very_minor"}}
        self.assertEqual(links.reader_comparison(old, data), graded)
        self.assertEqual(links.reader_comparison(graded, data), graded)
        for invalid in (None, "very minor", "substantive", False):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                links.reader_comparison(graded, {"categories": {"corrected_result": invalid}})

    def test_trailing_memo_links_after_a_quoted_sentence(self):
        text = "**Exact with typos (very minor).** The formula uses “below.”"
        self.assertEqual(links.comparison_cell(text + " [Proof correction](docs/Proof.md)."), text)
        self.assertEqual(links.comparison_cell("Use [lower values](docs/Proof.md)."), "Use lower values.")

    def test_summary_heading_on_older_reader_copy_keeps_original_binding(self):
        preamble = "<!--\n## 1. Human Verdict\n-->\n\n~~~md\n## 1. Human Verdict\n~~~\n"
        for count in ("0/2", "2/2"):
            with self.subTest(count=count):
                original = self.text.replace("## 4. Results", preamble +
                    "## 1. Human Verdict\n\nHuman review covers " + count + ".\n\n## 4. Results")
                record = dict(self.record, report_sha256=rows.digest(original.encode()))
                docs = {self.memo: self.prose.encode()}
                rendered = links.reader_markdown(self.paper, original, record, docs)
                self.assertIn(preamble + "## 1. Summary\n\nHuman review covers " + count, rendered)
                self.assertIn("More information", rendered)
                with self.assertRaisesRegex(ValueError, "changed since link review"):
                    changed = original.replace("Human Verdict\n\nHuman review", "Summary\n\nHuman review")
                    links.reader_markdown(self.paper, changed, record, docs)

    def test_render_copy_and_joined_export_preserve_reviewed_text(self):
        records, rendered = self.check()
        text = rendered[self.paper]
        self.assertEqual(self.files[self.prefix + links.REPORT].decode(), self.text)
        self.assertIn("| Theorem 1 | **Exact with source clarification.** Holds at zero. The source uses right continuity. |", text)
        self.assertIn("More information", text)
        self.assertIn(f"[Source clarifications]({self.memo}#memo-{self.pin})", text)
        self.assertNotIn("[more]", text)
        memo = links.memo_markdown(self.memo, self.prose, self.record)
        self.assertIn(f'- <span id="memo-{self.pin}"></span>The zero case', memo)
        data = rows.export_tables(records, self.files.__getitem__, set(self.files))
        self.assertEqual([s["source_item_id"] for s in data["sources"]], ["one", "two"])
        self.assertEqual(len(data["links"]), 1)
        self.assertEqual(data["links"][0]["row_sha256"], data["sources"][0]["row_sha256"])
        self.assertEqual(data["links"][0]["document_sha256"], rows.digest(self.prose.encode()))
        self.assertEqual(data["links"][0]["destination"], links.destination(self.link))
        self.assertIn("[more]", data["rows"][0]["comparison"])

    def test_display_order_moves_only_the_reader_rows_and_their_joined_exports(self):
        records, original = self.check()
        before = rows.export_tables(records, self.files.__getitem__, set(self.files))
        self.record["display_order"] = [r["row_sha256"] for r in reversed(self.record["rows"])]
        records, reordered = self.check()
        first, second = [line for line in original[self.paper].splitlines() if line.startswith("| Theorem")]
        self.assertEqual(reordered[self.paper], original[self.paper].replace(
            first + "\n" + second, second + "\n" + first))
        self.assertEqual(self.files[self.prefix + links.REPORT].decode(), self.text)
        after = rows.export_tables(records, self.files.__getitem__, set(self.files))
        self.assertEqual(after["rows"], [dict(r, row_number=n)
                                         for n, r in enumerate(reversed(before["rows"]), 1)])
        self.assertEqual(after["sources"], before["sources"][::-1])
        self.assertEqual(after["links"], before["links"])
        self.assertEqual(after["links"][0]["row_sha256"], after["rows"][1]["row_sha256"])

    def test_display_order_also_works_without_links_or_context(self):
        text = ("## 4. Results\n\n| Result | Comparison |\n| --- | --- |\n"
                "|  A  | **Exact.** |\n| B | **Exact.** |")
        self.files[self.prefix + links.REPORT] = text.encode()
        record = rows.make_template(self.paper, set(self.files), self.files.__getitem__, {})
        for item, sid in zip(record["rows"], ("one", "two")):
            item["source_item_ids"] = [sid]
        record["display_order"] = [r["row_sha256"] for r in reversed(record["rows"])]
        _, view = self.check(record)
        self.assertEqual(view[self.paper], text.rsplit("\n", 2)[0] +
                         "\n| B | **Exact.** |\n|  A  | **Exact.** |")

    def test_display_order_must_be_a_complete_permutation_of_the_reviewed_table(self):
        a, b = (r["row_sha256"] for r in self.record["rows"])
        for bad in (None, 1, "ba", [1, 0], {}, [], [b], [b, b], [a, b, a], [a, "0"*64],
                    [a, {}], [[], b]):
            with self.subTest(order=bad):
                self.record["display_order"] = bad
                with self.assertRaisesRegex(ValueError, "display_order"):
                    self.check()
                with self.assertRaisesRegex(ValueError, "display_order"):
                    rows.export_tables({self.paper: self.record}, self.files.__getitem__, set(self.files))
        self.record["display_order"] = [b, a]
        self.record["rows"].reverse()
        with self.assertRaisesRegex(ValueError, "report order"):
            self.check()

    def test_multiple_links_and_no_empty_column_for_plain_explanations(self):
        self.row["links"].append({"href": "#proofs", "label": "Proof correction"})
        _, projected = self.check()
        self.assertIn("<br>[Proof correction](#proofs)", projected[self.paper])
        self.files[self.prefix + links.REPORT] = self.text.replace(
            f"[Theorem 1]({self.ref})", "Theorem 1").replace(f" See [more]({self.ref}).", "").encode()
        plain = rows.make_template(self.paper, set(self.files), self.files.__getitem__, {})
        for row, sid in zip(plain["rows"], ["one", "two"]):
            row["source_item_ids"] = [sid]
        _, projected = self.check(plain)
        self.assertEqual(projected[self.paper].encode(), self.files[self.prefix + links.REPORT])
        plain["rows"][0]["context"] = "An endpoint convention."
        _, projected = self.check(plain)
        self.assertNotIn("More information", projected[self.paper])
        self.assertIn("An endpoint convention.", projected[self.paper])

    def test_distinct_paragraphs_under_one_heading_share_the_section_fallback(self):
        line = "- Use the other endpoint for the upper bound."
        memo = self.prose.replace("## Model", line + "\n\n## Model").encode()
        self.files[self.prefix + self.memo] = memo
        self.record["documents"][self.memo] = rows.digest(memo)
        second = dict(href=self.ref, label="Upper bound", paragraph_sha256=rows.digest(line.encode()))
        self.row["links"].append(second)
        _, projected = self.check()
        for item in self.row["links"]:
            self.assertIn(links.destination(item), projected[self.paper])
        second["paragraph_sha256"] = self.pin
        with self.assertRaisesRegex(ValueError, "duplicate result link"):
            self.check()
        second.update(paragraph_sha256=rows.digest(line.encode()), label=self.link["label"].upper())
        with self.assertRaisesRegex(ValueError, "duplicate result link"):
            self.check()

    def test_anchor_must_be_unique_and_contain_target(self):
        section = '<h2 id="boundary">Boundary</h2>'
        pin = f'<span id="memo-{self.pin}"></span>'
        other = '<h2 id="other">Other</h2>'
        links.check_anchors(self.paper, self.record, lambda _: section + pin)
        for text in (section, pin, pin + section, section + other + pin,
                     section + section + pin, section + pin + pin):
            with self.subTest(text=text), self.assertRaises(ValueError):
                links.check_anchors(self.paper, self.record, lambda _: text)

    def test_pending_unknown_or_duplicate_rows_do_not_get_a_join(self):
        for change in (
            lambda x: x.update(schema=True),
            lambda x: x.update(paper="Other"),
            lambda x: x.update(report_sha256="a"*64),
            lambda x: x["rows"].reverse(),
            lambda x: x["rows"].pop(),
            lambda x: x["rows"].append(x["rows"][0]),
            lambda x: x.update(documents={}),
            lambda x: x["rows"][0].update(source_item_ids=["missing"]),
            lambda x: x["rows"][0].update(source_item_ids=["one", "one"]),
            lambda x: x["rows"][0].update(result="Other"),
            lambda x: x["rows"][0].update(verdict="exact"),
            lambda x: x["rows"][0].update(links=[]),
            lambda x: x["rows"][0].update(context="<b>Injected</b>"),
            lambda x: x["rows"][0]["links"].append(x["rows"][0]["links"][0]),
        ):
            bad = copy.deepcopy(self.record)
            change(bad)
            with self.assertRaises(ValueError):
                self.check(bad)
        for key in (links.REPORT, self.memo, rows.SOURCE):
            path = self.prefix + key
            self.files[path] += b"\n"
            with self.assertRaises(ValueError):
                self.check()
            self.files[path] = self.files[path][:-1]

    def test_no_unreviewed_destinations_or_unanchored_clarifications(self):
        for change in (
            dict(href="https://outside.invalid/"), dict(href="../Other/notes.md"),
            dict(href="docs/OTHER.md"), dict(href="docs/../../file.md"),
            dict(href=self.memo), dict(label="Name](evil)"),
            dict(href="#proofs"), dict(paragraph_sha256="a"*64),
            dict(label="x\ninjection"), dict(css="bold"),
        ):
            bad = copy.deepcopy(self.record)
            bad["rows"][0]["links"][0].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check(bad)
        # Test the section requirement without relying on the old inline link.
        plain = copy.deepcopy(self.record)
        plain["rows"][1]["links"] = [{"label": "Text", "href": self.memo}]
        with self.assertRaisesRegex(ValueError, "section anchor"):
            self.check(plain)

    def test_current_coverage_binding_cannot_be_overridden(self):
        data = {"paper": "Example", "result_table": {"results": {
            "two": {"row_mappings": [{"row_sha256": self.row["row_sha256"]}]}
        }}}
        raw = encode(data)
        self.files[self.prefix + rows.COVERAGE] = raw
        self.record["source_files"][rows.COVERAGE] = rows.digest(raw)
        with self.assertRaisesRegex(ValueError, "overridden"):
            self.check()
        self.row.pop("source_item_ids")
        records, _ = self.check()
        data = rows.export_tables(records, self.files.__getitem__, set(self.files))
        self.assertEqual(data["sources"][0]["source_item_id"], "two")
        self.assertEqual(data["sources"][0]["origin"], "coverage")

    def test_illustration_is_never_counted_as_a_theorem(self):
        key = self.prefix + rows.SOURCE
        item = json.loads(self.files[key])
        presentation = dict(id="example", scope_disposition="deep_audit_material")
        item["source_named_result_inventory_review"] = {"candidate_presentations": [presentation]}
        self.row.pop("source_item_ids")
        self.row["source_presentation_id"] = "example"
        self.files[key] = encode(item)
        self.record["source_files"][rows.SOURCE] = rows.digest(self.files[key])
        records, _ = self.check()
        source = rows.export_tables(records, self.files.__getitem__, set(self.files))["sources"][0]
        self.assertEqual(source["origin"], "presentation")
        self.assertNotIn("source_item_id", source)
        presentation["scope_disposition"] = "main_text"
        self.files[key] = encode(item)
        self.record["source_files"][rows.SOURCE] = rows.digest(self.files[key])
        with self.assertRaisesRegex(ValueError, "presentation"):
            self.check()

    def test_acceptance_and_proof_join_are_required_for_compact_records(self):
        raw = links.table_rows(self.text)
        comparison = dict(paper=self.paper, state="accepted", projection="public_result_classification_v2",
            components={str(i): dict(source_item_id=sid, label="exact") for i, sid in enumerate(("one","two"))},
            display_rows=[dict(result=r.result, comparison=r.comparison, component_ids=[str(i)])
                          for i, r in enumerate(raw)],
            evidence_items={sid: dict(source_bundle_sha256="b"*64, target_id="target-"+sid,
                lean_declaration="Paper."+sid, proof_status="checked", proof_relation="as_stated",
                proof_endpoint_sha256="f"*64, proof_realization_sha256="1"*64) for sid in ("one","two")})
        del self.files[self.prefix + rows.SOURCE]
        for entry in self.record["rows"]:
            entry.pop("source_item_ids")
        def apply(data):
            obj = encode(data)
            self.files[self.prefix + rows.COMPARISON] = obj
            self.record["source_files"] = {rows.COMPARISON: rows.digest(obj)}
            return self.check()
        records, _ = apply(comparison)
        evidence = rows.export_tables(records, self.files.__getitem__, set(self.files))["sources"]
        self.assertEqual([s["target_id"] for s in evidence], ["target-one","target-two"])
        self.assertTrue(all(s["proof_status"] == "checked" for s in evidence))
        graph = {sid: dict(graph_sha256="d"*64, proof_status="checked", proof_relation="as_stated",
                           proof_endpoint_sha256="f"*64, proof_realization_sha256="1"*64)
                 for sid in ("one", "two")}
        with patch.object(rows, "_graph_sources", return_value=graph):
            records, _ = apply(comparison)
            self.assertEqual(rows.export_tables(records, self.files.__getitem__, set(self.files))
                             ["sources"][0]["graph_sha256"], "d"*64)
            for field in ("proof_endpoint_sha256", "proof_realization_sha256", "proof_relation",
                          "proof_status"):
                with patch.dict(graph["one"], {field: "b"*64}):
                    with self.assertRaisesRegex(ValueError, "disagrees with selected graph"):
                        apply(comparison)
        for change in (
            lambda x: x.update(state="pending"),
            lambda x: x["display_rows"].reverse(),
            lambda x: x["components"]["1"].update(source_item_id="one"),
            lambda x: x["evidence_items"]["one"].pop("proof_relation"),
            lambda x: x["evidence_items"]["one"].update(proof_endpoint_sha256=""),
            lambda x: x["evidence_items"]["one"].pop("proof_realization_sha256"),
            lambda x: x["evidence_items"]["one"].update(proof_realization_sha256="x"*64),
        ):
            bad = copy.deepcopy(comparison)
            change(bad)
            with self.assertRaises(ValueError):
                apply(bad)

    def test_selection_and_trusted_pins_cannot_be_extended_by_a_candidate(self):
        self.check()
        with tempfile.TemporaryDirectory() as temp:
            module = Path(temp) / "reader.py"
            pins = module.with_name(Path(rows.REGISTRY).name)
            approved = {"schema":1,"reports":{self.paper: rows.digest(self.files[self.path])}}
            self.files[rows.REGISTRY] = encode(approved)
            pins.write_bytes(self.files[rows.REGISTRY])
            with patch.object(rows, "__file__", str(module)):
                self.check(trusted=True)
                with self.assertRaisesRegex(ValueError, "omits"):
                    self.files.pop(rows.REGISTRY)
                    self.check(trusted=True)
                with self.assertRaisesRegex(ValueError, "omits"):
                    rows.check_release(set(), self.files.__getitem__, {}, public_tree=True)
                self.files[rows.REGISTRY] = pins.read_bytes()
                with self.assertRaisesRegex(ValueError, "approved"):
                    self.row["context"] = "An unapproved explanation."
                    self.check(trusted=True)
                self.files[rows.REGISTRY] = encode({"schema":1,"reports":{}})
                with self.assertRaisesRegex(ValueError, "replace"):
                    self.check(trusted=True)
        self.files["config/report_links/Other.json"] = b"{}"
        with self.assertRaisesRegex(ValueError, "extra"):
            self.check()

    def test_no_files_selected_by_private_visibility_or_untracked_artifacts(self):
        del self.files[self.prefix + self.memo]
        with self.assertRaisesRegex(ValueError, "unpublished"):
            self.check()
        self.files[self.prefix + "status.json"] = encode(dict(repository_visibility="private"))
        with self.assertRaises(ValueError):
            self.check()
        self.assertEqual(rows.check_release(set(), None, {}), ({}, {}))

    def test_symlinked_inputs_fail_closed(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "memo.md").write_text("ok")
            (root / "link").symlink_to(root / "memo.md")
            (root / "dir").symlink_to(root)
            for path in ("link", "dir/memo.md", "../memo.md", "/memo.md"):
                with self.assertRaises(ValueError):
                    links.regular(root, path)


if __name__ == "__main__":
    unittest.main()

"""Offline checks of real scaffold outputs and the bytes Git would commit."""

from __future__ import annotations

import argparse
import io
import shlex
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

from scripts import contribution_preflight as preflight
from scripts import paper_contribution as contribution
from scripts import paper_target_registration as registration
from scripts.tests import test_paper_contribution as fixtures
from scripts.tests import test_statement_first_scaffold as scaffold


class PreflightTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name) / "checkout"
        self.root.mkdir()
        self.repo = fixtures.GitFixture(self.root)
        self.folder = self.root / "papers" / fixtures.PAPER

    def screen(self, *, staged=False, expected=0, paper=fixtures.PAPER):
        out = io.StringIO()
        index = self.root / ".git/index"
        before = index.read_bytes()
        with redirect_stdout(out):
            code = preflight.run(self.root, paper, staged=staged)
        self.assertEqual(before, index.read_bytes())
        self.assertEqual(code, expected, out.getvalue())
        if expected:
            self.assertNotIn("git add --", out.getvalue())
        return out.getvalue()

    def test_statement_first_scaffold_preview_and_real_index(self):
        # Generate real outputs with synthetic text and status sync, skipping Lean.
        case = scaffold.StatementFirstScaffoldTests()
        case.install_status_sync_fixture(self.root)
        spec, _ = case.write_spec(self.root.parent)
        args = argparse.Namespace(
            url="https://example.test/paper.pdf", folder=fixtures.PAPER,
            title="Example", authors="A. Author", version="arXiv v2 (2025-01-01)",
            official_url=None, pdf_url=None, namespace=None, statement_spec=spec,
            no_download=True, force=False, with_notes=True, refresh_cache=False,
        )
        generator = scaffold.NEW_PAPER
        with (
            mock.patch.object(generator, "ROOT", self.root),
            mock.patch.object(generator, "PAPERS", self.folder.parent),
            mock.patch.object(generator, "parse_args", return_value=args),
            mock.patch.object(generator, "validate_rendered_statement_interface"),
            redirect_stdout(io.StringIO()),
        ):
            self.assertEqual(generator.main(), 0)
        contribution._extend_scaffold_source_ignores(self.folder)
        registration.register_paper_target(self.root / "lakefile.toml", fixtures.PAPER)
        for name in ("docs/FORMALIZATION_PLAN.md", "docs/FORMALIZATION_WORKING_MEMO.md",
                     "PAPER_NOTES.md"):
            relative = f"papers/{fixtures.PAPER}/{name}"
            self.assertEqual(self.repo.git("check-ignore", "--", relative), relative)
        preview = self.screen()
        self.assertIn("LOCAL ONLY", preview)
        self.assertNotIn("For every natural", preview)
        for filename in ("PaperInterface.lean", "audit/paper_statement_map.json"):
            self.assertIn(f"REVIEW papers/{fixtures.PAPER}/{filename}", preview)
        line, = [part for part in preview.splitlines() if part.startswith("git add -- ")]
        command = shlex.split(line)
        self.assertIn("lakefile.toml", command)
        self.assertIn(f"papers/{fixtures.PAPER}.lean", command)
        self.assertNotIn(f"papers/{fixtures.PAPER}", command)
        self.assertIn(f"papers/{fixtures.PAPER}/PaperInterface.lean", command)
        for excluded in ("FORMALIZATION_PLAN", "WORKING_MEMO", "PAPER_NOTES",
                         "source-audited", "statement-spec", "preparation_config"):
            self.assertNotIn(excluded, line)
        self.repo.git(*command[1:])
        staged = self.screen(staged=True)
        self.assertIn("redistribution rights", staged)
        self.assertIn("no publication approval", staged)

    def test_index_uses_actual_staged_bytes_only(self):
        self.repo.add_new_paper()
        path = self.folder / "PaperInterface.lean"
        path.write_text("-- API_KEY=do-not-print-this\n")
        self.repo.git("add", "--", str(path), str(self.folder / "status.json"))
        path.write_text("-- clean working copy\n")
        output = self.screen(staged=True, expected=2)
        self.assertIn("credential", output)
        self.assertNotIn("do-not-print-this", output)
        self.repo.git("add", "--", str(path))
        path.write_text("-- API_KEY=unstaged-only\n")
        self.screen(staged=True)

    def test_forced_sources_private_material_and_shared_edits(self):
        self.repo.add_new_paper()
        names = ("docs/FORMALIZATION_PLAN.md", "PAPER_NOTES.md", "source-audited.txt",
                 "docs/FORMALIZATION_WORKING_MEMO.md", "sources/paper.tex", "judge/prompt.md",
                 "audit/raw_response.json", ".review_traces/trace.jsonl", "statement-spec.json")
        for name in names:
            path = self.folder / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("private-data")
        self.repo.git("add", "--force", "--", str(self.folder))
        (self.root / "CONTRIBUTING.md").write_text("unrelated")
        self.repo.git("add", "--", "CONTRIBUTING.md")
        output = self.screen(staged=True, expected=2)
        self.assertIn("outside the selected paper", output)
        self.assertNotIn("private-data", output)
        for name in names:
            self.assertIn(f"BLOCK papers/{fixtures.PAPER}/{name}", output)

    def test_redacted_errors_for_local_paths_raw_judge_and_binary(self):
        self.repo.add_new_paper()
        path = self.folder / "README.md"
        for sample in ("/home/sensitive", "file:///tmp/sensitive", r"C:\Users\sensitive",
                       '{"raw_response_utf8":"sensitive"}', "Authorization: Bearer sensitive",
                       "https://example.test/?token=sensitive", "%PDF-1.7\nsensitive"):
            with self.subTest(sample=sample):
                path.write_text(sample)
                self.assertNotIn("sensitive", self.screen(expected=2))
        path.write_text("https://example.test/home/reference")
        self.screen()

    def test_credentials_and_signed_urls_are_redacted_before_url_masking(self):
        for item in ("Authorization: Basic sensitive", "https://sensitive@example.test/",
                     "https://example.test/?X-Goog-Signature=sensitive",
                     "https://example.test/?x-amz-signature=sensitive",
                     "https://example.test/?%74oken=sensitive", "password=sensitive"):
            for name in ("README.md", "PaperInterface.lean", "status.json"):
                with self.subTest(name=name, item=item):
                    raw = ('{"label":"' + item + '"}' if name.endswith("json") else item)
                    with self.assertRaisesRegex(preflight.Blocked, "credential") as error:
                        preflight._scan(name, raw.encode())
                    self.assertNotIn("sensitive", str(error.exception))
        for item in (b"password: sensitive", b"API_KEY: sensitive"):
            with self.assertRaises(preflight.Blocked):
                preflight._scan("README.md", item)

    def test_lean_identifiers_are_not_json_or_password_assignments(self):
        for raw in (b"structure Bidder where\n  messages : Type",
                    b"theorem completion : True := trivial",
                    b'def token : String := "label"'):
            preflight._scan("PaperInterface.lean", raw)
        for raw in (b"-- API_KEY=sensitive", b'-- {"prompt":"sensitive"}',
                    b'-- {"messages":[]}', b'def token := "sensitive"'):
            with self.assertRaises(preflight.Blocked):
                preflight._scan("PaperInterface.lean", raw)

    def test_symlink_and_unusual_filename(self):
        self.repo.add_new_paper()
        link = self.folder / "Other.lean"
        link.symlink_to("outside-name")
        (self.folder / "unsafe\nname.lean").write_text("test")
        output = self.screen(expected=2)
        self.assertIn("symlink", output)
        self.assertNotIn("outside-name", output)
        self.assertNotIn("unsafe\nname", output)
        self.repo.git("add", "--", str(link), str(self.folder / "status.json"))
        self.assertIn("symlink", self.screen(staged=True, expected=2))

    def test_json_cannot_hide_private_values(self):
        self.repo.add_new_paper()
        status = self.folder / "status.json"
        original = status.read_text().rstrip()[:-1]
        for extra in (r'"memo":"\u002fhome\u002fsensitive"',
                      '"raw_judge_output":"sensitive"',
                      '"note":"sensitive","note":"replaced"'):
            status.write_text(original + ", " + extra + "}")
            self.assertNotIn("sensitive", self.screen(expected=2))

    def test_compact_record_is_never_treated_as_a_new_scaffold(self):
        self.folder.mkdir()
        (self.folder / "scope.json").write_text('{"repository_visibility":"public"}')
        (self.folder / "Main.lean").write_text("-- existing work")
        self.assertIn("status.json", self.screen(expected=2))
        self.repo.git("add", "--", str(self.folder))
        self.assertIn("status.json", self.screen(staged=True, expected=2))

    def test_replacing_compact_record_with_new_status_is_never_suggested(self):
        self.folder.mkdir()
        scope = self.folder / "scope.json"
        scope.write_text("{}")
        self.repo.commit("released scope")
        scope.unlink()
        self.repo.write_paper(fixtures.PAPER, status="formalized")
        self.assertIn("replacement", self.screen(expected=2))
        self.repo.git("add", "--", str(self.folder))
        self.assertIn("replacement", self.screen(staged=True, expected=2))

    def test_empty_index_and_unrelated_lake_edits(self):
        self.repo.add_new_paper()
        self.screen(staged=True, expected=2)
        with (self.root / "lakefile.toml").open("a") as lakefile:
            lakefile.write("# unrelated edit\n")
        self.assertIn("registration", self.screen(expected=2))

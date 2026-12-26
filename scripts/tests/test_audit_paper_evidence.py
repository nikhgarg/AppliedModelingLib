"""Regression checks for the single CI decision over the current graph."""
import contextlib
import io
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import call, patch

from scripts import audit_paper_evidence as ci


class AuditTests(unittest.TestCase):
    def setUp(self):
        stack = contextlib.ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(contextlib.redirect_stdout(io.StringIO()))
        self.folder = ci.ROOT / "papers" / "Demo"
        self.head = stack.enter_context(patch.object(ci, "require_clean_head"))
        stack.enter_context(patch.object(ci, "git", return_value=b"verified\n"))
        self.full = stack.enter_context(patch.object(ci.evidence, "paper_dirs", return_value=[self.folder]))
        self.ids = stack.enter_context(patch.object(ci.conclusion, "paper_ids", return_value=["Demo"]))
        self.translation = stack.enter_context(patch.object(
            ci.translations, "selected_paper_folders", return_value=[self.folder]))
        self.generator = stack.enter_context(patch.object(ci.evidence, "check_report_generator", side_effect=lambda **kw: []))
        stack.enter_context(patch.object(ci.evidence, "lake_targets", return_value=([], [])))
        self.graph = stack.enter_context(patch.object(
            ci.evidence, "graph_native_closure_fast_path_findings", return_value=[]))
        self.provenance = stack.enter_context(patch.object(ci.conclusion, "audit_paper", return_value=[]))
        self.legacy = stack.enter_context(patch.object(ci.translations, "audit_paper", return_value=False))

    def test_one_graph_including_errors_and_warnings_never_falls_back(self):
        for public in (False, True):
            for level in ("WARN", "ERROR"):
                self.graph.reset_mock()
                self.graph.return_value = [ci.evidence.Finding(level, "Demo", "path", "test")]
                args = ["--allow-missing-source-bytes"] if public else []
                self.assertEqual(ci.main(["--paper", "Demo", *args]), int(level == "ERROR"))
                self.graph.assert_called_once_with(self.folder, release=False, require_source_bytes=not public)
                self.provenance.assert_not_called()
                self.legacy.assert_not_called()

    def test_each_run_rechecks_even_the_same_name_and_head(self):
        self.graph.side_effect = [[], [ci.evidence.Finding("ERROR", "Demo", "pointer", "changed graph")]]
        self.assertEqual(ci.main([]), 0)
        self.assertEqual(ci.main([]), 1)
        self.assertEqual(self.graph.call_count, 2)
        self.assertEqual(self.head.call_count, 4)

    def test_generator_failure_still_blocks(self):
        self.generator.side_effect = lambda **kw: [ci.evidence.Finding("ERROR", "Repo", "generator", "error")]
        self.assertEqual(ci.main([]), 1)
        self.graph.assert_called_once()

    def test_rejects_empty_inconsistent_and_missing_explicit_targets(self):
        with self.assertRaises(ValueError):
            ci.main(["--paper", "Missing"])
        self.translation.return_value = []
        with self.assertRaises(ValueError):
            ci.main([])
        self.translation.return_value = [self.folder]
        self.ids.return_value = ["Other"]
        with self.assertRaises(ValueError):
            ci.main([])
        self.graph.assert_not_called()

    def test_legacy_surface_is_checked_separately_and_failure_is_retained(self):
        with patch.object(ci.evidence, "run_paper_ci", return_value=([], False)) as run:
            self.legacy.side_effect = [True, False]
            self.assertEqual(ci.main(["--allow-missing-source-bytes"]), 1)
            run.assert_called_once_with("Demo", require_source_bytes=False)
            self.provenance.assert_called_once_with("Demo", require_source_bytes=False)
            self.assertEqual(self.legacy.call_args_list,
                             [call(self.folder, k, require_source_bytes=False) for k in ("statement", "coverage")])

    def test_mixed_inventory_does_not_drop_active_evidence(self):
        other = self.folder.with_name("Other")
        self.full.return_value = [self.folder, other]
        self.ids.return_value = ["Demo", "Other"]
        with patch.object(ci.evidence, "run_paper_ci", side_effect=[([], True), ([], False)]) as run:
            self.assertEqual(ci.main([]), 0)
            self.assertEqual(run.call_count, 2)
            self.provenance.assert_called_once_with("Other", require_source_bytes=True)
            self.legacy.assert_not_called()

    def test_graph_file_change_during_audit_does_not_pass(self):
        from scripts.ci_change_scope import git, require_clean_head
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            target = root / "current_accepted_graph.json"
            target.write_text("before")
            git(root, "init", "-q")
            git(root, "add", target.name)
            git(root, "-c", "user.name=Test", "-c", "user.email=fixture@example.org", "commit", "-qm", "base")

            def replace_graph(*args, **kwargs):
                target.write_text("after")
                return []

            self.graph.side_effect = replace_graph
            with patch.object(ci, "ROOT", root), patch.object(ci, "git", git), patch.object(
                ci, "require_clean_head", require_clean_head
            ), self.assertRaises(subprocess.CalledProcessError):
                ci.main([])
            self.graph.assert_called_once()

"""Offline onboarding regressions. Never invoke Lake or bootstrap any package."""
from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

from scripts import new_paper
from scripts import paper_contribution as cli
from scripts.tests.test_paper_contribution import EXISTING, PAPER, GitFixture


class OnboardingTests(unittest.TestCase):
    def setUp(self) -> None:
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.fixture = GitFixture(self.root)
        self.papers = self.root / "papers"
        for name, value in (("ROOT", self.root), ("PAPERS", self.papers)):
            patch = mock.patch.object(cli, name, value)
            patch.start()
            self.addCleanup(patch.stop)
        self.output = io.StringIO()

    def proof_root(self, paper: str) -> None:
        (self.papers / f"{paper}.lean").write_text(new_paper.root_import_text(paper))
        (self.papers / paper / "ProofInterface.lean").write_text(
            f"import {paper}.PaperInterface\n"
        )

    def compact(self, mode: str = "scope_only") -> Path:
        folder = self.papers / EXISTING
        (folder / "status.json").unlink()
        scope = folder / "scope.json"
        scope.write_text(json.dumps({
            "schema": 1, "id": EXISTING, "repository_visibility": "public",
            "public_documentation": mode, "status": "formalized",
        }))
        return scope

    def test_merge_still_checks_deleted_source_in_side_branch(self):
        original = self.fixture.git("branch", "--show-current")
        self.fixture.git("switch", "-q", "-c", "side")
        path = self.papers / EXISTING / "paper.pdf"
        path.write_bytes(b"synthetic")
        self.fixture.commit("add local source")
        path.unlink()
        self.fixture.commit("remove local source")
        self.fixture.git("switch", "-q", original)
        self.fixture.git("merge", "--no-ff", "-q", "-m", "merge side", "side")
        plan = cli.contribution_plan("base")
        self.assertEqual(plan.mode, "integration")
        self.assertTrue(plan.blocked)
        self.assertTrue(any("paper.pdf" in reason for reason in plan.reasons))

    def test_merge_resolution_cannot_bury_an_introduced_source(self):
        original = self.fixture.git("branch", "--show-current")
        self.fixture.git("switch", "-q", "-c", "side")
        self.fixture.git("commit", "--allow-empty", "-q", "-m", "side")
        self.fixture.git("switch", "-q", original)
        self.fixture.git("merge", "--no-ff", "--no-commit", "-q", "side")
        path = self.papers / EXISTING / "paper.pdf"
        path.write_bytes(b"synthetic")
        self.fixture.commit("merge with local source")
        path.unlink()
        self.fixture.commit("remove local source")
        self.assertTrue(cli.contribution_plan("base").blocked)

    def test_unreadable_history_does_not_approve_public_scope(self):
        with mock.patch.object(cli, "_commit_history_paths", side_effect=cli.ContributionError("failed")):
            with self.assertRaisesRegex(cli.ContributionError, "inspect contribution history"):
                cli.contribution_plan("base")

    def test_actual_scaffold_root_and_legacy_direct_root(self) -> None:
        self.fixture.add_new_paper()
        self.proof_root(PAPER)
        self.fixture.commit("generated root")
        self.assertEqual(cli.contribution_plan("base").mode, "paper")
        for paper in (PAPER, EXISTING):
            with self.subTest(paper=paper):
                modules = [paper, f"{paper}.PaperInterface"]
                if paper == PAPER:
                    modules.append(f"{paper}.ProofInterface")
                else:
                    # Legacy papers can have a proof file outside the direct root.
                    (self.papers / paper / "ProofInterface.lean").write_text("")
                cli._assert_semantically_isolated_paper(
                    paper, module_graph_loader=mock.Mock(return_value=(tuple(modules), ""))
                )

    def test_new_root_still_rejects_extra_imports_and_missing_proof_file(self) -> None:
        self.fixture.add_new_paper()
        self.proof_root(PAPER)
        root = self.papers / f"{PAPER}.lean"
        root.write_text(new_paper.root_import_text(PAPER) + "import Lean\n")
        self.fixture.commit("extra import")
        self.assertNotEqual(cli.contribution_plan("base").mode, "paper")
        root.write_text(new_paper.root_import_text(PAPER))
        (self.papers / PAPER / "ProofInterface.lean").unlink()
        self.fixture.commit("missing proof interface")
        self.assertNotEqual(cli.contribution_plan("base").mode, "paper")

    def test_proof_root_requires_both_interfaces_in_lean_closure(self) -> None:
        self.proof_root(EXISTING)
        for missing, present in [
            ("ProofInterface", "PaperInterface"), ("PaperInterface", "ProofInterface")
        ]:
            with self.subTest(missing=missing):
                graph = (EXISTING, f"{EXISTING}.{present}", f"{PAPER}.{missing}")
                with self.assertRaisesRegex(cli.ContributionError, f"omits {EXISTING}.{missing}"):
                    cli._assert_semantically_isolated_paper(
                        EXISTING, module_graph_loader=mock.Mock(return_value=(graph, ""))
                    )

    def test_compact_local_checks_are_explicitly_lean_only(self) -> None:
        self.compact("checked_report")
        self.proof_root(EXISTING)
        graph = (EXISTING, f"{EXISTING}.PaperInterface", f"{EXISTING}.ProofInterface")
        for option, target in [
            ("--lean-only", f"+{EXISTING}"), ("--fast", f"+{EXISTING}.PaperInterface")
        ]:
            with (
                self.subTest(option=option),
                mock.patch.object(cli, "_run") as run,
                mock.patch.object(cli, "_default_lean_module_graph_loader",
                                  return_value=mock.Mock(return_value=(graph, ""))) as build,
                mock.patch.object(cli, "_graph_only_lean_module_graph_loader",
                                  return_value=mock.Mock(return_value=(graph, ""))) as inspect,
                mock.patch.object(cli, "_execute_planned_closeout") as closeout,
                redirect_stdout(self.output),
            ):
                self.assertEqual(cli.main(["check", EXISTING, option]), 0)
                self.assertEqual(run.call_args_list[0].args[0], ["lake", "build", target])
                self.assertEqual(run.call_args_list[1].args[0][:3], ["git", "diff", "--check"])
                self.assertEqual(run.call_count, 2)
                self.assertEqual(build.return_value.call_count, int(option == "--fast"))
                self.assertEqual(inspect.return_value.call_count, int(option == "--lean-only"))
                closeout.assert_not_called()
                self.assertIn("No source comparison", self.output.getvalue())

    def test_compact_base_checks_do_not_enable_a_release_lane(self) -> None:
        self.compact("report")
        self.fixture.commit("public compact projection")
        self.fixture.git("tag", "compact")
        (self.papers / EXISTING / "PaperInterface.lean").write_text("-- edit\n")
        self.fixture.commit("change Lean")
        self.assertNotEqual(cli.contribution_plan("compact").mode, "paper")
        graph = (EXISTING, f"{EXISTING}.PaperInterface")
        with (
            mock.patch.object(cli, "_run"),
            mock.patch.object(cli, "_default_lean_module_graph_loader",
                              return_value=mock.Mock(return_value=(graph, ""))),
            redirect_stdout(self.output), redirect_stderr(self.output),
        ):
            args = ["check", EXISTING, "--base", "compact", "--fast"]
            self.assertEqual(cli.main(args), 0, self.output.getvalue())
            (self.papers / EXISTING / "README.md").write_text("changed\n")
            self.fixture.commit("change a release file")
            self.assertEqual(cli.main(args), 2)
            self.assertIn("only Lean edits", self.output.getvalue())

    def test_no_compact_audit_or_publication_even_if_source_missing_is_allowed(self) -> None:
        self.compact()
        for args in (
            ["check", EXISTING], ["check", EXISTING, "--allow-missing-source-bytes"],
            ["prepare-pr", EXISTING, "--base", "base"],
        ):
            with (
                self.subTest(args=args),
                mock.patch.object(cli, "_run") as run,
                redirect_stderr(self.output),
            ):
                self.assertEqual(cli.main(args), 2)
                self.assertIn("--lean-only", self.output.getvalue())
                self.assertIn("maintainers", self.output.getvalue())
                run.assert_not_called()

    def test_scope_identity_conflict_fails_before_any_build(self) -> None:
        scope = self.compact()
        scope.write_text(scope.read_text().replace(EXISTING, PAPER))
        with mock.patch.object(cli, "_run") as run, redirect_stderr(self.output):
            self.assertEqual(cli.main(["check", EXISTING, "--fast"]), 2)
            (scope.parent / "status.json").write_text("{}")
            self.assertEqual(cli.main(["check", EXISTING, "--lean-only"]), 2)
            run.assert_not_called()

    def published(self):
        folder = self.papers / EXISTING
        for name in (cli._PUBLIC_DISPLAY, "audit/paper_statement_map.json",
                     "audit/source_proof_fidelity.json", "FINAL_CLOSURE_RECEIPT.md",
                     "FINAL_VALIDATION_REPORT.md"):
            (folder / name).parent.mkdir(parents=True, exist_ok=True)
            (folder / name).write_text("{}")
        for name in ("scripts/public_release_report_rows.json", "scripts/public_release_review.json",
                     f"config/report_links/{EXISTING}.json"):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text("{}")
        (self.root / "config/public_documentation.json").write_text(json.dumps({EXISTING: "full"}))
        self.fixture.commit("released view")
        self.fixture.git("tag", "published")

    def test_public_view_has_a_recorded_check_but_never_claims_a_new_review(self):
        self.published()
        with (
            mock.patch.object(cli, "_run") as run,
            mock.patch.object(cli, "_assert_semantically_isolated_paper"),
            mock.patch.object(cli, "_execute_planned_closeout") as closeout,
            redirect_stdout(self.output), redirect_stderr(self.output),
        ):
            self.assertEqual(cli.main(["check", EXISTING]), 2)
            self.assertEqual(cli.main(["prepare-pr", EXISTING, "--base", "published"]), 2)
            run.assert_not_called()
            self.assertEqual(cli.main(["check", EXISTING, "--recorded"]), 0, self.output.getvalue())
            closeout.assert_not_called()
            commands = [" ".join(c.args[0]) for c in run.call_args_list]
            self.assertIn("public_release_documentation.py", commands[0])
            self.assertEqual(commands[1], f"lake build +{EXISTING}")
            self.assertIn("audit_paper_evidence.py", commands[2])
            self.assertIn("--library-premise-audit", commands[3])
            self.assertNotIn("--paper-closeout", " ".join(commands))
            self.assertIn("No fresh source review", self.output.getvalue())

    def test_pr_uses_existing_base_evidence_and_rejects_a_changed_review(self):
        self.published()
        folder = self.papers / EXISTING
        (folder / "PaperInterface.lean").write_text("-- local proof edit\n")
        self.fixture.commit("code only")
        args = ["check", EXISTING, "--base", "published", "--allow-missing-source-bytes"]
        with (
            mock.patch.object(cli, "_run") as run,
            mock.patch.object(cli, "_assert_semantically_isolated_paper"),
            redirect_stderr(self.output), redirect_stdout(self.output),
        ):
            self.assertEqual(cli.main(args), 0, self.output.getvalue())
            self.assertIn("audit_paper_evidence.py", run.call_args_list[2].args[0][1])
            run.reset_mock()
            (folder / cli._PUBLIC_DISPLAY).unlink()
            self.fixture.commit("removed marker")
            self.assertEqual(cli.main(args), 2)
            self.assertIn("fresh source review", self.output.getvalue())
            (folder / cli._PUBLIC_DISPLAY).write_text("{}")
            self.fixture.commit("restored marker")
            self.assertEqual(cli.main(args), 2)
            run.assert_not_called()

    def test_missing_registration_evidence_and_uncommitted_changes_stop_before_build(self):
        self.fixture.add_new_paper()
        self.fixture.commit("unregistered")
        with mock.patch.object(cli, "_run") as run, redirect_stderr(self.output):
            self.assertEqual(cli.main(["prepare-pr", PAPER, "--base", "base"]), 2)
            self.assertIn("registration", self.output.getvalue())
            self.published()
            args = ["check", EXISTING, "--recorded"]
            (self.root / "scripts/public_release_review.json").unlink()
            self.assertEqual(cli.main(args), 2)
            self.assertIn("clean worktree", self.output.getvalue())
            self.fixture.commit("missing registry")
            self.assertEqual(cli.main(args), 2)
            self.assertIn("incomplete public evidence", self.output.getvalue())
            run.assert_not_called()

    def test_external_paper_and_unknown_id_offer_a_lookup_without_starting_lean(self):
        with mock.patch.object(cli, "_run") as run, redirect_stderr(self.output):
            self.assertEqual(cli.main(["check", PAPER, "--lean-only"]), 2)
            self.assertIn("Unknown paper", self.output.getvalue())
            (self.papers / PAPER).mkdir()
            (self.papers / PAPER / "external.json").write_text("{}")
            self.assertEqual(cli.main(["check", PAPER, "--lean-only"]), 2)
            self.assertIn("maintained externally", self.output.getvalue())
            self.assertIn("report_lookup.py", self.output.getvalue())
            run.assert_not_called()

    def test_offline_doctor_never_starts_elan_and_reports_a_cold_build(self) -> None:
        (self.root / "lean-toolchain").write_text("fixture-version\n")
        with (
            mock.patch.object(cli.subprocess, "run") as run,
            mock.patch.object(cli.shutil, "which", return_value="/bin/tool"),
            mock.patch.object(cli, "_python_problems", return_value=[]),
            redirect_stdout(self.output),
        ):
            self.assertEqual(cli.main(["doctor"]), 0)
            run.assert_not_called()
            self.assertIn("fixture-version", self.output.getvalue())
            self.assertIn("lake build +AppliedModelingLib", self.output.getvalue())
            self.assertFalse((self.root / ".lake").exists())

    def test_missing_python_dependencies_have_an_install_command(self) -> None:
        (self.root / "lean-toolchain").write_text("fixture-version\n")
        with (
            mock.patch.object(cli.subprocess, "run") as run,
            mock.patch.object(cli.metadata, "version", side_effect=cli.metadata.PackageNotFoundError),
            redirect_stdout(self.output), redirect_stderr(self.output),
        ):
            self.assertEqual(cli.main(["doctor"]), 2)
            run.assert_not_called()
            for hint in ("jsonschema", "referencing", "pip install -r requirements.txt"):
                self.assertIn(hint, self.output.getvalue())

    def test_cold_new_with_spec_stops_before_scaffold_or_lake_registration(self) -> None:
        args = ["new", "https://example.test/paper", "--folder", PAPER, "--version", "v1",
                "--authors", "Author", "--title", "Title", "--statement-spec", "spec.json"]
        with mock.patch.object(cli, "_run") as run, redirect_stderr(self.output):
            self.assertEqual(cli.main(args), 2)
            self.assertIn("lake build +AppliedModelingLib", self.output.getvalue())
            self.assertFalse((self.papers / PAPER).exists())
            self.assertNotIn(PAPER, (self.root / "lakefile.toml").read_text())
            run.assert_not_called()


if __name__ == "__main__":
    unittest.main()

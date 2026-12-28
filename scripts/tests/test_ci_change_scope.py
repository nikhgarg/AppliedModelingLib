"""CI selection includes changed papers and former or transitive consumers."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from scripts.ci_change_scope import (
    ROOT, checked_plan, module_routes, plan, plan_digest, prune_build_cache, require_clean_head,
    run_checks, single_paper, successful_main_base,
)


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.org")
        self.write("lean-toolchain", (ROOT / "lean-toolchain").read_text())
        self.write("lakefile.toml", 'name="Fixture"\n' + '\n'.join(
            f'[[lean_lib]]\nname="{name}"\n' + ('srcDir="papers"\n' if name != 'AppliedModelingLib' else '')
            for name in ('AppliedModelingLib', 'AAA24Paper', 'BBB24Paper', 'CCC24Paper', 'DDD24Paper')))
        self.write('AppliedModelingLib.lean', '-- Library\n')
        for paper in ('AAA24Paper', 'BBB24Paper', 'CCC24Paper', 'DDD24Paper'):
            self.write(f'papers/{paper}/status.json', '{}\n')
            self.write(f'papers/{paper}.lean', f'import {paper}.Main\n')
            self.write(f'papers/{paper}/Main.lean', '-- Proofs\n')
        self.write('papers/BBB24Paper/Main.lean', 'import AAA24Paper.Main\n')
        self.write('papers/CCC24Paper/Main.lean', 'import BBB24Paper.Main\n')
        self.commit()
        self.git('tag', 'base')

    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.root), *args], stderr=subprocess.DEVNULL)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def commit(self):
        self.git('add', '--all')
        self.git('commit', '-qm', 'fixture')

    def successful_run(self, sha):
        return dict(status='completed', conclusion='success', event='push',
                    head_branch='main', head_sha=sha,
                    path='.github/workflows/lean_action_ci.yml',
                    head_repository={'full_name': 'Owner/Repo'})

    def test_docs_followup_still_checks_prior_unvalidated_proof_change(self):
        base = self.git('rev-parse', 'base').decode().strip()
        self.write('papers/AAA24Paper/Main.lean', '-- Changed proof\n')
        self.commit()
        unfinished = self.git('rev-parse', 'HEAD').decode().strip()
        self.write('docs/readme.md', '# Documentation follow-up\n')
        self.commit()
        failed = self.successful_run(unfinished)
        failed['conclusion'] = 'cancelled'
        selected = successful_main_base(self.root, 'HEAD',
            {'workflow_runs': [failed, self.successful_run(base)]}, 'Owner/Repo')
        self.assertEqual(selected, base)
        # A mixed proof/documentation diff conservatively takes the full lane.
        self.assertEqual(plan(self.root, selected)['mode'], 'integration')
        self.assertEqual(plan(self.root, unfinished)['mode'], 'docs')

    def test_successful_baseline_is_the_newest_validated_ancestor(self):
        old = self.git('rev-parse', 'HEAD').decode().strip()
        self.write('docs/a.md', 'First documentation change\n')
        self.commit()
        newer = self.git('rev-parse', 'HEAD').decode().strip()
        self.write('docs/b.md', 'Second documentation change\n')
        self.commit()
        runs = {'workflow_runs': [self.successful_run(newer), self.successful_run(old)]}
        self.assertEqual(successful_main_base(self.root, 'HEAD', runs, 'Owner/Repo'), newer)
        self.assertEqual(plan(self.root, newer)['mode'], 'docs')

    def test_no_untrusted_run_can_supply_a_main_baseline(self):
        sha = self.git('rev-parse', 'HEAD').decode().strip()
        for key, value in [('event', 'pull_request'), ('status', 'in_progress'),
                           ('head_branch', 'other'), ('conclusion', 'failure'),
                           ('path', '.github/workflows/pages.yml'),
                           ('head_sha', '0' * 40),
                           ('head_repository', {'full_name': 'Other/Repo'})]:
            row = self.successful_run(sha); row[key] = value
            with self.subTest(key=key):
                self.assertEqual(successful_main_base(self.root, 'HEAD',
                    {'workflow_runs': [row]}, 'Owner/Repo'), '')

    def test_restored_cache_keeps_live_modules_and_removes_deleted_interfaces(self):
        self.write('.lake/build/lib/lean/AAA24Paper/Main.olean', 'live compiled module')
        self.write('.lake/build/lib/lean/Removed/Main.olean', 'obsolete compiled module')
        self.write('.lake/build/lib/lean/Removed/Main.olean.private', 'obsolete private data')
        prune_build_cache(self.root, 'HEAD')
        self.assertTrue((self.root / '.lake/build/lib/lean/AAA24Paper/Main.olean').exists())
        self.assertFalse((self.root / '.lake/build/lib/lean/Removed/Main.olean').exists())
        self.assertFalse((self.root / '.lake/build/lib/lean/Removed/Main.olean.private').exists())

    def test_build_refuses_uncommitted_lean_inputs(self):
        head = self.git('rev-parse', 'HEAD').decode().strip()
        self.write('papers/AAA24Paper/Untracked.lean', '-- Hidden input')
        with self.assertRaisesRegex(ValueError, 'Untracked Lean'):
            require_clean_head(self.root, head)

    def test_isolated_and_batch_builds_reject_fatal_output_despite_zero_exit(self):
        from scripts.ci_change_scope import checked_lake_build
        from scripts import paper_contribution
        for message, status in (("PANIC at Lean.Expr", 0), ("backtrace:\nframe", 0),
                                ("internal error", 0), ("regular failure", 7)):
            command = ["lake", "build", "+AAA24Paper"]
            result = subprocess.CompletedProcess(command, status, "warning: ordinary\n", message)
            with self.subTest(message=message), patch("scripts.ci_change_scope.subprocess.run",
                                                       return_value=result), patch("builtins.print"):
                with self.assertRaises(subprocess.CalledProcessError):
                    checked_lake_build(self.root, command)
                with self.assertRaises(subprocess.CalledProcessError):
                    paper_contribution._run(command)

    def test_dependents_with_scope_only_must_stay_broad(self):
        (self.root / 'papers/CCC24Paper/status.json').unlink()
        self.write('papers/CCC24Paper/scope.json', '{}')
        self.commit()
        self.git('tag', 'mixed')
        self.write('papers/AAA24Paper/Main.lean', '-- Different proof')
        self.commit()
        self.assertEqual(plan(self.root, 'mixed')['mode'], 'integration')
        self.git('tag', 'before-list')
        self.write('papers/CCC24Paper/README.md', '# Results')
        self.commit()
        self.assertEqual(plan(self.root, 'before-list')['mode'], 'integration')

    def test_empty_selection_cannot_pass(self):
        with self.assertRaisesRegex(ValueError, 'empty paper selection'):
            run_checks(self.root, {'mode': 'papers', 'papers': []}, public=True)

    def test_scoped_audits_preserve_source_policy_and_graph_dispatch(self):
        selection = dict(mode='papers', papers=['AAA24Paper'], head='reviewed')
        for public in (False, True):
            with self.subTest(public=public), patch('scripts.ci_change_scope.require_clean_head') as check, \
                    patch('scripts.ci_change_scope.subprocess.run') as command:
                run_checks(self.root, selection, public=public)
                self.assertEqual(check.call_count, 4)
                calls = [c.args[0] for c in command.call_args_list]
                self.assertEqual([Path(cmd[1]).stem for cmd in calls], [
                    'audit_paper_evidence', 'audit_repository'])
                for call, cmd in zip(command.call_args_list, calls):
                    self.assertEqual('--allow-missing-source-bytes' in cmd, public)
                    self.assertEqual(cmd[cmd.index('--paper')+1], 'AAA24Paper')
                    self.assertTrue(call.kwargs['check'])

    def test_website_only_skips_lean(self):
        self.write('site/index.html', '<h1>Project</h1>')
        self.commit()
        self.assertEqual(plan(self.root, 'base')['mode'], 'docs')

    def test_aggregate_projection_also_skips_lean(self):
        self.write('papers/status.json', '{}\n')
        self.commit()
        self.assertEqual(plan(self.root, 'base')['mode'], 'docs')

    def test_quoted_imports_and_removed_edges_use_the_lean_header(self):
        self.write('papers/AAA24Paper/Main.lean', '-- First change\n')
        self.write('papers/BBB24Paper/Main.lean', 'import «AAA24Paper».Main\n')
        self.commit()
        self.assertEqual(plan(self.root, 'base')['targets'], ['AAA24Paper', 'BBB24Paper', 'CCC24Paper'])
        self.git('tag', 'quoted')
        self.write('papers/BBB24Paper/Main.lean', '-- Removed import\n')
        self.commit()
        self.assertEqual(plan(self.root, 'quoted')['targets'], ['BBB24Paper', 'CCC24Paper'])

    def test_shared_module_globs_only_select_affected_papers(self):
        with (self.root / 'lakefile.toml').open('a') as lake:
            lake.write('globs = ["DDD24Paper", "Support.+"]\n')
        self.write('papers/Support/Shared.lean', '-- registered support module')
        self.write('papers/AAA24Paper/Main.lean', 'import Support.Shared\n')
        self.commit()
        self.git('tag', 'globs')
        self.write('papers/CCC24Paper/Main.lean', 'import BBB24Paper.Main\n-- Edited proof\n')
        self.commit()
        self.assertEqual(plan(self.root, 'globs')['targets'], ['CCC24Paper'])
        self.git('tag', 'shared')
        self.write('papers/Support/Shared.lean', '-- updated\n')
        self.commit()
        self.assertEqual(plan(self.root, 'shared')['targets'],
                         ['AAA24Paper', 'BBB24Paper', 'CCC24Paper', 'DDD24Paper'])

    def test_one_edit_can_require_a_batch_of_checks(self):
        self.write('papers/DDD24Paper/Main.lean', '-- No consumers\n')
        self.commit()
        self.assertEqual(single_paper(plan(self.root, 'base')), 'DDD24Paper')
        self.git('tag', 'one')
        self.write('papers/AAA24Paper/Main.lean', '-- Two consumers\n')
        self.commit()
        expanded = plan(self.root, 'one')
        self.assertEqual(expanded['papers'], ['AAA24Paper', 'BBB24Paper', 'CCC24Paper'])
        self.assertEqual(single_paper(expanded), '')
        self.assertEqual(single_paper(dict(mode='integration', papers=['AAA24Paper'])), '')
        self.assertEqual(single_paper(dict(mode='papers', papers=['bad\nmode=docs'])), '')

    def test_multiple_papers_and_transitive_dependents(self):
        self.write('papers/AAA24Paper/Main.lean', '-- Updated theorem\n')
        self.write('papers/DDD24Paper/Main.lean', '-- Another theorem\n')
        self.commit()
        result = plan(self.root, 'base')
        self.assertEqual(result['mode'], 'papers')
        self.assertEqual(result['targets'], ['AAA24Paper', 'BBB24Paper', 'CCC24Paper', 'DDD24Paper'])

    def test_deleted_module_and_former_dependency_are_checked(self):
        (self.root / 'papers/AAA24Paper/Main.lean').unlink()
        self.write('papers/BBB24Paper/Main.lean', '-- Former dependency removed\n')
        self.commit()
        self.assertEqual(plan(self.root, 'base')['targets'], ['AAA24Paper', 'BBB24Paper', 'CCC24Paper'])

    def test_old_header_still_selects_a_former_consumer(self):
        self.write('papers/BBB24Paper/Main.lean', '-- Removed dependency\n')
        self.commit()
        from scripts.ci_change_scope import tracked_files
        views = [tracked_files(self.root, ref) for ref in ("base", "HEAD")]
        owners, edges = module_routes(self.root, (self.root / "lakefile.toml").read_bytes(), views,
                                       {"AppliedModelingLib", "AAA24Paper", "BBB24Paper",
                                        "CCC24Paper", "DDD24Paper"})
        self.assertEqual(owners["papers/BBB24Paper/Main.lean"], "BBB24Paper")
        self.assertEqual(edges["AAA24Paper"], {"BBB24Paper"})

    def test_changed_inputs_are_committed_and_native(self):
        self.write("papers/DDD24Paper/Main.lean", "-- fixture\n")
        self.commit()
        self.write("papers/BBB24Paper/Main.lean", "import DDD24Paper\n")
        self.assertEqual(plan(self.root, "base")["targets"], ["DDD24Paper"])
        with patch("scripts.ci_change_scope.module_routes", side_effect=FileNotFoundError) as routes:
            self.assertEqual(plan(self.root, "base", preflight=True)["mode"], "pending")
            routes.assert_not_called()
            self.assertEqual(plan(self.root, "base")["mode"], "integration")
            routes.assert_called_once()

    def test_overlapping_support_globs_and_unowned_edits_stay_broad(self):
        self.write("papers/Support/Shared.lean", "-- fixture\n")
        self.commit()
        self.assertEqual(plan(self.root, "base")["mode"], "integration")
        with (self.root / "lakefile.toml").open("a") as stream:
            stream.write('globs=["DDD24Paper", "Support.+"]\n'
                         '[[lean_lib]]\nname="EEE24Paper"\nsrcDir="papers"\n'
                         'globs=["EEE24Paper", "Support.+"]\n')
        self.commit()
        self.git("tag", "ambiguous")
        self.write("papers/AAA24Paper/Main.lean", "-- fixture\n")
        self.commit()
        self.assertEqual(plan(self.root, "ambiguous")["mode"], "integration")

    def test_non_library_consumer_and_symlinks_stay_broad(self):
        self.write("examples/Check.lean", "import DDD24Paper.Main\n")
        self.commit()
        self.git("tag", "example")
        self.write("papers/DDD24Paper/Main.lean", "-- changed\n")
        self.commit()
        self.assertEqual(plan(self.root, "example")["mode"], "integration")
        self.git("tag", "before-link")
        (self.root / "papers/AAA24Paper/Alias.lean").symlink_to("Main.lean")
        self.commit()
        self.assertEqual(plan(self.root, "before-link")["mode"], "integration")

    def test_saved_plan_is_bound_to_the_selected_commits_and_content(self):
        self.write("papers/DDD24Paper/README.md", "Published\n")
        self.commit()
        selection = plan(self.root, "base")
        path = self.root / "selection.json"
        path.write_text(json.dumps(selection))
        digest = plan_digest(selection)
        self.assertEqual(checked_plan(path, digest, self.root, "base", "HEAD"), selection)
        with self.assertRaises(ValueError):
            checked_plan(path, digest, self.root, "HEAD", "HEAD")
        with self.assertRaises(ValueError):
            checked_plan(path, digest, self.root, "base", "base")
        path.write_text(json.dumps({**selection, "targets": ["AAA24Paper"]}))
        with self.assertRaises(ValueError):
            checked_plan(path, digest, self.root, "base", "HEAD")

    def test_only_existing_public_scopes_can_omit_a_graph(self):
        (self.root / "papers/CCC24Paper/status.json").unlink()
        self.write("papers/CCC24Paper/scope.json", "{}")
        self.write("config/public_documentation.json", '{"CCC24Paper":"scope_only"}')
        self.commit()
        self.git("tag", "published")
        self.write("papers/AAA24Paper/Main.lean", "-- changed\n")
        self.commit()
        self.assertEqual(plan(self.root, "published")["mode"], "integration")
        selected = plan(self.root, "published", public=True)
        self.assertEqual(selected["compact"], ["CCC24Paper"])
        self.assertEqual(selected["targets"], ["AAA24Paper", "BBB24Paper", "CCC24Paper"])
        with patch("scripts.ci_change_scope.require_clean_head"), \
                patch("scripts.ci_change_scope.subprocess.run") as commands:
            run_checks(self.root, selected, public=True, already_checked="AAA24Paper")
            calls = [c.args[0] for c in commands.call_args_list]
            self.assertIn("public_release_documentation.py", str(calls[0]))
            self.assertEqual([(Path(c[1]).stem, c[c.index("--paper")+1]) for c in calls[1:]],
                             [("audit_paper_evidence", "BBB24Paper"),
                              ("audit_repository", "BBB24Paper"),
                              ("audit_repository", "CCC24Paper")])
            with self.assertRaises(ValueError):
                run_checks(self.root, selected, public=True, already_checked="CCC24Paper")
            with self.assertRaises(ValueError):
                run_checks(self.root, selected)
        self.git("tag", "old-status")
        (self.root / "papers/BBB24Paper/status.json").unlink()
        self.write("papers/BBB24Paper/scope.json", "{}")
        self.commit()
        self.assertEqual(plan(self.root, "old-status", public=True)["mode"], "integration")

    def test_malformed_or_incomplete_lake_inventory_cannot_select_a_paper(self):
        views = [{"A.lean": "abcdef"}]
        row = dict(path="A.lean", blob="abcdef", target="A", imports=[])
        for data in ([], [row, row], [{**row, "blob": "wrong"}], [{**row, "imports": ["unknown"]}],
                     [{**row, "target": "B"}], [{**row, "path": "B.lean"}], [{**row, "extra": 1}]):
            with self.subTest(data=data), patch("scripts.ci_change_scope._batch_blob_texts",
                                                return_value={"abcdef": ""}), \
                    patch("scripts.ci_change_scope.subprocess.run",
                          return_value=subprocess.CompletedProcess([], 0, json.dumps(data), b"")):
                with self.assertRaises(ValueError):
                    module_routes(self.root, b"", views, {"A"})

    def test_report_only_checks_its_paper_without_compilation(self):
        self.write('papers/AAA24Paper/FINAL_VALIDATION_REPORT.md', '# Report\n')
        self.commit()
        result = plan(self.root, 'base')
        self.assertEqual(result['papers'], ['AAA24Paper'])
        self.assertEqual(result['targets'], [])

    def test_pull_request_cannot_hide_reverted_shared_files_or_merges(self):
        def preflight():
            return plan(self.root, "base", preflight=True, pull_request=True)["mode"]

        self.write("papers/AAA24Paper/Main.lean", "-- changed\n")
        self.commit()
        self.write("papers/AAA24Paper/Main.lean", "-- second change\n")
        self.commit()
        self.assertEqual(preflight(), "pending")
        self.git("branch", "linear")
        self.write("scripts/audit.py", "# temporary\n")
        self.commit()
        self.git("revert", "--no-edit", "HEAD")
        self.assertEqual(preflight(), "integration")
        self.git("checkout", "-qb", "other", "base")
        self.write("papers/AAA24Paper/Notes.md", "# Notes\n")
        self.commit()
        self.git("merge", "-q", "--no-ff", "-m", "Merge", "linear")
        self.assertEqual(preflight(), "integration")
        self.assertEqual(plan(self.root, "base", preflight=True)["mode"], "pending")

    def test_evidence_or_aggregate_changes_cannot_ride_along_with_a_proof(self):
        self.write("papers/AAA24Paper/Main.lean", "-- changed\n")
        self.commit()
        for path in ("papers/AAA24Paper/status.json", "papers/AAA24Paper/audit/decision.md",
                     "papers/AAA24Paper/FINAL_CLOSURE_RECEIPT.md", "papers/status.json",
                     "docs/PAPER_STATUS.md", "config/public_documentation.json"):
            with self.subTest(path=path):
                self.write(path, "changed\n")
                self.commit()
                self.assertEqual(plan(self.root, "base", public=True)["mode"], "integration")
                self.git("revert", "--no-edit", "HEAD")

    def test_shared_build_and_tooling_changes_stay_broad(self):
        for path in ('AppliedModelingLib.lean', 'lean-toolchain', 'scripts/audit.py', 'docs/Unexpected.lean'):
            with self.subTest(path=path):
                self.write(path, '-- Changed\n')
                self.commit()
                self.assertEqual(plan(self.root, 'base')['mode'], 'integration')

    def test_custom_registered_consumer_forces_broader_validation(self):
        with (self.root / 'lakefile.toml').open('a') as stream:
            stream.write('\n[[lean_lib]]\nname="FixtureAudit"\nsrcDir="scripts"\nroots=["fixture_helper"]\n')
        self.write('scripts/fixture_helper.lean', 'import AAA24Paper.Main\n')
        self.commit()
        self.git('tag', '-f', 'base')
        self.write('papers/AAA24Paper/Main.lean', '-- Changed premise\n')
        self.commit()
        self.assertEqual(plan(self.root, 'base')['mode'], 'integration')

    def test_worktree_edits_cannot_change_committed_selection(self):
        self.write('site/index.html', '<h1>Project</h1>')
        self.commit()
        self.write('AppliedModelingLib.lean', '-- Uncommitted source edit\n')
        self.assertEqual(plan(self.root, 'base')['mode'], 'docs')


if __name__ == '__main__':
    unittest.main()

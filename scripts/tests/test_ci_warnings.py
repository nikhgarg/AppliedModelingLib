"""Warning comparisons are scoped to successful, comparable observations."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from scripts import ci_warnings as warnings


class WarningTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.history = self.root / "history.json"
        self.base = "a" * 40
        self.a = "warning: papers/AAA24Paper/Proof.lean:81:16: This simp argument is unused:\n  term\n"
        self.b = "[WARN] AppliedModelingLib/Example.lean: proof-boundary premise at line 214\n"
        self.c = ("[WARN] AAA24Paper papers/AAA24Paper/status.json: source-to-Lean human review "
                  "is incomplete (0/3); independent human review remains pending\n")

    def collect(self, *logs):
        d = self.root / ("batch" + str(len(list(self.root.iterdir()))))
        d.mkdir()
        for index, log in enumerate(logs):
            (d / f"{index}.log").write_text(log)
        return warnings.collect(d)

    def test_coordinates_are_not_new_but_an_extra_occurrence_is(self):
        previous, _ = self.collect(self.a + self.b + self.c)
        shifted = self.a.replace("81:16", "12:4") + self.b.replace("214", "8") + self.c.replace("0/3", "2/7")
        current, examples = self.collect(shifted + self.a)
        totals, new = warnings.compare(current, examples, previous)
        self.assertEqual(totals, Counter(existing=3, new=1))
        self.assertEqual(new, [self.a.splitlines()[0]])

    def test_message_changes_files_and_proof_terms_are_distinct(self):
        previous, _ = self.collect(self.a + self.b)
        current, examples = self.collect(self.a.replace("term", "other") +
                                         self.a.replace("Proof", "Result") + self.b.replace("premise", "proof"))
        totals, new = warnings.compare(current, examples, previous)
        self.assertEqual(totals["new"], 3)
        self.assertEqual(len(new), 3)

    def test_replays_across_builds_and_audit_batches_do_not_multiply(self):
        first = "+ python3 scripts/audit_repository.py --paper AAA24Paper\n"
        second = "Checking: /bin/python3 scripts/audit_repository.py --paper BBB24Paper\n"
        current, examples = self.collect(first + self.b + second + self.b, self.a, self.a)
        totals, _ = warnings.compare(current, examples, current)
        self.assertEqual(totals, Counter(existing=2))

    def test_new_paper_with_no_prior_diagnostics_and_new_file_in_existing_paper(self):
        empty = warnings.snapshot({}, {}, mode="integration", targets={"AAA24Paper"}, evidence=set())
        current, examples = self.collect(self.a + self.a.replace("AAA24Paper", "CCC24Paper") + self.c)
        totals, new = warnings.compare(current, examples, empty)
        self.assertEqual(totals, Counter(unknown=2, new=1))
        self.assertEqual(new, [self.a.splitlines()[0]])

    def test_snapshot_only_overwrites_checks_that_ran(self):
        previous, _ = self.collect(self.a + self.b + self.b + self.c)
        smaller, _ = self.collect(self.b)
        partial = warnings.snapshot(previous, smaller, mode="papers", targets=set(),
                                    evidence={"AAA24Paper"})
        self.assertEqual(sum(partial["audit/library"].values()), 2)
        self.assertEqual(partial["lean/AAA24Paper"], previous["lean/AAA24Paper"])
        self.assertEqual(partial["evidence/AAA24Paper"], {})
        full = warnings.snapshot(partial, {}, mode="integration", targets={"AAA24Paper"}, evidence=set())
        self.assertEqual(full["lean/AAA24Paper"], {})
        self.assertEqual(full["audit/library"], {})
        self.assertNotIn("evidence/AAA24Paper", full)

    def test_clean_recheck_clears_only_the_selected_papers_findings(self):
        log = "[WARN] papers/AAA24Paper/Proof.lean: unused premise\n"
        previous, examples = self.collect(log + log.replace("AAA24Paper", "BBB24Paper"))
        for targets, evidence in (({"AAA24Paper"}, set()), (set(), {"AAA24Paper"})):
            with self.subTest(targets=targets, evidence=evidence):
                clean = warnings.snapshot(previous, {}, mode="papers",
                                          targets=targets, evidence=evidence)
                totals, new = warnings.compare(previous, examples, clean)
                self.assertEqual(totals, Counter(existing=1, new=1))
                self.assertEqual(new, [log.strip()])

    def test_unmatched_or_missing_history_stays_unknown(self):
        current, examples = self.collect(self.a + self.b + self.c + "warning: unable to compare\n")
        totals, new = warnings.compare(current, examples, {})
        self.assertEqual(totals, Counter(unknown=4))
        self.assertFalse(new)
        self.assertIn("No matching", warnings.summary("integration", [], "", totals, new))
        self.assertEqual(warnings.baseline(self.history, self.base), ("", {}))
        self.history.write_text("bad history")
        self.assertEqual(warnings.baseline(self.history, self.base), ("", {}))
        self.history.write_text(json.dumps(dict(schema=1, commit=self.base, groups={"x": {"bad": -1}})))
        self.assertEqual(warnings.baseline(self.history, self.base), ("", {}))

    def test_docs_only_ancestor_is_valid_but_no_intervening_proofs(self):
        old, _ = self.collect(self.a)
        self.history.write_text(json.dumps(dict(schema=1, commit=self.base, groups=old)))
        self.assertEqual(warnings.baseline(self.history, self.base), (self.base, old))
        with patch("scripts.ci_warnings.subprocess.run") as ancestor, \
                patch("scripts.ci_change_scope.plan") as select:
            ancestor.return_value.returncode = 0
            select.return_value = {"mode": "docs"}
            self.assertEqual(warnings.baseline(self.history, "b"*40), (self.base, old))
            select.return_value = {"mode": "pending"}
            self.assertEqual(warnings.baseline(self.history, "b"*40), ("", {}))
            ancestor.return_value.returncode = 1
            select.return_value = {"mode": "docs"}
            self.assertEqual(warnings.baseline(self.history, "b"*40), ("", {}))

    def test_summary_bounds_and_escapes_diagnostics(self):
        text = "</pre><img src=x> [link](url)" + "."*900
        rendered = warnings.summary("papers", ["AAA24Paper"], self.base,
                                    Counter(new=25), [text]*25)
        self.assertNotIn("<img ", rendered)
        self.assertIn("&lt;/pre&gt;", rendered)
        self.assertIn("Showing 15 of 25", rendered)
        self.assertLess(len(rendered), 6000)
        self.assertIn("AAA24Paper", rendered)

    def test_cli_writes_fingerprints_only_and_never_updates_without_save(self):
        (self.root / "run.log").write_text(self.b)
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        command = [sys.executable, "-I", warnings.__file__, "--mode", "integration", "--logs",
                   str(self.root), "--snapshot", str(self.history), "--base", head,
                   "--plan-file", str(self.root / "unused.json")]
        first = subprocess.check_output([*command, "--save"], text=True)
        self.assertIn("| 0 | 0 | 1 |", first)
        snapshot = self.history.read_bytes()
        self.assertNotIn(b"Example.lean", snapshot)
        self.assertNotIn(b"premise", snapshot)
        (self.root / "run.log").write_text(self.b + self.b.replace("premise", "changed"))
        second = subprocess.check_output(command, text=True)
        self.assertIn("| 1 | 1 | 0 |", second)
        self.assertIn("changed", second)
        self.assertEqual(self.history.read_bytes(), snapshot)


if __name__ == "__main__":
    unittest.main()

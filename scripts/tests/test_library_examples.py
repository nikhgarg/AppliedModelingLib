"""Offline guards for the build commands advertised to first-time contributors."""
from pathlib import Path
import re
import tempfile
import unittest
from unittest import mock

from scripts import check_smoke as smoke


class LibraryExampleTests(unittest.TestCase):
    def test_smoke_builds_only_present_library_targets(self):
        for args in (["check_smoke.py"], ["check_smoke.py", "--first"]):
            with mock.patch("sys.argv", args), mock.patch.object(smoke, "run") as run:
                self.assertEqual(smoke.main(), 0)
            build, *checks = [call.args[0] for call in run.call_args_list]
            self.assertEqual(build[:2], ["lake", "build"])
            self.assertEqual(len(checks), 1 if "--first" in args else 2)
            if "--first" in args:
                self.assertEqual(build[2:], ["+AppliedModelingLib.Foundations.Probability.Gaussian"])
            for target in build[2:]:
                self.assertTrue(target.startswith("+AppliedModelingLib"))
                self.assertTrue((smoke.ROOT / (target[1:].replace(".", "/") + ".lean")).is_file())

    def test_invalid_or_paper_import_cannot_silently_pollute_an_example(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Test.lean"
            for text in ("-- import AppliedModelingLib", "import OldName", "import A23Paper"):
                path.write_text(text)
                with self.assertRaises(ValueError):
                    smoke.library_targets([path])

    def test_missing_lake_reports_setup_step(self):
        with mock.patch.object(smoke.subprocess, "run", side_effect=FileNotFoundError()):
            with self.assertRaisesRegex(SystemExit, "Install elan.*doctor"):
                smoke.run(["lake", "build"])

    def test_index_module_paths_exist(self):
        guide = (smoke.ROOT / "docs/APPLIEDMODELINGLIB_DOMAIN_INDEX.md").read_text()
        paths = set(re.findall(r"`(AppliedModelingLib(?:\.\w+)*)`", guide))
        self.assertTrue(paths)
        missing = [name for name in sorted(paths)
                   if not (smoke.ROOT / (name.replace(".", "/") + ".lean")).is_file()]
        self.assertEqual(missing, [])


if __name__ == "__main__":
    unittest.main()

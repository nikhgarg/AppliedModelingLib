import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts import result_classification_intake as intake


class PendingIntakeCheckTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.folder = self.root / "papers" / "Example"
        self.path = self.folder / intake.INTAKE_PATH
        self.path.parent.mkdir(parents=True)

    def test_absent_is_unassessed(self):
        self.assertEqual(intake.check_pending(self.root), 0)

    def test_checks_paper_locally(self):
        self.path.write_text("{}")
        with patch.object(intake, "document_errors", return_value=()) as check:
            self.assertEqual(intake.check_pending(self.root), 1)
            check.assert_called_once_with(self.folder)

    def test_invalid_record_identifies_paper(self):
        self.path.write_text("{")
        with self.assertRaisesRegex(ValueError, "Example: invalid pending"):
            intake.check_pending(self.root)

    def test_reject_link(self):
        self.path.symlink_to(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "Example: expected a regular"):
            intake.check_pending(self.root)

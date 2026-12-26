"""Selected evidence transport checks bytes and never claims closure or review."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from scripts import portable_selected_snapshot as owner


class SelectedSnapshotTests(unittest.TestCase):
    def test_no_git_round_trip_detects_changed_bytes_and_extra_files(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "source"
            snapshot = Path(temporary) / "snapshot"
            (root / "papers/P/audit").mkdir(parents=True)
            original = b'{"paper":"P","state":"pending"}\n'
            path = "papers/P/audit/result_classification_intake.json"
            (root / path).write_bytes(original)
            refs = [{"path": path, "sha256": hashlib.sha256(original).hexdigest()}]
            pin = owner.capture(root, snapshot, refs)
            verified = owner.verify(snapshot, pin)
            self.assertFalse(verified["acceptance_credential"])
            self.assertFalse(verified["complete_owner_closure"])
            cli = subprocess.run([sys.executable, "-m", "scripts.portable_selected_snapshot",
                "verify", "--snapshot", str(snapshot), "--manifest-sha256", pin],
                env={**os.environ, "PATH": "/nonexistent"}, capture_output=True, text=True)
            self.assertEqual(cli.returncode, 0, cli.stderr)
            (snapshot / path).write_bytes(b"changed")
            with self.assertRaises(ValueError):
                owner.verify(snapshot, pin)
            (snapshot / path).write_bytes(original)
            (snapshot / "unexpected.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "file set"):
                owner.verify(snapshot, pin)
            (snapshot / "unexpected.json").unlink()
            with self.assertRaisesRegex(ValueError, "manifest differs"):
                owner.verify(snapshot, "0" * 64)

    def test_refuses_stale_or_unsafe_inputs_and_existing_destination(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "source"
            root.mkdir()
            (root / "data.json").write_text("{}")
            destination = Path(temporary) / "snapshot"
            ref = {"path": "data.json", "sha256": "0" * 64}
            with self.assertRaises(ValueError):
                owner.capture(root, destination, [ref])
            self.assertFalse(destination.exists())
            for path in ("../data.json", ".git/config", "data.json/../x"):
                with self.subTest(path=path), self.assertRaises(ValueError):
                    owner.capture(root, destination, [{**ref, "path": path}])
            (root / "alias.json").symlink_to(root / "data.json")
            valid_sha = hashlib.sha256(b"{}").hexdigest()
            with self.assertRaises(ValueError):
                owner.capture(root, destination, [{"path": "alias.json", "sha256": valid_sha}])
            alias = Path(temporary) / "dangling-alias"
            alias.symlink_to(Path(temporary) / "not-created")
            with self.assertRaisesRegex(ValueError, "destination cannot be a symlink"):
                owner.capture(root, alias, [{"path": "data.json", "sha256": valid_sha}])
            self.assertFalse((Path(temporary) / "not-created").exists())
            with self.assertRaisesRegex(ValueError, "cannot contain one another"):
                owner.capture(root, destination, [{"path": "data.json", "sha256": valid_sha},
                                                   {"path": "data.json/nested", "sha256": valid_sha}])
            self.assertFalse(destination.exists())
            destination.mkdir()
            (destination / "keep.txt").write_text("preserve")
            with self.assertRaises(FileExistsError):
                owner.capture(root, destination, [{"path": "data.json", "sha256": valid_sha}])
            self.assertEqual((destination / "keep.txt").read_text(), "preserve")


if __name__ == "__main__":
    unittest.main()

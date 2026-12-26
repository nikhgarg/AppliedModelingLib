"""A selected engine can be checked by content without Git history."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from scripts import check_formalization_engine_revision as engine


class PortableEngineTests(unittest.TestCase):
    def test_fresh_and_recorded_controls_cannot_omit_shared_rules(self):
        from scripts import result_classification_semantic_reuse as reuse

        refs = [{"path": path, "sha256": hashlib.sha256(reuse.control_source_path(path).read_bytes()).hexdigest()}
                for path in reuse.CONTROL_PATHS if path != "scripts/classification_rules.py"]
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            with self.assertRaises(ValueError):
                reuse.validate_controls(root, refs)
            # Recorded pre-extraction sets need their registered old-engine
            # manifest; matching today's other files cannot bypass it.
            with self.assertRaises(FileNotFoundError):
                reuse.validate_recorded_controls(root, refs)

    def test_snapshot_rejects_unregistered_content_without_git(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source = root / "scripts/engine.py"
            source.parent.mkdir()
            source.write_text("value = 1\n")
            config = root / "config"
            config.mkdir()
            protocol = {"schema": 1, "audit_versions": {},
                        "coverage": {"normal_mode": {"rule": "Fixture prose."}},
                        "reuse": {"semantic_engine_epoch": "fixture-v1"},
                        "classification": {}, "pacing": {"rule": "Fixture prose."}}
            (config / "formalization_audit_protocol.json").write_text(json.dumps(protocol))
            blob = engine.CandidateBlob("scripts/engine.py", "100644", "", source.read_bytes())
            digest, count = engine.engine_tree_digest([blob])
            ledger = engine.bootstrap_payload(engine_sha256=digest,
                protocol_sha256=engine.formalization_review_protocol_digest(protocol), file_count=count)
            (config / "formalization_engine_revisions.json").write_text(json.dumps(ledger))
            registration, _, authority = engine.validated_runtime_engine_snapshot(root)
            self.assertEqual(registration.engine_tree_sha256, digest)
            self.assertIsNone(authority)
            source.write_text("value = 2\n")
            with self.assertRaises(engine.EngineRevisionError):
                engine.validated_runtime_engine_snapshot(root)


if __name__ == "__main__":
    unittest.main()

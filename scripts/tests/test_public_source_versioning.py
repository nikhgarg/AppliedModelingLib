"""A fresh source edition can be recorded without old audit history."""

import copy
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from scripts import prepare_v11_source_map as preparer
from scripts import source_edition_metadata as editions
from scripts import result_classification as rc, result_classification_v2 as v2


class PublicSourceVersioningTests(unittest.TestCase):
    def test_version_replacement_renders_one_row_without_relabeling_original(self):
        policy = rc.policy()
        presentation = {"kind": "version_replacement", "source_map_sha256": "0" * 64,
                        "version_edge_id": "edge", "version_edge_sha256": "1" * 64,
                        "predecessor_component_ids": ["old"], "successor_component_ids": ["new"],
                        "predecessor_result": "Conference Theorem 1", "successor_result": "Thesis Theorem 2"}
        record = {"schema": 2, "projection": "public_result_classification_v2",
                  "policy_version": policy["version"], "policy_sha256": rc.digest(policy),
                  "components": {"old": {"source_item_id": "s1", "labels": ["formalization_gap"],
                                           "public_explanation": "The printed claim is not covered.", "memo_ref": None},
                                 "new": {"source_item_id": "s2", "labels": ["exact"],
                                         "public_explanation": "", "memo_ref": None}},
                  "report_rows": [{"result": "Conference Theorem 1 → Thesis Theorem 2",
                                   "component_ids": ["old", "new"], "presentation": presentation}]}
        rows = v2.display_rows(record)
        self.assertEqual(len(rows), 1)
        self.assertIn("Thesis Theorem 2: Exact", rows[0]["comparison"])
        self.assertIn("Original assessment: Formalization gap", rows[0]["comparison"])
        self.assertEqual(rows[0]["version_replacement"]["predecessor_labels"], ["formalization_gap"])
        record["components"]["new"]["source_item_id"] = "s1"
        with self.assertRaises(rc.ClassificationError):
            v2.display_rows(record)

    def test_prepare_retained_edition_and_reject_changed_source(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            folder = root / "papers" / "Synthetic"
            folder.mkdir(parents=True)
            (root / "config").mkdir()
            for path in (editions.SCHEMA_RELATIVE, editions.VOCABULARY_RELATIVE):
                shutil.copyfile(Path(path), root / path)
            raw = b"Synthetic source, version one.\n"
            (folder / "source.txt").write_bytes(raw)
            digest = hashlib.sha256(raw).hexdigest()
            vocabulary = (root / editions.VOCABULARY_RELATIVE).read_bytes()
            source_map = {"paper": "Synthetic", "source_artifact_path": "source.txt",
                          "source_artifact_sha256": digest, "items": {}}
            metadata = {
                "schema": 1,
                "actor": {"kind": "agent", "name": "synthetic", "identity_assurance": "self_declared"},
                "recorded_at": "2026-01-01T00:00:00Z",
                "vocabulary_ref": {"path": editions.VOCABULARY_RELATIVE,
                                   "sha256": hashlib.sha256(vocabulary).hexdigest()},
                "editions": [{
                    "id": "primary", "role": "primary_review_source",
                    "artifact_refs": [{"path": "papers/Synthetic/source.txt", "sha256": digest}],
                    "title": "Synthetic source", "document_kind": "preprint",
                    "document_initial_year": None, "document_revision_year": None,
                    "publication_association": "unassessed", "publication_year": None,
                    "venue_id": None, "doi": None, "topic_coverage": "unassessed",
                    "topic_ids": [], "evidence": [],
                    "year_evidence": {"document_initial_year": [], "document_revision_year": [],
                                      "publication_year": []},
                }],
            }
            config = {"schema": 1, "paper": "Synthetic", "preparation_kind": "retained_source_metadata",
                      editions.FIELD: metadata}
            original = copy.deepcopy(source_map)
            prepared = preparer.prepare(source_map, config, folder=folder)
            self.assertEqual(source_map, original)
            self.assertEqual(editions.validate(folder, prepared), metadata)
            (folder / "source.txt").write_bytes(b"Changed source")
            with self.assertRaisesRegex(editions.MetadataError, "artifact bytes changed"):
                editions.validate(folder, prepared)


if __name__ == "__main__":
    unittest.main()

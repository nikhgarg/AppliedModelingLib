"""The public record keeps the private decisions and uses the public input digest."""
from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import public_release_memo_coverage as review
from scripts import report_memo_coverage as owner


def raw(data):
    return (json.dumps(data, indent=2) + "\n").encode()


class SourceProjection(unittest.TestCase):
    def setUp(self):
        self.private = {
            review.MAP: raw({"paper": "Example", "items": {"result": {}}}),
            review.FIDELITY: raw({"paper": "Example", "defects": [
                {"id": "one", "source_claim": "A", "detail": "old"}]}),
        }
        self.public = dict(self.private)
        self.public[review.FIDELITY] = self.private[review.FIDELITY].replace(b'"old"', b'"new"')
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Example"
            review._source_files(path, self.private)
            self.original = owner.coverage_source_sha256(path)
            review._source_files(path, self.public)
            self.updated = owner.coverage_source_sha256(path)
        self.document = {
            "paper": "Example", "schema": 3, "source_items_sha256": self.original,
            "result_classification": {"comparison": self.original},
            "report_inventory_complete": True, "all_selected_semantic_review_sha256": "a"*64,
        }

    def project(self):
        self.private[review.COVERAGE] = raw(self.document)
        with patch("scripts.public_release_projection.project_bytes",
                   side_effect=lambda path, data, **_: data.replace(b'"old"', b'"new"')):
            return review.project_coverage("Example", self.private, self.public,
                                           include_source_display_marker=False)

    def test_projection_changes_only_the_source_digest(self):
        self.assertNotEqual(self.original, self.updated)
        self.assertEqual(self.project(), raw(dict(self.document, source_items_sha256=self.updated)))
        self.assertEqual(self.document["result_classification"]["comparison"], self.original)

    def test_cannot_refresh_from_an_unreviewed_or_stale_owner(self):
        for key, value in [("schema", 2), ("source_items_sha256", "b"*64),
                           ("all_selected_semantic_review_sha256", ""),
                           ("report_inventory_complete", False), ("paper", "Other")]:
            with self.subTest(key=key), patch.dict(self.document, {key: value}), self.assertRaises(ValueError):
                self.project()
        for key in (review.MAP, review.FIDELITY):
            with self.subTest(key=key), patch.dict(self.public, {key: self.public[key]+b" "}), \
                    self.assertRaisesRegex(ValueError, "source projection"):
                self.project()

    def test_pending_requires_a_separate_intake_and_matches_only_missing_states(self):
        paper = "Example"
        pending = dict(paper=paper, state="pending", acceptance_credential=False)
        cov = dict(paper=paper, schema=2, all_selected_semantic_review_sha256="",
                   report_inventory_complete=False, result_table={"complete": False})
        self.assertEqual(len(review._pending_diagnostics(cov, pending)), 3)
        for intake in [None, {**pending, "paper": "Other"}, {**pending, "state": "accepted"},
                       {**pending, "acceptance_credential": True}]:
            self.assertFalse(review._pending_diagnostics(cov, intake))
        self.assertFalse(review._pending_diagnostics(dict(cov, schema=3), pending))

    def test_missing_inputs_and_ambiguous_owners_fail(self):
        paper = "Example"
        base = "papers/Example/"
        files = {base + review.COVERAGE: raw(self.document), base + review.INTAKE_PATH: b"{}",
                 base + review.COMPARISON: b"{}"}
        with self.assertRaisesRegex(ValueError, "also be pending"):
            review.check_memos(paper, {}, set(files), files.__getitem__)
        with self.assertRaisesRegex(ValueError, "missing"):
            review.check_all({paper: {}}, set(), files.__getitem__, {})
        self.assertEqual(review.check_all({paper: {}}, set(), files.__getitem__, {paper: {}}), [])
        for name in ("../Example", "a/b", "."):
            with self.assertRaises(ValueError):
                review.check_memos(name, {}, set(), files.__getitem__)

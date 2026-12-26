"""Release bindings must be independent of both the tree and its self digests."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import public_release_review as review
from scripts import result_classification as rc
from scripts import result_classification_v2 as v2


class ReleaseBindings(unittest.TestCase):
    def test_new_projection_can_be_prepared_but_cannot_certify_itself(self):
        record = json.loads((Path(__file__).parent / "fixtures" / "accepted_public_component.json").read_bytes())
        self.assertEqual(v2.public_record_errors(record), ())
        with self.assertRaisesRegex(ValueError, "no independent"):
            review.check_content(record, required=True)
        approved = {"Demo": {"content": record["public_content_sha256"]}}
        with patch.object(review, "reviewed_reports", return_value=approved):
            review.check_content(record, required=True)
            record["evidence_items"]["thm1"]["proof_endpoint_sha256"] = "9" * 64
            record.pop("public_content_sha256")
            record["public_content_sha256"] = rc.digest(record)
            self.assertEqual(v2._public_record_structure_errors(record), ())
            self.assertIn("independently reviewed", str(rc.public_record_errors(record)))
            self.assertIn("independently reviewed", str(v2.public_record_errors(record)))
            self.assertEqual(v2.public_display(record)["state"], "needs_review")

    def test_registry_shape_duplicate_keys_and_invalid_hash(self):
        with tempfile.TemporaryDirectory() as d, patch.object(review, "__file__", str(Path(d) / "public_release_review.py")):
            path = Path(d) / Path(review.BINDINGS).name
            for bad in ("{}", '{"schema":1,"schema":1,"reports":{}}',
                        '{"schema":1,"reports":{"Demo":{"files":"invalid","scope":"","content":"bad"}}}'):
                path.write_text(bad)
                with self.assertRaises(ValueError):
                    review.reviewed_reports()

    def test_removing_or_promoting_a_reviewed_paper_needs_review(self):
        with patch.object(review, "reviewed_reports", return_value={"Demo": dict(scope=hashlib.sha256(b"ok").hexdigest())}):
            review.check_scope("Demo", b"ok")
            with self.assertRaisesRegex(ValueError, "scope differs"):
                review.check_scope("Demo", b"other")
            for scopes in ({}, {"Demo": {"public_documentation": "scope_only"}}):
                with self.assertRaisesRegex(ValueError, "inventory"):
                    review.check_selection(scopes)
            review.check_selection({"Demo": {"public_documentation": "report"}})

"""Receipt references bind the same bytes that were validated."""
import hashlib
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import judge_issuance as issuance


class IssuanceSnapshotTests(unittest.TestCase):
    def test_reference_pins_validated_bytes_with_or_without_case_review(self):
        for with_case in (False, True):
            with self.subTest(with_case=with_case), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                bundle, receipt = root / 'bundle.json', root / 'receipt.json'
                bundle.write_bytes(b'{"id":"bundle"}')
                receipt.write_bytes(b'{"id":"receipt"}')
                case = {'review': 'present'} if with_case else None
                with patch.object(issuance, 'validate_output_receipt', return_value={'valid': True}) as validate, \
                     patch.object(issuance, '_validate_issuance_runtime_metadata'), \
                     patch.object(issuance, '_validate_independent_case_review') as review:
                    ref = issuance.make_issuance_ref(root, bundle, receipt, independent_case_review=case)
                self.assertEqual(validate.call_args.args[:2], ({'id': 'receipt'}, {'id': 'bundle'}))
                self.assertEqual(ref['bundle']['sha256'], hashlib.sha256(bundle.read_bytes()).hexdigest())
                self.assertEqual(ref['output_receipt']['sha256'], hashlib.sha256(receipt.read_bytes()).hexdigest())
                self.assertEqual(review.called, with_case)
                self.assertEqual(ref.get('independent_case_review'), case)

    def test_changed_bundle_or_receipt_is_rejected(self):
        for with_case in (False, True):
            for changed in ('bundle', 'receipt'):
                with self.subTest(with_case=with_case, changed=changed), tempfile.TemporaryDirectory() as temp:
                    root = Path(temp)
                    bundle, receipt = root / 'bundle.json', root / 'receipt.json'
                    bundle.write_text('{"id":"bundle"}')
                    receipt.write_text('{"id":"receipt"}')
                    def validate(*args, **kwargs):
                        (bundle if changed == 'bundle' else receipt).write_text('{"id":"changed"}')
                        return {'valid': True}
                    with patch.object(issuance, 'validate_output_receipt', side_effect=validate), \
                         patch.object(issuance, '_validate_issuance_runtime_metadata'), \
                         patch.object(issuance, '_validate_independent_case_review'), \
                         self.assertRaisesRegex(issuance.JudgeIssuanceError, 'changed during .*validation'):
                        issuance.make_issuance_ref(
                            root, bundle, receipt,
                            independent_case_review={'review': 'present'} if with_case else None,
                        )

    def test_duplicate_json_fields_are_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            bundle, receipt = root / 'bundle.json', root / 'receipt.json'
            bundle.write_text('{"id":1,"id":2}')
            receipt.write_text('{}')
            with self.assertRaises(issuance.JudgeIssuanceError):
                issuance.make_issuance_ref(root, bundle, receipt)

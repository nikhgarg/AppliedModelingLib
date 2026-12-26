import hashlib
import importlib.util
import json
import multiprocessing
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('snapshot_owner', Path(__file__).parents[1] / 'retained_artifact_bytes.py')
owner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(owner)


def snapshot(args):
    return owner.retain_paper_input(*args)


class PaperSnapshotTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.source = self.root / 'papers/PaperA/source.json'
        self.source.parent.mkdir(parents=True)
        self.raw = b'original exact bytes\n'
        self.source.write_bytes(self.raw)
        self.ref = {'path': 'papers/PaperA/source.json', 'sha256': hashlib.sha256(self.raw).hexdigest()}

    def test_concurrent_dedup_and_direct_retrieval(self):
        with multiprocessing.get_context('fork').Pool(6) as pool:
            refs = pool.map(snapshot, [(self.root, self.ref)] * 12)
        self.assertTrue(all(ref == refs[0] for ref in refs))
        path = self.root / refs[0]['path']
        self.assertEqual(list(path.parent.iterdir()), [path])
        self.source.unlink()
        self.assertEqual(owner.read_literal_artifact(self.root, refs[0]), self.raw)
        self.assertEqual(owner.read_historical_artifact(self.root, self.ref, durable=True), self.raw)
        self.assertFalse((self.root / 'audit').exists())

    def test_tampering_and_symlinks(self):
        ref = owner.retain_paper_input(self.root, self.ref)
        path = self.root / ref['path']
        path.write_bytes(b'tampered')
        with self.assertRaises(owner.RetainedArtifactError):
            owner.retain_paper_input(self.root, self.ref)
        self.source.unlink()
        with self.assertRaises(owner.RetainedArtifactError):
            owner.read_historical_artifact(self.root, self.ref)
        self.source.write_bytes(self.raw)
        path.unlink()
        path.symlink_to(self.source)
        with self.assertRaises(owner.RetainedArtifactError):
            owner.retain_paper_input(self.root, self.ref)
        path.unlink()
        path.parent.rmdir()
        path.parent.symlink_to(self.source.parent, target_is_directory=True)
        with self.assertRaises(owner.RetainedArtifactError):
            owner.retain_paper_input(self.root, self.ref)
        path.parent.unlink()
        self.source.unlink()
        outside = self.root / 'outside'
        outside.write_bytes(self.raw)
        self.source.symlink_to(outside)
        with self.assertRaises(owner.RetainedArtifactError):
            owner.retain_paper_input(self.root, self.ref)

    def test_legacy_index_when_no_paper_snapshot(self):
        retained = self.root / 'elsewhere.json'
        retained.write_bytes(self.raw)
        audit = self.root / 'audit'
        audit.mkdir()
        (audit / 'retained-review-inputs.json').write_text(json.dumps({
            'schema': 1, 'objects': {self.ref['sha256']: 'elsewhere.json'}}))
        self.source.unlink()
        self.assertEqual(owner.read_historical_artifact(self.root, self.ref), self.raw)

    def test_boundaries_and_bad_source_hash(self):
        for path in ('docs/other.json', 'papers/PaperA/../other', 'papers/PaperA/.lake/file', '/tmp/a'):
            with self.subTest(path=path), self.assertRaises(owner.RetainedArtifactError):
                owner.retain_paper_input(self.root, {**self.ref, 'path': path})
        self.source.write_bytes(b'changed')
        with self.assertRaises(owner.RetainedArtifactError):
            owner.retain_paper_input(self.root, self.ref)


if __name__ == '__main__':
    unittest.main()

import json,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
from scripts import retain_closeout_evidence as r
from scripts.closeout_content_store import store_closeout_object,retained_manifest_path,CloseoutContentStoreError
class RetentionRestoreTests(unittest.TestCase):
 def setUp(self):
  self.t=tempfile.TemporaryDirectory();self.addCleanup(self.t.cleanup);self.root=Path(self.t.name);(self.root/'papers/Fixture').mkdir(parents=True)
  first=r.prepare_retention(self.root,'Fixture',[self.surface(1)],allow_successor=True);r.publish_retention(self.root,first)
  self.path=retained_manifest_path(self.root,'Fixture');self.old=self.path.read_bytes();self.candidate=r.prepare_retention(self.root,'Fixture',[self.surface(2)],allow_successor=True)
 def surface(self,n):
  child=store_closeout_object(self.root,{'n':n},kind='proof_detail')
  return store_closeout_object(self.root,{'child':child},kind='final_holistic_audit_surface')
 def record(self):return r.record_retention_failure(self.root,self.candidate,plan_identity='a'*64,phase='graph_publication_failed',error=OSError('synthetic failure'))
 def test_old_and_candidate_states_restore_and_keep_candidate_reachable(self):
  with r.retention_publication(self.root,'Fixture') as pub:
   rec=self.record();pub.restore(self.root,self.candidate,self.old,recovery=rec);self.assertEqual(self.path.read_bytes(),self.old)
   pub.publish(self.root,self.candidate);self.assertNotEqual(self.path.read_bytes(),self.old)
   pub.restore(self.root,self.candidate,self.old,recovery=rec);self.assertEqual(self.path.read_bytes(),self.old)
   self.assertIn(self.root/json.loads(self.candidate.manifest_reference_bytes)['path'],r.retention_checkpoint_paths(self.root,'Fixture'))
 def test_first_manifest_is_removed_but_candidate_remains_checkpointed(self):
  with tempfile.TemporaryDirectory() as d:
   root=Path(d);(root/'papers/Fixture').mkdir(parents=True)
   ref=store_closeout_object(root,{'fixture':True},kind='final_holistic_audit_surface')
   prepared=r.prepare_retention(root,'Fixture',[ref],allow_successor=True)
   with r.retention_publication(root,'Fixture') as pub:
    rec=r.record_retention_failure(root,prepared,plan_identity='a'*64,phase='graph_publication_failed',error=OSError('synthetic'))
    pub.publish(root,prepared);pub.restore(root,prepared,None,recovery=rec)
    self.assertFalse(retained_manifest_path(root,'Fixture').exists())
    self.assertIn(root/json.loads(prepared.manifest_reference_bytes)['path'],r.retention_checkpoint_paths(root,'Fixture'))
 def test_foreign_manifest_is_never_overwritten(self):
  with r.retention_publication(self.root,'Fixture') as pub:
   rec=self.record();pub.publish(self.root,self.candidate)
   other=r.prepare_retention(self.root,'Fixture',[self.surface(3)],allow_successor=True);pub.publish(self.root,other);foreign=self.path.read_bytes()
   with self.assertRaisesRegex(CloseoutContentStoreError,'preserve concurrent'):pub.restore(self.root,self.candidate,self.old,recovery=rec)
   self.assertEqual(self.path.read_bytes(),foreign)
 def test_invalid_old_bytes_or_missing_record_fail_closed(self):
  with r.retention_publication(self.root,'Fixture') as pub:
   rec=self.record();pub.publish(self.root,self.candidate);current=self.path.read_bytes()
   with self.assertRaisesRegex(CloseoutContentStoreError,'prior manifest'):pub.restore(self.root,self.candidate,b'bad',recovery=rec)
   rec.unlink()
   with self.assertRaises(CloseoutContentStoreError):pub.restore(self.root,self.candidate,self.old,recovery=rec)
   self.assertEqual(self.path.read_bytes(),current)
 def test_post_replace_failure_keeps_recovery_reference(self):
  with r.retention_publication(self.root,'Fixture') as pub:
   rec=self.record();pub.publish(self.root,self.candidate);actual=r._atomic_write
   def after(path,raw):actual(path,raw);raise OSError('post-replace failure')
   with patch.object(r,'_atomic_write',side_effect=after):
    with self.assertRaises(OSError):pub.restore(self.root,self.candidate,self.old,recovery=rec)
   self.assertEqual(self.path.read_bytes(),self.old);self.assertTrue(rec.is_file())
   self.assertIn(self.root/json.loads(self.candidate.manifest_reference_bytes)['path'],r.retention_checkpoint_paths(self.root,'Fixture'))
 def test_dead_coordinator_cannot_restore(self):
  with r.retention_publication(self.root,'Fixture') as pub:rec=self.record()
  with self.assertRaisesRegex(CloseoutContentStoreError,'live paper coordinator'):pub.restore(self.root,self.candidate,self.old,recovery=rec)
if __name__=='__main__':unittest.main()

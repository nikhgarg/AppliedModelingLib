"""Capture and validate a synthetic portable package without private paper data."""
import copy
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts.portable_draft_capture import capture
from scripts.portable_package import paper_errors, source_atom_anchor_error

EXAMPLE = Path(__file__).resolve().parents[2] / 'docs/examples/portable-classification'


class PortablePackageCaptureTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.draft = self.root / 'draft'
        audit = self.draft / 'audit'
        audit.mkdir(parents=True)
        source = json.loads((EXAMPLE / 'source_map.json').read_bytes())
        lines = ['Theorem 1. Zero equals zero.', 'Lemma A. Zero equals zero.',
                 'Proposition. Another selected result.']
        (self.draft / 'synthetic-source.txt').write_text('\n'.join(lines) + '\n')
        source.update(source_artifact_path='synthetic-source.txt', source_artifact_sha256='auto')
        for index, item in enumerate(source['items'].values()):
            item['source_anchor_evidence'] = [{'path': 'synthetic-source.txt', 'line_start': index + 1,
                'line_end': index + 1, 'quoted_text': lines[index], 'quoted_text_sha256': 'auto'}]
            item['source_claim_atoms'][0]['source_quote_sha256'] = 'anchor:0'
        (audit / 'paper_statement_map.json').write_text(json.dumps(source))
        bindings = json.loads((EXAMPLE / 'target_bindings.json').read_bytes())
        for row in bindings:
            row.update(source_map_sha256='auto', target_sha256='auto', preamble_sha256='auto')
        (audit / 'target_bindings.json').write_text(json.dumps(bindings))
        comparisons = json.loads((EXAMPLE / 'comparisons.json').read_bytes())
        for row in comparisons:
            row['source_map_sha256'] = 'auto'
        (audit / 'comparison_facts_pending.json').write_text(json.dumps(comparisons))
        self.target = {'theorem_name': 'Synthetic.zero',
                       'formal_statement': (EXAMPLE / 'target.lean').read_text(), 'preamble': ''}
        self.destination = self.root / 'out/papers/SyntheticPaper'

    def test_exact_source_clause_must_be_unique_in_its_own_anchor(self):
        path = self.draft / 'audit/paper_statement_map.json'
        original = json.loads(path.read_text())
        for clause, other_anchor, accepted in (
            ('Zero equals zero.', False, True),
            ('Absent from the selected source.', False, False),
            ('e', False, False),
            ('Lemma A.', True, False),
        ):
            with self.subTest(clause=clause):
                mapping = copy.deepcopy(original)
                item = mapping['items']['theorem_1']
                if other_anchor:
                    item['source_anchor_evidence'].append(
                        copy.deepcopy(mapping['items']['lemma_a']['source_anchor_evidence'][0]))
                item['source_claim_atoms'][0].update(
                    identity_schema=3, verbatim_source_clause=clause)
                path.write_text(json.dumps(mapping))
                if accepted:
                    capture(self.draft, self.destination, [self.target])
                    self.assertEqual(paper_errors(self.destination), ())
                    shutil.rmtree(self.destination)
                else:
                    with self.assertRaisesRegex(ValueError, 'verbatim clause must occur exactly once'):
                        capture(self.draft, self.destination, [self.target])

    def test_clause_identity_uses_normalized_anchor_and_valid_schema(self):
        item = {'source_anchor_evidence': [{'quoted_text_sha256': 'a' * 64,
                    'quoted_text': 'first\r\nsecond'}],
                'source_claim_atoms': [{'source_quote_sha256': 'a' * 64,
                    'identity_schema': 3, 'verbatim_source_clause': 'first\nsecond'}]}
        self.assertEqual(source_atom_anchor_error(item), '')
        item['source_claim_atoms'][0]['identity_schema'] = True
        self.assertIn('invalid clause identity schema', source_atom_anchor_error(item))
        item['source_claim_atoms'][0].update(identity_schema=2, verbatim_source_clause=None)
        self.assertEqual(source_atom_anchor_error(item), '')
        item['source_claim_atoms'][0]['verbatim_source_clause'] = 'first'
        self.assertIn('invalid clause identity schema', source_atom_anchor_error(item))

    def test_correctly_pinned_fabricated_clause_is_rejected(self):
        path = self.draft / 'audit/paper_statement_map.json'
        mapping = json.loads(path.read_text())
        mapping['items']['theorem_1']['source_claim_atoms'][0].update(
            identity_schema=3, verbatim_source_clause='Fabricated unrelated statement.')
        path.write_text(json.dumps(mapping))
        # Construct the pre-fix package with all normal pins correctly updated.
        with patch('scripts.portable_draft_capture.source_atom_anchor_error', return_value=''), \
             patch('scripts.portable_package.source_atom_anchor_error', return_value=''):
            capture(self.draft, self.destination, [self.target])
        self.assertTrue(any('verbatim clause must occur exactly once' in e
                            for e in paper_errors(self.destination)))

    def test_capture_validates_source_target_and_retained_inputs(self):
        capture(self.draft, self.destination, [self.target])
        self.assertEqual(paper_errors(self.destination), ())
        source = self.destination / 'synthetic-source.txt'
        source.write_text('changed source\n')
        self.assertTrue(paper_errors(self.destination))

    def test_display_only_map_gets_source_aware_capture_diagnostic(self):
        path = self.draft / 'audit/paper_statement_map.json'
        source = json.loads(path.read_text())
        del source['source_artifact_path']
        path.write_text(json.dumps(source))
        with self.assertRaisesRegex(ValueError, 'display-only public map'):
            capture(self.draft, self.destination, [self.target])
        self.assertFalse(self.destination.exists())

    def test_capture_preserves_context_request_and_supply(self):
        audit = self.draft / 'audit'
        scope = {'paper': 'SyntheticPaper', 'source_item_ids': ['theorem_1'],
                 'clause_ids': ['t1.claim']}
        finding = {'id': 'f1', 'kind': 'unproved_obligation', 'stage': 'proof',
                   'affected_scopes': [scope], 'clause_scope': 'selected_clauses',
                   'lean_targets': [], 'evidence': [{'artifact_ref': {
                       'path': 'papers/SyntheticPaper/synthetic-source.txt', 'sha256': 'auto'},
                       'selector': 'Theorem 1', 'kind': 'source'}],
                   'consequence': 'possible_proof_gap',
                   'uncertainty': {'state': 'missing_evidence', 'reason': 'Need a definition.'},
                   'capture_mode': 'contemporaneous'}
        request = {'id': 'r1', 'finding_id': 'f1', 'requested_kind': 'proof_evidence',
                   'supplier_owner': 'reviewer', 'selector': {**scope, 'lean_declarations': [],
                       'artifact_path': None, 'expected_sha256': None}, 'reason': 'Need a definition.'}
        supply = {'id': 's1', 'request_id': 'r1', 'supplier_id': 'contributor',
                  'artifacts': [{'id': 'host:definition'}], 'successor_reviews': [{'id': 'host:review'}]}
        for name, value in (('findings.json', [finding]), ('context_requests.json', [request]),
                            ('context_supplies.json', [supply])):
            (audit / name).write_text(json.dumps(value))
        capture(self.draft, self.destination, [self.target])
        intake = json.loads((self.destination / 'audit/result_classification_intake.json').read_text())
        self.assertIn(request, intake['context_requests'])
        self.assertIn(supply, intake['context_supplies'])
        self.assertEqual(paper_errors(self.destination), ())
        shutil.rmtree(self.destination)
        supply['request_id'] = 'missing'
        (audit / 'context_supplies.json').write_text(json.dumps([supply]))
        with self.assertRaises(ValueError):
            capture(self.draft, self.destination, [self.target])
        self.assertFalse(self.destination.exists())
        (audit / 'result_classification_intake.json').write_text('{}')
        with self.assertRaisesRegex(ValueError, 'draft already has an intake'):
            capture(self.draft, self.destination, [self.target])

    def test_edition_metadata_is_checked_with_and_without_proof_record(self):
        from scripts import result_proof_relationship as proof
        from scripts import source_edition_metadata as editions

        host_root = self.destination.parent.parent
        for name in (editions.SCHEMA_RELATIVE, editions.VOCABULARY_RELATIVE):
            path = host_root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(EXAMPLE.parents[2] / name, path)
        digest = lambda raw: hashlib.sha256(raw).hexdigest()
        path = self.draft / 'audit/paper_statement_map.json'
        source = json.loads(path.read_text())
        source[editions.FIELD] = {'schema': 1, 'recorded_at': '2026-10-09T12:00:00Z',
            'actor': {'kind': 'agent', 'name': 'synthetic', 'identity_assurance': 'self_declared'},
            'vocabulary_ref': {'path': editions.VOCABULARY_RELATIVE,
                               'sha256': digest((host_root / editions.VOCABULARY_RELATIVE).read_bytes())},
            'editions': [{'id': 'primary', 'role': 'primary_review_source', 'title': 'Synthetic edition',
                'document_kind': 'conference_paper', 'document_initial_year': None,
                'document_revision_year': None, 'publication_association': 'unassessed',
                'publication_year': None, 'venue_id': None, 'doi': None, 'topic_ids': [],
                'topic_coverage': 'unassessed', 'artifact_refs': [{
                    'path': 'papers/SyntheticPaper/synthetic-source.txt',
                    'sha256': digest((self.draft / 'synthetic-source.txt').read_bytes())}],
                'evidence': [], 'year_evidence': {'document_initial_year': [],
                    'document_revision_year': [], 'publication_year': []}}]}
        path.write_text(json.dumps(source))
        proof_path = self.draft / 'audit/result_classification_proof_relationships.json'
        for with_proof in (False, True):
            with self.subTest(with_proof=with_proof):
                if with_proof:
                    proof_path.write_text(json.dumps(proof.pending_documentary_record('SyntheticPaper')))
                capture(self.draft, self.destination, [self.target])
                self.assertEqual(paper_errors(self.destination), ())
                if with_proof:
                    code = ("from pathlib import Path; import sys; "
                            "from scripts.portable_package import paper_errors; "
                            "assert not paper_errors(Path(sys.argv[1])); "
                            "assert 'scripts.result_classification' not in sys.modules")
                    subprocess.run([sys.executable, '-c', code, str(self.destination)],
                                   cwd=EXAMPLE.parents[2], check=True)
                vocabulary = host_root / editions.VOCABULARY_RELATIVE
                raw = vocabulary.read_bytes()
                vocabulary.write_bytes(raw + b' ')
                self.assertTrue(any('source edition metadata' in e for e in paper_errors(self.destination)))
                vocabulary.write_bytes(raw)
                shutil.rmtree(self.destination)

        # An edition-level replacement has its own source and evidence; it
        # does not make the original source claim exact.
        revision = b'Theorem 2. Zero equals zero for supported inputs.\n'
        (self.draft / 'revision.txt').write_bytes(revision)
        designation = b'Theorem 2 replaces Theorem 1.\n'
        (self.draft / 'designation.txt').write_bytes(designation)
        original = source['items']['theorem_1']
        original.update(claim_bearing=True, semantic_contract={'spec_declaration': 'Synthetic.Spec'})
        original['source_claim_atoms'][0]['source_locator'] = 'synthetic-source.txt:1'
        revised = copy.deepcopy(original)
        revised['statement'] = revision.decode().strip()
        revised['source_anchor_evidence'] = [{'path': 'revision.txt', 'line_start': 1, 'line_end': 1,
            'quoted_text': revised['statement'], 'quoted_text_sha256': 'auto'}]
        revised['source_claim_atoms'][0].update(id='t2.claim', source_locator='revision.txt:1',
                                                source_quote_sha256='anchor:0')
        revision_ref = {'path': 'papers/SyntheticPaper/revision.txt', 'sha256': digest(revision)}
        revised[editions.CLAIM_BINDING_FIELD] = {'schema': 1, 'edition_id': 'revision',
                                                 'source_artifact_ref': revision_ref}
        source['items']['revised_theorem'] = revised
        source[editions.FIELD]['editions'].append({**source[editions.FIELD]['editions'][0],
            'id': 'revision', 'role': 'related_version', 'artifact_refs': [revision_ref]})
        source[editions.CLAIM_VERSIONS_FIELD] = {'schema': 1, 'edges': [{
            'id': 'replacement', 'relation': 'version_replaces', 'predecessor_source_item_id': 'theorem_1',
            'successor_source_item_id': 'revised_theorem', 'basis': {'kind': 'maintainer_designation',
                'artifact_ref': {'path': 'papers/SyntheticPaper/designation.txt', 'sha256': digest(designation)},
                'line_start': 1, 'line_end': 1, 'slice_sha256': digest(designation.rstrip(b'\n'))},
            'archival_equivalence_claimed': False}]}
        shutil.copyfile(EXAMPLE.parents[2] / editions.CLAIM_VERSIONS_SCHEMA_RELATIVE,
                        host_root / editions.CLAIM_VERSIONS_SCHEMA_RELATIVE)
        path.write_text(json.dumps(source))
        capture(self.draft, self.destination, [self.target])
        self.assertEqual(paper_errors(self.destination), ())
        shutil.rmtree(self.destination)
        # Native source owners also accept repository-relative anchor and atom
        # locators. Capture must retain their spelling and the same source bytes.
        for item in source['items'].values():
            for anchor in item['source_anchor_evidence']:
                anchor['path'] = 'papers/SyntheticPaper/' + anchor['path']
            for atom in item['source_claim_atoms']:
                locator = atom.get('source_locator')
                if locator:
                    atom['source_locator'] = 'papers/SyntheticPaper/' + locator
        path.write_text(json.dumps(source))
        capture(self.draft, self.destination, [self.target])
        self.assertEqual(paper_errors(self.destination), ())
        retained = json.loads((self.destination / 'audit/paper_statement_map.json').read_text())
        self.assertTrue(retained['items']['revised_theorem']['source_anchor_evidence'][0]['path'].startswith('papers/SyntheticPaper/'))
        shutil.rmtree(self.destination)
        source['source_artifact_path'] = 'papers/SyntheticPaper/synthetic-source.txt'
        path.write_text(json.dumps(source))
        capture(self.draft, self.destination, [self.target])
        self.assertEqual(paper_errors(self.destination), ())
        retained = json.loads((self.destination / 'audit/paper_statement_map.json').read_text())
        self.assertEqual(retained['source_artifact_path'], source['source_artifact_path'])
        (self.destination / 'designation.txt').write_text('A different designation.\n')
        self.assertTrue(any('source edition metadata' in e for e in paper_errors(self.destination)))
        shutil.rmtree(self.destination)

        for invalid in ('papers/Other/synthetic-source.txt', '../synthetic-source.txt', '/tmp/synthetic-source.txt'):
            source['source_artifact_path'] = invalid
            path.write_text(json.dumps(source))
            with self.assertRaises(ValueError):
                capture(self.draft, self.destination, [self.target])
            self.assertFalse(self.destination.exists())
        source['source_artifact_path'] = 'synthetic-source.txt'

        source.pop(editions.CLAIM_VERSIONS_FIELD)
        source['items'].pop('revised_theorem')
        source[editions.FIELD]['editions'][0]['role'] = 'invalid'
        path.write_text(json.dumps(source))
        proof_path.unlink()
        with self.assertRaisesRegex(ValueError, 'source edition metadata'):
            capture(self.draft, self.destination, [self.target])
        self.assertFalse(self.destination.exists())

        del source[editions.FIELD]
        source['items']['theorem_1'][editions.CLAIM_BINDING_FIELD] = {'schema': 1}
        path.write_text(json.dumps(source))
        with self.assertRaisesRegex(ValueError, 'edition-specific claims require'):
            capture(self.draft, self.destination, [self.target])

    def test_capture_retains_and_checks_distinct_governing_context(self):
        path = self.draft / 'audit/paper_statement_map.json'
        mapping = json.loads(path.read_text())
        item = next(iter(mapping['items'].values()))
        quote = 'Definition: parameters are nonnegative.'
        (self.draft / 'context.txt').write_text(quote + '\n')
        item['semantic_context_requirements'] = [{
            'semantic_role': 'definition', 'source_anchor_evidence': [{
                'path': 'context.txt', 'line_start': 1, 'line_end': 1,
                'quoted_text': quote, 'quoted_text_sha256': 'auto',
            }],
        }]
        path.write_text(json.dumps(mapping))
        (self.draft / 'context.txt').unlink()
        with self.assertRaisesRegex(ValueError, 'paper-local'):
            capture(self.draft, self.destination, [self.target])
        self.assertFalse(self.destination.exists())
        (self.draft / 'context.txt').write_text(quote + '\n')
        capture(self.draft, self.destination, [self.target])
        context = self.destination / 'context.txt'
        self.assertEqual(context.read_text(), quote + '\n')
        self.assertEqual(paper_errors(self.destination), ())
        context.write_text('Different definition.\n')
        self.assertTrue(any('semantic context' in error for error in paper_errors(self.destination)))
        context.unlink()
        self.assertTrue(any('semantic context' in error for error in paper_errors(self.destination)))

    def test_malformed_or_missing_package_inputs_return_errors(self):
        capture(self.draft, self.destination, [self.target])
        audit = self.destination / 'audit'
        for name, invalid in [('paper_statement_map.json', '[]'),
                              ('target_bindings.json', '{bad json')]:
            with self.subTest(name=name):
                path = audit / name
                original = path.read_bytes()
                path.write_text(invalid)
                self.assertTrue(paper_errors(self.destination))
                path.write_bytes(original)
        proof = audit / 'result_classification_proof_relationships.json'
        proof.write_text('{bad json')
        self.assertTrue(paper_errors(self.destination))
        proof.unlink()
        (audit / 'target_bindings.json').unlink()
        self.assertTrue(paper_errors(self.destination))

    def test_repinned_map_cannot_break_source_atom_or_artifact_path(self):
        capture(self.draft, self.destination, [self.target])
        audit = self.destination / 'audit'
        map_path = audit / 'paper_statement_map.json'
        original = json.loads(map_path.read_text())
        for mutation, expected in [('atom', 'source atom must identify one of its source anchors'),
                                   ('wrong_quote', 'source atom must identify one of its source anchors'),
                                   ('wrong_pair', 'quoted_text_sha256 is stale'),
                                   ('anchor_nul', 'lacks a valid path'),
                                   ('placement', 'invalid reported statement placement'),
                                   ('path_none', 'missing or changed source artifact'),
                                   ('path_list', 'missing or changed source artifact'),
                                   ('path_nul', 'missing or changed source artifact')]:
            with self.subTest(mutation=mutation):
                source = copy.deepcopy(original)
                if mutation in ('atom', 'wrong_quote', 'wrong_pair'):
                    item = next(iter(source['items'].values()))
                    atom = item['source_claim_atoms'][0]
                    atom['source_quote_sha256'] = [] if mutation == 'atom' else '0' * 64
                    if mutation == 'wrong_pair':
                        item['source_anchor_evidence'][0]['quoted_text_sha256'] = '0' * 64
                elif mutation == 'anchor_nul':
                    next(iter(source['items'].values()))['source_anchor_evidence'][0]['path'] = 'bad\0path'
                elif mutation == 'placement':
                    next(iter(source['items'].values()))['statement_placement'] = 'proof_appendix'
                else:
                    source['source_artifact_path'] = {'path_none': None, 'path_list': [],
                                                      'path_nul': 'bad\0path'}[mutation]
                map_path.write_text(json.dumps(source))
                digest = hashlib.sha256(map_path.read_bytes()).hexdigest()
                for name in ('target_bindings.json', 'comparison_facts_pending.json'):
                    path = audit / name
                    rows = json.loads(path.read_text())
                    for row in rows:
                        row['source_map_sha256'] = digest
                    path.write_text(json.dumps(rows))
                path = audit / 'result_classification_intake.json'
                intake = json.loads(path.read_text())
                intake['input_files']['audit/paper_statement_map.json'] = digest
                for ref in intake['evidence_refs']:
                    if ref['path'].endswith('/audit/paper_statement_map.json'):
                        ref['sha256'] = digest
                path.write_text(json.dumps(intake))
                self.assertTrue(any(expected in e for e in paper_errors(self.destination)))

    def test_capture_normalizes_quote_line_endings(self):
        path = self.draft / 'audit/paper_statement_map.json'
        source = json.loads(path.read_text())
        first = next(iter(source['items'].values()))['source_anchor_evidence'][0]
        first['line_end'] = 2
        first['quoted_text'] = 'Theorem 1. Zero equals zero.\r\nLemma A. Zero equals zero.'
        path.write_text(json.dumps(source))
        capture(self.draft, self.destination, [self.target])
        result = json.loads((self.destination / 'audit/paper_statement_map.json').read_text())
        quote = next(iter(result['items'].values()))['source_anchor_evidence'][0]['quoted_text']
        self.assertNotIn('\r', quote)
        self.assertEqual(paper_errors(self.destination), ())

    def test_changed_target_and_conflicting_bindings_are_rejected(self):
        bad = copy.deepcopy(self.target)
        bad['theorem_name'] = 'Synthetic.other'
        with self.assertRaisesRegex(ValueError, 'one retained theorem snapshot'):
            capture(self.draft, self.destination, [bad])
        audit = self.draft / 'audit/target_bindings.json'
        bindings = json.loads(audit.read_text())
        bindings[1]['target_id'] = bindings[0]['target_id']
        bindings[1]['theorem_id'] = 'different'
        bindings[0]['theorem_id'] = 'original'
        audit.write_text(json.dumps(bindings))
        targets = [{**self.target, 'theorem_id': 'original'}, {**self.target, 'theorem_id': 'different'}]
        with self.assertRaises(ValueError):
            capture(self.draft, self.destination, targets)

    def test_duplicate_json_keys_are_not_silently_normalized(self):
        source = self.draft / 'audit/paper_statement_map.json'
        old = source.read_text()
        source.write_text(old.replace('"paper": "SyntheticPaper"',
                                      '"paper": "Wrong", "paper": "SyntheticPaper"'))
        with self.assertRaisesRegex(ValueError, 'duplicate JSON'):
            capture(self.draft, self.destination, [self.target])
        self.assertFalse(self.destination.exists())

    def test_reference_snapshot_parses_the_same_bytes_that_are_pinned(self):
        capture(self.draft, self.destination, [self.target])
        audit = self.destination / 'audit'
        snapshot = audit / 'reference_theorems.json'
        old_text = snapshot.read_text()
        changed = json.loads(old_text)
        changed[0]['theorem_name'] = 'Wrong.statement'
        raw = (json.dumps(changed) + '\n').encode()
        snapshot.write_bytes(raw)
        intake_path = audit / 'result_classification_intake.json'
        intake = json.loads(intake_path.read_text())
        for ref in intake['evidence_refs']:
            if ref['path'].endswith('/reference_theorems.json'):
                ref['sha256'] = hashlib.sha256(raw).hexdigest()
        intake_path.write_text(json.dumps(intake))
        original_read_text = Path.read_text
        def old_contents_during_first_read(path, *args, **kwargs):
            if path == snapshot:
                return old_text
            return original_read_text(path, *args, **kwargs)
        with patch.object(Path, 'read_text', old_contents_during_first_read):
            self.assertTrue(paper_errors(self.destination))

    def test_snapshot_file_covers_every_bound_target_with_mixed_id_forms(self):
        audit = self.draft / 'audit'
        path = audit / 'target_bindings.json'
        bindings = json.loads(path.read_text())
        # Two existing rows bind different source items to zero. The third
        # source item remains unmatched; neither is a coverage error.
        bindings.append({**bindings[0], 'target_id': 'one', 'theorem_id': 'platform-one',
                         'lean_declaration': 'Synthetic.one'})
        path.write_text(json.dumps(bindings))
        other = {'theorem_id': 'platform-one', 'theorem_name': 'Synthetic.one',
                 'formal_statement': 'theorem Synthetic.one : 1 = 1 := by rfl\n', 'preamble': ''}
        capture(self.draft, self.destination, [self.target, other])
        audit = self.destination / 'audit'
        snapshot = audit / 'reference_theorems.json'
        intake_path = audit / 'result_classification_intake.json'
        intake = json.loads(intake_path.read_text())
        refs = json.loads(snapshot.read_text())
        # Both recognized snapshot spellings must cover their target.
        next(ref for ref in refs if ref['target_id'] == 'one').pop('target_id')

        def store(value):
            snapshot.write_text(json.dumps(value) + '\n')
            for ref in intake['evidence_refs']:
                if ref['path'].endswith('/reference_theorems.json'):
                    ref['sha256'] = hashlib.sha256(snapshot.read_bytes()).hexdigest()
            intake_path.write_text(json.dumps(intake))

        store(refs)
        self.assertEqual(paper_errors(self.destination), ())
        # Two spellings for the same target are not two independent snapshots.
        by_id = {**next(ref for ref in refs if ref.get('theorem_id') == 'platform-one'),
                 'target_id': 'one'}
        store([*refs, by_id])
        self.assertTrue(any('exactly one' in e for e in paper_errors(self.destination)))
        # Repinning a partial list must not authenticate the missing target.
        store([ref for ref in refs if ref.get('theorem_id') != 'platform-one'])
        self.assertTrue(any('each bound target' in e for e in paper_errors(self.destination)))
        # Existing packages may use other retained target sources instead.
        snapshot.unlink()
        intake['evidence_refs'] = [ref for ref in intake['evidence_refs']
                                   if not ref['path'].endswith('/reference_theorems.json')]
        intake_path.write_text(json.dumps(intake))
        self.assertEqual(paper_errors(self.destination), ())

    def test_duplicate_target_snapshot_keys_are_rejected_even_if_repinned(self):
        capture(self.draft, self.destination, [self.target])
        audit = self.destination / 'audit'
        snapshot = audit / 'reference_theorems.json'
        text = snapshot.read_text()
        snapshot.write_text(text.replace('"theorem_name":', '"theorem_name": "wrong", "theorem_name":', 1))
        intake_path = audit / 'result_classification_intake.json'
        intake = json.loads(intake_path.read_text())
        for ref in intake['evidence_refs']:
            if ref['path'].endswith('/reference_theorems.json'):
                ref['sha256'] = hashlib.sha256(snapshot.read_bytes()).hexdigest()
        intake_path.write_text(json.dumps(intake))
        self.assertTrue(any('snapshot' in error for error in paper_errors(self.destination)))


if __name__ == '__main__':
    unittest.main()

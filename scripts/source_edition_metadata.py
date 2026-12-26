"""Documentary edition metadata inside the existing source-map owner.

This owner checks structure, exact retained evidence and vocabulary, and does
not issue source-to-Lean judgments, publication equivalence or proof credit.
"""
from __future__ import annotations

import hashlib
import json
import re
from datetime import datetime
from pathlib import Path
from typing import Mapping

import jsonschema

from scripts.source_artifact_companion import semantic_review_source_identity

FIELD = 'source_edition_metadata'
SCHEMA_RELATIVE = 'config/source_edition_metadata.schema.json'
VOCABULARY_RELATIVE = 'config/source_metadata_vocabulary.json'
CLAIM_BINDING_FIELD = 'source_edition_binding'
CLAIM_VERSIONS_FIELD = 'source_claim_versions'
CLAIM_VERSIONS_SCHEMA_RELATIVE = 'config/source_claim_versions.schema.json'
MAP_KEY = ('paper', 'source_map_sha256')
EDITION_KEY = MAP_KEY + ('edition_origin_pointer',)
PRESENTATION_KEY = MAP_KEY + ('source_item_id', 'source_anchor_origin_pointer')
TABLE_KEYS = {
    'source_metadata_assessments': MAP_KEY,
    'source_editions': EDITION_KEY,
    'source_edition_artifacts': EDITION_KEY + ('artifact_origin_pointer',),
    'source_edition_evidence': EDITION_KEY + ('evidence_origin_pointer',),
    'source_edition_topics': EDITION_KEY + ('topic_id',),
    'source_presentation_editions': PRESENTATION_KEY,
    'source_claim_version_edges': MAP_KEY + ('version_edge_origin_pointer',),
}
TABLE_FIELDS = {
    'source_metadata_assessments': 'metadata_state actor_kind actor identity_assurance recorded_at vocabulary_ref primary_edition_origin_pointer',
    'source_editions': 'edition_native_id edition_role title document_kind document_initial_year document_revision_year publication_association publication_year venue_id venue_name venue_kind doi topic_coverage vocabulary_sha256 annotation_assurance',
    'source_edition_artifacts': 'artifact_ref is_primary_review_text',
    'source_edition_evidence': 'evidence_native_id evidence_role artifact_ref line_start line_end slice_sha256',
    'source_edition_topics': 'vocabulary_sha256 topic_name topic_coverage',
    'source_presentation_editions': 'matched_edition_origin_pointer matched_artifact_sha256 edition_binding_state',
    'source_claim_version_edges': 'version_edge_native_id relation predecessor_source_item_id successor_source_item_id predecessor_edition_origin_pointer successor_edition_origin_pointer version_edge_sha256 basis_kind basis_artifact_ref basis_line_start basis_line_end basis_slice_sha256 archival_equivalence_claimed validation_state',
}
TABLE_COLUMNS = {name: keys + tuple(TABLE_FIELDS[name].split()) for name, keys in TABLE_KEYS.items()}


class MetadataError(ValueError):
    pass


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise MetadataError(f'duplicate metadata JSON field: {key}')
        result[key] = value
    return result


def retained_path(root: Path, text: str) -> Path:
    if not isinstance(text, str) or not text or '\\' in text:
        raise MetadataError('metadata reference needs a canonical repository path')
    relative = Path(text)
    if (relative.is_absolute() or relative.as_posix() != text
        or any(part in {'.', '..', '.git', '.lake', '.cache', '.review_traces', '__pycache__'} for part in relative.parts)
        or relative.suffix in {'.pyc', '.pyo'}):
        raise MetadataError('metadata references must be retained files outside runtime caches')
    if any((root / Path(*relative.parts[:i])).is_symlink() for i in range(1, len(relative.parts) + 1)):
        raise MetadataError('metadata references must not traverse symlinks')
    path = (root / relative).resolve()
    if not path.is_relative_to(root.resolve()):
        raise MetadataError('metadata reference escapes repository')
    return path


def _read(path: Path, snapshot: Mapping[Path, bytes | None] | None) -> bytes:
    if snapshot is None:
        return path.read_bytes()
    raw = snapshot.get(path.resolve())
    if not isinstance(raw, bytes):
        raise MetadataError(f'metadata artifact absent from frozen inputs: {path}')
    return raw


def vocabulary_path(root: Path, metadata: Mapping) -> Path:
    if not isinstance(metadata, Mapping):
        raise MetadataError('source edition metadata must be an object')
    reference = metadata.get('vocabulary_ref')
    text = reference.get('path') if isinstance(reference, dict) else None
    if not isinstance(text, str) or not re.fullmatch(r'config/source_metadata_vocabulary(?:_v[1-9][0-9]*)?\.json', text):
        raise MetadataError('metadata vocabulary must use a retained source vocabulary version')
    return retained_path(root, text)


def input_paths(folder: Path, source_map: Mapping) -> list[Path]:
    if FIELD not in source_map:
        return []
    root = folder.resolve().parents[1]
    metadata = source_map[FIELD]
    if not isinstance(metadata, dict):
        raise MetadataError('source edition metadata must be an object')
    paths = [retained_path(root, SCHEMA_RELATIVE), vocabulary_path(root, metadata)]
    for edition in metadata.get('editions', []):
        if not isinstance(edition, dict):
            raise MetadataError('metadata edition must be an object')
        references = [*edition.get('artifact_refs', []),
                      *[span.get('artifact_ref') for span in edition.get('evidence', []) if isinstance(span, dict)]]
        for reference in references:
            if not isinstance(reference, dict):
                raise MetadataError('metadata artifact reference must be an object')
            path = retained_path(root, reference.get('path'))
            if not path.is_relative_to(folder.resolve()):
                raise MetadataError('edition artifacts/evidence must belong to the owning paper')
            paths.append(path)
    if has_claim_versions(source_map):
        paths.append(retained_path(root, CLAIM_VERSIONS_SCHEMA_RELATIVE))
        versions = source_map.get(CLAIM_VERSIONS_FIELD)
        if not isinstance(versions, Mapping) or not isinstance(versions.get('edges'), list):
            raise MetadataError('source claim versions need a typed edge list')
        for edge in versions['edges']:
            try:
                path = retained_path(root, edge['basis']['artifact_ref']['path'])
            except (TypeError, KeyError) as error:
                raise MetadataError('claim version edge needs retained basis evidence') from error
            if not path.is_relative_to(folder.resolve()):
                raise MetadataError('claim version basis must belong to the owning paper')
            paths.append(path)
    return list(dict.fromkeys(paths))


def has_claim_versions(source_map: Mapping) -> bool:
    items = source_map.get('items', {})
    return (CLAIM_VERSIONS_FIELD in source_map or any(
        isinstance(item, Mapping) and CLAIM_BINDING_FIELD in item
        for item in (items.values() if isinstance(items, Mapping) else [])))


def claim_binding(source_map: Mapping, source_item_id: str) -> dict:
    """Resolve an explicit edition, or the unchanged primary predecessor.

    This pure accessor grants no validation or mathematical acceptance. Only
    replacement predecessors may use the implicit primary binding in validate.
    """
    item = source_map['items'][source_item_id]
    if CLAIM_BINDING_FIELD in item:
        return item[CLAIM_BINDING_FIELD]
    primary = next(e for e in source_map[FIELD]['editions'] if e['role'] == 'primary_review_source')
    path, sha = semantic_review_source_identity(source_map)
    paper = primary['artifact_refs'][0]['path'].split('/')[1]
    path = path if path.startswith('papers/') else f'papers/{paper}/{path}'
    return {'schema': 1, 'edition_id': primary['id'], 'source_artifact_ref': {'path': path, 'sha256': sha}}


def validate_claim_versions(folder: Path, source_map: Mapping, *, file_bytes_override=None,
                            metadata=None) -> dict | None:
    """Authenticate edition-specific claims and documentary replacement edges.

    Statements, atoms and Lean routes remain ordinary source-map items. This
    check transfers no source-semantic, proof or classification acceptance.
    """
    if not has_claim_versions(source_map):
        return None
    if metadata is None:
        metadata = validate(folder, source_map, file_bytes_override=file_bytes_override)
        if metadata is None:
            raise MetadataError('edition-specific claims require retained edition metadata')
        return source_map[CLAIM_VERSIONS_FIELD]
    root = folder.resolve().parents[1]
    schema = json.loads(_read(retained_path(root, CLAIM_VERSIONS_SCHEMA_RELATIVE), file_bytes_override))
    versions = source_map.get(CLAIM_VERSIONS_FIELD)
    try:
        jsonschema.Draft7Validator(schema).validate(versions)
    except jsonschema.ValidationError as error:
        raise MetadataError('invalid source claim versions: ' + error.message) from error
    binding_schema = {**schema['definitions']['edition_binding'], 'definitions': schema['definitions']}
    editions = {edition['id']: edition for edition in metadata['editions']}
    bindings = {}

    def local_path(text):
        text = text if isinstance(text, str) and text.startswith('papers/') else f'papers/{folder.name}/{text}'
        return retained_path(root, text)

    def lines_for(reference):
        raw = _read(retained_path(root, reference['path']), file_bytes_override)
        if digest(raw) != reference['sha256']:
            raise MetadataError('claim version artifact bytes changed')
        return raw.decode('utf-8').replace('\r\n', '\n').replace('\r', '\n').split('\n')

    def slice_digest(lines, start, end):
        if type(start) is not int or type(end) is not int or start < 1 or end < start or end > len(lines):
            raise MetadataError('claim version source range is invalid')
        return digest('\n'.join(lines[start-1:end]).encode('utf-8'))

    predecessors = {e['predecessor_source_item_id'] for e in versions['edges']}
    for sid, item in source_map['items'].items():
        if CLAIM_BINDING_FIELD not in item and sid not in predecessors:
            continue
        binding = claim_binding(source_map, sid)
        try:
            jsonschema.Draft7Validator(binding_schema).validate(binding)
        except jsonschema.ValidationError as error:
            raise MetadataError('invalid source edition binding: ' + error.message) from error
        edition = editions.get(binding['edition_id'])
        reference = binding['source_artifact_ref']
        if edition is None or reference not in edition['artifact_refs']:
            raise MetadataError('source claim artifact is not owned by its declared edition')
        if item.get('cited_source_artifact_id') is not None:
            raise MetadataError('edition claim and cited-prerequisite roles cannot be mixed')
        if (item.get('claim_bearing') is not True or not item.get('semantic_contract')
                or not isinstance(item.get('semantic_contract'), Mapping)
                or not item.get('source_claim_atoms')):
            raise MetadataError('edition claim needs its own ordinary claim atoms and semantic contract')
        lines = lines_for(reference)
        path = retained_path(root, reference['path'])
        anchors = item.get('source_anchor_evidence')
        if not isinstance(anchors, list) or not anchors:
            raise MetadataError('edition claim needs an exact statement anchor')
        for anchor in [*anchors, *item.get('semantic_source_anchor_evidence', [])]:
            if (local_path(anchor['path']) != path
                    or slice_digest(lines, anchor['line_start'], anchor['line_end']) != anchor['quoted_text_sha256']
                    or digest(anchor['quoted_text'].replace('\r\n', '\n').replace('\r', '\n').encode()) != anchor['quoted_text_sha256']):
                raise MetadataError('edition claim mixes editions or has a stale statement anchor')
        for atom in item['source_claim_atoms']:
            locator = re.fullmatch(r'(.+):([1-9][0-9]*)(?:-([1-9][0-9]*))?', atom['source_locator'])
            if (locator is None or local_path(locator[1]) != path
                    or slice_digest(lines, int(locator[2]), int(locator[3] or locator[2])) != atom['source_quote_sha256']):
                raise MetadataError('edition claim atom does not bind its own source edition')
        bindings[sid] = binding
    identifiers, pairs, predecessor_of = set(), set(), {}
    for edge in versions['edges']:
        previous, successor = edge['predecessor_source_item_id'], edge['successor_source_item_id']
        pair = previous, successor
        if edge['id'] in identifiers or pair in pairs or previous == successor or successor in predecessor_of:
            raise MetadataError('duplicate, self or competing claim version edge')
        if previous not in bindings or successor not in bindings:
            raise MetadataError('claim version edge has an unbound endpoint')
        if CLAIM_BINDING_FIELD not in source_map['items'][successor]:
            raise MetadataError('replacement successor requires an explicit edition binding')
        if bindings[previous]['edition_id'] == bindings[successor]['edition_id']:
            raise MetadataError('claim replacement must relate distinct source editions')
        basis = edge['basis']; lines = lines_for(basis['artifact_ref'])
        if basis['kind'] == 'source_statement':
            # Endpoint editions own source statements; a separate memo
            # must use the maintainer-designation lane.
            endpoint_artifacts = [reference for sid in pair
                for reference in editions[bindings[sid]['edition_id']]['artifact_refs']]
            if basis['artifact_ref'] not in endpoint_artifacts:
                raise MetadataError('source statement basis must belong to an endpoint edition')
        if slice_digest(lines, basis['line_start'], basis['line_end']) != basis['slice_sha256']:
            raise MetadataError('claim version basis slice changed')
        if not '\n'.join(lines[basis['line_start']-1:basis['line_end']]).strip():
            raise MetadataError('claim version basis must contain substantive evidence')
        identifiers.add(edge['id']); pairs.add(pair); predecessor_of[successor] = previous
    for sid in predecessor_of:
        seen = set(); current = sid
        while current in predecessor_of:
            if current in seen:
                raise MetadataError('cyclic claim version replacements')
            seen.add(current); current = predecessor_of[current]
    return versions


def validate(folder: Path, source_map: Mapping, *, file_bytes_override: Mapping[Path, bytes | None] | None = None) -> dict | None:
    if FIELD not in source_map:
        if has_claim_versions(source_map):
            raise MetadataError('edition-specific claims require retained edition metadata')
        return None
    root = folder.resolve().parents[1]
    metadata = source_map[FIELD]
    schema = json.loads(_read(retained_path(root, SCHEMA_RELATIVE), file_bytes_override), object_pairs_hook=_unique)
    try:
        jsonschema.Draft7Validator(schema).validate(metadata)
    except jsonschema.ValidationError as error:
        raise MetadataError(f'malformed source edition metadata: {error.message}') from error
    try:
        timestamp = datetime.fromisoformat(metadata['recorded_at'].replace('Z', '+00:00'))
        if timestamp.tzinfo is None:
            raise ValueError('timestamp needs a timezone')
    except ValueError as error:
        raise MetadataError('metadata recorded_at needs a timezone-qualified ISO timestamp') from error
    actor = metadata['actor']
    if actor['identity_assurance'] == 'session_message' and actor['kind'] != 'human':
        raise MetadataError('session-message human attribution requires an explicit human actor')
    vocabulary_raw = _read(vocabulary_path(root, metadata), file_bytes_override)
    if digest(vocabulary_raw) != metadata['vocabulary_ref']['sha256']:
        raise MetadataError('metadata vocabulary bytes changed')
    vocabulary = json.loads(vocabulary_raw, object_pairs_hook=_unique)
    if (type(vocabulary.get('schema')) is not int or vocabulary['schema'] != 1
        or not isinstance(vocabulary.get('venues'), dict) or not isinstance(vocabulary.get('topics'), dict)
        or any(not isinstance(value, dict) or not isinstance(value.get('name'), str) or not value['name']
               for value in [*vocabulary['venues'].values(), *vocabulary['topics'].values()])
        or any(value.get('kind') not in {'conference', 'journal'} for value in vocabulary['venues'].values())):
        raise MetadataError('registered source vocabulary is malformed')
    input_paths(folder, source_map)
    primary = [edition for edition in metadata['editions'] if edition['role'] == 'primary_review_source']
    if len(primary) != 1:
        raise MetadataError('metadata must identify exactly one primary reviewed edition')
    identifiers = [edition['id'] for edition in metadata['editions']]
    if len(set(identifiers)) != len(identifiers):
        raise MetadataError('duplicate edition identifier')
    canonical_path, canonical_sha = semantic_review_source_identity(source_map)
    canonical_path = canonical_path if canonical_path.startswith('papers/') else f'papers/{folder.name}/{canonical_path}'
    if {'path': canonical_path, 'sha256': canonical_sha} not in primary[0]['artifact_refs']:
        raise MetadataError('primary edition must bind the exact canonical review text')
    artifact_owners = {}
    for edition in metadata['editions']:
        artifacts = edition['artifact_refs']
        if edition['role'] != 'related_version' and not artifacts:
            raise MetadataError('reviewed/governing edition requires retained artifact bytes')
        if edition['role'] == 'related_version' and edition['publication_association'] == 'audited_document':
            raise MetadataError('related citation cannot assert audited-document publication')
        if edition['publication_association'] == 'unassessed' and any(edition[name] is not None for name in ('publication_year', 'venue_id', 'doi')):
            raise MetadataError('unassessed publication must keep publication fields unknown')
        if edition['publication_association'] == 'related_citation' and edition['role'] != 'related_version':
            raise MetadataError('related publication belongs in a separate related-version entry')
        if edition['venue_id'] is not None and edition['venue_id'] not in vocabulary['venues']:
            raise MetadataError('unsupported venue identifier')
        initial, revision = edition['document_initial_year'], edition['document_revision_year']
        if initial is not None and revision is not None and revision < initial:
            raise MetadataError('document revision precedes initial document year')
        if len({reference['path'] for reference in artifacts}) != len(artifacts):
            raise MetadataError('duplicate edition artifact path')
        for reference in artifacts:
            path = retained_path(root, reference['path'])
            if digest(_read(path, file_bytes_override)) != reference['sha256']:
                raise MetadataError('edition artifact bytes changed')
            if reference['path'] in artifact_owners:
                raise MetadataError('one retained artifact cannot identify competing editions')
            artifact_owners[reference['path']] = edition['id']
        evidence = {}
        for span in edition['evidence']:
            if span['id'] in evidence:
                raise MetadataError('duplicate evidence identifier')
            reference = span['artifact_ref']
            path = retained_path(root, reference['path'])
            raw = _read(path, file_bytes_override)
            if digest(raw) != reference['sha256']:
                raise MetadataError('metadata evidence artifact bytes changed')
            lines = raw.decode('utf-8').replace('\r\n', '\n').split('\n')
            start, end = span['line_start'], span['line_end']
            if end < start or end > len(lines):
                raise MetadataError('metadata evidence line range is invalid')
            text = '\n'.join(lines[start-1:end])
            if digest(text.encode('utf-8')) != span['slice_sha256']:
                raise MetadataError('metadata evidence slice changed')
            evidence[span['id']] = (span, text)
        for field in ('document_initial_year', 'document_revision_year', 'publication_year'):
            cited = edition['year_evidence'][field]
            if (edition[field] is None) != (not cited):
                raise MetadataError('known years need explicit evidence; unknown years must not claim year evidence')
            for identifier in cited:
                if identifier not in evidence:
                    raise MetadataError('year refers to absent evidence')
                span, text = evidence[identifier]
                if not re.search(r'(?<!\d)' + str(edition[field]) + r'(?!\d)', text) or span['role'] not in {'source_document_header', 'bibliographic_record'}:
                    raise MetadataError('year is not present in the cited documentary evidence')
                if field != 'publication_year' and (span['role'] != 'source_document_header' or span['artifact_ref'] not in artifacts):
                    raise MetadataError('document dates must bind this edition header, not another citation')
            if field == 'publication_year' and edition[field] is not None and edition['publication_association'] == 'audited_document':
                if not any(evidence[key][0]['role'] == 'source_document_header'
                           and evidence[key][0]['artifact_ref'] in artifacts for key in cited):
                    raise MetadataError('audited-document publication year requires this edition header, not only a citation')
        coverage, topics = edition['topic_coverage'], edition['topic_ids']
        if coverage == 'unassessed' and topics or coverage == 'partial' and not topics:
            raise MetadataError('topic coverage and recorded positive tags disagree')
        if any(topic not in vocabulary['topics'] for topic in topics):
            raise MetadataError('unsupported topic identifier')
    validate_claim_versions(folder, source_map, file_bytes_override=file_bytes_override, metadata=metadata)
    return metadata


def project(folder: Path, source_map: Mapping, map_sha: str, tables: dict, capture, captured: dict) -> None:
    base = {'paper': folder.name, 'source_map_sha256': map_sha}
    for path in input_paths(folder, source_map):
        capture(path)
    metadata = validate(folder, source_map, file_bytes_override=captured)
    primary_pointer = None
    if metadata is None:
        actor = {'kind': None, 'name': None, 'identity_assurance': None}
        vocabulary = None
    else:
        actor = metadata['actor']
        vocabulary = json.loads(captured[vocabulary_path(folder.parents[1], metadata)], object_pairs_hook=_unique)
    tables['source_metadata_assessments'].append({**base, 'metadata_state': 'unassessed' if metadata is None else 'documentary_metadata_checked',
        'actor_kind': actor['kind'], 'actor': actor['name'], 'identity_assurance': actor['identity_assurance'],
        'recorded_at': metadata['recorded_at'] if metadata else None,
        'vocabulary_ref': metadata['vocabulary_ref'] if metadata else None, 'primary_edition_origin_pointer': None})
    artifact_editions = {}
    edition_pointers = {}
    canonical_path, canonical_sha = semantic_review_source_identity(source_map) if metadata else ('', '')
    canonical_path = canonical_path if canonical_path.startswith('papers/') else f'papers/{folder.name}/{canonical_path}'
    for index, edition in enumerate(metadata['editions'] if metadata else []):
        pointer = f'/{FIELD}/editions/{index}'
        edition_pointers[edition['id']] = pointer
        key = {**base, 'edition_origin_pointer': pointer}
        if edition['role'] == 'primary_review_source':
            primary_pointer = pointer
        venue = vocabulary['venues'].get(edition['venue_id'])
        tables['source_editions'].append({**key, 'edition_native_id': edition['id'], 'edition_role': edition['role'],
            **{name: edition[name] for name in ('title', 'document_kind', 'document_initial_year', 'document_revision_year',
                'publication_association', 'publication_year', 'venue_id', 'doi', 'topic_coverage')},
            'venue_name': venue['name'] if venue else None, 'venue_kind': venue['kind'] if venue else None,
            'vocabulary_sha256': metadata['vocabulary_ref']['sha256'], 'annotation_assurance': 'documentary_annotation_not_mathematical_acceptance'})
        for offset, reference in enumerate(edition['artifact_refs']):
            tables['source_edition_artifacts'].append({**key, 'artifact_origin_pointer': pointer + f'/artifact_refs/{offset}',
                'artifact_ref': reference, 'is_primary_review_text': reference == {'path': canonical_path, 'sha256': canonical_sha}})
            artifact_editions[reference['path']] = (pointer, reference, edition['role'], edition['id'])
        for offset, span in enumerate(edition['evidence']):
            tables['source_edition_evidence'].append({**key, 'evidence_origin_pointer': pointer + f'/evidence/{offset}',
                'evidence_native_id': span['id'], 'evidence_role': span['role'],
                **{name: span[name] for name in ('artifact_ref', 'line_start', 'line_end', 'slice_sha256')}})
        for topic in edition['topic_ids']:
            tables['source_edition_topics'].append({**key, 'topic_id': topic, 'topic_name': vocabulary['topics'][topic]['name'],
                'vocabulary_sha256': metadata['vocabulary_ref']['sha256'], 'topic_coverage': edition['topic_coverage']})
    tables['source_metadata_assessments'][-1]['primary_edition_origin_pointer'] = primary_pointer
    for index, edge in enumerate(source_map.get(CLAIM_VERSIONS_FIELD, {}).get('edges', [])):
        from scripts.classification_rules import digest as json_digest
        basis = edge['basis']
        tables['source_claim_version_edges'].append({**base,
            'version_edge_origin_pointer': f'/{CLAIM_VERSIONS_FIELD}/edges/{index}',
            'version_edge_native_id': edge['id'], 'relation': edge['relation'],
            'predecessor_source_item_id': edge['predecessor_source_item_id'],
            'successor_source_item_id': edge['successor_source_item_id'],
            'predecessor_edition_origin_pointer': edition_pointers[claim_binding(source_map, edge['predecessor_source_item_id'])['edition_id']],
            'successor_edition_origin_pointer': edition_pointers[claim_binding(source_map, edge['successor_source_item_id'])['edition_id']],
            'version_edge_sha256': json_digest(edge), 'basis_kind': basis['kind'],
            'basis_artifact_ref': basis['artifact_ref'], 'basis_line_start': basis['line_start'],
            'basis_line_end': basis['line_end'], 'basis_slice_sha256': basis['slice_sha256'],
            'archival_equivalence_claimed': False, 'validation_state': 'retained_version_relation_checked_not_mathematical_acceptance'})
    for presentation in tables['source_item_presentations']:
        if any(presentation[k] != base[k] for k in MAP_KEY):
            continue
        path = presentation['source_artifact_path']
        path = path if path is None or path.startswith('papers/') else f'papers/{folder.name}/{path}'
        target = artifact_editions.get(path)
        binding = source_map['items'][presentation['source_item_id']].get(CLAIM_BINDING_FIELD)
        if target and target[2] == 'related_version' and (not binding or binding['edition_id'] != target[3]):
            target = None
        state = ('unassessed' if metadata is None else 'artifact_not_in_metadata' if target is None else
            'retained_anchor_unchecked' if presentation['anchor_validation_state'] != 'current_source_owner_checked' else
            'exact_metadata_artifact_and_source_slice')
        exact = state == 'exact_metadata_artifact_and_source_slice'
        tables['source_presentation_editions'].append({**{k: presentation[k] for k in PRESENTATION_KEY},
            'matched_edition_origin_pointer': target[0] if exact else None,
            'matched_artifact_sha256': target[1]['sha256'] if exact else None, 'edition_binding_state': state})

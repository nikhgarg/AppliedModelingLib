#!/usr/bin/env python3
"""Content-addressed storage for non-authoritative closeout payloads.

The closeout planner and worker pass several large immutable JSON objects.  A
receipt should bind those bytes, not copy them into every operational file.
This module provides one deliberately small storage contract: canonical JSON
bytes are addressed by SHA-256, written atomically, and re-read with both path
and digest validation.  Stored objects are non-authoritative transport inputs; neither an
object nor a reference can grant paper-closeout acceptance. Final evidence can
be exported to Git-retained canonical storage; caches remain disposable.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import tempfile
from pathlib import Path
from typing import Any, Mapping


CONTENT_OBJECT_REFERENCE_SCHEMA = 1
CONTENT_OBJECT_STORE_RELATIVE = Path(".lake") / "closeout-objects" / "sha256"
RETAINED_OBJECT_STORE_RELATIVE = Path("audit") / "retained-closeout-objects" / "sha256"
RETAINED_MANIFEST_RELATIVE = Path("audit") / "retained_closeout_evidence.json"
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


class CloseoutContentStoreError(ValueError):
    """A closeout object or reference is malformed, missing, or corrupt."""


def canonical_json_bytes(value: object) -> bytes:
    """Return the one byte representation accepted by the object store."""

    return (
        json.dumps(
            value,
            ensure_ascii=True,
            sort_keys=True,
            separators=(",", ":"),
        )
        + "\n"
    ).encode("utf-8")


def content_sha256(value: object) -> str:
    return hashlib.sha256(canonical_json_bytes(value)).hexdigest()


def _object_relative_path(digest: str, *, retained: bool = False) -> Path:
    if not SHA256_RE.fullmatch(digest):
        raise CloseoutContentStoreError("closeout object digest is not SHA-256")
    store = RETAINED_OBJECT_STORE_RELATIVE if retained else CONTENT_OBJECT_STORE_RELATIVE
    return store / digest[:2] / f"{digest}.json"


def _safe_object_path(root: Path, relative: object) -> Path:
    text = str(relative or "").strip()
    candidate = Path(text)
    if not text or candidate.is_absolute() or ".." in candidate.parts:
        raise CloseoutContentStoreError("closeout object path is not repository-relative")
    root = root.resolve()
    if candidate.parts[:len(RETAINED_OBJECT_STORE_RELATIVE.parts)] == RETAINED_OBJECT_STORE_RELATIVE.parts:
        component = root
        for part in candidate.parts:
            component /= part
            if component.is_symlink():
                raise CloseoutContentStoreError("retained closeout object must not use a symlink or cache alias")
    path = (root / candidate).resolve()
    try:
        path.relative_to(root)
    except ValueError as exc:
        raise CloseoutContentStoreError("closeout object path escapes the repository") from exc
    return path


def _atomic_write(path: Path, payload: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, raw_temp = tempfile.mkstemp(
        prefix=f".{path.name}.", suffix=".tmp", dir=path.parent
    )
    temp = Path(raw_temp)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temp, path)
    finally:
        try:
            temp.unlink()
        except FileNotFoundError:
            pass


def store_closeout_object(
    root: Path, value: object, *, kind: str, retained: bool = False
) -> dict[str, Any]:
    """Store canonical JSON once and return a compact exact-byte reference."""

    kind = str(kind).strip()
    if not kind or not re.fullmatch(r"[a-z][a-z0-9_]*", kind):
        raise CloseoutContentStoreError("closeout object kind is invalid")
    payload = canonical_json_bytes(value)
    digest = hashlib.sha256(payload).hexdigest()
    relative = _object_relative_path(digest, retained=retained)
    path = _safe_object_path(root, relative)
    try:
        existing = path.read_bytes()
    except FileNotFoundError:
        _atomic_write(path, payload)
    except OSError as exc:
        raise CloseoutContentStoreError(f"could not read closeout object: {exc}") from exc
    else:
        if existing != payload:
            raise CloseoutContentStoreError(
                "content-addressed closeout object path contains different bytes"
            )
    return {
        "schema": CONTENT_OBJECT_REFERENCE_SCHEMA,
        "acceptance_credential": False,
        "operational_scheduling_only": True,
        "kind": kind,
        "sha256": digest,
        "byte_length": len(payload),
        "path": relative.as_posix(),
    }


def load_closeout_object(
    root: Path,
    reference: object,
    *,
    expected_kind: str,
) -> object:
    """Load and authenticate an exact stored object, failing closed on drift."""

    return _load_closeout_object(root, reference, expected_kind=expected_kind)


def _object_loader():
    """Reuse canonical decoding only inside one read-only object traversal.

    Every read still authenticates the current reference, path and bytes. The
    decoded values stay private to retention and must not be modified there.
    """
    decoded = {}

    def read(root: Path, reference: object, *, expected_kind: str) -> object:
        return _load_closeout_object(root, reference, expected_kind=expected_kind,
                                     _decoded=decoded)

    return read


def _load_closeout_object(root: Path, reference: object, *, expected_kind: str,
                         _decoded=None) -> object:

    if not isinstance(reference, Mapping):
        raise CloseoutContentStoreError("closeout object reference is not an object")
    required = {
        "schema",
        "acceptance_credential",
        "operational_scheduling_only",
        "kind",
        "sha256",
        "byte_length",
        "path",
    }
    if set(reference) != required:
        raise CloseoutContentStoreError("closeout object reference fields are malformed")
    digest = str(reference.get("sha256") or "")
    if (
        reference.get("schema") != CONTENT_OBJECT_REFERENCE_SCHEMA
        or not isinstance(reference.get("schema"), int)
        or isinstance(reference.get("schema"), bool)
        or reference.get("acceptance_credential") is not False
        or reference.get("operational_scheduling_only") is not True
        or reference.get("kind") != expected_kind
        or not SHA256_RE.fullmatch(digest)
        or not isinstance(reference.get("byte_length"), int)
        or isinstance(reference.get("byte_length"), bool)
        or int(reference["byte_length"]) < 0
        or str(reference.get("path") or "") not in {
            _object_relative_path(digest).as_posix(),
            _object_relative_path(digest, retained=True).as_posix(),
        }
    ):
        raise CloseoutContentStoreError("closeout object reference is invalid")
    path = closeout_object_path(root, reference)
    try:
        payload = path.read_bytes()
    except OSError as exc:
        raise CloseoutContentStoreError(f"closeout object is unavailable: {exc}") from exc
    if (
        len(payload) != reference["byte_length"]
        or hashlib.sha256(payload).hexdigest() != digest
    ):
        raise CloseoutContentStoreError("closeout object bytes do not match their reference")
    key = (root.resolve(), path, expected_kind, digest, len(payload))
    if _decoded is not None and key in _decoded:
        previous_bytes, value = _decoded[key]
        if previous_bytes == payload:
            return value
    try:
        value = json.loads(payload)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise CloseoutContentStoreError("closeout object is not canonical JSON") from exc
    if canonical_json_bytes(value) != payload:
        raise CloseoutContentStoreError("closeout object is not canonically encoded")
    if _decoded is not None:
        _decoded[key] = (payload, value)
    return value


def closeout_object_path(root: Path, reference: Mapping[str, Any]) -> Path:
    """Resolve the same exact digest from durable storage before disposable storage.

    Callers must authenticate with load_closeout_object before using this for
    a second transaction read. A corrupt retained object never falls back to
    an apparently good cache, and no arbitrary alternate address is accepted.
    """
    digest = str(reference.get("sha256") or "")
    retained = _object_relative_path(digest, retained=True)
    ordinary = _object_relative_path(digest)
    if reference.get("path") not in {retained.as_posix(), ordinary.as_posix()}:
        raise CloseoutContentStoreError("closeout object reference path is invalid")
    durable = _safe_object_path(root, retained)
    if durable.exists() or durable.is_symlink() or reference["path"] == retained.as_posix():
        return durable
    return _safe_object_path(root, ordinary)


def _nested_references(value: object):
    if is_closeout_object_reference(value):
        yield dict(value)
    elif isinstance(value, Mapping):
        for child in value.values():
            yield from _nested_references(child)
    elif isinstance(value, (tuple, list)):
        for child in value:
            yield from _nested_references(child)


def retain_closeout_objects(root: Path, references: list[dict[str, Any]]) -> dict[str, Any]:
    """Retain a complete exact-byte reference closure, without acquiring Lean.

    Validate the whole closure before writing. Old embedded cache addresses
    stay unchanged; their digests resolve to the retained canonical bytes.
    This export grants no acceptance or currentness and must be committed.
    """
    return _retain_closeout_objects(root, references, _read=_object_loader())


def _retain_closeout_objects(root: Path, references: list[dict[str, Any]], *, _read) -> dict[str, Any]:
    if not references:
        raise CloseoutContentStoreError("retention requires at least one root reference")
    pending = list(references)
    values = {}
    while pending:
        ref = pending.pop()
        if not isinstance(ref, Mapping) or not isinstance(ref.get("kind"), str):
            raise CloseoutContentStoreError("malformed retention root")
        value = _read(root, ref, expected_kind=ref["kind"])
        key = (ref["sha256"], ref["kind"])
        if key not in values:
            values[key] = value
            pending.extend(_nested_references(value))
    objects = [store_closeout_object(root, value, kind=kind, retained=True)
               for (_, kind), value in sorted(values.items())]
    by_key = {(ref["sha256"], ref["kind"]): ref for ref in objects}
    return {"schema": 1, "acceptance_credential": False,
            "roots": [by_key[(ref["sha256"], ref["kind"])] for ref in references],
            "objects": objects}


def retained_manifest_path(root: Path, paper: str) -> Path:
    """Resolve the paper-owned retained index without cache or symlink aliases."""
    if not re.fullmatch(r"[A-Za-z0-9_]+", paper):
        raise CloseoutContentStoreError("invalid retained-evidence paper")
    root = root.resolve()
    path = root / "papers" / paper / RETAINED_MANIFEST_RELATIVE
    for component in (path, *path.parents):
        if component == root:
            break
        if component.is_symlink():
            raise CloseoutContentStoreError("retained manifest must not use a symlink or cache alias")
    return path


def validate_retained_manifest(root: Path, paper: str, manifest: object) -> dict[str, Any]:
    """Validate complete current roots and immutable predecessor transport.

    Both generations remain non-accepting. An old schema-1 manifest stays
    readable; schema 2 adds only a content-addressed predecessor reference.
    """
    return _validate_retained_manifest(root, paper, manifest, _read=_object_loader())


def _retained_manifest_structure(paper: str, manifest: object) -> dict:
    """Check index structure without authenticating unrelated payloads or history."""
    legacy_fields = {"schema", "acceptance_credential", "paper", "roots", "objects"}
    if (not isinstance(manifest, dict)
        or not isinstance(manifest.get("schema"), int) or isinstance(manifest.get("schema"), bool)
        or manifest.get("schema") not in {1, 2}
        or set(manifest) != (legacy_fields if manifest["schema"] == 1 else legacy_fields | {"previous_manifest"})
        or manifest["acceptance_credential"] is not False
        or manifest["paper"] != paper
        or not isinstance(manifest["roots"], list)
        or not manifest["roots"]
        or not isinstance(manifest["objects"], list)
        or not manifest["objects"]):
        raise CloseoutContentStoreError("invalid retained evidence manifest")
    indexed = {}
    for ref in manifest["objects"]:
        if (not isinstance(ref, dict) or not isinstance(ref.get("kind"), str)
                or ref.get("path") != _object_relative_path(
                    str(ref.get("sha256") or ""), retained=True).as_posix()):
            raise CloseoutContentStoreError("manifest contains a disposable object")
        key = (ref["sha256"], ref["kind"])
        if key in indexed and indexed[key] != ref:
            raise CloseoutContentStoreError("ambiguous retained object inventory")
        indexed[key] = ref
    if any(not isinstance(ref, dict) or not isinstance(ref.get("kind"), str) for ref in manifest["roots"]):
        raise CloseoutContentStoreError("malformed retained evidence root")
    kinds = [ref.get("kind") for ref in manifest["roots"]]
    if len(kinds) != len(set(kinds)):
        raise CloseoutContentStoreError("ambiguous retained evidence roots")
    if any(ref not in manifest["objects"] for ref in manifest["roots"]):
        raise CloseoutContentStoreError("retained evidence root is absent from object inventory")
    return indexed


def _validate_retained_manifest(root: Path, paper: str, manifest: object, *, _read, _nested_by_digest=None) -> dict[str, Any]:
    if _nested_by_digest is None:
        _nested_by_digest = {}
    _retained_manifest_structure(paper, manifest)
    # Full retention authority still checks every durable object and predecessor.
    for ref in manifest["objects"]:
        _read(root, ref, expected_kind=ref["kind"])
    # Validate completeness against embedded references, without writing.
    indexed = {(ref["sha256"], ref["kind"]) for ref in manifest["objects"]}
    for ref in manifest["objects"]:
        value = _read(root, ref, expected_kind=ref["kind"])
        key = (ref["sha256"], ref["kind"])
        if key not in _nested_by_digest:
            _nested_by_digest[key] = tuple(_nested_references(value))
        for child in _nested_by_digest[key]:
            if (child["sha256"], child["kind"]) not in indexed:
                raise CloseoutContentStoreError("retained evidence closure is incomplete")
            _read(root, child, expected_kind=child["kind"])
    if manifest["schema"] == 2 and manifest["previous_manifest"] is not None:
        previous = manifest["previous_manifest"]
        if previous not in manifest["objects"]:
            raise CloseoutContentStoreError("retained predecessor is absent from object inventory")
        previous_value = _read(root, previous, expected_kind="retained_closeout_manifest")
        _validate_retained_manifest(root, paper, previous_value, _read=_read,
                                    _nested_by_digest=_nested_by_digest)
    return manifest


def _read_retained_manifest(root: Path, paper: str) -> object:
    """Read index bytes only; each caller must validate its required scope."""
    path = retained_manifest_path(root, paper)
    if not path.exists():
        return None
    try:
        manifest = json.loads(path.read_bytes())
    except (OSError, ValueError) as exc:
        raise CloseoutContentStoreError("retained evidence manifest is unreadable") from exc
    if not isinstance(manifest, dict):
        raise CloseoutContentStoreError("invalid retained evidence manifest")
    return manifest


def load_retained_manifest(root: Path, paper: str) -> dict[str, Any] | None:
    """Authenticate the complete retained inventory and history, without Lean."""
    manifest = _read_retained_manifest(root, paper)
    if manifest is None:
        return None
    return validate_retained_manifest(root, paper, manifest)


def retained_checkpoint_paths(root: Path, paper: str) -> list[Path]:
    """List only this paper's authenticated immutable objects for an exact commit."""
    manifest = load_retained_manifest(root, paper)
    if manifest is None:
        return []
    return sorted({root / ref["path"] for ref in manifest["objects"]})


def retained_closeout_reference(root: Path, paper: str, *, kind: str) -> dict[str, Any] | None:
    """Authenticate one active durable root and its reachable reference closure.

    This selected lookup grants no authority over siblings or predecessor history.
    Publication and checkpoint callers use full manifest validation separately;
    consumers still authenticate the selected payload's domain schema/currentness.
    """
    return _retained_closeout_reference(root, paper, kind=kind, _read=_object_loader())


_UNREAD_MANIFEST = object()


def _retained_closeout_reference(root: Path, paper: str, *, kind: str, _read,
                                 _nested_by_digest=None, _manifest=_UNREAD_MANIFEST) -> dict[str, Any] | None:
    if _nested_by_digest is None:
        _nested_by_digest = {}
    manifest = _read_retained_manifest(root, paper) if _manifest is _UNREAD_MANIFEST else _manifest
    if manifest is None:
        return None
    indexed = _retained_manifest_structure(paper, manifest)
    roots = [ref for ref in manifest["roots"] if ref["kind"] == kind]
    if not roots:
        return None
    selected = roots[0]
    pending, visited, read = [selected], set(), _read
    while pending:
        reference = pending.pop()
        if not isinstance(reference.get("kind"), str):
            raise CloseoutContentStoreError("malformed selected retained reference")
        key = (reference["sha256"], reference["kind"])
        retained = indexed.get(key)
        if retained is None:
            raise CloseoutContentStoreError("retained evidence closure is incomplete")
        if reference.get("path") not in {
            _object_relative_path(reference["sha256"]).as_posix(), retained["path"],
        }:
            raise CloseoutContentStoreError("closeout object reference path is invalid")
        durable = {**reference, "path": retained["path"]}
        if durable != retained:
            raise CloseoutContentStoreError("selected reference differs from retained inventory")
        # Force the durable address even when an embedded old reference names a
        # cache; missing/corrupt retained bytes must never fall back to that cache.
        value = read(root, durable, expected_kind=reference["kind"])
        if key not in visited:
            visited.add(key)
            if key not in _nested_by_digest:
                _nested_by_digest[key] = tuple(_nested_references(value))
            pending.extend(_nested_by_digest[key])
    return selected


def is_closeout_object_reference(value: object, *, kind: str = "") -> bool:
    """Recognize a reference shape without reading storage."""

    return isinstance(value, Mapping) and (
        value.get("schema") == CONTENT_OBJECT_REFERENCE_SCHEMA
        and value.get("acceptance_credential") is False
        and value.get("operational_scheduling_only") is True
        and (not kind or value.get("kind") == kind)
        and SHA256_RE.fullmatch(str(value.get("sha256") or "")) is not None
    )

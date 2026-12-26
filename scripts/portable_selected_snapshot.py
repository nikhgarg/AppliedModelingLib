#!/usr/bin/env python3
"""Transport an explicit set of content-pinned files without Git or acceptance."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from scripts.retained_artifact_bytes import durable_artifact_path, read_literal_artifact

MANIFEST = "snapshot-manifest.json"


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON field: {key}")
        result[key] = value
    return result


def _references(value):
    if not isinstance(value, list) or not value:
        raise ValueError("snapshot needs a nonempty explicit reference list")
    paths = set()
    for ref in value:
        if not isinstance(ref, dict):
            raise ValueError("each snapshot reference must be an object")
        path = durable_artifact_path(ref.get("path"))
        if path == MANIFEST or path in paths:
            raise ValueError("snapshot paths must be unique and cannot name the manifest")
        if any(path.startswith(other + "/") or other.startswith(path + "/") for other in paths):
            raise ValueError("snapshot file paths cannot contain one another")
        paths.add(path)
    return value


def _read(root: Path, ref: dict) -> bytes:
    path = root / ref["path"]
    if not path.is_file():
        raise ValueError(f"snapshot input is not a regular file: {ref['path']}")
    return read_literal_artifact(root, ref)


def capture(root: Path, destination: Path, refs: list[dict]) -> str:
    """Copy only caller-selected pinned bytes; do not infer an owner closure."""
    if root.is_symlink() or not root.is_dir():
        raise ValueError("snapshot source must be a literal directory")
    if destination.is_symlink():
        raise ValueError("snapshot destination cannot be a symlink")
    root, destination = root.resolve(), destination.resolve()
    if destination.is_relative_to(root) or root.is_relative_to(destination):
        raise ValueError("snapshot destination must be outside the source tree")
    refs = _references(refs)
    material = [(ref, _read(root, ref)) for ref in refs]
    # Refuse an existing destination before creating anything or overwriting it.
    destination.mkdir(mode=0o700)
    for ref, raw in material:
        target = destination / ref["path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
    manifest = {"schema": 1, "artifact_kind": "portable_selected_snapshot",
                "acceptance_credential": False, "complete_owner_closure": False,
                "files": refs}
    raw = (json.dumps(manifest, sort_keys=True, ensure_ascii=False, indent=2) + "\n").encode()
    (destination / MANIFEST).write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def verify(snapshot: Path, expected_manifest_sha256: str) -> dict:
    """Verify the exact selected file set against an independently supplied pin."""
    if snapshot.is_symlink() or not snapshot.is_dir():
        raise ValueError("snapshot must be a literal directory")
    snapshot = snapshot.resolve()
    manifest_path = snapshot / MANIFEST
    if manifest_path.is_symlink() or not manifest_path.is_file():
        raise ValueError("snapshot manifest must be a literal file")
    raw = manifest_path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected_manifest_sha256:
        raise ValueError("snapshot manifest differs from the supplied digest")
    manifest = json.loads(raw, object_pairs_hook=_unique)
    if (not isinstance(manifest, dict)
            or set(manifest) != {"schema", "artifact_kind", "acceptance_credential",
                                 "complete_owner_closure", "files"}
            or type(manifest["schema"]) is not int or manifest["schema"] != 1
            or manifest["artifact_kind"] != "portable_selected_snapshot"
            or manifest["acceptance_credential"] is not False
            or manifest["complete_owner_closure"] is not False):
        raise ValueError("unsupported or acceptance-claiming snapshot manifest")
    refs = _references(manifest["files"])
    for ref in refs:
        _read(snapshot, ref)
    expected = {MANIFEST, *(ref["path"] for ref in refs)}
    actual = set()
    for path in snapshot.rglob("*"):
        if path.is_symlink():
            raise ValueError("snapshot must not contain symlinks")
        if path.is_file():
            actual.add(path.relative_to(snapshot).as_posix())
        elif not path.is_dir():
            raise ValueError("snapshot must contain only regular files and directories")
    if actual != expected:
        raise ValueError("snapshot file set differs from its manifest")
    return manifest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    create = sub.add_parser("capture")
    create.add_argument("--root", type=Path, required=True)
    create.add_argument("--destination", type=Path, required=True)
    create.add_argument("--references", type=Path, required=True,
                        help="JSON list of explicitly selected path/SHA-256 references")
    check = sub.add_parser("verify")
    check.add_argument("--snapshot", type=Path, required=True)
    check.add_argument("--manifest-sha256", required=True,
                       help="expected digest obtained independently from the snapshot")
    args = parser.parse_args()
    try:
        if args.command == "capture":
            refs = json.loads(args.references.read_bytes(), object_pairs_hook=_unique)
            print(capture(args.root, args.destination, refs))
        else:
            manifest = verify(args.snapshot, args.manifest_sha256)
            print(f"Verified {len(manifest['files'])} selected files; no acceptance or completeness asserted.")
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()

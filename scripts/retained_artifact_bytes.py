"""Exact artifact bytes, independent of storage topology or review authority."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Callable, Mapping


class RetainedArtifactError(ValueError):
    """A logical artifact reference does not bind the supplied bytes."""


class MissingGitArtifactError(RetainedArtifactError):
    """The Git tree has no entry for the requested literal path."""


def literal_artifact_path(value: object) -> str:
    if (not isinstance(value, str) or not value or "\\" in value
            or any(c in value for c in "\x00\r\n")
            or Path(value).is_absolute() or Path(value).as_posix() != value
            or any(p in {"", ".", ".."} for p in value.split("/"))):
        raise RetainedArtifactError("artifact needs a literal bounded relative path")
    return value


def durable_artifact_path(value: object) -> str:
    """Require a literal path outside Git metadata and disposable caches."""
    path = literal_artifact_path(value)
    parts = Path(path).parts
    for part in parts:
        lowered = part.lower()
        tokens = set(filter(None, re.split(r"[._-]+", lowered)))
        if lowered in {".git", ".lake", ".review_traces", "__pycache__"} or tokens & {"cache", "caches"}:
            raise RetainedArtifactError("durable artifact cannot use a cache or Git metadata")
    return path


def read_exact_artifact(reference: Mapping, reader: Callable[[Mapping], bytes],
                        *, expected_role: str | None = None) -> bytes:
    """Verify content returned by a backend; never grant review acceptance.

    The caller owns reference shape, role/scope selection and issuer authority.
    A backend may use Git, a portable bundle or another immutable object store.
    Commit IDs and other locators are not required by this content contract.
    """
    if not isinstance(reference, Mapping):
        raise RetainedArtifactError("artifact reference must be an object")
    literal_artifact_path(reference.get("path"))
    sha = reference.get("sha256")
    if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise RetainedArtifactError("artifact needs an exact SHA256")
    if expected_role is not None and reference.get("role") != expected_role:
        raise RetainedArtifactError("artifact role differs from the selected role")
    length = reference.get("byte_length")
    if "byte_length" in reference and (type(length) is not int or length < 0):
        raise RetainedArtifactError("artifact byte length must be a nonnegative integer")
    raw = reader(reference)
    if (not isinstance(raw, bytes) or hashlib.sha256(raw).hexdigest() != sha
            or (length is not None and len(raw) != length)):
        raise RetainedArtifactError("artifact bytes differ from their content reference")
    return raw


def read_literal_git_artifact(root: Path, commit_oid: str, path: str) -> bytes:
    """Git retrieval adapter; ancestry supplies no content or review authority."""
    literal_artifact_path(path)
    if (not isinstance(commit_oid, str)
            or not re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", commit_oid)):
        raise RetainedArtifactError("Git locator needs a literal commit identifier")
    entry = subprocess.check_output(
        ["git", "ls-tree", "-z", commit_oid, "--", path], cwd=root,
        stderr=subprocess.DEVNULL)
    if entry == b"":
        raise MissingGitArtifactError("retained Git artifact is missing or ambiguous")
    try:
        header, name = entry.rstrip(b"\0").split(b"\t")
        mode, kind, _blob = header.split()
    except ValueError as exc:
        raise RetainedArtifactError("retained Git artifact is missing or ambiguous") from exc
    if mode not in {b"100644", b"100755"} or kind != b"blob" or name.decode() != path:
        raise RetainedArtifactError("retained artifact must be a literal regular Git blob")
    return subprocess.check_output(["git", "show", commit_oid + ":" + path],
                                   cwd=root, stderr=subprocess.DEVNULL)


def read_literal_artifact(root: Path, reference: Mapping) -> bytes:
    """Read exact regular repository bytes without symlinks or cache fallback."""
    relative = Path(literal_artifact_path(reference.get("path")))
    if any(root.joinpath(*relative.parts[:i]).is_symlink()
            for i in range(1, len(relative.parts) + 1)):
        raise RetainedArtifactError("retained artifact must use a literal regular path")
    return read_exact_artifact(reference, lambda _reference: (root / relative).read_bytes())



def retain_paper_bytes(root: Path, paper_name: str, raw: bytes) -> dict:
    """Retain exact bytes under a paper; retention grants no review authority."""
    root = Path(root)
    if root.is_symlink() or not root.is_dir():
        raise RetainedArtifactError("retention root must be a literal directory")
    if (not isinstance(paper_name, str) or Path(paper_name).parts != (paper_name,)
            or paper_name in {".", ".."} or not isinstance(raw, bytes)):
        raise RetainedArtifactError("retained bytes need a paper and byte content")
    sha = hashlib.sha256(raw).hexdigest()
    relative = literal_artifact_path(f"papers/{paper_name}/audit/retained-review-inputs/{sha}")
    paper = root / "papers" / paper_name
    audit = paper / "audit"
    objects = audit / "retained-review-inputs"
    for directory in (root / "papers", paper, audit, objects):
        if directory.is_symlink():
            raise RetainedArtifactError("retained input directory must be literal")
    audit.mkdir(exist_ok=True)
    objects.mkdir(exist_ok=True)
    target = root / relative
    # Publish an already complete file without replacing any existing object.
    # Identical concurrent writers may race, but only one link is created.
    if not target.exists() and not target.is_symlink():
        fd, temporary = tempfile.mkstemp(dir=objects, prefix=".snapshot-")
        try:
            with os.fdopen(fd, "wb") as stream:
                stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
            try:
                os.link(temporary, target)
            except FileExistsError:
                pass
        finally:
            os.unlink(temporary)
    result = {"path": relative, "sha256": sha}
    if not target.is_file() or read_literal_artifact(root, result) != raw:
        raise RetainedArtifactError("retained input differs from its exact bytes")
    return result


def retain_paper_input(root: Path, reference: Mapping) -> dict:
    """Snapshot a paper-owned input under its existing audit directory."""
    root = Path(root)
    if root.is_symlink() or not root.is_dir():
        raise RetainedArtifactError("retention root must be a literal directory")
    if not isinstance(reference, Mapping):
        raise RetainedArtifactError("artifact reference must be an object")
    path = durable_artifact_path(reference.get("path"))
    parts = Path(path).parts
    if len(parts) < 3 or parts[0] != "papers":
        raise RetainedArtifactError("artifact must be owned by one paper")
    if not (root / path).is_file():
        raise RetainedArtifactError("artifact must be a regular file")
    return retain_paper_bytes(root, parts[1], read_literal_artifact(root, reference))


def _retained_index(root: Path) -> dict:
    path = root / "audit/retained-review-inputs.json"
    if any(p.is_symlink() for p in (root / "audit", path)):
        raise RetainedArtifactError("retained input index must be a literal regular path")
    if path.exists() and not path.is_file():
        raise RetainedArtifactError("retained input index must be a regular file")
    index = json.loads(path.read_bytes())
    if (not isinstance(index, dict) or set(index) != {"schema", "objects"}
            or type(index["schema"]) is not int or index["schema"] != 1
            or not isinstance(index["objects"], dict)):
        raise RetainedArtifactError("retained input index is malformed")
    return index["objects"]


def read_historical_artifact(root: Path, reference: Mapping, *, durable: bool = False) -> bytes:
    """Resolve exact bytes from the live path, paper snapshot, or legacy index.

    The original reference supplies the digest; storage locators grant no review
    authority.
    """
    if not isinstance(reference, Mapping):
        raise RetainedArtifactError("artifact reference must be an object")
    relative = Path(literal_artifact_path(reference.get("path")))
    if durable:
        durable_artifact_path(relative.as_posix())
    sha = reference.get("sha256")
    if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise RetainedArtifactError("artifact needs an exact SHA256")
    if any(root.joinpath(*relative.parts[:i]).is_symlink()
            for i in range(1, len(relative.parts) + 1)):
        raise RetainedArtifactError("retained artifact must use a literal regular path")
    try:
        return read_literal_artifact(root, reference)
    except (FileNotFoundError, RetainedArtifactError):
        parts = relative.parts
        if len(parts) >= 3 and parts[0] == "papers":
            snapshot = f"papers/{parts[1]}/audit/retained-review-inputs/{sha}"
            candidate = root / snapshot
            if candidate.exists() or candidate.is_symlink():
                if not candidate.is_file():
                    raise RetainedArtifactError("retained input must be a regular file")
                return read_literal_artifact(root, {**reference, "path": snapshot})
        mapped = _retained_index(root).get(sha)
        if mapped is None:
            raise RetainedArtifactError("historical artifact is not retained")
        if durable:
            durable_artifact_path(mapped)
        return read_literal_artifact(root, {**reference, "path": mapped})


def read_matching_retained_artifact(root: Path, path: str,
                                    matches: Callable[[bytes], bool]) -> bytes:
    """Find current or retained bytes authenticated by a caller-owned identity.

    Some existing records pin a validated inner object rather than its enclosing
    file's digest. The caller must validate that identity, including its scope;
    this reader only locates candidate bytes and verifies retained index entries.
    The index is scanned only when the current file does not match.
    """
    relative = Path(literal_artifact_path(path))
    if any(root.joinpath(*relative.parts[:i]).is_symlink()
            for i in range(1, len(relative.parts) + 1)):
        raise RetainedArtifactError("retained artifact must use a literal regular path")
    if (root / relative).exists() and not (root / relative).is_file():
        raise RetainedArtifactError("retained artifact must be a regular file")
    try:
        raw = (root / relative).read_bytes()
    except FileNotFoundError:
        raw = None
    if raw is not None and matches(raw):
        return raw
    try:
        objects = _retained_index(root)
    except FileNotFoundError as exc:
        raise RetainedArtifactError("matching artifact is not retained") from exc
    for digest, mapped in objects.items():
        try:
            mapped_path = Path(literal_artifact_path(mapped))
            if not (root / mapped_path).is_file():
                continue
            raw = read_literal_artifact(root, {"path": mapped, "sha256": digest})
        except (OSError, RetainedArtifactError):
            continue
        if matches(raw):
            return raw
    raise RetainedArtifactError("matching artifact is not retained")

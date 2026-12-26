#!/usr/bin/env python3
"""Export exact closeout evidence for Git retention; never rederive or accept it."""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import stat
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterator

from scripts.closeout_content_store import (
    CloseoutContentStoreError,
    SHA256_RE,
    _atomic_write,
    _object_loader,
    _retain_closeout_objects,
    _validate_retained_manifest,
    canonical_json_bytes,
    load_closeout_object,
    retained_manifest_path,
    retained_checkpoint_paths,
    retained_closeout_reference,
    store_closeout_object,
    validate_retained_manifest,
)


@dataclass(frozen=True)
class PreparedRetention:
    """Exact non-accepting transport candidate and compare-and-swap basis."""

    paper: str
    manifest_reference_bytes: bytes
    expected_manifest_sha256: str | None


class RetentionRecoveryError(CloseoutContentStoreError):
    """A transport retry had effects that its result record could not preserve."""

    def __init__(self, message: str, *, phase: str, installation_state: str, recovery_record: Path):
        super().__init__(message)
        self.failure_phase = phase
        self.manifest_installation_state = installation_state
        self.recovery_record = recovery_record


def _sha256_text(value: object) -> bool:
    return isinstance(value, str) and SHA256_RE.fullmatch(value) is not None


def _diagnostic(value: object) -> bool:
    return (isinstance(value, dict) and set(value) == {"type", "message"}
            and all(isinstance(item, str) for item in value.values()))


_LIVE_PUBLICATIONS: set[RetentionPublication] = set()


def _validate_roots(references: list[dict]) -> None:
    if (not isinstance(references, list) or not references
        or any(not isinstance(ref, dict) or not isinstance(ref.get("kind"), str) for ref in references)):
        raise CloseoutContentStoreError("retention roots must be a nonempty reference list")
    kinds = [ref["kind"] for ref in references]
    if len(kinds) != len(set(kinds)):
        raise CloseoutContentStoreError("paper retention requires one unambiguous root per kind")


def _existing(root: Path, paper: str, *, _read=None) -> tuple[dict | None, str | None]:
    path = retained_manifest_path(root, paper)
    if not path.exists():
        return None, None
    try:
        content = path.read_bytes()
        payload = json.loads(content)
    except (OSError, ValueError) as error:
        raise CloseoutContentStoreError("retained evidence manifest is unreadable") from error
    if _read is None:
        validate_retained_manifest(root, paper, payload)
    else:
        _validate_retained_manifest(root, paper, payload, _read=_read)
    if canonical_json_bytes(payload) != content:
        raise CloseoutContentStoreError("preserve noncanonical existing manifest bytes before automatic supersession")
    return payload, hashlib.sha256(content).hexdigest()


def prepare_retention(
    root: Path, paper: str, references: list[dict], *, allow_successor: bool = False
) -> PreparedRetention:
    """Retain complete objects and an immutable candidate; keep active index intact."""
    _validate_roots(references)
    read = _object_loader()
    path = retained_manifest_path(root, paper)
    if not path.parent.parent.is_dir():
        raise CloseoutContentStoreError("retention needs an existing bounded paper folder")
    previous, previous_sha = _existing(root, paper, _read=read)
    if previous is not None and not allow_successor:
        raise CloseoutContentStoreError("preserve the existing retained manifest; record a successor before replacing it")
    # Validate new closure before archiving or changing an old manifest.
    retained = _retain_closeout_objects(root, references, _read=read)
    def root_keys(value: dict) -> set[tuple[str, str]]:
        return {(ref["kind"], ref["sha256"]) for ref in value["roots"]}
    if previous is not None and root_keys(previous) == root_keys(retained):
        manifest = previous  # Same evidence: no new history generation.
    elif allow_successor:
        previous_ref = (store_closeout_object(root, previous, kind="retained_closeout_manifest", retained=True)
                        if previous is not None else None)
        complete = _retain_closeout_objects(root, [*references, *([previous_ref] if previous_ref else [])],
                                            _read=read)
        manifest = {**complete, "schema": 2, "paper": paper,
                    "roots": complete["roots"][:len(references)], "previous_manifest": previous_ref}
    else:
        manifest = {**retained, "paper": paper}
    _validate_retained_manifest(root, paper, manifest, _read=read)
    manifest_ref = store_closeout_object(root, manifest, kind="retained_closeout_manifest", retained=True)
    return PreparedRetention(paper, canonical_json_bytes(manifest_ref), previous_sha)


def _publish_retention_locked(root: Path, prepared: PreparedRetention) -> Path:
    """Select transport under the cooperating graph/manifest coordinator."""
    if not isinstance(prepared, PreparedRetention):
        raise CloseoutContentStoreError("invalid prepared retention transport")
    paper = prepared.paper
    path = retained_manifest_path(root, paper)
    read = _object_loader()
    try:
        reference = json.loads(prepared.manifest_reference_bytes)
        manifest = read(root, reference, expected_kind="retained_closeout_manifest")
    except (TypeError, ValueError) as error:
        raise CloseoutContentStoreError("prepared retention manifest is unavailable") from error
    _validate_retained_manifest(root, paper, manifest, _read=read)
    current, current_sha = _existing(root, paper, _read=read)
    if current_sha == reference["sha256"]:
        return path  # Repeated delivery validates history without rewriting it.
    if current_sha != prepared.expected_manifest_sha256:
        raise CloseoutContentStoreError("retained manifest changed; newer index was preserved")
    previous_ref = manifest.get("previous_manifest")
    if current is not None:
        if manifest["schema"] != 2 or previous_ref is None:
            raise CloseoutContentStoreError("retention successor must preserve its exact predecessor")
        previous = read(root, previous_ref, expected_kind="retained_closeout_manifest")
        if canonical_json_bytes(previous) != canonical_json_bytes(current):
            raise CloseoutContentStoreError("retention predecessor differs from the compare-and-swap basis")
    elif previous_ref is not None:
        raise CloseoutContentStoreError("initial retained manifest cannot invent a predecessor")
    _atomic_write(path, canonical_json_bytes(manifest))
    return path


class RetentionPublication:
    """A live cooperating-writer lock; never a mathematical acceptance credential."""

    def __init__(self, root: Path, paper: str, lock: object):
        self.root = root.resolve()
        self.paper = paper
        self._lock = lock

    def _validate(self, root: Path, prepared: PreparedRetention) -> None:
        if (self not in _LIVE_PUBLICATIONS or self._lock.closed or self.root != root.resolve()
            or not isinstance(prepared, PreparedRetention) or self.paper != prepared.paper):
            raise CloseoutContentStoreError("retention publication needs its live paper coordinator")

    def publish(self, root: Path, prepared: PreparedRetention) -> Path:
        self._validate(root, prepared)
        return _publish_retention_locked(root, prepared)

    def restore(self, root: Path, prepared: PreparedRetention, previous: bytes | None, *, recovery: Path) -> None:
        """Restore only this publication's selected manifest, under its live lock."""
        self._validate(root, prepared)
        digest = hashlib.sha256(previous).hexdigest() if previous is not None else None
        if digest != prepared.expected_manifest_sha256:
            raise CloseoutContentStoreError("prior manifest does not match the prepared basis")
        reference = json.loads(prepared.manifest_reference_bytes)
        recorded = _read_recovery_record(root, prepared.paper, recovery, require_failure=True)
        if recorded["manifest"] != reference or recorded["expected_manifest_sha256"] != digest:
            raise CloseoutContentStoreError("recovery does not retain this pending candidate")
        _, selected = _existing(root, prepared.paper)
        if selected == digest:
            return
        if selected != reference["sha256"]:
            raise CloseoutContentStoreError("retained manifest changed; preserve concurrent selection")
        path = retained_manifest_path(root, prepared.paper)
        if previous is None:
            path.unlink()
        else:
            _atomic_write(path, previous)
        if _existing(root, prepared.paper)[1] != digest:
            raise CloseoutContentStoreError("prior manifest restoration did not round-trip")


@contextmanager
def retention_publication(root: Path, paper: str) -> Iterator[RetentionPublication]:
    """Serialize prepare, graph publication and manifest install for one paper.

    The existing graph publisher still owns acceptance. This disposable lock
    coordinates cooperating writers only; Git records preserve the evidence.
    """
    retained_manifest_path(root, paper)  # Reject paper/path aliases before locking.
    lock_dir = root.resolve() / ".review_traces" / "retained-closeout-publication"
    for component in (lock_dir, *lock_dir.parents):
        if component == root.resolve():
            break
        if component.is_symlink():
            raise CloseoutContentStoreError("retention publication lock path is a symlink")
    lock_dir.mkdir(parents=True, exist_ok=True)
    descriptor = os.open(lock_dir / (paper + ".lock"), os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "rb") as lock:
        if not stat.S_ISREG(os.fstat(lock.fileno()).st_mode):
            raise CloseoutContentStoreError("retention publication lock must be regular")
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise CloseoutContentStoreError("retention publication is busy; retry from current inputs") from error
        coordinator = RetentionPublication(root, paper, lock)
        _LIVE_PUBLICATIONS.add(coordinator)
        try:
            yield coordinator
        finally:
            _LIVE_PUBLICATIONS.remove(coordinator)


def publish_retention(root: Path, prepared: PreparedRetention, *,
                      publication: RetentionPublication | None = None) -> Path:
    """Atomically select transport, optionally inside the finalizer's live lock."""
    if not isinstance(prepared, PreparedRetention):
        raise CloseoutContentStoreError("invalid prepared retention transport")
    if publication is not None:
        if not isinstance(publication, RetentionPublication):
            raise CloseoutContentStoreError("invalid retention publication coordinator")
        return publication.publish(root, prepared)
    with retention_publication(root, prepared.paper) as coordinator:
        return coordinator.publish(root, prepared)


def _recovery_directory(root: Path, paper: str) -> Path:
    directory = retained_manifest_path(root, paper).parent / "retained_closeout_recovery" / "sha256"
    for component in (directory, directory.parent):
        if component.is_symlink():
            raise CloseoutContentStoreError("retention recovery must not use a symlink")
    return directory


def _write_recovery_record(root: Path, paper: str, record: dict) -> Path:
    payload = canonical_json_bytes(record)
    path = _recovery_directory(root, paper) / (hashlib.sha256(payload).hexdigest() + ".json")
    if not retained_manifest_path(root, paper).parent.parent.is_dir():
        raise CloseoutContentStoreError("retention recovery needs an existing bounded paper folder")
    if path.is_symlink():
        raise CloseoutContentStoreError("retention recovery record is a symlink")
    if path.exists():
        if path.read_bytes() != payload:
            raise CloseoutContentStoreError("retention recovery record has different bytes")
    else:
        _atomic_write(path, payload)
    return path


def _read_recovery_record(root: Path, paper: str, path: Path, *, require_failure: bool = False) -> dict:
    directory = _recovery_directory(root, paper)
    # Compare un-resolved paths before reading: a cache alias must not qualify.
    path = path if path.is_absolute() else root.resolve() / path
    if (path.parent != directory or path.is_symlink() or path.suffix != ".json"
        or not SHA256_RE.fullmatch(path.stem)):
        raise CloseoutContentStoreError("retention recovery record is not a bounded immutable paper record")
    try:
        payload = path.read_bytes()
        record = json.loads(payload)
    except (OSError, ValueError) as error:
        raise CloseoutContentStoreError("retention recovery record is unavailable") from error
    if hashlib.sha256(payload).hexdigest() != path.stem or canonical_json_bytes(record) != payload:
        raise CloseoutContentStoreError("retention recovery record bytes do not match their address")
    common = {"schema", "artifact_kind", "acceptance_credential", "paper", "recorded_utc", "manifest"}
    failure_fields = {"phase", "graph_publication_state", "expected_manifest_sha256", "plan_identity_sha256", "error"}
    result_fields = {"recovery_record", "outcome", "acceptance_reissued", "selected_manifest_sha256", "error"}
    # Early schema-1 result records remain readable. New results include an
    # explicit post-retry pointer observation; no inferred legacy observation.
    if isinstance(record, dict) and "selected_manifest_observation" in record:
        result_fields.add("selected_manifest_observation")
    kind = record.get("artifact_kind") if isinstance(record, dict) else None
    if require_failure and kind != "retained_closeout_recovery":
        raise CloseoutContentStoreError("recovery origin must be the original failure record")
    if (not isinstance(record, dict) or record.get("schema") != 1
        or not isinstance(record.get("schema"), int) or isinstance(record.get("schema"), bool)
        or record.get("acceptance_credential") is not False or record.get("paper") != paper
        or not isinstance(kind, str) or kind not in {"retained_closeout_recovery", "retained_closeout_recovery_result"}
        or set(record) != common | (failure_fields if kind == "retained_closeout_recovery" else result_fields)):
        raise CloseoutContentStoreError("invalid structured retention recovery record")
    try:
        recorded = datetime.fromisoformat(record["recorded_utc"].replace("Z", "+00:00"))
        if recorded.utcoffset().total_seconds() != 0:
            raise ValueError("non-UTC record")
    except (AttributeError, TypeError, ValueError) as error:
        raise CloseoutContentStoreError("invalid retention recovery timestamp") from error
    manifest_ref = record["manifest"]
    manifest = load_closeout_object(root, manifest_ref, expected_kind="retained_closeout_manifest")
    validate_retained_manifest(root, paper, manifest)
    if ".lake" in Path(manifest_ref["path"]).parts:
        raise CloseoutContentStoreError("retention recovery needs a durable candidate")
    diagnostic = record["error"]
    if diagnostic is not None and not _diagnostic(diagnostic):
        raise CloseoutContentStoreError("invalid retention recovery diagnostic")
    if kind == "retained_closeout_recovery":
        states = {"graph_publication_failed": "may_have_written", "retention_install_failed": "returned"}
        basis = record["expected_manifest_sha256"]
        if (not isinstance(record["phase"], str) or record["phase"] not in states
            or record["graph_publication_state"] != states[record["phase"]]
            or diagnostic is None or not _sha256_text(record["plan_identity_sha256"])
            or (basis is not None and not _sha256_text(basis))):
            raise CloseoutContentStoreError("invalid retention recovery failure binding")
    else:
        origin = record["recovery_record"]
        if (not isinstance(origin, dict) or set(origin) != {"path", "sha256", "byte_length"}
            or record["acceptance_reissued"] is not False
            or not isinstance(record["outcome"], str)
            or record["outcome"] not in {"installed", "already_selected", "refused", "publication_error"}):
            raise CloseoutContentStoreError("invalid retention recovery result")
        original_path = root.resolve() / str(origin["path"])
        original = _read_recovery_record(root, paper, original_path, require_failure=True)
        original_bytes = canonical_json_bytes(original)
        if (original["artifact_kind"] != "retained_closeout_recovery" or original["manifest"] != manifest_ref
            or origin["sha256"] != hashlib.sha256(original_bytes).hexdigest()
            or not isinstance(origin["byte_length"], int) or isinstance(origin["byte_length"], bool)
            or origin["byte_length"] != len(original_bytes)
            or ((record["outcome"] in {"refused", "publication_error"}) != (diagnostic is not None))
            or (record["outcome"] in {"installed", "already_selected"} and record["selected_manifest_sha256"] != manifest_ref["sha256"])
            or (record["selected_manifest_sha256"] is not None
                and not _sha256_text(record["selected_manifest_sha256"]))):
            raise CloseoutContentStoreError("retention recovery result differs from its origin")
        if "selected_manifest_observation" in record:
            observation = record["selected_manifest_observation"]
            if (not isinstance(observation, dict) or set(observation) != {"phase", "state", "error"}
                or observation["phase"] != "after_retry" or not isinstance(observation["state"], str)
                or observation["state"] not in {"authenticated", "absent", "unavailable"}
                or ((observation["state"] == "authenticated") != (record["selected_manifest_sha256"] is not None))
                or (observation["state"] == "unavailable" and not _diagnostic(observation["error"]))
                or (observation["state"] != "unavailable" and observation["error"] is not None)):
                raise CloseoutContentStoreError("invalid post-retry manifest observation")
    return record


def record_retention_failure(root: Path, prepared: PreparedRetention, *,
                             plan_identity: str, phase: str, error: Exception) -> Path:
    """Preserve a partial publication and exact repair inputs in paper-owned Git data."""
    states = {"graph_publication_failed": "may_have_written", "retention_install_failed": "returned"}
    basis = prepared.expected_manifest_sha256
    if (not isinstance(phase, str) or phase not in states or not _sha256_text(plan_identity)
        or (basis is not None and not _sha256_text(basis))):
        raise CloseoutContentStoreError("invalid retention failure phase or plan identity")
    manifest_ref = json.loads(prepared.manifest_reference_bytes)
    manifest = load_closeout_object(root, manifest_ref, expected_kind="retained_closeout_manifest")
    validate_retained_manifest(root, prepared.paper, manifest)
    if ".lake" in Path(manifest_ref["path"]).parts:
        raise CloseoutContentStoreError("retention recovery needs a durable candidate")
    record = {"schema": 1, "artifact_kind": "retained_closeout_recovery", "acceptance_credential": False,
              "paper": prepared.paper, "recorded_utc": datetime.now(timezone.utc).isoformat(),
              "phase": phase, "graph_publication_state": states[phase], "manifest": manifest_ref,
              "expected_manifest_sha256": prepared.expected_manifest_sha256, "plan_identity_sha256": plan_identity,
              "error": {"type": type(error).__name__, "message": str(error)}}
    path = _write_recovery_record(root, prepared.paper, record)
    _read_recovery_record(root, prepared.paper, path)
    return path


def _observe_manifest(root: Path, paper: str) -> tuple[str | None, dict]:
    try:
        _, digest = _existing(root, paper)
    except (OSError, ValueError) as error:
        return None, {"phase": "after_retry", "state": "unavailable",
                      "error": {"type": type(error).__name__, "message": str(error)}}
    return digest, {"phase": "after_retry", "state": "authenticated" if digest else "absent", "error": None}


def _persist_recovery_result(root: Path, paper: str, result: dict, origin_path: Path) -> None:
    try:
        _write_recovery_record(root, paper, result)
    except (OSError, ValueError) as error:
        diagnostic = result["error"]
        primary = "" if diagnostic is None else f"; original publication error: {diagnostic['type']}: {diagnostic['message']}"
        raise RetentionRecoveryError(
            f"retention recovery result persistence failed ({result['outcome']}); original recovery record remains available: {error}{primary}",
            phase="recovery_result_persistence_failed", installation_state=result["outcome"], recovery_record=origin_path,
        ) from error


def recover_retention(root: Path, paper: str, record_path: Path) -> Path:
    """Retry only exact transport publication; issue no closeout acceptance."""
    record = _read_recovery_record(root, paper, record_path)
    if record["artifact_kind"] != "retained_closeout_recovery":
        raise CloseoutContentStoreError("recovery needs the original failure record")
    prepared = PreparedRetention(paper, canonical_json_bytes(record["manifest"]), record["expected_manifest_sha256"])
    origin_bytes = canonical_json_bytes(record)
    origin_path = _recovery_directory(root, paper) / (hashlib.sha256(origin_bytes).hexdigest() + ".json")
    result = {"schema": 1, "artifact_kind": "retained_closeout_recovery_result", "acceptance_credential": False,
              "paper": paper, "recorded_utc": datetime.now(timezone.utc).isoformat(), "manifest": record["manifest"],
              "recovery_record": {"path": origin_path.relative_to(root.resolve()).as_posix(),
                                  "sha256": hashlib.sha256(origin_bytes).hexdigest(), "byte_length": len(origin_bytes)},
              "acceptance_reissued": False, "selected_manifest_sha256": None, "error": None}
    with retention_publication(root, paper) as coordinator:
        _, before_sha = _existing(root, paper)
        try:
            path = publish_retention(root, prepared, publication=coordinator)
        except (OSError, RuntimeError, TypeError, ValueError) as error:
            observed_sha, observation = _observe_manifest(root, paper)
            result.update(outcome="refused" if observation["state"] != "unavailable" and observed_sha == before_sha else "publication_error",
                          selected_manifest_sha256=observed_sha, selected_manifest_observation=observation,
                          error={"type": type(error).__name__, "message": str(error)})
            _persist_recovery_result(root, paper, result, origin_path)
            raise
        observed_sha, observation = _observe_manifest(root, paper)
        if observed_sha != record["manifest"]["sha256"]:
            raise RetentionRecoveryError("retention recovery returned but exact candidate selection could not be confirmed",
                    phase="recovery_selection_observation_failed", installation_state="publication_returned",
                    recovery_record=origin_path)
        result.update(outcome="already_selected" if before_sha == record["manifest"]["sha256"] else "installed",
                      selected_manifest_sha256=observed_sha, selected_manifest_observation=observation)
        _persist_recovery_result(root, paper, result, origin_path)
    return path


def retention_checkpoint_paths(root: Path, paper: str) -> list[Path]:
    """Stage exact current/history and failed-candidate objects, never the global store."""
    paths = set(retained_checkpoint_paths(root, paper))
    directory = _recovery_directory(root, paper)
    if directory.exists():
        for path in directory.iterdir():
            record = _read_recovery_record(root, paper, path)
            manifest_ref = record["manifest"]
            manifest = load_closeout_object(root, manifest_ref, expected_kind="retained_closeout_manifest")
            paths.add(root.resolve() / manifest_ref["path"])
            paths.update(root.resolve() / ref["path"] for ref in manifest["objects"])
    return sorted(paths)


def export(root: Path, paper: str, references: list[dict]) -> Path:
    """Preserve the manual first-export contract; successors belong to closeout."""
    prepared = prepare_retention(root, paper, references)
    path = publish_retention(root, prepared)
    manifest = load_closeout_object(root, json.loads(prepared.manifest_reference_bytes), expected_kind="retained_closeout_manifest")
    for ref in manifest["roots"]:
        retained_closeout_reference(root, paper, kind=ref["kind"])
    return path


def prepare_current_pass_retention(current_pass: object) -> PreparedRetention:
    """Consume existing runtime authority solely to retain its exact plan objects."""
    from scripts.current_closeout.pass_capability import validate_current_closeout_pass

    accepted = validate_current_closeout_pass(current_pass)
    plan = accepted.plan_receipt()
    references = []
    for field in ("lean_import_closure_projection", "v11_lean_review_graph", "final_holistic_audit_surface"):
        reference = plan.get(field)
        if not isinstance(reference, dict) or reference.get("kind") != field:
            raise CloseoutContentStoreError("current closeout plan lacks exact retained " + field)
        references.append(reference)
    return prepare_retention(accepted.repository_root, accepted.paper, references, allow_successor=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--paper", required=True)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--references", type=Path,
                        help="JSON list of exact content-store root references")
    action.add_argument("--recover-record", type=Path,
                        help="paper-owned failure record; retry transport only, without accepting a paper")
    args = parser.parse_args()
    args.root = args.root.resolve()
    path = (recover_retention(args.root, args.paper, args.recover_record) if args.recover_record
            else export(args.root, args.paper, json.loads(args.references.read_text())))
    print(path.relative_to(args.root))
    print("Checkpoint the paper's retention/recovery records and the exact object paths returned by retention_checkpoint_paths(root, paper). The paper-only checkpoint does not include the shared objects automatically.")


if __name__ == "__main__":
    main()

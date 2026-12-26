#!/usr/bin/env python3
"""Content-pinned source regions and one appendix-aware review-scope selector.

The source inventory, rather than section titles, Lean names, or proof imports,
owns main-text/appendix classification.  This module materializes and validates
one complete line partition of the canonical text source, assigns every source
inventory entry to a region, and exposes the projections used by terminal
review.  It grants no source-to-Lean judgment and never parses Lean source.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Iterable, Mapping
from pathlib import Path, PurePosixPath
from typing import Any

from scripts.source_artifact_companion import (
    resolve_paper_source_artifact_path,
    semantic_review_source_identity,
)

from scripts.formalization_protocol import (
    CLOSEOUT_REVIEW_POLICY_FIELD,
    CLOSEOUT_REPEAT_SCOPE_ALL_SELECTED,
    CLOSEOUT_REPEAT_SCOPE_MAIN_PRIMARY,
    CLOSEOUT_SOURCE_SCOPE_ALL_PROSE,
    CLOSEOUT_SOURCE_SCOPE_MAIN_NAMED_THEORY,
    FormalizationProtocolError,
    ResolvedCloseoutReviewPolicy,
    explicit_closeout_review_policy_from_source_map,
)
from scripts.source_coverage_scope import (
    DEEP_PAPER_WITH_ALL_PROSE_CLAIMS,
    USER_APPROVED_SCOPE_EXCLUSION_KEY,
    current_canonical_text_source,
    source_coverage_mode_from_map,
    source_item_is_named_theoretical_statement,
    source_named_result_environment_kinds_from_map,
    source_prose_definition_presentation_sha256,
)
from scripts.source_review_input import (
    SourceReviewInputError,
    canonical_source_anchor_evidence,
)
from scripts.source_named_result_index import (
    extract_named_result_presentations,
    review_candidate_visible_kind,
    source_presentation_reconciliation_errors,
)


SOURCE_REGION_PARTITION_FIELD = "source_region_partition"
SOURCE_REGION_PARTITION_SCHEMA = 2
SUPPORTED_SOURCE_REGION_PARTITION_SCHEMAS = frozenset({1, 2, 3, 4, 5, 6, 7})
# Storage representation is separate from the unchanged review-content identity.
SOURCE_REGION_PROJECTION_SCHEMA = 1
SOURCE_REGION_KINDS = frozenset({"main_text", "appendix", "supplement"})
# Artifact spans do not belong to the paper inventory. Earlier storage schemas
# retain their exact kind set; schemas 4-6 represent these physical spans.
SOURCE_ARTIFACT_ONLY_REGION_KINDS = frozenset({"archive_front_matter", "neighboring_work"})
SOURCE_PRIMARY_REGION_KIND = "main_text"
SOURCE_ITEM_REGIONS_FIELD = "source_item_regions"
SOURCE_ITEM_PRESENTATION_REGIONS_FIELD = "source_item_presentation_regions"
SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD = "source_item_presentation_origins"
SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD = "source_item_noncanonical_presentations"
SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD = "source_item_primary_locations"
CANDIDATE_PRESENTATION_REGIONS_FIELD = "candidate_presentation_regions"
CANDIDATE_PRESENTATION_ORIGINS_FIELD = "candidate_presentation_origins"
PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD = (
    "prose_definition_presentation_regions"
)
PROMOTED_SOURCE_ITEMS_FIELD = "promoted_source_items"
_ISO_LIKE_UTC_TIMESTAMP_RE = re.compile(
    r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z$"
)
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


class SourceReviewScopeError(ValueError):
    """The chosen source partition or appendix classification is invalid."""


def source_region_input_paths(
    folder: Path, source_map: Mapping[str, object], *, repository_root: Path
) -> tuple[Path, ...]:
    """Enumerate the complete explicit source-owner roster without reading bytes.

    The shared source resolver treats an override as a complete bundle. Include
    archive and scanned-companion provenance, not just the canonical text.
    This uses descriptors; the existing owners still validate their meaning
    and hashes. Archive member paths identify content inside the archive and
    therefore are not extra filesystem inputs.
    """
    raw_paths = [source_map.get("source_artifact_path")]
    archive = source_map.get("source_archive_surface")
    if archive is not None:
        if not isinstance(archive, Mapping) or not isinstance(archive.get("archive"), Mapping):
            raise SourceReviewScopeError("source archive descriptor is malformed")
        raw_paths.append(archive["archive"].get("path"))
    companion = source_map.get("source_text_companion")
    if companion is not None:
        if not isinstance(companion, Mapping):
            raise SourceReviewScopeError("source companion descriptor is malformed")
        for role in ("canonical_text", "visual_primary_scan", "transcript_input_scan", "semantic_review_transcription"):
            descriptor = companion.get(role)
            if descriptor is not None:
                if not isinstance(descriptor, Mapping):
                    raise SourceReviewScopeError(f"source companion {role} is malformed")
                raw_paths.append(descriptor.get("path"))
    review = source_map.get("source_named_result_inventory_review")
    partition = review.get(SOURCE_REGION_PARTITION_FIELD) if isinstance(review, Mapping) else None
    if isinstance(partition, Mapping) and partition.get("schema") == 7:
        noncanonical = partition.get(SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD)
        if not isinstance(noncanonical, Mapping):
            raise SourceReviewScopeError("noncanonical presentation descriptors are malformed")
        for indexed in noncanonical.values():
            if not isinstance(indexed, Mapping):
                raise SourceReviewScopeError("noncanonical presentation indexes are malformed")
            for row in indexed.values():
                if not isinstance(row, Mapping) or not isinstance(row.get("retained_anchor"), Mapping):
                    raise SourceReviewScopeError("noncanonical presentation anchor is malformed")
                raw_paths.append(row["retained_anchor"].get("path"))
    paths = set()
    for raw_path in raw_paths:
        lexical = (repository_root if str(raw_path).startswith("papers/") else folder) / str(raw_path)
        if any(parent.is_symlink() for parent in (lexical, *lexical.parents)):
            raise SourceReviewScopeError("source region inputs must not traverse symlinks")
        path, error = resolve_paper_source_artifact_path(
            folder, raw_path, repository_root=repository_root)
        if path is None or ".lake" in path.parts:
            raise SourceReviewScopeError(error or "source region inputs must be outside .lake")
        paths.add(path)
    from scripts import source_edition_metadata as editions
    if editions.has_claim_versions(source_map):
        paths.update(editions.input_paths(folder, source_map))
    return tuple(sorted(paths))


def source_region_file_snapshot(
    folder: Path, source_map: Mapping[str, object], *, repository_root: Path
) -> dict[Path, bytes | None]:
    """Capture every explicit source-owner input before placement validation."""
    captured = {}
    for path in source_region_input_paths(folder, source_map, repository_root=repository_root):
        try:
            captured[path] = path.read_bytes()
        except FileNotFoundError:
            captured[path] = None
    return captured


def _nonempty(value: object, *, label: str) -> str:
    text = str(value or "").strip()
    if not text:
        raise SourceReviewScopeError(f"{label} is required")
    return text


def _normalized_path(value: object) -> str:
    text = str(value or "").replace("\\", "/").strip()
    while text.startswith("./"):
        text = text[2:]
    path = PurePosixPath(text)
    if (
        not text
        or path.is_absolute()
        or any(part in {"", ".", ".."} for part in path.parts)
    ):
        return ""
    return path.as_posix()


def _paper_local_path(folder: Path, value: object) -> Path | None:
    text = _normalized_path(value)
    if not text:
        return None
    paper_root = folder.resolve()
    repository_root = paper_root.parents[1]
    raw = Path(text)
    candidates = {
        (paper_root / raw).resolve(),
        (repository_root / raw).resolve(),
    }
    valid = sorted(
        {
            candidate
            for candidate in candidates
            if candidate.is_relative_to(paper_root) and candidate.is_file()
        },
        key=lambda path: path.as_posix(),
    )
    return valid[0] if len(valid) == 1 else None


def _canonical_anchor(
    folder: Path,
    locator: object,
    *,
    canonical_source_path: str,
) -> dict[str, Any]:
    try:
        anchors = canonical_source_anchor_evidence(
            folder, _nonempty(locator, label="source region source_locator")
        )
    except SourceReviewInputError as exc:
        raise SourceReviewScopeError(str(exc)) from exc
    if len(anchors) != 1:
        raise SourceReviewScopeError(
            "each source region source_locator must identify exactly one source slice"
        )
    anchor = dict(anchors[0])
    if _paper_local_path(folder, anchor.get("path")) != _paper_local_path(
        folder, canonical_source_path
    ):
        raise SourceReviewScopeError(
            "every source region must belong to the canonical text source"
        )
    anchor["path"] = canonical_source_path
    return anchor


def _region_for_line(
    regions: Iterable[Mapping[str, Any]], line_start: int, line_end: int
) -> str:
    matches = [
        str(region["id"])
        for region in regions
        if int(region["source_anchor"]["line_start"]) <= line_start
        and line_end <= int(region["source_anchor"]["line_end"])
    ]
    return matches[0] if len(matches) == 1 else ""


def _anchor_region_ids(
    folder: Path,
    anchors: object,
    *,
    canonical_source_path: str,
    source_text: str,
    regions: list[Mapping[str, Any]],
) -> set[str]:
    if not isinstance(anchors, list):
        return set()
    canonical_file, _error = resolve_paper_source_artifact_path(
        folder, canonical_source_path, repository_root=folder.resolve().parents[1]
    )
    if canonical_file is None:
        return set()
    result: set[str] = set()
    for raw in anchors:
        if not isinstance(raw, Mapping):
            return set()
        anchor_file, _error = resolve_paper_source_artifact_path(
            folder, raw.get("path"), repository_root=folder.resolve().parents[1]
        )
        if anchor_file != canonical_file:
            return set()
        line_start = raw.get("line_start")
        line_end = raw.get("line_end")
        quote = raw.get("quoted_text")
        quote_digest = str(raw.get("quoted_text_sha256") or "").strip().lower()
        if (
            not isinstance(line_start, int)
            or isinstance(line_start, bool)
            or not isinstance(line_end, int)
            or isinstance(line_end, bool)
            or not isinstance(quote, str)
            or not quote
            or not _SHA256_RE.fullmatch(quote_digest)
            or hashlib.sha256(
                quote.replace("\r\n", "\n").replace("\r", "\n").encode("utf-8")
            ).hexdigest()
            != quote_digest
        ):
            return set()
        lines = source_text.split("\n")
        if source_text.endswith("\n"):
            lines.pop()
        if (
            line_start < 1
            or line_end < line_start
            or line_end > len(lines)
            or quote.replace("\r\n", "\n").replace("\r", "\n")
            != "\n".join(lines[line_start - 1 : line_end])
        ):
            return set()
        region_id = _region_for_line(regions, line_start, line_end)
        if not region_id:
            return set()
        result.add(region_id)
    return result


def _exact_assignment(
    value: object,
    *,
    expected_ids: set[str],
    region_ids: set[str],
    label: str,
    nullable_ids: frozenset[str] = frozenset(),
) -> dict[str, str | None]:
    if not isinstance(value, Mapping):
        raise SourceReviewScopeError(f"source region partition {label} must be an object")
    result: dict[str, str] = {}
    for raw_id, raw_region in value.items():
        if isinstance(raw_id, str) and raw_id in nullable_ids and raw_region is None:
            result[raw_id] = None
            continue
        if (
            not isinstance(raw_id, str) or not raw_id or raw_id != raw_id.strip()
            or not isinstance(raw_region, str) or not raw_region
            or raw_region != raw_region.strip()
        ):
            raise SourceReviewScopeError(f"{label} entries must use nonempty canonical string ids")
        entry_id = _nonempty(raw_id, label=f"{label} entry id")
        region_id = _nonempty(raw_region, label=f"{label}.{entry_id}")
        if entry_id in result:
            raise SourceReviewScopeError(
                f"source region partition {label} repeats {entry_id!r}"
            )
        if region_id not in region_ids:
            raise SourceReviewScopeError(
                f"source region partition {label}.{entry_id} names an unknown region"
            )
        result[entry_id] = region_id
    if set(result) != expected_ids:
        missing = sorted(expected_ids - set(result))
        unknown = sorted(set(result) - expected_ids)
        raise SourceReviewScopeError(
            f"source region partition {label} is not exhaustive "
            f"(missing={missing}, unknown={unknown})"
        )
    return dict(sorted(result.items()))


def _scope_approval(value: object, *, label: str) -> dict[str, object]:
    if not isinstance(value, Mapping) or set(value) != {
        "schema",
        "approval_kind",
        "approval_reference",
        "approved_at",
    }:
        raise SourceReviewScopeError(f"{label}.approval fields are malformed")
    if value.get("schema") != 1 or value.get("approval_kind") != (
        "explicit_user_instruction"
    ):
        raise SourceReviewScopeError(
            f"{label}.approval must record schema 1 explicit_user_instruction"
        )
    reference = _nonempty(
        value.get("approval_reference"), label=f"{label}.approval_reference"
    )
    if len(reference) < 20:
        raise SourceReviewScopeError(
            f"{label}.approval_reference must be substantive"
        )
    approved_at = _nonempty(value.get("approved_at"), label=f"{label}.approved_at")
    if not _ISO_LIKE_UTC_TIMESTAMP_RE.fullmatch(approved_at):
        raise SourceReviewScopeError(
            f"{label}.approved_at must be an ISO-like UTC timestamp"
        )
    return {
        "schema": 1,
        "approval_kind": "explicit_user_instruction",
        "approval_reference": reference,
        "approved_at": approved_at,
    }


def _presentation_assignments(
    value: object, *, items: Mapping[str, Any], region_ids: set[str],
    primary_regions: Mapping[str, str],
    noncanonical: Mapping[str, Mapping[str, Any]] | None = None,
) -> dict[str, dict[str, str]]:
    """Bind each existing anchor index and an explicit primary item region."""
    if not isinstance(value, Mapping) or set(value) != set(items):
        raise SourceReviewScopeError("source item presentation regions are not exhaustive")
    result = {}
    for item_id, item in items.items():
        anchors = item.get("source_anchor_evidence")
        if not isinstance(anchors, list) or not anchors:
            raise SourceReviewScopeError("source item presentations require nonempty retained anchors")
        assigned = _exact_assignment(
            value[item_id], expected_ids={str(i) for i in range(len(anchors))},
            region_ids=region_ids, label=f"source item {item_id!r} presentation regions",
            nullable_ids=frozenset((noncanonical or {}).get(item_id, {})),
        )
        unknown = set((noncanonical or {}).get(item_id, {}))
        if any(assigned[index] is not None for index in unknown):
            raise SourceReviewScopeError("noncanonical presentations must have unknown primary-paper regions")
        known_regions = {region for region in assigned.values() if region is not None}
        if (known_regions and primary_regions.get(item_id) not in known_regions
                or not known_regions and primary_regions.get(item_id) is not None):
            raise SourceReviewScopeError("primary source item region has no assigned presentation")
        result[item_id] = assigned
    return dict(sorted(result.items()))


def _item_placement_errors(
    folder: Path, items: Mapping[str, Any], primary_regions: Mapping[str, str],
    presentation_regions: Mapping[str, Mapping[str, str]] | None, *,
    source_path: str, source_text: str, regions: list[Mapping[str, Any]],
    origins: Mapping[str, Mapping[str, Any]] | None = None,
    noncanonical: Mapping[str, Mapping[str, Any]] | None = None,
) -> list[str]:
    errors = []
    for item_id, region_id in primary_regions.items():
        anchors = items[item_id].get("source_anchor_evidence")
        def placement_anchor(index: str) -> Any:
            origin = (origins or {}).get(item_id, {}).get(index)
            if origin is None:
                return anchors[int(index)]
            anchor = dict(origin["canonical_anchor"])
            anchor["quoted_text"] = "\n".join(source_text.split("\n")[
                anchor["line_start"] - 1:anchor["line_end"]])
            return anchor
        if presentation_regions is None:
            groups = [(anchors, region_id)]
        else:
            groups = [([placement_anchor(index)], assigned)
                      for index, assigned in presentation_regions[item_id].items()
                      if index not in (noncanonical or {}).get(item_id, {})]
        for group, assigned in groups:
            if _anchor_region_ids(
                folder, group, canonical_source_path=source_path,
                source_text=source_text, regions=regions,
            ) != {assigned}:
                errors.append(
                    f"source item {item_id!r} presentation does not lie wholly inside assigned region {assigned!r}"
                )
    return errors


def _compact_anchor(anchor: Mapping[str, Any]) -> dict[str, Any]:
    return {key: anchor.get(key) for key in
            ("path", "line_start", "line_end", "quoted_text_sha256")}


def _noncanonical_structure_errors(items: Mapping[str, Any], value: object,
                                   canonical_path: str) -> list[str]:
    """Check retained coordinates only; current owner checks artifact identity."""
    if not isinstance(value, Mapping):
        return ["noncanonical presentations must be an object"]
    errors = []
    for item_id, indexed in value.items():
        if item_id not in items or not isinstance(indexed, Mapping) or not indexed:
            errors.append("noncanonical presentations name an unknown item or malformed indexes")
            continue
        anchors = items[item_id].get("source_anchor_evidence")
        for index, row in indexed.items():
            if (not isinstance(anchors, list) or not isinstance(index, str)
                    or index not in {str(i) for i in range(len(anchors))}):
                errors.append("noncanonical presentation names an unknown anchor index")
                continue
            if not isinstance(row, Mapping) or set(row) != {
                    "basis", "retained_anchor", "source_artifact_sha256",
                    "origin_domain", "primary_paper_placement_state"}:
                errors.append("noncanonical presentation fields are malformed")
                continue
            anchor = row["retained_anchor"]
            if (row["basis"] != "retained_noncanonical_excerpt"
                    or row["origin_domain"] != "outside_canonical_source_artifact"
                    or row["primary_paper_placement_state"] != "not_established"
                    or not isinstance(row["source_artifact_sha256"], str)
                    or not _SHA256_RE.fullmatch(row["source_artifact_sha256"])):
                errors.append("noncanonical presentation identity/state is malformed")
            if (not isinstance(anchor, Mapping) or set(anchor) != {
                    "path", "line_start", "line_end", "quoted_text_sha256"}
                    or not isinstance(anchors[int(index)], Mapping)
                    or anchor != _compact_anchor(anchors[int(index)])
                    or not _normalized_path(anchor.get("path"))
                    or _normalized_path(anchor.get("path")) == canonical_path
                    or ".lake" in PurePosixPath(str(anchor.get("path"))).parts
                    or type(anchor.get("line_start")) is not int
                    or type(anchor.get("line_end")) is not int
                    or anchor["line_start"] < 1 or anchor["line_end"] < anchor["line_start"]
                    or not isinstance(anchor.get("quoted_text_sha256"), str)
                    or not _SHA256_RE.fullmatch(anchor["quoted_text_sha256"])):
                errors.append("noncanonical presentation does not pin a valid retained foreign excerpt")
    return errors


def _noncanonical_presentations(
    folder: Path, source_map: Mapping[str, Any], value: object, *, source_path: str,
    materialized: bool, origins: Mapping[str, Mapping[str, Any]] | None = None,
    file_bytes_override: Mapping[Path, bytes | None] | None = None,
) -> dict[str, dict[str, Any]]:
    """Pin foreign bytes without asserting source equivalence or paper placement."""
    root = folder.resolve().parents[1]
    canonical, error = resolve_paper_source_artifact_path(folder, source_path, repository_root=root)
    if canonical is None:
        raise SourceReviewScopeError(error)
    expected, paths = {}, {}
    for item_id, item in source_map["items"].items():
        anchors = item.get("source_anchor_evidence")
        if not isinstance(anchors, list) or not anchors:
            raise SourceReviewScopeError("noncanonical presentations require retained anchors")
        for index, anchor in enumerate(anchors):
            if not isinstance(anchor, Mapping) or not _normalized_path(anchor.get("path")):
                raise SourceReviewScopeError("noncanonical presentation path is malformed")
            path, error = resolve_paper_source_artifact_path(folder, anchor["path"], repository_root=root)
            if path is None or ".lake" in path.parts:
                raise SourceReviewScopeError(error or "noncanonical source must be outside .lake")
            if path != canonical and str(index) not in (origins or {}).get(item_id, {}):
                expected.setdefault(item_id, set()).add(str(index))
                paths[item_id, str(index)] = path
    if not isinstance(value, Mapping) or set(value) != set(expected):
        raise SourceReviewScopeError("noncanonical presentations must exactly cover unlocated foreign excerpts")
    result = {}
    for item_id, indexes in expected.items():
        indexed = value[item_id]
        if not isinstance(indexed, Mapping) or set(indexed) != indexes:
            raise SourceReviewScopeError("noncanonical presentation indexes are not exhaustive")
        result[item_id] = {}
        for index in sorted(indexes):
            entry = indexed[index]
            if not materialized and (not isinstance(entry, Mapping) or entry != {"basis": "retained_noncanonical_excerpt"}):
                raise SourceReviewScopeError("noncanonical presentation plan accepts only retained_noncanonical_excerpt basis")
            path = paths[item_id, index]
            try:
                raw = path.read_bytes() if file_bytes_override is None else file_bytes_override[path]
                if not isinstance(raw, bytes):
                    raise ValueError("source artifact missing")
                text = raw.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
            except (OSError, KeyError, UnicodeDecodeError, ValueError) as exc:
                raise SourceReviewScopeError("noncanonical source bytes unavailable in current input bundle") from exc
            anchor = source_map["items"][item_id]["source_anchor_evidence"][int(index)]
            lines = text.split("\n")
            if text.endswith("\n"):
                lines.pop()
            spans = [{"id": "foreign", "source_anchor": {"line_start": 1, "line_end": len(lines)}}]
            if _anchor_region_ids(folder, [anchor], canonical_source_path=anchor["path"],
                                  source_text=text, regions=spans) != {"foreign"}:
                raise SourceReviewScopeError("noncanonical presentation is not an exact current retained slice")
            row = {"basis": "retained_noncanonical_excerpt", "retained_anchor": _compact_anchor(anchor),
                   "source_artifact_sha256": hashlib.sha256(raw).hexdigest(),
                   "origin_domain": "outside_canonical_source_artifact",
                   "primary_paper_placement_state": "not_established"}
            if materialized and entry != row:
                raise SourceReviewScopeError("noncanonical presentation binding is stale")
            result[item_id][index] = row
    return dict(sorted(result.items()))


def _primary_location_structure_errors(items, value, primary_regions, presentation_regions):
    if not isinstance(value, Mapping) or set(value) != set(items):
        return ["primary source locations must exactly cover source items"]
    errors = []
    for sid, row in value.items():
        if not isinstance(row, Mapping):
            errors.append("primary source location must be an object")
            continue
        basis = row.get("basis")
        if basis == "native_statement_heading":
            if set(row) != {"basis", "statement_anchor_index", "statement_anchor", "statement_region_id"}:
                errors.append("native primary statement location fields are malformed")
                continue
            index, anchor = row["statement_anchor_index"], row["statement_anchor"]
            assigned = presentation_regions.get(sid, {})
            if (not isinstance(index, str) or index not in assigned or assigned[index] is None
                    or row["statement_region_id"] != assigned.get(index)
                    or row["statement_region_id"] != primary_regions.get(sid)):
                errors.append("primary source region must equal its statement presentation region")
            if (not isinstance(anchor, Mapping) or set(anchor) != {"path", "line_start", "line_end", "quoted_text_sha256"}
                    or not _normalized_path(anchor.get("path"))
                    or type(anchor.get("line_start")) is not int or type(anchor.get("line_end")) is not int
                    or anchor["line_start"] < 1 or anchor["line_end"] < anchor["line_start"]
                    or not isinstance(anchor.get("quoted_text_sha256"), str)
                    or not _SHA256_RE.fullmatch(anchor["quoted_text_sha256"])):
                errors.append("primary statement anchor is malformed")
        elif basis in {"retained_presentation_only", "primary_paper_placement_not_established"}:
            if set(row) != {"basis"} or ((primary_regions.get(sid) is None)
                    != (basis == "primary_paper_placement_not_established")):
                errors.append("primary location basis disagrees with its physical placement")
        else:
            errors.append("unsupported primary source location basis")
    return errors


def _primary_locations(source_map, value, *, source_path, source_text, source_format,
                       primary_regions, presentation_regions, origins, materialized):
    """Authenticate statement locations; a proof/support primary is a different fact."""
    items = source_map["items"]
    if not isinstance(value, Mapping) or set(value) != set(items):
        raise SourceReviewScopeError("primary source locations must exactly cover source items")
    native = extract_named_result_presentations(source_text, source_format=source_format,
                                               source_path=source_path)
    lines = source_text.split("\n")
    result = {}
    for sid, item in items.items():
        candidates = {}
        for index, assigned in presentation_regions[sid].items():
            if assigned is None:
                continue
            origin = (origins or {}).get(sid, {}).get(index)
            anchor = origin["canonical_anchor"] if origin else item["source_anchor_evidence"][int(index)]
            matches = [p for p in native if p.kind == item.get("source_kind")
                and p.line_start == anchor["line_start"]]
            if len(matches) == 1:
                candidates[index] = matches[0]
        entry = value[sid]
        if candidates and isinstance(entry, Mapping) and entry.get("basis") == "native_statement_heading":
            fields = {"basis", "statement_anchor_index", "statement_anchor", "statement_region_id"} if materialized else {"basis", "statement_anchor_index"}
            if (not isinstance(entry, Mapping) or set(entry) != fields
                    or entry.get("basis") != "native_statement_heading"
                    or not isinstance(entry.get("statement_anchor_index"), str)
                    or entry["statement_anchor_index"] not in candidates):
                raise SourceReviewScopeError("primary result location requires an explicit native statement anchor index")
            index = entry["statement_anchor_index"]
            statement = candidates[index]
            region_id = presentation_regions[sid][index]
            if primary_regions[sid] != region_id:
                raise SourceReviewScopeError("primary source region must follow its statement, not another proof/support presentation")
            quote = lines[statement.line_start-1]
            row = {"basis": "native_statement_heading", "statement_anchor_index": index,
                "statement_anchor": {"path": source_path, "line_start": statement.line_start,
                    "line_end": statement.line_start, "quoted_text_sha256": hashlib.sha256(quote.encode()).hexdigest()},
                "statement_region_id": region_id}
        else:
            row = {"basis": "primary_paper_placement_not_established" if primary_regions[sid] is None
                   else "retained_presentation_only"}
        if (materialized or row["basis"] != "native_statement_heading") and entry != row:
            raise SourceReviewScopeError("primary source location basis is absent, stale or misattributes a support passage")
        result[sid] = row
    return dict(sorted(result.items()))


def _unlocated_named_statement_ids(source_map, partition, edition_statement_ids=()):
    if partition.get("schema") != 7:
        return []
    return [sid for sid, item in source_map["items"].items()
        if sid not in edition_statement_ids
        and item.get("source_kind") in {"theorem", "lemma", "proposition", "corollary", "claim"}
        and source_item_is_named_theoretical_statement(item,
            declared_environment_kinds=source_named_result_environment_kinds_from_map(source_map))
        and partition[SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD][sid]["basis"] != "native_statement_heading"]


def _edition_statement_ids(folder, source_map, *, file_bytes_override=None):
    """Locate named statements in authenticated claim editions, not proofs.

    Their placement in the primary paper remains unknown. The bounded exact
    statement excerpt must itself begin at a native result heading.
    """
    from scripts import source_edition_metadata as editions
    if not editions.has_claim_versions(source_map):
        return set()
    editions.validate(folder, source_map, file_bytes_override=file_bytes_override)
    result = set()
    for sid, item in source_map['items'].items():
        if editions.CLAIM_BINDING_FIELD not in item or item.get('source_kind') not in {
                'theorem', 'lemma', 'proposition', 'corollary', 'claim'}:
            continue
        native = [presentation for anchor in item['source_anchor_evidence']
            for presentation in extract_named_result_presentations(anchor['quoted_text'], source_path=anchor['path'])]
        if len(native) > 1:
            raise SourceReviewScopeError(f'items.{sid}: edition statement anchors include multiple native result headings')
        if len(native) != 1 or native[0].kind != item['source_kind'] or native[0].line_start != 1:
            raise SourceReviewScopeError(f'items.{sid}: edition claim needs a native statement heading anchor')
        result.add(sid)
    return result


def _presentation_origins(
    folder: Path, source_map: Mapping[str, Any], value: object, *,
    source_path: str, source_text: str, regions: list[Mapping[str, Any]],
    materialized: bool,
    file_bytes_override: Mapping[Path, bytes | None] | None = None,
    excluded_indexes: Mapping[str, Mapping[str, Any]] | None = None,
) -> dict[str, dict[str, Any]]:
    """Pin existing single-excerpt transcription origins, without judging math.

    Only this map's registered semantic transcription can use an origin. Its
    sole excerpt must match its own native reconciliation presentation or a
    unique equation tag on both pinned artifacts. A locator alone cannot bind
    an origin. Multiple excerpt origins need a future explicit owner;
    a theorem's location must not silently locate all its proof excerpts.
    current_canonical_text_source has already validated all companion inputs.
    """
    canonical_file, _ = resolve_paper_source_artifact_path(
        folder, source_path, repository_root=folder.resolve().parents[1])
    expected = {}
    for item_id, item in source_map["items"].items():
        anchors = item.get("source_anchor_evidence")
        if not isinstance(anchors, list) or not anchors:
            raise SourceReviewScopeError("presentation origins require retained anchors")
        for index, anchor in enumerate(anchors):
            if str(index) in (excluded_indexes or {}).get(item_id, {}):
                continue
            path, _ = resolve_paper_source_artifact_path(
                folder, anchor.get("path") if isinstance(anchor, Mapping) else None,
                repository_root=folder.resolve().parents[1])
            if path is None or path != canonical_file:
                if len(anchors) != 1:
                    raise SourceReviewScopeError("transcription origins require exactly one retained item excerpt")
                expected[item_id] = {str(index)}
    if not isinstance(value, Mapping) or set(value) != set(expected) or not expected:
        raise SourceReviewScopeError("presentation origins must exactly cover noncanonical item excerpts")
    semantic_path, semantic_digest = semantic_review_source_identity(source_map)
    semantic_file, _ = resolve_paper_source_artifact_path(
        folder, semantic_path, repository_root=folder.resolve().parents[1])
    if semantic_file is None or semantic_file == canonical_file:
        raise SourceReviewScopeError("presentation origins require a registered semantic transcription")
    try:
        raw = (semantic_file.read_bytes() if file_bytes_override is None
               else file_bytes_override[semantic_file])
        if not isinstance(raw, bytes) or hashlib.sha256(raw).hexdigest() != semantic_digest:
            raise ValueError("transcription digest does not match")
        semantic_text = raw.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
    except (OSError, KeyError, UnicodeDecodeError, ValueError) as exc:
        raise SourceReviewScopeError("semantic transcription is absent or stale") from exc
    semantic_region = [{"id": "transcription", "source_anchor": {
        "line_start": 1, "line_end": len(semantic_text.split("\n"))}}]
    lines = source_text.split("\n")
    if source_text.endswith("\n"):
        lines.pop()
    result = {}
    canonical_presentations = extract_named_result_presentations(source_text,
        source_path=source_path,
        source_format="tex" if Path(source_path).suffix == ".tex" else "text")
    for item_id, indexes in expected.items():
        assigned = value[item_id]
        if not isinstance(assigned, Mapping) or set(assigned) != indexes:
            raise SourceReviewScopeError("presentation origin indexes are not exhaustive")
        item = source_map["items"][item_id]
        rows = {}
        for index in indexes:
            entry = assigned[index]
            fields = {"basis", "presentation_kind", "presentation_label", "semantic_anchor", "canonical_anchor"} if materialized else {"basis"}
            if not isinstance(entry, Mapping) or set(entry) != fields:
                raise SourceReviewScopeError("presentation origin fields are malformed")
            semantic_anchor = item["source_anchor_evidence"][int(index)]
            if _anchor_region_ids(folder, [semantic_anchor],
                    canonical_source_path=semantic_path, source_text=semantic_text,
                    regions=semantic_region) != {"transcription"}:
                raise SourceReviewScopeError("presentation origin excerpt is not an exact registered transcription slice")
            basis = entry["basis"]
            if basis == "reconciliation_core_anchor":
                reconciliation = item.get("source_presentation_reconciliation")
                origin = reconciliation.get("core_anchor") if isinstance(reconciliation, Mapping) else None
                native_errors = source_presentation_reconciliation_errors(item,
                    canonical_presentations, source_text=source_text, source_path=source_path)
                if not isinstance(reconciliation, Mapping) or native_errors:
                    raise SourceReviewScopeError("origin native presentation reconciliation is absent or invalid")
                kind, label = reconciliation.get("presentation_kind"), reconciliation.get("presentation_label")
                semantic_presentations = extract_named_result_presentations(
                    semantic_anchor["quoted_text"], source_format="text", source_path=semantic_path)
                if (item.get("source_kind") != kind or len(semantic_presentations) != 1
                    or semantic_presentations[0].line_start != 1
                    or (semantic_presentations[0].kind, semantic_presentations[0].label) != (kind, label)):
                    raise SourceReviewScopeError("origin presentation identity differs from its retained transcription excerpt")
            elif basis == "unique_equation_tag":
                # Accept an exact single existing locator, never newly authored
                # prose, a guessed heading, or a locator from another item.
                locator = item.get("source_location")
                match = (re.fullmatch(r"([^\s:]+):([1-9][0-9]*)(?:-([1-9][0-9]*))?", locator)
                         if isinstance(locator, str) else None)
                if match is None:
                    raise SourceReviewScopeError("origin source_location must be one exact retained locator")
                path, start, end = match.group(1), int(match.group(2)), int(match.group(3) or match.group(2))
                if end < start or end > len(lines):
                    raise SourceReviewScopeError("origin source_location is outside canonical text")
                quote = "\n".join(lines[start - 1:end])
                semantic_tags = re.findall(r"\\tag\{([1-9][0-9]*)\}", semantic_anchor["quoted_text"])
                canonical_tags = re.findall(r"\(([1-9][0-9]*)\)[ \t]*(?:\n|$)", quote)
                if (item.get("source_kind") != "equation" or len(semantic_tags) != 1
                    or canonical_tags != semantic_tags):
                    raise SourceReviewScopeError("origin requires the same explicit equation tag in both slices")
                kind, label = "equation", semantic_tags[0]
                if (len(re.findall(r"\\tag\{" + re.escape(label) + r"\}", semantic_text)) != 1
                    or len(re.findall(r"\(" + re.escape(label) + r"\)[ \t]*(?:\n|$)", source_text)) != 1):
                    raise SourceReviewScopeError("origin equation tag must be unique in both complete artifacts")
                origin = {"path": path, "line_start": start, "line_end": end,
                    "quoted_text": quote, "quoted_text_sha256": hashlib.sha256(quote.encode()).hexdigest()}
            else:
                raise SourceReviewScopeError("unsupported presentation origin basis")
            if not _anchor_region_ids(folder, [origin], canonical_source_path=source_path,
                    source_text=source_text, regions=regions):
                raise SourceReviewScopeError("presentation origin is not an exact canonical source slice in one region")
            # Validate full retained core first, then store just its coordinates.
            compact = _compact_anchor(origin)
            compact["path"] = source_path
            row = {"basis": basis, "presentation_kind": kind, "presentation_label": label,
                "semantic_anchor": _compact_anchor(semantic_anchor),
                "canonical_anchor": compact}
            if materialized and entry != row:
                raise SourceReviewScopeError("presentation origin binding is stale")
            rows[index] = row
        result[item_id] = rows
    return dict(sorted(result.items()))


def _candidate_presentation_origins(
    folder: Path, candidates: Mapping[str, Mapping[str, Any]], value: object, *,
    source_path: str, source_text: str, source_format: str,
    regions: list[Mapping[str, Any]], materialized: bool,
) -> dict[str, dict[str, Any]]:
    """Separate an extracted deep-only heading from its full context excerpt.

    Schemas 1-5 keep whole-excerpt scalar assignments. Schema 6 uses this
    explicit exception only for exact canonical excerpts spanning several
    paper regions. No newly authored locator chooses a heading: its first
    line, full native presentation span, visible kind and label must match
    the retained candidate. Holistic and selected-theory candidates cannot
    acquire a heading through this physical-placement owner.
    """
    lines = source_text.split("\n")
    if source_text.endswith("\n"):
        lines.pop()
    whole = [{"id": "canonical", "source_anchor": {
        "line_start": 1, "line_end": len(lines)}}]
    expected = {}
    for candidate_id, candidate in candidates.items():
        anchor = candidate.get("source_anchor")
        if _anchor_region_ids(folder, [anchor], canonical_source_path=source_path,
                source_text=source_text, regions=whole) != {"canonical"}:
            raise SourceReviewScopeError("candidate excerpt is not an exact canonical slice")
        memberships = [region for region in regions
            if max(anchor["line_start"], region["source_anchor"]["line_start"])
               <= min(anchor["line_end"], region["source_anchor"]["line_end"])]
        if len(memberships) > 1:
            expected[candidate_id] = memberships
    if not isinstance(value, Mapping) or set(value) != set(expected) or not expected:
        raise SourceReviewScopeError("candidate origins must exactly cover cross-region excerpts")
    presentations = extract_named_result_presentations(source_text,
        source_format=source_format, source_path=source_path, include_review_candidates=True)
    result = {}
    for candidate_id, memberships in expected.items():
        candidate, entry = candidates[candidate_id], value[candidate_id]
        fields = {"basis", "presentation_kind", "presentation_label", "retained_anchor",
                  "heading_anchor", "heading_region_id", "excerpt_region_ids"} if materialized else {"basis"}
        if not isinstance(entry, Mapping) or set(entry) != fields or entry.get("basis") != "native_named_heading":
            raise SourceReviewScopeError("candidate origin fields or basis are malformed")
        if (candidate.get("discovery_basis") != "mechanical_labelled_heading"
            or candidate.get("scope_disposition") != "deep_audit_material"):
            raise SourceReviewScopeError("cross-region heading origins require mechanically discovered deep-audit candidates")
        if any(region["kind"] not in SOURCE_REGION_KINDS for region in memberships):
            raise SourceReviewScopeError("candidate context cannot occupy artifact-only content")
        anchor = candidate["source_anchor"]
        matches = [p for p in presentations
            if (p.line_start, p.line_end) == (anchor["line_start"], anchor["line_end"])
            and review_candidate_visible_kind(p.kind) == candidate.get("visible_kind")
            and p.label == candidate.get("presentation_label")]
        if len(matches) != 1:
            raise SourceReviewScopeError("candidate origin must match exactly one current native heading and presentation")
        heading_line = matches[0].line_start
        quote = lines[heading_line - 1]
        heading = {"path": source_path, "line_start": heading_line, "line_end": heading_line,
                   "quoted_text_sha256": hashlib.sha256(quote.encode("utf-8")).hexdigest()}
        row = {"basis": "native_named_heading", "presentation_kind": candidate["visible_kind"],
               "presentation_label": candidate["presentation_label"],
               "retained_anchor": _compact_anchor(anchor), "heading_anchor": heading,
               "heading_region_id": _region_for_line(regions, heading_line, heading_line),
               "excerpt_region_ids": [region["id"] for region in memberships]}
        if materialized and entry != row:
            raise SourceReviewScopeError("candidate origin or context membership is stale")
        result[candidate_id] = row
    return dict(sorted(result.items()))


def _candidate_origin_structure_errors(
    candidates: Mapping[str, Mapping[str, Any]], origins: object,
    regions: list[Mapping[str, Any]], canonical_path: str,
) -> list[str]:
    """Check schema-6 coordinates and total memberships without source reads."""
    if not isinstance(origins, Mapping) or not origins:
        return ["candidate origins must be a nonempty object"]
    errors = []
    expected_ids = set()
    for candidate_id, candidate in candidates.items():
        anchor = candidate.get("source_anchor")
        if (not isinstance(anchor, Mapping) or type(anchor.get("line_start")) is not int
            or type(anchor.get("line_end")) is not int or anchor["line_start"] < 1
            or anchor["line_end"] < anchor["line_start"]):
            errors.append("candidate retained anchor is malformed")
            continue
        if sum(max(anchor["line_start"], r["source_anchor"]["line_start"])
               <= min(anchor["line_end"], r["source_anchor"]["line_end"])
               for r in regions) > 1:
            expected_ids.add(candidate_id)
    if set(origins) != expected_ids:
        errors.append("candidate origins must exactly cover cross-region excerpts")
    for candidate_id, row in origins.items():
        candidate = candidates.get(candidate_id)
        if candidate is None or not isinstance(row, Mapping) or set(row) != {
            "basis", "presentation_kind", "presentation_label", "retained_anchor",
            "heading_anchor", "heading_region_id", "excerpt_region_ids"}:
            errors.append("candidate origin fields or identity are malformed")
            continue
        anchor = candidate.get("source_anchor")
        heading = row.get("heading_anchor")
        if (not isinstance(anchor, Mapping) or not isinstance(heading, Mapping)
            or set(heading) != {"path", "line_start", "line_end", "quoted_text_sha256"}
            or type(anchor.get("line_start")) is not int or type(anchor.get("line_end")) is not int
            or type(heading.get("line_start")) is not int or type(heading.get("line_end")) is not int
            or heading["path"] != canonical_path
            or heading["line_start"] != heading["line_end"]
            or heading["line_start"] != anchor["line_start"]
            or not isinstance(heading.get("quoted_text_sha256"), str)
            or not _SHA256_RE.fullmatch(heading["quoted_text_sha256"])):
            errors.append("candidate origin heading anchor is malformed")
            continue
        memberships = [region for region in regions
            if max(anchor["line_start"], region["source_anchor"]["line_start"])
               <= min(anchor["line_end"], region["source_anchor"]["line_end"])]
        if (row.get("basis") != "native_named_heading"
            or candidate.get("discovery_basis") != "mechanical_labelled_heading"
            or candidate.get("scope_disposition") != "deep_audit_material"
            or row.get("presentation_kind") != candidate.get("visible_kind")
            or row.get("presentation_label") != candidate.get("presentation_label")
            or row.get("retained_anchor") != _compact_anchor(anchor)
            or len(memberships) < 2
            or any(region["kind"] not in SOURCE_REGION_KINDS for region in memberships)
            or row.get("excerpt_region_ids") != [region["id"] for region in memberships]
            or row.get("heading_region_id") != _region_for_line(regions, heading["line_start"], heading["line_end"])):
            errors.append("candidate origin identity or exhaustive context membership is malformed")
    return errors


def materialize_source_region_partition(
    folder: Path,
    map_payload: Mapping[str, Any],
    plan: object,
    *,
    candidate_presentations: object,
    prose_presentations: object,
    prose_presentation_sha256_by_id: Mapping[str, str],
    partition_schema: int | None = None,
) -> dict[str, Any]:
    """Bind a curator plan to exact canonical source bytes and inventory entries.

    Schemas 2-6 reference normalized LF slices without copying their text.
    Schema 4 adds artifact-only spans and retains schema 3's exhaustive
    presentation assignments. No paper inventory entry may occupy those spans.
    Schema 5 adds existing canonical origins for single transcription excerpts.
    Schema 6 separately binds deep-audit headings and cross-region contexts.
    """

    if partition_schema is None:
        artifact_regions = (isinstance(plan, Mapping)
                            and isinstance(plan.get("regions"), list)
                            and any(isinstance(row, Mapping) and isinstance(row.get("kind"), str) and row.get("kind")
                                    in SOURCE_ARTIFACT_ONLY_REGION_KINDS
                                    for row in plan["regions"]))
        partition_schema = (7 if isinstance(plan, Mapping)
                            and SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD in plan else
                            6 if isinstance(plan, Mapping)
                            and CANDIDATE_PRESENTATION_ORIGINS_FIELD in plan else
                            5 if isinstance(plan, Mapping)
                            and SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD in plan else
                            4 if artifact_regions else
                            3 if isinstance(plan, Mapping)
                            and SOURCE_ITEM_PRESENTATION_REGIONS_FIELD in plan else
                            SOURCE_REGION_PARTITION_SCHEMA)
    if type(partition_schema) is not int or partition_schema not in (
        SUPPORTED_SOURCE_REGION_PARTITION_SCHEMAS
    ):
        raise SourceReviewScopeError("unsupported source region partition schema")

    plan_fields = {
        "complete",
        "validator",
        "method",
        "validated_at",
        "regions",
        SOURCE_ITEM_REGIONS_FIELD,
        CANDIDATE_PRESENTATION_REGIONS_FIELD,
        PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD,
        PROMOTED_SOURCE_ITEMS_FIELD,
    }
    if partition_schema in {3, 4, 5, 6, 7}:
        plan_fields.add(SOURCE_ITEM_PRESENTATION_REGIONS_FIELD)
    if partition_schema == 5 or (partition_schema in {6, 7} and isinstance(plan, Mapping)
                                and SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD in plan):
        plan_fields.add(SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD)
    if partition_schema == 6 or (partition_schema == 7 and isinstance(plan, Mapping)
                               and CANDIDATE_PRESENTATION_ORIGINS_FIELD in plan):
        plan_fields.add(CANDIDATE_PRESENTATION_ORIGINS_FIELD)
    if partition_schema == 7:
        plan_fields.add(SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD)
        plan_fields.add(SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD)
    if not isinstance(plan, Mapping) or set(plan) != plan_fields:
        raise SourceReviewScopeError("source region partition plan fields are malformed")
    if plan.get("complete") is not True:
        raise SourceReviewScopeError("source region partition plan must record complete: true")
    validator = _nonempty(plan.get("validator"), label="source region validator")
    method = _nonempty(plan.get("method"), label="source region method")
    validated_at = _nonempty(
        plan.get("validated_at"), label="source region validation timestamp"
    )
    if not _ISO_LIKE_UTC_TIMESTAMP_RE.fullmatch(validated_at):
        raise SourceReviewScopeError(
            "source region validated_at must be an ISO-like UTC timestamp"
        )
    source_artifact_sha256 = str(
        map_payload.get("source_artifact_sha256") or ""
    ).strip().lower()
    if not _SHA256_RE.fullmatch(source_artifact_sha256):
        raise SourceReviewScopeError(
            "canonical source artifact digest must be a lowercase SHA-256"
        )
    current = current_canonical_text_source(
        folder, map_payload, repository_root=folder.resolve().parents[1]
    )
    if current is None:
        raise SourceReviewScopeError(
            "cannot read the companion/archive-validated canonical text source"
        )
    source_text, source_path, _source_format = current
    raw_regions = plan.get("regions")
    if not isinstance(raw_regions, list) or not raw_regions:
        raise SourceReviewScopeError("source region partition regions must be nonempty")
    regions: list[dict[str, Any]] = []
    ids: set[str] = set()
    permitted_kinds = (SOURCE_REGION_KINDS | SOURCE_ARTIFACT_ONLY_REGION_KINDS
                       if partition_schema in (4, 5, 6, 7) else SOURCE_REGION_KINDS)
    for index, raw in enumerate(raw_regions):
        label = f"source region {index}"
        if not isinstance(raw, Mapping) or set(raw) != {
            "id",
            "kind",
            "source_locator",
        }:
            raise SourceReviewScopeError(f"{label} fields are malformed")
        if (
            not isinstance(raw.get("id"), str) or raw["id"] != raw["id"].strip()
            or not isinstance(raw.get("kind"), str) or raw["kind"] != raw["kind"].strip()
        ):
            raise SourceReviewScopeError(f"{label} id/kind must use canonical strings")
        region_id = _nonempty(raw.get("id"), label=f"{label}.id")
        if region_id in ids:
            raise SourceReviewScopeError(f"source region id {region_id!r} is duplicated")
        ids.add(region_id)
        kind = _nonempty(raw.get("kind"), label=f"{label}.kind")
        if kind not in permitted_kinds:
            raise SourceReviewScopeError(
                f"{label}.kind must be one of: " + ", ".join(sorted(permitted_kinds))
            )
        regions.append(
            {
                "id": region_id,
                "kind": kind,
                "source_anchor": _canonical_anchor(
                    folder,
                    raw.get("source_locator"),
                    canonical_source_path=source_path,
                ),
            }
        )
    regions.sort(key=lambda row: int(row["source_anchor"]["line_start"]))
    source_lines = source_text.split("\n")
    if source_text.endswith("\n"):
        source_lines.pop()
    line_count = len(source_lines)
    expected_start = 1
    for region in regions:
        anchor = region["source_anchor"]
        if int(anchor["line_start"]) != expected_start:
            raise SourceReviewScopeError(
                "source regions must form one ordered nonoverlapping partition without gaps"
            )
        expected_start = int(anchor["line_end"]) + 1
    if expected_start != line_count + 1:
        raise SourceReviewScopeError(
            "source regions must cover every line of the canonical text source"
        )
    if not any(region["kind"] == SOURCE_PRIMARY_REGION_KIND for region in regions):
        raise SourceReviewScopeError(
            "source region partition must contain at least one main_text region"
        )

    raw_items = map_payload.get("items")
    if not isinstance(raw_items, Mapping) or any(
        not isinstance(key, str) or not key.strip() or key != key.strip()
        or not isinstance(value, Mapping)
        for key, value in raw_items.items()
    ):
        raise SourceReviewScopeError("source map item inventory is malformed")
    raw_candidates = candidate_presentations
    if not isinstance(raw_candidates, list) or any(
        not isinstance(row, Mapping) or not isinstance(row.get("id"), str)
        or not row["id"].strip() or row["id"] != row["id"].strip()
        for row in raw_candidates
    ):
        raise SourceReviewScopeError("candidate presentation inventory is malformed")
    candidate_by_id = {
        str(row["id"]).strip(): row for row in raw_candidates if isinstance(row, Mapping)
    }
    if len(candidate_by_id) != len(raw_candidates):
        raise SourceReviewScopeError("candidate presentation ids are duplicated")
    prose_ids = set(prose_presentation_sha256_by_id)
    if any(
        not isinstance(key, str)
        or not key.strip()
        or not _SHA256_RE.fullmatch(str(value).strip().lower())
        for key, value in prose_presentation_sha256_by_id.items()
    ):
        raise SourceReviewScopeError("prose-definition presentation identities are malformed")

    paper_region_ids = {region["id"] for region in regions
                        if region["kind"] in SOURCE_REGION_KINDS}
    noncanonical_plan = plan.get(SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD) if partition_schema == 7 else None
    origins = (_presentation_origins(folder, map_payload,
        plan[SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD], source_path=source_path,
        source_text=source_text, regions=regions, materialized=False,
        excluded_indexes=noncanonical_plan)
        if SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD in plan else None)
    noncanonical = (_noncanonical_presentations(folder, map_payload, noncanonical_plan,
        source_path=source_path, materialized=False, origins=origins)
        if partition_schema == 7 else None)
    nullable_items = frozenset(sid for sid, rows in (noncanonical or {}).items()
        if len(rows) == len(raw_items[sid]['source_anchor_evidence']))
    source_item_regions = _exact_assignment(
        plan.get(SOURCE_ITEM_REGIONS_FIELD),
        expected_ids={str(key) for key in raw_items},
        region_ids=paper_region_ids,
        label=SOURCE_ITEM_REGIONS_FIELD, nullable_ids=nullable_items,
    )
    candidate_origins = (_candidate_presentation_origins(folder, candidate_by_id,
        plan[CANDIDATE_PRESENTATION_ORIGINS_FIELD], source_path=source_path,
        source_text=source_text, source_format=_source_format, regions=regions,
        materialized=False) if CANDIDATE_PRESENTATION_ORIGINS_FIELD in plan else {})
    candidate_regions = _exact_assignment(
        plan.get(CANDIDATE_PRESENTATION_REGIONS_FIELD),
        expected_ids=set(candidate_by_id) - set(candidate_origins),
        region_ids=paper_region_ids,
        label=CANDIDATE_PRESENTATION_REGIONS_FIELD,
    )
    prose_plan_regions = _exact_assignment(
        plan.get(PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD),
        expected_ids=prose_ids,
        region_ids=paper_region_ids,
        label=PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD,
    )

    presentation_regions = (
        _presentation_assignments(
            plan[SOURCE_ITEM_PRESENTATION_REGIONS_FIELD], items=raw_items,
            region_ids=paper_region_ids, primary_regions=source_item_regions,
            noncanonical=noncanonical,
        ) if partition_schema in {3, 4, 5, 6, 7} else None
    )
    placement_errors = _item_placement_errors(
        folder, raw_items, source_item_regions, presentation_regions,
        source_path=source_path, source_text=source_text, regions=regions,
        origins=origins, noncanonical=noncanonical,
    )
    if placement_errors:
        raise SourceReviewScopeError("; ".join(placement_errors))
    primary_locations = (_primary_locations(map_payload, plan[SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD],
        source_path=source_path, source_text=source_text, source_format=_source_format,
        primary_regions=source_item_regions, presentation_regions=presentation_regions,
        origins=origins, materialized=False) if partition_schema == 7 else None)
    for candidate_id, region_id in candidate_regions.items():
        anchored_regions = _anchor_region_ids(
            folder,
            [candidate_by_id[candidate_id].get("source_anchor")],
            canonical_source_path=source_path,
            source_text=source_text,
            regions=regions,
        )
        if anchored_regions != {region_id}:
            raise SourceReviewScopeError(
                f"candidate {candidate_id!r} does not lie wholly inside assigned region {region_id!r}"
            )
    if not isinstance(prose_presentations, list) or len(prose_presentations) != len(
        prose_presentation_sha256_by_id
    ):
        raise SourceReviewScopeError(
            "prose-definition presentation inventory is malformed"
        )
    definition_by_digest = {
        source_prose_definition_presentation_sha256(row): row
        for row in prose_presentations
        if isinstance(row, Mapping)
    }
    if len(definition_by_digest) != len(prose_presentations):
        raise SourceReviewScopeError(
            "prose-definition presentation identities are duplicated"
        )
    if set(prose_presentation_sha256_by_id.values()) != set(definition_by_digest):
        raise SourceReviewScopeError(
            "prose-definition local ids do not bind the complete presentation inventory"
        )
    for local_id, region_id in prose_plan_regions.items():
        presentation_sha256 = prose_presentation_sha256_by_id[local_id]
        raw = definition_by_digest.get(presentation_sha256)
        anchored_regions = _anchor_region_ids(
            folder,
            [raw.get("source_anchor")] if isinstance(raw, Mapping) else None,
            canonical_source_path=source_path,
            source_text=source_text,
            regions=regions,
        )
        if anchored_regions != {region_id}:
            raise SourceReviewScopeError(
                "prose-definition presentation does not lie wholly inside its assigned region"
            )

    raw_promotions = plan.get(PROMOTED_SOURCE_ITEMS_FIELD)
    if not isinstance(raw_promotions, list):
        raise SourceReviewScopeError("promoted_source_items must be an explicit list")
    promotions: list[dict[str, object]] = []
    promoted_ids: set[str] = set()
    kind_by_region = {str(region["id"]): str(region["kind"]) for region in regions}
    for index, raw in enumerate(raw_promotions):
        label = f"promoted_source_items[{index}]"
        if not isinstance(raw, Mapping) or set(raw) != {
            "source_item",
            "reason",
            "approval",
        }:
            raise SourceReviewScopeError(f"{label} fields are malformed")
        source_item = _nonempty(raw.get("source_item"), label=f"{label}.source_item")
        if source_item not in source_item_regions or source_item in promoted_ids:
            raise SourceReviewScopeError(
                f"{label}.source_item must name one unpromoted source inventory item"
            )
        if kind_by_region.get(source_item_regions[source_item]) not in {"appendix", "supplement"}:
            raise SourceReviewScopeError(
                f"{label}.source_item must be assigned to appendix or supplement"
            )
        reason = _nonempty(raw.get("reason"), label=f"{label}.reason")
        if len(reason) < 20:
            raise SourceReviewScopeError(f"{label}.reason must be substantive")
        promotions.append(
            {
                "source_item": source_item,
                "reason": reason,
                "approval": _scope_approval(raw.get("approval"), label=label),
            }
        )
        promoted_ids.add(source_item)

    if partition_schema in {2, 3, 4, 5, 6, 7}:
        for region in regions:
            del region["source_anchor"]["quoted_text"]

    result = {
        "schema": partition_schema,
        "complete": True,
        "validator": validator,
        "method": method,
        "validated_at": validated_at,
        "source_artifact_sha256": source_artifact_sha256,
        "canonical_source_path": source_path,
        "regions": regions,
        SOURCE_ITEM_REGIONS_FIELD: source_item_regions,
        CANDIDATE_PRESENTATION_REGIONS_FIELD: candidate_regions,
        PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD: {
            str(prose_presentation_sha256_by_id[local_id]).strip().lower(): region_id
            for local_id, region_id in sorted(prose_plan_regions.items())
        },
        PROMOTED_SOURCE_ITEMS_FIELD: sorted(
            promotions, key=lambda row: str(row["source_item"])
        ),
    }
    if presentation_regions is not None:
        result[SOURCE_ITEM_PRESENTATION_REGIONS_FIELD] = presentation_regions
    if origins is not None:
        result[SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD] = origins
    if CANDIDATE_PRESENTATION_ORIGINS_FIELD in plan:
        result[CANDIDATE_PRESENTATION_ORIGINS_FIELD] = candidate_origins
    if noncanonical is not None:
        result[SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD] = noncanonical
        result[SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD] = primary_locations
    return result


def source_region_partition_errors(
    source_map: object,
    *,
    require_explicit: bool,
) -> list[str]:
    """Validate a materialized partition without source discovery or Lean work."""

    if not isinstance(source_map, Mapping):
        return ["source map must be an object"]
    review = source_map.get("source_named_result_inventory_review")
    partition = (
        review.get(SOURCE_REGION_PARTITION_FIELD)
        if isinstance(review, Mapping)
        else None
    )
    if partition is None and not require_explicit:
        return []
    if not isinstance(partition, Mapping):
        return ["source_named_result_inventory_review.source_region_partition is required"]
    errors: list[str] = []
    expected_fields = {
        "schema",
        "complete",
        "validator",
        "method",
        "validated_at",
        "source_artifact_sha256",
        "canonical_source_path",
        "regions",
        SOURCE_ITEM_REGIONS_FIELD,
        CANDIDATE_PRESENTATION_REGIONS_FIELD,
        PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD,
        PROMOTED_SOURCE_ITEMS_FIELD,
    }
    if partition.get("schema") in (3, 4, 5, 6, 7):
        expected_fields.add(SOURCE_ITEM_PRESENTATION_REGIONS_FIELD)
    if partition.get("schema") == 5 or (partition.get("schema") in (6, 7)
        and SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD in partition):
        expected_fields.add(SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD)
    if partition.get("schema") == 6 or (partition.get("schema") == 7
        and CANDIDATE_PRESENTATION_ORIGINS_FIELD in partition):
        expected_fields.add(CANDIDATE_PRESENTATION_ORIGINS_FIELD)
    if partition.get("schema") == 7:
        expected_fields.add(SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD)
        expected_fields.add(SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD)
    if set(partition) != expected_fields:
        errors.append("source region partition fields are malformed")
    partition_schema = partition.get("schema")
    if type(partition_schema) is not int or partition_schema not in (
        SUPPORTED_SOURCE_REGION_PARTITION_SCHEMAS
    ):
        errors.append(
            "source region partition schema must be one of: 1, 2, 3, 4, 5, 6, 7"
        )
    if partition.get("complete") is not True:
        errors.append("source region partition complete must be true")
    for field in ("validator", "method"):
        if not str(partition.get(field) or "").strip():
            errors.append(f"source region partition {field} is required")
    validated_at = str(partition.get("validated_at") or "").strip()
    if not _ISO_LIKE_UTC_TIMESTAMP_RE.fullmatch(validated_at):
        errors.append(
            "source region partition validated_at must be an ISO-like UTC timestamp"
        )
    partition_source_sha256 = str(
        partition.get("source_artifact_sha256") or ""
    ).strip().lower()
    if not _SHA256_RE.fullmatch(partition_source_sha256):
        errors.append("source region partition source_artifact_sha256 is malformed")
    if partition_source_sha256 != str(
        source_map.get("source_artifact_sha256") or ""
    ).strip().lower():
        errors.append("source region partition does not pin the canonical source artifact")
    canonical_source_path = _normalized_path(partition.get("canonical_source_path"))
    if not canonical_source_path:
        errors.append("source region partition canonical_source_path is malformed")
    regions = partition.get("regions")
    if not isinstance(regions, list) or not regions:
        errors.append("source region partition regions must be nonempty")
        return errors
    region_ids: set[str] = set()
    paper_region_ids: set[str] = set()
    permitted_kinds = (SOURCE_REGION_KINDS | SOURCE_ARTIFACT_ONLY_REGION_KINDS
                       if partition_schema in (4, 5, 6, 7) else SOURCE_REGION_KINDS)
    previous_end = 0
    for index, raw in enumerate(regions):
        if not isinstance(raw, Mapping) or set(raw) != {"id", "kind", "source_anchor"}:
            errors.append(f"source region {index} fields are malformed")
            continue
        region_id = str(raw.get("id") or "").strip()
        kind = str(raw.get("kind") or "").strip()
        anchor = raw.get("source_anchor")
        if (
            not isinstance(raw.get("id"), str) or raw["id"] != region_id
            or not region_id or region_id in region_ids
        ):
            errors.append(f"source region {index} has a blank or duplicate id")
        region_ids.add(region_id)
        if not isinstance(raw.get("kind"), str) or raw["kind"] != kind or kind not in permitted_kinds:
            errors.append(f"source region {index} has an unsupported kind")
        if kind in SOURCE_REGION_KINDS:
            paper_region_ids.add(region_id)
        if not isinstance(anchor, Mapping):
            errors.append(f"source region {index} has no source anchor")
            continue
        anchor_fields = {
            "path",
            "line_start",
            "line_end",
            "quoted_text_sha256",
        }
        if partition_schema == 1:
            anchor_fields.add("quoted_text")
        if set(anchor) != anchor_fields:
            errors.append(f"source region {index} source anchor fields are malformed")
        if _normalized_path(anchor.get("path")) != canonical_source_path:
            errors.append(f"source region {index} belongs to another source artifact")
        start = anchor.get("line_start")
        end = anchor.get("line_end")
        quote = anchor.get("quoted_text")
        digest = str(anchor.get("quoted_text_sha256") or "").strip().lower()
        if (
            not isinstance(start, int)
            or isinstance(start, bool)
            or not isinstance(end, int)
            or isinstance(end, bool)
            or start != previous_end + 1
            or end < start
        ):
            errors.append("source regions overlap or leave an ambiguous boundary")
        else:
            previous_end = end
        if not _SHA256_RE.fullmatch(digest):
            errors.append(f"source region {index} has a malformed slice digest")
        elif partition_schema == 1 and (
            not isinstance(quote, str) or not quote or hashlib.sha256(
                quote.replace("\r\n", "\n").replace("\r", "\n").encode("utf-8")
            ).hexdigest()
            != digest
        ):
            errors.append(f"source region {index} has a stale quote digest")
    if not any(
        isinstance(raw, Mapping) and raw.get("kind") == SOURCE_PRIMARY_REGION_KIND
        for raw in regions
    ):
        errors.append("source region partition has no main_text region")
    raw_items = source_map.get("items")
    raw_candidates = review.get("candidate_presentations") if isinstance(review, Mapping) else None
    raw_definitions = (
        review.get("prose_definition_presentations")
        if isinstance(review, Mapping)
        else None
    )
    if not isinstance(raw_items, Mapping) or any(
        not isinstance(key, str) or not key.strip() or key != key.strip()
        or not isinstance(row, Mapping)
        for key, row in raw_items.items()
    ):
        errors.append("source map item inventory is malformed")
    if not isinstance(raw_candidates, list) or any(
        not isinstance(row, Mapping)
        or not isinstance(row.get("id"), str)
        or not row["id"].strip()
        or row["id"] != row["id"].strip()
        for row in raw_candidates
    ):
        errors.append("candidate presentation inventory is malformed")
    elif len({row["id"] for row in raw_candidates}) != len(raw_candidates):
        errors.append("candidate presentation ids are duplicated")
    if not isinstance(raw_definitions, list) or any(
        not isinstance(row, Mapping) for row in raw_definitions
    ):
        errors.append("prose-definition presentation inventory is malformed")
    elif len({source_prose_definition_presentation_sha256(row) for row in raw_definitions}) != len(raw_definitions):
        errors.append("prose-definition presentation identities are duplicated")
    expected_assignments: tuple[tuple[str, set[str]], ...] = (
        (
            SOURCE_ITEM_REGIONS_FIELD,
            set(raw_items) if isinstance(raw_items, Mapping) else set(),
        ),
        (
            CANDIDATE_PRESENTATION_REGIONS_FIELD,
            {
                str(row.get("id") or "").strip()
                for row in raw_candidates
                if isinstance(row, Mapping)
            }
            if isinstance(raw_candidates, list)
            else set(),
        ),
        (
            PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD,
            {
                source_prose_definition_presentation_sha256(row)
                for row in raw_definitions
                if isinstance(row, Mapping)
            }
            if isinstance(raw_definitions, list)
            else set(),
        ),
    )
    if CANDIDATE_PRESENTATION_ORIGINS_FIELD in expected_fields:
        origins = partition.get(CANDIDATE_PRESENTATION_ORIGINS_FIELD)
        # The legacy scalar still means a whole excerpt, for the complementary
        # inventory only. Origin entries carry their distinct heading meaning.
        if isinstance(origins, Mapping):
            expected_assignments = tuple((field, expected - set(origins)
                if field == CANDIDATE_PRESENTATION_REGIONS_FIELD else expected)
                for field, expected in expected_assignments)
        if not errors:
            errors.extend(_candidate_origin_structure_errors(
                {row["id"]: row for row in raw_candidates}, origins,
                regions, canonical_source_path))
    noncanonical = partition.get(SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD) if partition_schema == 7 else None
    if partition_schema == 7 and isinstance(raw_items, Mapping):
        errors.extend(_noncanonical_structure_errors(raw_items, noncanonical, canonical_source_path))
    nullable_items = frozenset(sid for sid, rows in (noncanonical or {}).items()
        if isinstance(rows, Mapping) and sid in raw_items
        and isinstance(raw_items[sid].get('source_anchor_evidence'), list)
        and len(rows) == len(raw_items[sid]['source_anchor_evidence'])) if isinstance(noncanonical, Mapping) and isinstance(raw_items, Mapping) else frozenset()
    for field, expected in expected_assignments:
        if partition_schema == 7 and field == SOURCE_ITEM_REGIONS_FIELD:
            try:
                _exact_assignment(partition.get(field), expected_ids=expected,
                    region_ids=paper_region_ids, label=field, nullable_ids=nullable_items)
            except SourceReviewScopeError as exc:
                errors.append(str(exc))
            continue
        raw_assignment = partition.get(field)
        if (
            not isinstance(raw_assignment, Mapping)
            or any(
                not isinstance(key, str)
                or not key.strip()
                or key != key.strip()
                or not isinstance(value, str)
                or not value.strip()
                or value != value.strip()
                for key, value in raw_assignment.items()
            )
            or set(raw_assignment) != expected
        ):
            errors.append(f"source region partition {field} is not exhaustive")
            continue
        if any(str(value) not in region_ids for value in raw_assignment.values()):
            errors.append(f"source region partition {field} names an unknown region")
        elif any(value not in paper_region_ids for value in raw_assignment.values()):
            errors.append(f"source region partition {field} assigns paper inventory to artifact-only content")
    source_item_regions = partition.get(SOURCE_ITEM_REGIONS_FIELD)
    if partition_schema in (3, 4, 5, 6, 7) and not errors:
        try:
            _presentation_assignments(
                partition.get(SOURCE_ITEM_PRESENTATION_REGIONS_FIELD),
                items=raw_items, region_ids=paper_region_ids,
                primary_regions=source_item_regions, noncanonical=noncanonical,
            )
        except SourceReviewScopeError as exc:
            errors.append(str(exc))
    if partition_schema == 7 and not errors:
        errors.extend(_primary_location_structure_errors(raw_items,
            partition.get(SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD), source_item_regions,
            partition[SOURCE_ITEM_PRESENTATION_REGIONS_FIELD]))
    if SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD in expected_fields:
        origins = partition.get(SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD)
        if not isinstance(origins, Mapping) or not origins:
            errors.append("presentation origins must be a nonempty object")
        else:
            for item_id, indexed in origins.items():
                if not isinstance(raw_items, Mapping) or item_id not in raw_items or not isinstance(indexed, Mapping) or not indexed:
                    errors.append("presentation origins name an unknown item or malformed index set")
                    continue
                anchors = raw_items[item_id].get("source_anchor_evidence")
                for index, row in indexed.items():
                    if not isinstance(anchors, list) or not isinstance(index, str) or index not in {str(i) for i in range(len(anchors))}:
                        errors.append("presentation origin names an unknown anchor index")
                        continue
                    if not isinstance(row, Mapping) or set(row) != {"basis", "presentation_kind", "presentation_label", "semantic_anchor", "canonical_anchor"}:
                        errors.append("presentation origin fields are malformed")
                        continue
                    if row.get("basis") not in ("unique_equation_tag", "reconciliation_core_anchor"):
                        errors.append("unsupported presentation origin basis")
                    if not all(isinstance(row.get(field), str) and row[field].strip() for field in ("presentation_kind", "presentation_label")):
                        errors.append("presentation origin kind and label are required")
                    for role in ("semantic_anchor", "canonical_anchor"):
                        anchor = row.get(role)
                        if (not isinstance(anchor, Mapping) or set(anchor) != {"path", "line_start", "line_end", "quoted_text_sha256"}
                            or not _normalized_path(anchor.get("path"))
                            or type(anchor.get("line_start")) is not int or type(anchor.get("line_end")) is not int
                            or anchor["line_start"] < 1 or anchor["line_end"] < anchor["line_start"]
                            or not isinstance(anchor.get("quoted_text_sha256"), str) or not _SHA256_RE.fullmatch(anchor["quoted_text_sha256"])):
                            errors.append("presentation origin anchor is malformed")
                    if not isinstance(anchors[int(index)], Mapping) or row.get("semantic_anchor") != _compact_anchor(anchors[int(index)]):
                        errors.append("presentation origin does not pin its retained excerpt")
                    if isinstance(row.get("canonical_anchor"), Mapping) and row["canonical_anchor"].get("path") != partition.get("canonical_source_path"):
                        errors.append("presentation origin must use canonical source coordinates")
    kind_by_region = {
        str(raw.get("id") or "").strip(): str(raw.get("kind") or "").strip()
        for raw in regions
        if isinstance(raw, Mapping)
    }
    promotions = partition.get(PROMOTED_SOURCE_ITEMS_FIELD)
    if not isinstance(promotions, list):
        errors.append("promoted_source_items must be an explicit list")
    else:
        seen_promotions: set[str] = set()
        for index, raw in enumerate(promotions):
            label = f"promoted_source_items[{index}]"
            if not isinstance(raw, Mapping) or set(raw) != {
                "source_item",
                "reason",
                "approval",
            }:
                errors.append(f"{label} fields are malformed")
                continue
            source_item = str(raw.get("source_item") or "").strip()
            assigned_region = (
                str(source_item_regions.get(source_item) or "").strip()
                if isinstance(source_item_regions, Mapping)
                else ""
            )
            if (
                not source_item
                or source_item in seen_promotions
                or not isinstance(raw_items, Mapping)
                or source_item not in raw_items
                or kind_by_region.get(assigned_region) not in {"appendix", "supplement"}
            ):
                errors.append(f"{label} does not identify one appendix/supplement item")
            seen_promotions.add(source_item)
            if len(str(raw.get("reason") or "").strip()) < 20:
                errors.append(f"{label}.reason must be substantive")
            try:
                _scope_approval(raw.get("approval"), label=label)
            except SourceReviewScopeError as exc:
                errors.append(str(exc))
    return errors


def current_source_region_partition_errors(
    folder: Path,
    source_map: object,
    *,
    file_bytes_override: Mapping[Path, bytes | None] | None = None,
) -> list[str]:
    """Revalidate exact region bytes, total coverage, and physical assignments."""

    errors = source_region_partition_errors(source_map, require_explicit=True)
    if errors or not isinstance(source_map, Mapping):
        return errors
    current = current_canonical_text_source(
        folder,
        source_map,
        repository_root=folder.resolve().parents[1],
        file_bytes_override=file_bytes_override,
    )
    if current is None:
        return ["source region partition canonical text source is unavailable"]
    source_text, source_path, _source_format = current
    review = source_map["source_named_result_inventory_review"]
    assert isinstance(review, Mapping)
    partition = review[SOURCE_REGION_PARTITION_FIELD]
    assert isinstance(partition, Mapping)
    if _paper_local_path(folder, partition.get("canonical_source_path")) != (
        _paper_local_path(folder, source_path)
    ):
        errors.append("source region partition canonical_source_path is stale")
        return errors
    lines = source_text.split("\n")
    if source_text.endswith("\n"):
        lines.pop()
    raw_regions = partition["regions"]
    assert isinstance(raw_regions, list)
    regions = [raw for raw in raw_regions if isinstance(raw, Mapping)]
    if not regions:
        return errors
    if int(regions[-1]["source_anchor"]["line_end"]) != len(lines):
        errors.append("source regions do not cover every canonical source line")
    for index, region in enumerate(regions):
        anchor = region["source_anchor"]
        assert isinstance(anchor, Mapping)
        start = int(anchor["line_start"])
        end = int(anchor["line_end"])
        expected_quote = "\n".join(lines[start - 1 : end])
        expected_digest = hashlib.sha256(expected_quote.encode("utf-8")).hexdigest()
        if (
            anchor.get("path") != source_path
            or str(anchor.get("quoted_text_sha256") or "").strip().lower() != expected_digest
            or (partition["schema"] == 1 and anchor.get("quoted_text") != expected_quote)
        ):
            errors.append(f"source region {index} is not the exact current source slice")

    raw_items = source_map.get("items")
    assert isinstance(raw_items, Mapping)
    source_item_regions = partition[SOURCE_ITEM_REGIONS_FIELD]
    assert isinstance(source_item_regions, Mapping)
    origins = None
    if SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD in partition:
        try:
            origins = _presentation_origins(folder, source_map,
                partition[SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD], source_path=source_path,
                source_text=source_text, regions=regions, materialized=True,
                file_bytes_override=file_bytes_override,
                excluded_indexes=partition.get(SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD))
        except SourceReviewScopeError as exc:
            return errors + [str(exc)]
    noncanonical = None
    if partition["schema"] == 7:
        try:
            noncanonical = _noncanonical_presentations(folder, source_map,
                partition[SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD], source_path=source_path,
                materialized=True, origins=origins, file_bytes_override=file_bytes_override)
        except SourceReviewScopeError as exc:
            return errors + [str(exc)]
    errors.extend(_item_placement_errors(
        folder, raw_items, source_item_regions,
        partition.get(SOURCE_ITEM_PRESENTATION_REGIONS_FIELD),
        source_path=source_path, source_text=source_text, regions=regions,
        origins=origins, noncanonical=noncanonical,
    ))
    if partition["schema"] == 7 and not errors:
        try:
            _primary_locations(source_map, partition[SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD],
                source_path=source_path, source_text=source_text, source_format=_source_format,
                primary_regions=source_item_regions,
                presentation_regions=partition[SOURCE_ITEM_PRESENTATION_REGIONS_FIELD],
                origins=origins, materialized=True)
        except SourceReviewScopeError as exc:
            return errors + [str(exc)]

    raw_candidates = review.get("candidate_presentations")
    assert isinstance(raw_candidates, list)
    candidate_by_id = {
        str(row.get("id") or "").strip(): row
        for row in raw_candidates
        if isinstance(row, Mapping)
    }
    if CANDIDATE_PRESENTATION_ORIGINS_FIELD in partition:
        try:
            _candidate_presentation_origins(folder, candidate_by_id,
                partition[CANDIDATE_PRESENTATION_ORIGINS_FIELD], source_path=source_path,
                source_text=source_text, source_format=_source_format, regions=regions,
                materialized=True)
        except SourceReviewScopeError as exc:
            return errors + [str(exc)]
    candidate_regions = partition[CANDIDATE_PRESENTATION_REGIONS_FIELD]
    assert isinstance(candidate_regions, Mapping)
    for candidate_id, region_id in candidate_regions.items():
        raw = candidate_by_id.get(str(candidate_id))
        anchored = _anchor_region_ids(
            folder,
            [raw.get("source_anchor")] if isinstance(raw, Mapping) else None,
            canonical_source_path=source_path,
            source_text=source_text,
            regions=regions,
        )
        if anchored != {str(region_id)}:
            errors.append(
                f"candidate {candidate_id!r} does not lie wholly inside assigned region {region_id!r}"
            )

    raw_definitions = review.get("prose_definition_presentations")
    assert isinstance(raw_definitions, list)
    definition_by_digest = {
        source_prose_definition_presentation_sha256(row): row
        for row in raw_definitions
        if isinstance(row, Mapping)
    }
    prose_regions = partition[PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD]
    assert isinstance(prose_regions, Mapping)
    for presentation_sha256, region_id in prose_regions.items():
        raw = definition_by_digest.get(str(presentation_sha256))
        anchored = _anchor_region_ids(
            folder,
            [raw.get("source_anchor")] if isinstance(raw, Mapping) else None,
            canonical_source_path=source_path,
            source_text=source_text,
            regions=regions,
        )
        if anchored != {str(region_id)}:
            errors.append(
                "prose-definition presentation does not lie wholly inside its assigned region"
            )

    return errors


def current_closeout_review_policy_errors(
    folder: Path,
    source_map: object,
    *,
    file_bytes_override: Mapping[Path, bytes | None] | None = None,
) -> list[str]:
    """Validate the one chosen scope policy against its complete partition.

    This is the sole appendix-tier policy reader.  Source-manifest gates call
    it after their ordinary inventory checks; presentation and Lean discovery
    do not independently reinterpret the policy.
    """

    if not isinstance(source_map, Mapping):
        return ["source map must be an object"]
    review = source_map.get("source_named_result_inventory_review")
    partition_present = (
        isinstance(review, Mapping)
        and SOURCE_REGION_PARTITION_FIELD in review
    )
    policy_present = CLOSEOUT_REVIEW_POLICY_FIELD in source_map
    if partition_present and not policy_present:
        return [
            "source region partition requires one explicit closeout_review_policy"
        ]
    if not policy_present:
        return []
    try:
        policy = explicit_closeout_review_policy_from_source_map(source_map)
    except FormalizationProtocolError as exc:
        return [str(exc)]
    assert policy is not None
    errors = current_source_region_partition_errors(
        folder,
        source_map,
        file_bytes_override=file_bytes_override,
    )
    try:
        edition_statement_ids = _edition_statement_ids(folder, source_map,
            file_bytes_override=file_bytes_override)
    except (OSError, ValueError, TypeError, KeyError) as exc:
        return errors + [f'edition statement location: {exc}']
    if edition_statement_ids and policy.repeat_final_scope != CLOSEOUT_REPEAT_SCOPE_ALL_SELECTED:
        errors.append('edition-specific claims require all_selected repeat/final scope')
    mode, mode_error = source_coverage_mode_from_map(source_map)
    if mode_error:
        errors.append(mode_error)
    elif (
        policy.source_scope == CLOSEOUT_SOURCE_SCOPE_ALL_PROSE
        and mode != DEEP_PAPER_WITH_ALL_PROSE_CLAIMS
    ):
        errors.append(
            "all_prose closeout review policy requires "
            "deep_paper_with_all_prose_claims coverage"
        )
    elif (
        policy.source_scope != CLOSEOUT_SOURCE_SCOPE_ALL_PROSE
        and mode == DEEP_PAPER_WITH_ALL_PROSE_CLAIMS
    ):
        errors.append(
            "named-theory closeout review policy cannot claim a deep all-prose source scope"
        )
    if not errors and policy.repeat_final_scope == CLOSEOUT_REPEAT_SCOPE_MAIN_PRIMARY:
        assert isinstance(review, Mapping)
        partition = review[SOURCE_REGION_PARTITION_FIELD]
        if any(region is None for region in partition[SOURCE_ITEM_REGIONS_FIELD].values()):
            errors.append("main_primary cannot omit items whose primary-paper placement is not established")
        if _unlocated_named_statement_ids(source_map, partition):
            errors.append("main_primary requires established named-result statement locations")
    if errors or policy.source_scope != CLOSEOUT_SOURCE_SCOPE_MAIN_NAMED_THEORY:
        return sorted(set(errors))

    assert isinstance(review, Mapping)
    partition = review.get(SOURCE_REGION_PARTITION_FIELD)
    assert isinstance(partition, Mapping)
    regions = partition.get("regions")
    assignments = partition.get(SOURCE_ITEM_REGIONS_FIELD)
    items = source_map.get("items")
    assert isinstance(regions, list)
    assert isinstance(assignments, Mapping)
    assert isinstance(items, Mapping)
    if _unlocated_named_statement_ids(source_map, partition, edition_statement_ids):
        errors.append("main_named_theory requires established named-result statement locations")
    kind_by_region = {
        str(region.get("id") or "").strip(): str(
            region.get("kind") or ""
        ).strip()
        for region in regions
        if isinstance(region, Mapping)
    }
    approval = (
        policy.scope_approval.projection()
        if policy.scope_approval is not None
        else {}
    )
    environment_kinds = source_named_result_environment_kinds_from_map(source_map)
    for raw_item_id, raw_item in items.items():
        item_id = str(raw_item_id)
        if item_id in edition_statement_ids:
            continue
        region_id = str(assignments.get(item_id) or "")
        if (
            kind_by_region.get(region_id) == SOURCE_PRIMARY_REGION_KIND
            or not isinstance(raw_item, dict)
            or not source_item_is_named_theoretical_statement(
                raw_item,
                declared_environment_kinds=environment_kinds,
            )
        ):
            continue
        if assignments.get(item_id) is None:
            errors.append(f"items.{item_id}: main_named_theory requires established primary-paper placement")
            continue
        exclusion = raw_item.get(USER_APPROVED_SCOPE_EXCLUSION_KEY)
        if not isinstance(exclusion, Mapping):
            errors.append(
                f"items.{item_id}: main_named_theory policy requires an exact "
                "user-approved appendix exclusion"
            )
            continue
        for field in (
            "schema",
            "approval_kind",
            "approval_reference",
            "approved_at",
        ):
            if exclusion.get(field) != approval.get(field):
                errors.append(
                    f"items.{item_id}: appendix exclusion does not reference "
                    "the chosen main_named_theory approval"
                )
                break
    return sorted(set(errors))


def source_region_partition_projection(source_map: object) -> dict[str, object]:
    """Return content and decisions that define the complete source partition."""

    errors = source_region_partition_errors(source_map, require_explicit=True)
    if errors:
        raise SourceReviewScopeError("; ".join(errors))
    assert isinstance(source_map, Mapping)
    review = source_map["source_named_result_inventory_review"]
    assert isinstance(review, Mapping)
    partition = review[SOURCE_REGION_PARTITION_FIELD]
    assert isinstance(partition, Mapping)
    result = {
        "schema": 3 if partition["schema"] == 7 else 2 if partition["schema"] == 6 else SOURCE_REGION_PROJECTION_SCHEMA,
        "source_artifact_sha256": partition["source_artifact_sha256"],
        "regions": [
            {
                "id": raw["id"],
                "kind": raw["kind"],
                "source_quote_sha256": raw["source_anchor"]["quoted_text_sha256"],
                "line_count": (
                    int(raw["source_anchor"]["line_end"])
                    - int(raw["source_anchor"]["line_start"])
                    + 1
                ),
            }
            for raw in partition["regions"]
        ],
        SOURCE_ITEM_REGIONS_FIELD: dict(partition[SOURCE_ITEM_REGIONS_FIELD]),
        CANDIDATE_PRESENTATION_REGIONS_FIELD: dict(
            partition[CANDIDATE_PRESENTATION_REGIONS_FIELD]
        ),
        PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD: dict(
            partition[PROSE_DEFINITION_PRESENTATION_REGIONS_FIELD]
        ),
        PROMOTED_SOURCE_ITEMS_FIELD: list(partition[PROMOTED_SOURCE_ITEMS_FIELD]),
    }
    presentations = partition.get(SOURCE_ITEM_PRESENTATION_REGIONS_FIELD)
    if isinstance(presentations, Mapping) and any(
        set(assigned.values()) != {partition[SOURCE_ITEM_REGIONS_FIELD][item_id]}
        for item_id, assigned in presentations.items()
    ):
        result[SOURCE_ITEM_PRESENTATION_REGIONS_FIELD] = {
            item_id: dict(assigned) for item_id, assigned in presentations.items()
        }
    if SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD in partition:
        result[SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD] = partition[SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD]
    if CANDIDATE_PRESENTATION_ORIGINS_FIELD in partition:
        result[CANDIDATE_PRESENTATION_ORIGINS_FIELD] = partition[CANDIDATE_PRESENTATION_ORIGINS_FIELD]
    if partition["schema"] == 7:
        result[SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD] = partition[SOURCE_ITEM_NONCANONICAL_PRESENTATIONS_FIELD]
        result[SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD] = partition[SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD]
    return result


def primary_source_region_projection(source_map: object) -> dict[str, object]:
    """Return only complete main-region bytes plus their classification witnesses."""

    complete = source_region_partition_projection(source_map)
    assert isinstance(source_map, Mapping)
    review = source_map["source_named_result_inventory_review"]
    assert isinstance(review, Mapping)
    partition = review[SOURCE_REGION_PARTITION_FIELD]
    assert isinstance(partition, Mapping)
    kind_by_id = {
        str(raw["id"]): str(raw["kind"])
        for raw in partition["regions"]
        if isinstance(raw, Mapping)
    }
    main_ids = {
        region_id
        for region_id, kind in kind_by_id.items()
        if kind == SOURCE_PRIMARY_REGION_KIND
    }
    primary_item_regions = {
        str(item): str(region)
        for item, region in partition[SOURCE_ITEM_REGIONS_FIELD].items()
        if str(region) in main_ids
    }
    promoted = list(partition[PROMOTED_SOURCE_ITEMS_FIELD])
    promoted_ids = {str(raw["source_item"]) for raw in promoted}
    # A promoted appendix item's exact source bundle is retained later in its
    # semantic row. Its promotion decision belongs here; unrelated appendix
    # region bytes remain outside the terminal main-review identity.
    result = {
        "schema": 1,
        "main_regions": [
            region
            for region, raw in zip(
                complete["regions"], partition["regions"], strict=True
            )
            if isinstance(raw, Mapping) and raw.get("kind") == SOURCE_PRIMARY_REGION_KIND
        ],
        "primary_source_item_regions": primary_item_regions,
        "promoted_source_items": promoted,
        "primary_source_item_ids": sorted(set(primary_item_regions) | promoted_ids),
    }
    if SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD in partition:
        result[SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD] = {
            item_id: rows for item_id, rows in partition[SOURCE_ITEM_PRESENTATION_ORIGINS_FIELD].items()
            if item_id in set(primary_item_regions) | promoted_ids}
    if partition["schema"] == 7:
        result["schema"] = 2
        result[SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD] = {
            sid: row for sid, row in partition[SOURCE_ITEM_PRIMARY_LOCATIONS_FIELD].items()
            if sid in set(primary_item_regions) | promoted_ids}
    return result


def selected_terminal_source_item_ids(
    source_map: object,
    policy: ResolvedCloseoutReviewPolicy,
) -> frozenset[str] | None:
    """Select source-item seeds for one terminal review.

    ``None`` denotes all selected items. ``main_primary`` returns source-classified
    main entries and explicit promotions; semantic prerequisites governing those
    seeds are added from Lean-emitted statement/definition edges by the caller.
    """

    if policy.repeat_final_scope == CLOSEOUT_REPEAT_SCOPE_ALL_SELECTED:
        return None
    if policy.repeat_final_scope != CLOSEOUT_REPEAT_SCOPE_MAIN_PRIMARY:
        raise SourceReviewScopeError("unsupported terminal repeat/final scope")
    if isinstance(source_map, Mapping):
        review = source_map.get("source_named_result_inventory_review")
        partition = review.get(SOURCE_REGION_PARTITION_FIELD) if isinstance(review, Mapping) else None
        if isinstance(partition, Mapping) and any(
                region is None for region in partition.get(SOURCE_ITEM_REGIONS_FIELD, {}).values()):
            raise SourceReviewScopeError("main_primary cannot omit items with unestablished primary-paper placement")
        if isinstance(partition, Mapping) and _unlocated_named_statement_ids(source_map, partition):
            raise SourceReviewScopeError("main_primary requires established named-result statement locations")
    primary = primary_source_region_projection(source_map)
    return frozenset(str(value) for value in primary["primary_source_item_ids"])

"""Documentary parent presentations for an exact existing statement-map version.

The optional companion supplies grouping coordinates, not source statements or
judgments. The source map and named-presentation index remain the authorities.
Clause allocation is explicitly curator-declared; byte checks do not judge its
mathematical correspondence. No parent outcome or alias equivalence is inferred.
"""
from __future__ import annotations

import json
from pathlib import Path

import jsonschema

from scripts.source_artifact_companion import (
    semantic_review_source_identity, source_text_companion_validation_issues,
)
from scripts.source_edition_metadata import digest, retained_path, _read, _unique
from scripts.source_named_result_index import (
    byte_pinned_anchor_covers_presentation, extract_named_result_presentations,
)
from scripts.source_review_scope import (
    current_source_region_partition_errors, source_region_input_paths,
)

PATH = "audit/source_result_groups.json"
SCHEMA_PATH = "config/source_result_groups.schema.json"
GROUP_KEY = ("paper", "source_map_sha256", "group_record_sha256", "group_origin_pointer")
MEMBER_KEY = GROUP_KEY + ("member_origin_pointer",)
TABLE_KEYS = {
    "source_result_groups": GROUP_KEY,
    "source_result_group_members": MEMBER_KEY,
    "source_result_group_atoms": MEMBER_KEY + ("source_claim_atom_id",),
}
TABLE_FIELDS = {
    "source_result_groups": "group_native_id source_kind native_label printed_label source_artifact_path source_artifact_sha256 line_start line_end slice_sha256 source_region_id source_region_kind member_roster_state validation_state mathematical_review",
    "source_result_group_members": "source_item_id source_anchor_origin_pointer member_granularity clause_line_start clause_line_end clause_slice_sha256 membership_basis",
    "source_result_group_atoms": "source_item_id",
}


class GroupingError(ValueError):
    pass


def _atom_binds_anchor(atom, anchor, paper):
    """Authenticate one literal source slice, allowing local/repository paths."""
    prefix = f"papers/{paper}/"
    local = anchor["path"].removeprefix(prefix)
    paths = {local, prefix + local}
    locators = {f"{path}:{anchor['line_start']}-{anchor['line_end']}" for path in paths}
    if anchor["line_start"] == anchor["line_end"]:
        locators.update(f"{path}:{anchor['line_start']}" for path in paths)
    return (atom.get("source_quote_sha256") == anchor["quoted_text_sha256"]
            and atom.get("source_locator") in locators)


def validate(folder: Path, source_map: dict, source_ref: dict, record: dict, *, snapshot=None):
    """Check exact frozen documentary inputs; grant no semantic or coverage credit."""
    root = folder.resolve().parents[1]
    schema = json.loads(_read(retained_path(root, SCHEMA_PATH), snapshot), object_pairs_hook=_unique)
    try:
        jsonschema.Draft7Validator(schema).validate(record)
    except jsonschema.ValidationError as error:
        raise GroupingError("malformed result grouping: " + error.message) from error
    if record["paper"] != folder.name or source_map.get("paper") != folder.name:
        raise GroupingError("result grouping paper mismatch")
    if record["source_map_ref"] != source_ref:
        raise GroupingError("result grouping binds another source-map version")
    map_path = retained_path(root, f"papers/{folder.name}/audit/paper_statement_map.json")
    if source_ref != {"path": map_path.relative_to(root).as_posix(), "sha256": digest(_read(map_path, snapshot))}:
        raise GroupingError("result grouping source-map bytes changed")
    if json.loads(_read(map_path, snapshot), object_pairs_hook=_unique) != source_map:
        raise GroupingError("result grouping map payload differs from its retained bytes")
    items = source_map.get("items")
    if type(source_map.get("schema")) is not int or source_map["schema"] != 1 or not isinstance(items, dict):
        raise GroupingError("result grouping requires a schema-1 source inventory")
    for source_input in source_region_input_paths(folder, source_map, repository_root=root):
        retained_path(root, source_input.relative_to(root).as_posix())
        if snapshot is not None:
            _read(source_input, snapshot)
    companion_issues = source_text_companion_validation_issues(
        folder, source_map, repository_root=root, file_bytes_override=snapshot)
    if companion_issues:
        raise GroupingError("result grouping source companion: " + "; ".join(issue.message for issue in companion_issues))
    canonical_path, canonical_sha = semantic_review_source_identity(source_map)
    canonical_path = canonical_path if canonical_path.startswith("papers/") else f"papers/{folder.name}/{canonical_path}"
    source_path = retained_path(root, canonical_path)
    if not source_path.is_relative_to(folder.resolve()):
        raise GroupingError("result grouping source must belong to the owning paper")
    raw = _read(source_path, snapshot)
    if digest(raw) != canonical_sha:
        raise GroupingError("result grouping canonical source bytes changed")
    text = raw.decode("utf-8").replace("\r\n", "\n")
    lines = text.split("\n")
    review = source_map.get("source_named_result_inventory_review", {})
    presentations = extract_named_result_presentations(text,
        source_path=canonical_path,
        environment_kinds=review.get("environment_kinds"), heading_kinds=review.get("heading_kinds"))
    seen_ids, seen_presentations = set(), set()
    origins = None

    def checked_slice(anchor):
        start, end = anchor["line_start"], anchor["line_end"]
        if end < start or end > len(lines):
            raise GroupingError("result grouping source slice has invalid bounds")
        value = "\n".join(lines[start-1:end])
        if digest(value.encode()) != anchor["slice_sha256"]:
            raise GroupingError("result grouping source slice changed")
        return value

    for group in record["groups"]:
        if group["id"] in seen_ids:
            raise GroupingError("duplicate result group ID")
        seen_ids.add(group["id"])
        anchor = group["presentation_anchor"]
        if anchor["artifact_ref"] != {"path": canonical_path, "sha256": canonical_sha}:
            raise GroupingError("result group must bind the canonical source artifact")
        parent_text = checked_slice(anchor)
        coordinate = (anchor["line_start"], anchor["line_end"])
        if coordinate in seen_presentations:
            raise GroupingError("duplicate parent presentation")
        seen_presentations.add(coordinate)
        matches = [p for p in presentations if (p.line_start, p.line_end) == coordinate
                   and p.kind == group["source_kind"] and p.label == group["native_label"]]
        if len(matches) != 1:
            raise GroupingError("parent is not one exact independently indexed named presentation")
        seen_members = set()
        for member in group["members"]:
            sid = member["source_item_id"]
            if sid in seen_members:
                raise GroupingError("duplicate member item within a result group")
            seen_members.add(sid)
            item = items.get(sid)
            if not isinstance(item, dict) or item.get("source_kind") != group["source_kind"]:
                raise GroupingError("group member is absent or has another source kind")
            atoms = item.get("source_claim_atoms", [])
            if not isinstance(atoms, list) or not all(isinstance(atom, dict) for atom in atoms):
                raise GroupingError("group member source atoms must be a list of objects")
            ids = [atom.get("id") for atom in atoms]
            if not all(isinstance(atom_id, str) and atom_id for atom_id in ids):
                raise GroupingError("group member source atom IDs must be nonempty strings")
            if len(ids) != len(set(ids)) or not set(member["source_claim_atom_ids"]) <= set(ids):
                raise GroupingError("group member selects absent or ambiguous source atoms")
            anchors = item.get("source_anchor_evidence", [])
            index = member["source_anchor_index"]
            if index >= len(anchors) or not byte_pinned_anchor_covers_presentation(
                    anchors[index], matches[0], source_text=text, source_path=canonical_path):
                raise GroupingError("group member lacks a current complete parent-presentation anchor")
            clause = member["clause_anchor"]
            if not (anchor["line_start"] <= clause["line_start"] <= clause["line_end"] <= anchor["line_end"]):
                raise GroupingError("member clause lies outside its parent presentation")
            clause_text = checked_slice(clause)
            if not clause_text.strip() or parent_text.count(clause_text) != 1:
                raise GroupingError("member clause must occur uniquely within the parent presentation")
            same = (clause["line_start"], clause["line_end"]) == coordinate
            if same != (member["member_granularity"] == "whole_result"):
                raise GroupingError("member granularity disagrees with its source slice")
            canonical_clause = {
                "path": canonical_path, "line_start": clause["line_start"],
                "line_end": clause["line_end"], "quoted_text_sha256": clause["slice_sha256"],
            }
            for atom in atoms:
                if atom.get("id") not in member["source_claim_atom_ids"]:
                    continue
                if atom.get("source_quote_sha256") == anchors[index]["quoted_text_sha256"]:
                    if not _atom_binds_anchor(atom, anchors[index], folder.name):
                        raise GroupingError("selected atom locator does not bind the member's parent presentation")
                    continue
                # A canonical clause needs no raw-to-transcription origin.
                # Bind the exact declared clause, not any nearby parent slice.
                if _atom_binds_anchor(atom, canonical_clause, folder.name):
                    continue
                # The existing source owner authenticates this documentary
                # raw-to-transcription origin. Hash equality alone cannot bind
                # a neighboring source claim or establish semantic equivalence.
                if origins is None:
                    errors = current_source_region_partition_errors(folder, source_map,
                                                                     file_bytes_override=snapshot)
                    if errors:
                        raise GroupingError("selected atom source origin: " + "; ".join(errors))
                    origins = review["source_region_partition"].get("source_item_presentation_origins", {})
                origin = origins.get(sid, {}).get(str(index))
                if not isinstance(origin, dict) or origin.get("basis") != "reconciliation_core_anchor":
                    raise GroupingError("selected atom lacks a validated named-presentation origin")
                raw_anchor = origin["canonical_anchor"]
                if (not _atom_binds_anchor(atom, raw_anchor, folder.name)
                    or origin["semantic_anchor"] != {k: anchors[index][k] for k in
                        ("path", "line_start", "line_end", "quoted_text_sha256")}
                    or (origin["presentation_kind"], origin["presentation_label"]) !=
                        (group["source_kind"], group["native_label"])):
                    raise GroupingError("selected atom does not bind the member's parent presentation")
    return record


def project(folder, source_map, source_ref, tables, capture, captured, absent):
    """Append grouping and member tables using the caller's frozen transaction."""
    path = folder / PATH
    if not path.exists() and not path.is_symlink():
        absent.add(path)
        return None
    raw, record_ref = capture(path)
    record = json.loads(raw, object_pairs_hook=_unique)
    _, schema_ref = capture(folder.parents[1] / SCHEMA_PATH)
    for source_path in source_region_input_paths(folder, source_map, repository_root=folder.parents[1]):
        capture(retained_path(folder.parents[1], source_path.relative_to(folder.parents[1]).as_posix()))
    validate(folder, source_map, source_ref, record, snapshot=captured)
    regions = [r for r in tables["source_regions"] if r["paper"] == folder.name
               and r["source_map_sha256"] == source_ref["sha256"]]
    for index, group in enumerate(record["groups"]):
        pointer = f"/groups/{index}"
        key = {"paper": folder.name, "source_map_sha256": source_ref["sha256"],
               "group_record_sha256": record_ref["sha256"], "group_origin_pointer": pointer}
        anchor = group["presentation_anchor"]
        # A registered transcription uses different line coordinates from the
        # region owner's raw inventory. Join the exact selected presentations,
        # whose physical origins that owner already validated, in either format.
        selected_presentations = []
        for member in group["members"]:
            sid = member["source_item_id"]
            escaped = sid.replace("~", "~0").replace("/", "~1")
            source_pointer = f"/items/{escaped}/source_anchor_evidence/{member['source_anchor_index']}"
            matches = [r for r in tables.get("source_item_presentations", [])
                if (r["paper"], r["source_map_sha256"], r["source_item_id"], r["source_anchor_origin_pointer"]) ==
                   (folder.name, source_ref["sha256"], sid, source_pointer)
                and r["anchor_validation_state"] == "current_source_owner_checked"]
            if len(matches) == 1:
                selected_presentations.append(matches[0])
        region_ids = {row["source_region_id"] for row in selected_presentations}
        region = ([r for r in regions if r["source_region_id"] in region_ids]
                  if len(selected_presentations) == len(group["members"])
                  and len(region_ids) == 1 and None not in region_ids else [])
        tables["source_result_groups"].append({**key, "group_native_id": group["id"],
            **{k: group[k] for k in ("source_kind", "native_label", "printed_label", "member_roster_state")},
            "source_artifact_path": anchor["artifact_ref"]["path"],
            "source_artifact_sha256": anchor["artifact_ref"]["sha256"],
            **{k: anchor[k] for k in ("line_start", "line_end", "slice_sha256")},
            "source_region_id": region[0]["source_region_id"] if len(region) == 1 else None,
            "source_region_kind": region[0]["source_region_kind"] if len(region) == 1 else None,
            "validation_state": "exact_named_presentation_and_declared_members_checked",
            "mathematical_review": "not_issued"})
        for offset, member in enumerate(group["members"]):
            mkey = {**key, "member_origin_pointer": pointer + f"/members/{offset}"}
            clause = member["clause_anchor"]
            sid = member["source_item_id"]
            escaped = sid.replace("~", "~0").replace("/", "~1")
            tables["source_result_group_members"].append({**mkey, "source_item_id": sid,
                "source_anchor_origin_pointer": f"/items/{escaped}/source_anchor_evidence/{member['source_anchor_index']}",
                "member_granularity": member["member_granularity"],
                "clause_line_start": clause["line_start"], "clause_line_end": clause["line_end"],
                "clause_slice_sha256": clause["slice_sha256"], "membership_basis": member["membership_basis"]})
            for atom in member["source_claim_atom_ids"]:
                tables["source_result_group_atoms"].append({**mkey, "source_item_id": sid,
                    "source_claim_atom_id": atom})
    return schema_ref

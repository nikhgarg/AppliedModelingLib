#!/usr/bin/env python3
"""Validate portable comparison shape and source/target joins, not proofs or judgments."""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

import jsonschema
from referencing import Registry, Resource
from referencing.jsonschema import DRAFT7

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

CONFIG = Path(__file__).resolve().parents[1] / "config"
MISSING = object()
SCHEMAS = (
    "target_bindings.schema.json", "portable_result_comparison.schema.json",
    "result_classification_v2.schema.json", "classification_impact_annotations.schema.json",
    "result_classification_intake.schema.json", "audit_learning_observation.schema.json",
    "report_sections.schema.json",
)


def parse_json(raw: bytes):
    """Reject ambiguous duplicate object keys."""
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON key: {key}")
            result[key] = value
        return result
    def reject_constant(value):
        raise ValueError(f"invalid JSON number: {value}")
    return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant)


def read_json(path: Path):
    raw = path.read_bytes()
    return raw, parse_json(raw)


def validate(source_bytes: bytes, bindings: object, comparisons: object,
             intake: object = MISSING) -> list[str]:
    """Return shape and link errors using the exact source-map bytes."""
    try:
        source = parse_json(source_bytes)
    except (ValueError, UnicodeDecodeError) as exc:
        return [f"invalid source map: {exc}"]
    schemas = {name: json.loads((CONFIG / name).read_text()) for name in SCHEMAS}
    registry = Registry().with_resources(
        ((CONFIG / name).as_uri(), Resource.from_contents(schema, default_specification=DRAFT7))
        for name, schema in schemas.items()
    )
    def shape(name, value):
        schema = {"$id": (CONFIG / name).as_uri(), **schemas[name]}
        return [f"{name}: {error.message}" for error in
                jsonschema.Draft7Validator(schema, registry=registry).iter_errors(value)]
    problems = shape("target_bindings.schema.json", bindings)
    if not isinstance(comparisons, list):
        problems.append("comparisons must be a list")
    else:
        for row in comparisons:
            problems.extend(shape("portable_result_comparison.schema.json", row))
    if intake is not MISSING:
        problems.extend(shape("result_classification_intake.schema.json", intake))
    if problems:
        return problems
    if not isinstance(source, dict) or not isinstance(source.get("items"), dict):
        return ["source map must contain an item dictionary"]
    paper, items = source.get("paper"), source["items"]
    if not isinstance(paper, str) or not paper.strip():
        return ["source map needs a paper identity"]
    from scripts.source_review_input import SourceReviewInputError, reported_statement_placement

    digest = hashlib.sha256(source_bytes).hexdigest()
    clauses = {}
    for item_id, item in items.items():
        if not item_id.strip():
            problems.append("source map needs nonblank source-item IDs")
            continue
        if isinstance(item, dict):
            try:
                reported_statement_placement(item)
            except SourceReviewInputError as exc:
                problems.append(f"{item_id}: {exc}")
        atoms = item.get("source_claim_atoms", []) if isinstance(item, dict) else None
        if not isinstance(atoms, list) or any(not isinstance(a, dict) or
                not isinstance(a.get("id"), str) or not a["id"].strip() for a in atoms):
            problems.append(f"{item_id}: malformed source claim atoms")
            continue
        ids = [a["id"] for a in atoms]
        if len(ids) != len(set(ids)):
            problems.append(f"{item_id}: duplicate source claim atom")
        clauses[item_id] = set(ids)
    targets, links = {}, {}
    target_platform_ids, platform_targets = {}, {}
    for b in bindings:
        tid, sid = b["target_id"], b["source_item_id"]
        if b["paper"] != paper or b["source_map_sha256"] != digest:
            problems.append(f"{tid}: source-map identity differs")
        if sid not in clauses or not set(b["source_claim_atom_ids"]) <= clauses[sid]:
            problems.append(f"{tid}: source item or clauses do not resolve")
        identity = (b["lean_declaration"], b["target_sha256"], b.get("preamble_sha256"))
        previous = targets.get(tid)
        if previous and (previous[:2] != identity[:2] or
                         (previous[2] and identity[2] and previous[2] != identity[2])):
            problems.append(f"{tid}: conflicting target identity")
        if previous is None or (previous[2] is None and identity[2] is not None):
            targets[tid] = identity
        platform_id = b.get("theorem_id")
        if platform_id is not None:
            if tid in target_platform_ids and target_platform_ids[tid] != platform_id:
                problems.append(f"{tid}: conflicting platform theorem identity")
            if platform_id in platform_targets and platform_targets[platform_id] != tid:
                problems.append(f"{platform_id}: platform theorem bound to multiple target IDs")
            target_platform_ids[tid] = platform_id
            platform_targets[platform_id] = tid
        key = (sid, tid)
        if key in links:
            problems.append(f"{tid}: duplicate source-item binding for {sid}")
        links[key] = set(b["source_claim_atom_ids"])
    seen = set()
    from scripts import classification_rules as classification

    for row in comparisons:
        cid, sid, tid = row["comparison_id"], row["source_item_id"], row["target_id"]
        if cid in seen:
            problems.append(f"{cid}: duplicate comparison ID")
        seen.add(cid)
        if row["paper"] != paper or row["source_map_sha256"] != digest:
            problems.append(f"{cid}: source-map identity differs")
        if row.get("candidate_source_error") and intake is MISSING:
            problems.append(f"{cid}: source-error finding requires an intake record")
        if (sid, tid) not in links or not set(row["source_claim_atom_ids"]) <= links[(sid, tid)]:
            problems.append(f"{cid}: source clauses or target binding do not resolve")
        proposed = row["proposed_classification"]
        try:
            coverage = "partial" if proposed in {"unresolved", "formalization_gap", "incorrect"} else "proved"
            resolved = classification.resolve_facts(
                {**row["facts"], "proof_coverage": coverage},
                comparison_policy=classification.policy("result-comparison-2026-10-12"))
            if proposed != "unresolved" and resolved != proposed:
                problems.append(f"{cid}: proposed {proposed} conflicts with recorded facts ({resolved})")
        except classification.ClassificationError as exc:
            problems.append(f"{cid}: proposed {proposed} conflicts with recorded facts: {exc}")
        for change in (*row["facts"]["premise_findings"], *row["facts"]["material_differences"]):
            evidence = change.get("source_error_evidence")
            if evidence is None:
                continue
            from scripts.source_claim_atom_schema import obligation_source_component_sha256
            from scripts.source_review_input import source_semantic_input_bundle, validated_approved_review_contexts

            try:
                item = items[sid]
                atoms = {atom["id"]: atom for atom in item["source_claim_atoms"]}
                _, bundle_sha, bundle_error = source_semantic_input_bundle(item, require_context_roles=True)
                contexts, context_error = validated_approved_review_contexts(item)
                selected = evidence["source_claim_atom_ids"]
                components = {atom: obligation_source_component_sha256(atoms[atom]) for atom in selected}
                if (bundle_error or context_error or not set(selected) <= set(row["source_claim_atom_ids"])
                        or not all(components.values()) or evidence["source_component_sha256s"] != components
                        or evidence["source_bundle_sha256"] != bundle_sha
                        or evidence["governing_context_sha256"] != classification.digest(contexts)):
                    problems.append(f"{cid}: source-error evidence differs from recorded source identities")
            except (KeyError, TypeError, ValueError):
                problems.append(f"{cid}: source-error evidence lacks recorded source identities")
    if intake is not MISSING:
        from scripts.audit_learning_observations import (
            ObservationError, context_supply_errors, validate_finding, validate_request, validate_scope_clauses,
        )

        if intake["paper"] != paper or intake["source_map_item_ids"] != sorted(items):
            problems.append("intake: paper or complete source inventory does not resolve")
        if intake["input_files"].get("audit/paper_statement_map.json") != digest:
            problems.append("intake: source-map identity differs or is missing")
        findings = intake.get("findings", [])
        requests = intake.get("context_requests", [])
        by_id = {finding["id"]: finding for finding in findings}
        if len(by_id) != len(findings) or len({request["id"] for request in requests}) != len(requests):
            problems.append("intake: duplicate finding or request ID")
        problems.extend(context_supply_errors(intake.get("context_supplies", []), requests))
        scopes = [{"paper": paper, "source_item_ids": sorted(items),
                   "clause_ids": sorted(set().union(*clauses.values()))}]
        for row in comparisons:
            finding_id = row.get("candidate_source_error", {}).get("finding_id")
            if not finding_id:
                continue
            finding = by_id.get(finding_id, {})
            scoped = any(
                scope.get("paper") == paper and row["source_item_id"] in scope.get("source_item_ids", [])
                and ((finding.get("clause_scope") == "whole_items" and not scope.get("clause_ids")) or
                     (finding.get("clause_scope") == "selected_clauses" and
                      set(row["source_claim_atom_ids"]) <= set(scope.get("clause_ids", []))))
                for scope in finding.get("affected_scopes", [])
            )
            if finding.get("kind") != "source_error_claim" or not scoped:
                problems.append(f"{row['comparison_id']}: source-error finding is missing or outside comparison scope")
        for finding in findings:
            try:
                validate_finding(finding, scopes)
            except (ObservationError, ValueError, TypeError) as exc:
                problems.append(f"{finding['id']}: {exc}")
            for scope in finding["affected_scopes"]:
                item_ids, clause_ids = scope["source_item_ids"], set(scope["clause_ids"])
                allowed = set().union(*(clauses.get(sid, set()) for sid in item_ids))
                if (scope["paper"] != paper or not set(item_ids) <= set(clauses) or
                    not clause_ids <= allowed or
                    (finding["clause_scope"] == "selected_clauses" and
                     any(not (clause_ids & clauses.get(sid, set())) for sid in item_ids))):
                    problems.append(f"{finding['id']}: finding scope does not resolve")
                try:
                    validate_scope_clauses(scope, clauses)
                except ObservationError as exc:
                    problems.append(f"{finding['id']}: finding scope does not resolve: {exc}")
            for target in finding.get("lean_targets", []):
                if "target_id" not in target:
                    continue
                tid = target["target_id"]
                identity = targets.get(tid)
                scoped = any(
                    (sid, tid) in links and (finding.get("clause_scope") != "selected_clauses" or
                        bool(links[(sid, tid)] & set(scope.get("clause_ids", []))))
                    for scope in finding.get("affected_scopes", []) if scope.get("paper") == paper
                    for sid in scope.get("source_item_ids", [])
                )
                if (identity is None or identity[0] != target.get("declaration") or
                    (target.get("target_sha256") is not None and identity[1] != target["target_sha256"]) or
                    not scoped):
                    problems.append(f"{finding['id']}: target ID does not match its scoped binding")
        for request in requests:
            finding = by_id.get(request["finding_id"])
            if finding is None:
                problems.append(f"{request['id']}: finding ID does not resolve")
                continue
            try:
                validate_request(request, finding)
            except (ObservationError, ValueError, TypeError) as exc:
                problems.append(f"{request['id']}: {exc}")
            selector = request["selector"]
            allowed = set().union(*(clauses.get(sid, set()) for sid in selector["source_item_ids"]))
            if (selector["paper"] != paper or not set(selector["source_item_ids"]) <= set(clauses) or
                    not set(selector["clause_ids"]) <= allowed):
                problems.append(f"{request['id']}: request source scope does not resolve")
            try:
                validate_scope_clauses(selector, clauses)
            except ObservationError as exc:
                problems.append(f"{request['id']}: request source scope does not resolve: {exc}")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_map", type=Path)
    parser.add_argument("bindings", type=Path)
    parser.add_argument("comparisons", type=Path)
    parser.add_argument("--intake", type=Path)
    args = parser.parse_args()
    try:
        raw = args.source_map.read_bytes()
        _, bindings = read_json(args.bindings)
        _, comparisons = read_json(args.comparisons)
        intake = read_json(args.intake)[1] if args.intake else MISSING
        errors = validate(raw, bindings, comparisons, intake)
    except (OSError, ValueError, jsonschema.exceptions.SchemaError) as exc:
        errors = [str(exc)]
    if errors:
        for error in errors:
            print(error)
        return 1
    print("Valid record shapes and source/target links; no proof or judgment was accepted.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

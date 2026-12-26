"""Validate retained portable paper inputs without asserting review or proof acceptance."""
from __future__ import annotations

import hashlib
import re
from pathlib import Path
from typing import Mapping

from scripts import classification_rules as rc
from scripts.validate_portable_classification import parse_json


def _at(value: object, selector: str):
    """Resolve a literal JSON pointer without accepting malformed array indexes."""
    if not isinstance(selector, str) or (selector and not selector.startswith("/")):
        raise ValueError("invalid JSON pointer")
    for token in selector[1:].split("/") if selector else []:
        if re.search(r"~(?![01])", token):
            raise ValueError("invalid JSON pointer escape")
        token = token.replace("~1", "/").replace("~0", "~")
        try:
            if isinstance(value, list):
                if not re.fullmatch(r"0|[1-9][0-9]*", token):
                    raise ValueError("invalid array index")
                value = value[int(token)]
            else:
                value = value[token]
        except (KeyError, IndexError, ValueError, TypeError) as exc:
            raise ValueError("native JSON pointer unavailable: " + selector) from exc
    return value


def source_atom_anchor_error(item: Mapping) -> str:
    """Require every selected atom to identify an anchor for its own item."""
    anchors, atoms = item.get("source_anchor_evidence"), item.get("source_claim_atoms", [])
    if not isinstance(anchors, list) or not isinstance(atoms, list):
        return "source anchors or claim atoms are malformed"
    from scripts.source_claim_atom_schema import (
        EXACT_CLAUSE_IDENTITY_SCHEMA, VERBATIM_CLAUSE_FIELD,
        exact_clause_occurrences, identity_schema,
    )

    quotes = {}
    for anchor in anchors:
        if isinstance(anchor, Mapping) and isinstance(anchor.get("quoted_text_sha256"), str):
            quotes.setdefault(anchor["quoted_text_sha256"], []).append(anchor.get("quoted_text"))
    for atom in atoms:
        if (not isinstance(atom, Mapping) or not isinstance(atom.get("source_quote_sha256"), str)
                or atom["source_quote_sha256"] not in quotes):
            return "source atom must identify one of its source anchors"
        schema = identity_schema(atom)
        if (schema is None or (schema != EXACT_CLAUSE_IDENTITY_SCHEMA
                               and atom.get(VERBATIM_CLAUSE_FIELD) is not None)):
            return "source atom has an invalid clause identity schema"
        if schema == EXACT_CLAUSE_IDENTITY_SCHEMA:
            selected = quotes[atom["source_quote_sha256"]]
            if any(not isinstance(quote, str) or exact_clause_occurrences(
                    atom, quote.replace("\r\n", "\n").replace("\r", "\n")) != 1
                   for quote in selected):
                return "source atom verbatim clause must occur exactly once in its selected source anchor"
    return ""


def reviewed_target_errors(review: Mapping, bindings: list) -> tuple[str, ...]:
    """Check recorded review-time hashes, leaving absent historical hashes unknown."""
    if "reviewed_target" not in review:
        return ()
    target = review["reviewed_target"]
    expected_keys = {"formal_statement_sha256", "preamble_sha256"}
    if (not bindings or not isinstance(target, Mapping) or set(target) != expected_keys
            or any(not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{64}", value)
                   for value in target.values())
            or any(target != {"formal_statement_sha256": b.get("target_sha256"),
                              "preamble_sha256": b.get("preamble_sha256")} for b in bindings)):
        return ("review-time target statement or preamble differs from the current binding",)
    return ()


def binding_snapshot_errors(bindings: list, theorems: list, *, id_field: str = "target_id") -> tuple[str, ...]:
    """Bind declared target identities to retained theorem bytes."""
    try:
        snapshots, snapshot_ids = {}, {}
        for theorem in theorems:
            identity = (theorem["theorem_name"],
                        hashlib.sha256(theorem["formal_statement"].encode()).hexdigest(),
                        hashlib.sha256(theorem["preamble"].encode()).hexdigest())
            tid = theorem[id_field]
            if tid in snapshots and snapshots[tid] != identity:
                return (f"conflicting retained theorem snapshots: {tid}",)
            snapshots[tid] = identity
            extra_ids = snapshot_ids.setdefault(tid, {})
            for field in ("target_id", "theorem_id"):
                value = theorem.get(field)
                if field == id_field or value is None:
                    continue
                if (not isinstance(value, str) or not value.strip()
                        or (field in extra_ids and extra_ids[field] != value)):
                    return (f"conflicting retained theorem identities: {tid}",)
                extra_ids[field] = value
        problems = []
        for binding in bindings:
            tid = binding.get(id_field)
            if not isinstance(tid, str) or not tid:
                problems.append(f"completed target binding lacks {id_field}")
            elif snapshots.get(tid) != (binding["lean_declaration"],
                    binding["target_sha256"], binding["preamble_sha256"]):
                problems.append(f"target binding differs from retained theorem: {tid}")
            elif any(binding.get(field) is not None and binding[field] != value
                     for field, value in snapshot_ids.get(tid, {}).items()):
                problems.append(f"target binding has conflicting retained theorem identity: {tid}")
        return tuple(problems)
    except (KeyError, TypeError, AttributeError):
        return ("target binding or retained theorem is malformed",)


def paper_source_path(folder: Path, name: object) -> Path:
    """Resolve either supported source path spelling inside the owning paper."""
    from scripts.source_artifact_companion import resolve_paper_source_artifact_path

    path, error = resolve_paper_source_artifact_path(
        folder, name, repository_root=folder.resolve().parents[1])
    if path is None:
        raise ValueError(error)
    return path


def paper_errors(folder: Path) -> tuple[str, ...]:
    """Check retained source, intake and pending comparisons for one paper.

    This is a portable input check, not a proof or review credential.
    """
    from scripts.result_classification_intake import errors as intake_errors
    from scripts.source_review_input import (
        _verbatim_anchor_quotes, source_anchor_file_error, source_semantic_input_bundle,
    )

    folder = folder.resolve()
    audit = folder / "audit"
    source_path = audit / "paper_statement_map.json"
    from scripts.validate_portable_classification import validate
    paths = (source_path, audit / "target_bindings.json", audit / "comparison_facts_pending.json",
             audit / "result_classification_intake.json")
    try:
        source_raw, bindings_raw, comparisons_raw, intake_raw = (path.read_bytes() for path in paths)
        source, bindings, comparisons, intake = (parse_json(raw) for raw in
                                                  (source_raw, bindings_raw, comparisons_raw, intake_raw))
    except (OSError, ValueError) as exc:
        return (f"portable package input unavailable or invalid: {exc}",)
    problems = list(validate(source_raw, bindings, comparisons, intake))
    if problems:
        return tuple(problems)
    problems.extend(intake_errors(folder, intake))
    try:
        artifact_name = source.get("source_artifact_path")
        if not isinstance(artifact_name, str) or not artifact_name.strip() or "\0" in artifact_name:
            raise ValueError("invalid source artifact path")
        artifact = paper_source_path(folder, artifact_name)
        if (not artifact.is_relative_to(folder) or not artifact.is_file()
                or hashlib.sha256(artifact.read_bytes()).hexdigest() != source.get("source_artifact_sha256")):
            problems.append("missing or changed source artifact")
    except (OSError, ValueError, RuntimeError):
        problems.append("missing or changed source artifact")
    if "source_edition_metadata" in source or "source_claim_versions" in source or any(
            "source_edition_binding" in item for item in source.get("items", {}).values()):
        from scripts import source_edition_metadata as editions

        try:
            editions.validate(folder, source)
        except (OSError, ValueError, TypeError, KeyError) as exc:
            problems.append(f"source edition metadata: {exc}")
    for item_id, item in source.get("items", {}).items():
        _, _, problem = _verbatim_anchor_quotes(item.get("source_anchor_evidence"), label="source")
        if not problem:
            problem = source_anchor_file_error(folder, item)
        if not problem:
            _, _, problem = source_semantic_input_bundle(
                item, require_context_roles=True, include_approved_contexts=False
            )
        if not problem:
            for context in item.get("semantic_context_requirements", []):
                problem = source_anchor_file_error(folder, context)
                if problem:
                    problem = "semantic context: " + problem
                    break
        if not problem:
            problem = source_atom_anchor_error(item)
        if problem:
            problems.append(f"{item_id}: {problem}")
    # A link is an attributed reference, not an adopted or current review.
    for row in comparisons:
        if not isinstance(row, Mapping) or not isinstance(row.get("review_refs", []), list):
            continue  # the schema reports malformed observations
        seen_links = set()
        for link in row.get("review_refs", []):
            try:
                from scripts.audit_learning_observations import _path

                ref = link["artifact_ref"]
                identity = (ref["path"], link["selector"])
                if identity in seen_links:
                    raise ValueError("duplicate review and selector")
                seen_links.add(identity)
                path = _path(folder.parent.parent, ref["path"])
                if (not path.is_relative_to(folder) or not path.is_file()
                        or ref not in intake.get("evidence_refs", [])):
                    raise ValueError("review must be a paper-local file pinned in intake")
                raw = path.read_bytes()
                if hashlib.sha256(raw).hexdigest() != ref["sha256"]:
                    raise ValueError("review bytes differ from the reference")
                _at(rc._object_from_bytes(raw, path), link["selector"])
            except (OSError, ValueError, TypeError, KeyError) as exc:
                problems.append(f"review link: {exc}")
    for row in comparisons:
        if not isinstance(row, Mapping) or not isinstance(row.get("provenance"), Mapping) or "path" not in row["provenance"]:
            continue
        try:
            from scripts.audit_learning_observations import _path
            provenance = row["provenance"]
            relative = f"papers/{folder.name}/{provenance['path']}"
            review_path = _path(folder.parent.parent, relative)
            if not review_path.is_relative_to(folder):
                raise ValueError("prior review must be paper-local")
            raw = review_path.read_bytes()
            ref = {"path": relative, "sha256": hashlib.sha256(raw).hexdigest()}
            if ref not in intake.get("evidence_refs", []) or ref["sha256"] != provenance["sha256"]:
                raise ValueError("prior review bytes are not pinned")
            review = parse_json(raw)
            if any(key in provenance and provenance[key] != review.get(key)
                   for key in ("reviewer", "model", "reviewed_at")):
                raise ValueError("prior review attribution differs")
            if "prior_verdict" in provenance and provenance["prior_verdict"] != review.get("verdict"):
                raise ValueError("prior review verdict differs")
            if "prior_categories" in provenance and provenance["prior_categories"] != review.get("categories"):
                raise ValueError("prior review categories differ")
            if "target_id" in review and review["target_id"] != row["target_id"]:
                raise ValueError("prior review target differs")
            matching = [b for b in bindings if b.get("target_id") == row["target_id"]]
            problems.extend(reviewed_target_errors(review, matching))
        except (OSError, ValueError, TypeError, KeyError) as exc:
            problems.append(f"prior review: {exc}")
    reference_path = audit / "reference_theorems.json"
    if reference_path.exists():
        try:
            raw = reference_path.read_bytes()
            refs = parse_json(raw)
            ref = {"path": f"papers/{folder.name}/audit/reference_theorems.json",
                   "sha256": hashlib.sha256(raw).hexdigest()}
            if ref not in intake.get("evidence_refs", []):
                problems.append("referenced theorem snapshots are not pinned")
            if not isinstance(refs, list):
                raise ValueError("referenced theorem snapshots must be a list")
            seen = set()
            covered_targets = {}
            for index, snapshot in enumerate(refs):
                field = "target_id" if "target_id" in snapshot else "theorem_id"
                identity = (field, snapshot[field])
                if identity in seen:
                    raise ValueError("referenced theorem snapshot identity is duplicated")
                seen.add(identity)
                selected = [b for b in bindings if b.get(field) == snapshot[field]]
                if not selected:
                    raise ValueError("referenced theorem snapshot has no target binding")
                for binding in selected:
                    covered_targets.setdefault(binding["target_id"], set()).add(index)
                if "theorem_id" in snapshot and any(b.get("theorem_id") != snapshot["theorem_id"] for b in selected):
                    raise ValueError("referenced theorem identity differs from its target binding")
                problems.extend(binding_snapshot_errors(selected, [snapshot], id_field=field))
            if any(len(covered_targets.get(binding["target_id"], ())) != 1 for binding in bindings):
                problems.append("each bound target needs exactly one referenced theorem snapshot")
        except (OSError, ValueError, TypeError, KeyError):
            problems.append("referenced theorem snapshots are malformed")
    proof_path = audit / "result_classification_proof_relationships.json"
    if proof_path.exists():
        from scripts.result_proof_relationship import material_errors

        try:
            proof = parse_json(proof_path.read_text(encoding="utf-8"))
            if not isinstance(proof, Mapping) or proof.get("paper") != folder.name:
                problems.append("proof relationship belongs to a different paper")
            else:
                problems.extend(f"proof relationship: {error}" for error in
                                material_errors(proof, repository_root=folder.parent.parent))
        except (OSError, ValueError, TypeError):
            problems.append("proof relationship is malformed or unavailable")
    if any(path.read_bytes() != raw for path, raw in zip(
            paths, (source_raw, bindings_raw, comparisons_raw, intake_raw), strict=True)):
        problems.append("portable package input changed during validation")
    return tuple(problems)

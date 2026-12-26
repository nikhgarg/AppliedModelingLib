"""Turn a reviewer-authored draft into a new, validated pending paper package.

Only mechanical hashes and the existing pending intake are generated. The
caller supplies retained theorem snapshots and must retain review-time context.
This does not authenticate inputs, review mathematics, or accept a result.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import sys
import tempfile
from pathlib import Path

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts.portable_package import binding_snapshot_errors, paper_errors, paper_source_path, source_atom_anchor_error
from scripts.result_classification_intake import prepare
from scripts.source_review_input import source_anchor_file_error
from scripts.validate_portable_classification import parse_json


def _sha(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def _read(path: Path):
    return parse_json(path.read_bytes())


def _write(path: Path, value: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def _pin(current: object, expected: str, field: str) -> str:
    if current not in (None, "auto", expected):
        raise ValueError(f"{field} disagrees with retained bytes")
    return expected


def _source_path(root: Path, raw: str) -> Path:
    relative = Path(raw)
    path = (root / relative).resolve()
    if (relative.is_absolute() or ".." in relative.parts or not path.is_relative_to(root.resolve())
            or not path.is_file() or path.suffix.lower() == ".pdf"):
        raise ValueError("source must be a retained, paper-local non-PDF file")
    return path


def _artifact_refs(value):
    if isinstance(value, dict):
        if set(value) == {"path", "sha256"}:
            yield value
        else:
            for child in value.values():
                yield from _artifact_refs(child)
    elif isinstance(value, list):
        for child in value:
            yield from _artifact_refs(child)


def _proof_pin(current: object, expected: str, field: str) -> str:
    if current is None:
        raise ValueError(f"{field} must be an exact digest or auto")
    return _pin(current, expected, field)


def capture(draft: Path, destination: Path, targets: list[dict]) -> None:
    """Create a new package from drafts; never overwrite an existing package."""
    draft, destination = draft.resolve(), destination.absolute()
    if destination.parent.name != "papers" or destination.exists() or destination.is_symlink():
        raise ValueError("destination must be a new paper directory under papers/")
    if (draft / "audit/result_classification_intake.json").exists():
        raise ValueError("draft already has an intake; preserve it instead of recapturing it")
    source_bytes = (draft / "audit/paper_statement_map.json").read_bytes()
    source = parse_json(source_bytes)
    if not isinstance(source, dict) or not source.get("source_artifact_path"):
        raise ValueError("source-aware capture requires a retained source_artifact_path; "
                         "for a display-only public map, use the pending sidecar workflow "
                         "in docs/integrations/portable-paper-packages.md")
    bindings = _read(draft / "audit/target_bindings.json")
    comparisons = _read(draft / "audit/comparison_facts_pending.json")
    if source.get("paper") != destination.name:
        raise ValueError("source paper identity differs from destination")
    if not isinstance(bindings, list) or not isinstance(comparisons, list):
        raise ValueError("target bindings and comparisons must be lists")

    source_files = {source["source_artifact_path"]}
    for item in source["items"].values():
        anchors = item["source_anchor_evidence"]
        groups = [anchors]
        if "semantic_source_anchor_evidence" in item:
            groups.append(item["semantic_source_anchor_evidence"])
        contexts = item.get("semantic_context_requirements", [])
        if not isinstance(contexts, list) or any(not isinstance(context, dict) for context in contexts):
            raise ValueError("semantic contexts must be a list of objects")
        groups.extend(context.get("source_anchor_evidence") for context in contexts)
        for group in groups:
            if not isinstance(group, list) or not group:
                raise ValueError("source anchor groups must be nonempty lists")
            for anchor in group:
                source_files.add(anchor["path"])
                # Source review hashes line-ending-normalized excerpts.
                anchor["quoted_text"] = anchor["quoted_text"].replace("\r\n", "\n").replace("\r", "\n")
                anchor["quoted_text_sha256"] = _pin(anchor.get("quoted_text_sha256"),
                    _sha(anchor["quoted_text"].encode()), "source quote")
        for atom in item["source_claim_atoms"]:
            origin = atom.get("source_quote_sha256")
            if isinstance(origin, str) and origin.startswith("anchor:"):
                index = origin.removeprefix("anchor:")
                if not index.isdecimal() or int(index) >= len(anchors):
                    raise ValueError("source atom has an invalid anchor index")
                atom["source_quote_sha256"] = anchors[int(index)]["quoted_text_sha256"]
        problem = source_atom_anchor_error(item)
        if problem:
            raise ValueError(problem)
    def draft_source_relative(name):
        raw = Path(name)
        if raw.is_absolute() or ".." in raw.parts:
            raise ValueError("source must be a retained, paper-local non-PDF file")
        return paper_source_path(destination, name).relative_to(destination.resolve())

    artifact = _source_path(draft, str(draft_source_relative(source["source_artifact_path"])))
    source["source_artifact_sha256"] = _pin(source.get("source_artifact_sha256"),
                                            _sha(artifact.read_bytes()), "source artifact")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as temp:
        paper = Path(temp) / "papers" / destination.name
        for name in source_files:
            # Preserve the recorded spelling while staging the owning paper's
            # retained file for either supported source path form.
            relative = draft_source_relative(name)
            original = _source_path(draft, str(relative))
            target = paper / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, target)
        # Edition schemas and vocabularies belong to the destination's host,
        # not the reviewer-authored draft. Stage those same bytes for the
        # existing edition validator; keep cited source artifacts paper-local.
        edition_inputs = {}
        if "source_edition_metadata" in source:
            from scripts import source_edition_metadata as editions

            stage_root, host_root = paper.parent.parent, destination.parent.parent
            for path in editions.input_paths(paper, source):
                relative = path.relative_to(stage_root)
                if relative.parts[0] == "config":
                    original = editions.retained_path(host_root, relative.as_posix())
                    raw = original.read_bytes()
                    edition_inputs[original] = raw
                else:
                    paper_relative = path.relative_to(paper)
                    raw = _source_path(draft, paper_relative.as_posix()).read_bytes()
                if path.exists() and path.read_bytes() != raw:
                    raise ValueError("edition input conflicts with a captured source")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
        for item in source["items"].values():
            problem = source_anchor_file_error(paper, item)
            if problem:
                raise ValueError(problem)
        map_path = paper / "audit/paper_statement_map.json"
        if source == parse_json(source_bytes):
            map_path.parent.mkdir(parents=True, exist_ok=True)
            map_path.write_bytes(source_bytes)
        else:
            _write(map_path, source)
        map_sha = _sha(map_path.read_bytes())
        snapshots = {}
        for binding in bindings:
            binding["source_map_sha256"] = _pin(binding.get("source_map_sha256"), map_sha, "source map")
            candidates = [t for t in targets if t.get("theorem_name") == binding.get("lean_declaration")
                          and (not binding.get("theorem_id") or t.get("theorem_id") == binding["theorem_id"])]
            if len(candidates) != 1:
                raise ValueError("target binding needs one retained theorem snapshot")
            target = candidates[0]
            for field, key in (("target_sha256", "formal_statement"), ("preamble_sha256", "preamble")):
                binding[field] = _pin(binding.get(field), _sha(target[key].encode()), field)
            snapshot = {key: target[key] for key in ("theorem_name", "formal_statement", "preamble")}
            snapshot["target_id"] = binding["target_id"]
            if binding.get("theorem_id"):
                snapshot["theorem_id"] = binding["theorem_id"]
            if binding["target_id"] in snapshots and snapshots[binding["target_id"]] != snapshot:
                raise ValueError("target identity has conflicting snapshots")
            snapshots[binding["target_id"]] = snapshot
        if binding_snapshot_errors(bindings, list(snapshots.values()), id_field="target_id"):
            raise ValueError("target bindings differ from retained snapshots")
        review_files = {}
        for row in comparisons:
            row["source_map_sha256"] = _pin(row.get("source_map_sha256"), map_sha, "source map")
            for link in row.get("review_refs", []):
                ref = link["artifact_ref"]
                prefix = f"papers/{paper.name}/"
                if not ref["path"].startswith(prefix):
                    raise ValueError("review evidence must be paper-local")
                relative = ref["path"][len(prefix):]
                original = _source_path(draft, relative)
                ref["sha256"] = _pin(ref.get("sha256"), _sha(original.read_bytes()), "review evidence")
                review_files[relative] = original
            if row.get("observation_role") == "prior_review":
                provenance = row["provenance"]
                relative = provenance["path"]
                original = _source_path(draft, relative)
                digest = _sha(original.read_bytes())
                provenance["sha256"] = _pin(provenance.get("sha256"), digest, "prior review")
                review_files[relative] = original
        _write(paper / "audit/target_bindings.json", bindings)
        _write(paper / "audit/comparison_facts_pending.json", comparisons)
        snapshot_path = paper / "audit/reference_theorems.json"
        _write(snapshot_path, list(snapshots.values()))
        intake = prepare(paper, transport_state="unavailable",
                         reason="External proof and classification evidence has not been adopted.",
                         resolution_needed=["Review the source, target and proof evidence."],
                         requested_material=[
                             {"requested_kind": "proof_evidence", "supplier_owner": "external proof provider",
                              "artifact_path": None, "expected_sha256": None},
                             {"requested_kind": "review_issuance", "supplier_owner": "classification reviewer",
                              "artifact_path": None, "expected_sha256": None},
                         ])
        intake["evidence_refs"] = [{"path": f"papers/{paper.name}/audit/reference_theorems.json",
                                    "sha256": _sha(snapshot_path.read_bytes())}]
        for relative, original in review_files.items():
            retained = paper / relative
            if retained.exists():
                if retained.read_bytes() != original.read_bytes():
                    raise ValueError("prior review conflicts with a captured input")
            else:
                retained.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(original, retained)
            ref = {"path": f"papers/{paper.name}/{relative}", "sha256": _sha(retained.read_bytes())}
            if ref not in intake["evidence_refs"]:
                intake["evidence_refs"].append(ref)
        finding_path = draft / "audit/findings.json"
        if finding_path.exists():
            findings = _read(finding_path)
            if not isinstance(findings, list):
                raise ValueError("draft findings must be a list")
            for finding in findings:
                for evidence in finding["evidence"]:
                    ref = evidence["artifact_ref"]
                    prefix = f"papers/{paper.name}/"
                    if not ref["path"].startswith(prefix):
                        raise ValueError("finding evidence must be paper-local")
                    relative = ref["path"][len(prefix):]
                    if Path(relative).is_absolute() or ".." in Path(relative).parts:
                        raise ValueError("finding evidence must be paper-local")
                    retained = paper / relative
                    if not retained.exists():
                        original = _source_path(draft, relative)
                        retained.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copyfile(original, retained)
                    ref["sha256"] = _pin(ref.get("sha256"), _sha(retained.read_bytes()), "finding evidence")
                    if ref not in intake["evidence_refs"] and ref["path"] not in {
                            f"papers/{paper.name}/{name}" for name in intake["input_files"]}:
                        intake["evidence_refs"].append(ref.copy())
            intake["findings"].extend(findings)
        for field in ("context_requests", "context_supplies"):
            path = draft / "audit" / f"{field}.json"
            if path.exists():
                entries = _read(path)
                if not isinstance(entries, list):
                    raise ValueError(f"draft {field} must be a list")
                intake.setdefault(field, []).extend(entries)
        proof_path = draft / "audit/result_classification_proof_relationships.json"
        if proof_path.exists():
            from scripts import result_proof_relationship as proof_owner

            proof_bytes = proof_path.read_bytes()
            proof = parse_json(proof_bytes)
            if proof.get("paper") != paper.name or proof.get("state") != "pending":
                raise ValueError("draft proof relationships must be pending and belong to this paper")
            retained_keys = {(ref["path"], ref["sha256"]) for ref in proof_owner.retained_refs(proof)}
            refs = [ref for ref in _artifact_refs(proof) if (ref["path"], ref["sha256"]) in retained_keys]
            units = proof["proof_relationship_units"].values()
            inventory = proof["proof_relationship_inventory_review"]
            auto = (any(ref["sha256"] == "auto" for ref in refs)
                    or any(unit[key] == "auto" for unit in units
                           for key in ("material_identity_sha256", "review_input_sha256"))
                    or inventory["review_input_sha256"] == "auto")
            if auto and (any(proof[key] for key in ("components", "evidence_items", "report_rows",
                                                     "supplements", "annotations", "history"))
                         or proof["presentation_review"]["state"] == "accepted"
                         or proof["supplement_inventory_review"]["decision"] is not None
                         or inventory["decision"] is not None or inventory["complete"]
                         or inventory["candidate_universe"] is not None
                         or any(unit["review"]["state"] not in {"pending", "not_issued"}
                                or unit["review"]["decision"] is not None
                                or unit["target_selection_state"] != "unavailable"
                                for unit in proof["proof_relationship_units"].values())):
                raise ValueError("automatic proof pins require unissued, pending material")
            prefix = f"papers/{paper.name}/"
            for ref in refs:
                if not ref["path"].startswith(prefix):
                    raise ValueError("draft proof evidence must be paper-local")
                relative = ref["path"][len(prefix):]
                original = _source_path(draft, relative)
                retained = paper / relative
                if not retained.exists():
                    retained.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(original, retained)
                ref["sha256"] = _proof_pin(ref["sha256"], _sha(retained.read_bytes()), "draft proof evidence")
                if ref not in intake["evidence_refs"] and relative not in intake["input_files"]:
                    intake["evidence_refs"].append(ref.copy())
            for unit in proof["proof_relationship_units"].values():
                unit["material_identity_sha256"] = _proof_pin(unit["material_identity_sha256"],
                    proof_owner.material_identity(proof, unit), "proof material identity")
                unit["review_input_sha256"] = _proof_pin(unit["review_input_sha256"],
                    proof_owner.review_identity(proof, unit), "proof review identity")
            inventory["review_input_sha256"] = _proof_pin(inventory["review_input_sha256"],
                proof_owner.inventory_identity(proof), "proof inventory identity")
            retained = paper / "audit/result_classification_proof_relationships.json"
            if proof == parse_json(proof_bytes):
                retained.write_bytes(proof_bytes)
            else:
                _write(retained, proof)
            intake["evidence_refs"].append({"path": prefix + "audit/result_classification_proof_relationships.json",
                                            "sha256": _sha(retained.read_bytes())})
        _write(paper / "audit/result_classification_intake.json", intake)
        problems = paper_errors(paper)
        if problems:
            raise ValueError("; ".join(problems))
        if any(path.read_bytes() != raw for path, raw in edition_inputs.items()):
            raise ValueError("host edition configuration changed during capture")
        paper.rename(destination)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draft", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--target-snapshot", type=Path, action="append", required=True)
    args = parser.parse_args()
    try:
        capture(args.draft, args.destination, [_read(path) for path in args.target_snapshot])
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print("Pending package created; source fidelity, review and proof are not authenticated.")


if __name__ == "__main__":
    main()

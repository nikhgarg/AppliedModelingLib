#!/usr/bin/env python3
"""Evaluate immutable judge outputs against separately stored reviewed gold.

The evaluator is deliberately lane-neutral.  Judge-visible inputs, reviewed
gold, and predictions are three different artifacts with different digests.
It does not call a model, acquire paper evidence, or turn pending review into
ground truth.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import re
import subprocess
import sys
from collections.abc import Mapping, Sequence
from datetime import datetime
from pathlib import Path
from typing import Any

if __package__ in {None, ""}:  # Preserve the documented direct-file CLI.
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts import judge_issuance
from scripts.result_classification import digest

ROOT = Path(__file__).resolve().parents[1]

LANE_DECISIONS = {
    "semantic_match": frozenset(
        {"matches", "matches_approved_corrected_target", "mismatch", "uncertain"}
    ),
    "result_relationship": frozenset(
        {
            "exact",
            "source_clarification",
            "typos",
            "additional_assumptions",
            "corrected_result",
            "formalization_gap",
            "incorrect",
        }
    ),
    "presentation": frozenset({"passes", "revise", "uncertain"}),
}
SPLITS = frozenset({"development", "regression", "evaluation"})
CASE_ORIGINS = frozenset(
    {"retained_paper_evidence", "reviewed_regression", "synthetic_contract_fixture"}
)
REVIEW_STATES = frozenset({"accepted", "pending"})
EXPOSURE_STATES = frozenset({"known", "untouched"})
PREDICTION_KINDS = frozenset({"recorded_blind_run", "structural_test_fixture"})
MANAGED_PREDICTION_FORMAT = "managed-judge-evaluation-predictions-v2"
SOURCE_ERROR_PREDICTION_FORMAT = "managed-judge-evaluation-predictions-v3"
PROOF_PREDICTION_FORMAT = "managed-judge-evaluation-predictions-v4"
COHORT_PREDICTION_FORMAT = "managed-judge-evaluation-predictions-v5"
SOURCE_ERROR_CATEGORIES = frozenset({"typos", "corrected_result_needed"})
SUPPLEMENT_KINDS = frozenset({"supplement_relationship", "supplement_inventory"})
SUPPLEMENT_DECISIONS = frozenset({"accepted", "rejected", "uncertain"})
SEQUENCING_METHODS = frozenset(
    {"orchestrator_sealed_before_gold_v1", "external_attestation_v1"}
)
SHA256_RE = re.compile(r"[0-9a-f]{64}\Z")

_ANSWER_KEYS = frozenset(
    {
        "expected_label",
        "expected_judgment",
        "expected_decision",
        "expected_output",
        "gold",
        "gold_answer",
        "gold_label",
        "gold_judgment",
        "gold_decision",
        "gold_sha256",
        "adjudicated_label",
        "adjudicated_decision",
        "prior_answer",
        "prior_judgment",
        "prior_label",
        "proposed_label",
        "result_classification_proposed_label",
    }
)
_FILLED_DECISION_KEYS = frozenset(
    {"judgment", "reviewer_decision", "result_classification_facts"}
)
_AUTHORING_HISTORY_KEYS = frozenset(
    {"authoring_history", "feedback_history", "prior_verdict", "report_label"}
)


class JudgeEvaluationError(ValueError):
    """Raised when evaluation artifacts are inconsistent or leak answers."""


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise JudgeEvaluationError(f"duplicate JSON field `{key}`")
        result[key] = value
    return result


def read_json(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(), object_pairs_hook=_unique_object)
    except (OSError, json.JSONDecodeError) as exc:
        raise JudgeEvaluationError(f"cannot read JSON object {path}: {exc}") from exc
    if not isinstance(value, dict):
        raise JudgeEvaluationError(f"expected one JSON object: {path}")
    return value


def _text(value: object, label: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise JudgeEvaluationError(f"{label} must be nonempty text")
    return value.strip()


def _sha256(value: object, label: str) -> str:
    candidate = str(value or "").strip().lower()
    if not SHA256_RE.fullmatch(candidate):
        raise JudgeEvaluationError(f"{label} must be a lowercase SHA-256 digest")
    return candidate


def _timestamp(value: object, label: str) -> str:
    candidate = _text(value, label)
    try:
        datetime.fromisoformat(candidate.replace("Z", "+00:00"))
    except ValueError as exc:
        raise JudgeEvaluationError(f"{label} must be an ISO timestamp") from exc
    return candidate


def _aware_datetime(value: object, label: str) -> datetime:
    candidate = _timestamp(value, label)
    parsed = datetime.fromisoformat(candidate.replace("Z", "+00:00"))
    if parsed.tzinfo is None or parsed.utcoffset() is None:
        raise JudgeEvaluationError(f"{label} must include a timezone")
    return parsed


def _string_list(value: object, label: str) -> list[str]:
    if not isinstance(value, list):
        raise JudgeEvaluationError(f"{label} must be a string list")
    result = [_text(item, f"{label} item") for item in value]
    if len(set(result)) != len(result):
        raise JudgeEvaluationError(f"{label} contains duplicates")
    return result


def _assert_fields(
    value: object,
    *,
    required: set[str],
    optional: set[str] = frozenset(),
    label: str,
) -> Mapping[str, Any]:
    if not isinstance(value, Mapping):
        raise JudgeEvaluationError(f"{label} must be an object")
    missing = required - set(value)
    unknown = set(value) - required - optional
    if missing or unknown:
        details = []
        if missing:
            details.append("missing " + ", ".join(sorted(missing)))
        if unknown:
            details.append("unknown " + ", ".join(sorted(unknown)))
        raise JudgeEvaluationError(f"{label} has " + "; ".join(details))
    return value


def assert_input_only(
    value: object,
    *,
    label: str = "judge-visible input",
    components: tuple[str | int, ...] = (),
    judgment_kind: str | None = None,
) -> None:
    """Reject answer/history leakage without interpreting mathematical content."""

    if isinstance(value, Mapping):
        for raw_key, child in value.items():
            key = str(raw_key).strip().lower()
            if (
                key in _ANSWER_KEYS
                or key in _AUTHORING_HISTORY_KEYS
                or key.startswith(("expected_", "gold_"))
            ):
                raise JudgeEvaluationError(f"{label} contains forbidden field `{raw_key}`")
            if (
                key in _FILLED_DECISION_KEYS
                and child not in (None, "", [], {})
                and not judge_issuance._is_inventory_source_status_judgment(
                    raw_key,
                    child,
                    components=components,
                    judgment_kind=judgment_kind,
                )
            ):
                raise JudgeEvaluationError(
                    f"{label} contains filled decision field `{raw_key}`"
                )
            assert_input_only(
                child,
                label=label,
                components=(*components, raw_key),
                judgment_kind=judgment_kind,
            )
    elif isinstance(value, list):
        for index, child in enumerate(value):
            assert_input_only(
                child,
                label=label,
                components=(*components, index),
                judgment_kind=judgment_kind,
            )


def _input_case_core(case: Mapping[str, Any]) -> dict[str, Any]:
    core = {
        key: case[key]
        for key in (
            "id",
            "lane",
            "split",
            "paper_family",
            "case_origin",
            "task_tags",
            "input_sha256",
        )
    }
    if "paired_case_id" in case:
        core["paired_case_id"] = case["paired_case_id"]
    for field in ("judgment_kind", "source_error_material_ref", "presentation_task_ref",
                  "supplement_task_ref"):
        if field in case:
            core[field] = case[field]
    return core


def _judgment_kind(case: Mapping[str, Any]) -> str:
    return str(case.get("judgment_kind", case["lane"]))


def _native_comparison_case(case: Mapping[str, Any]) -> bool:
    from scripts import result_classification_v2 as owner
    return _judgment_kind(case) == "result_relationship" and owner.is_native_comparison_input(case["input"])


def _portable_comparison_case(case: Mapping[str, Any]) -> bool:
    return _judgment_kind(case) == 'result_relationship' and 'portable_comparison' in case['input']


def _portable_comparison_binding(case: Mapping[str, Any]) -> dict[str, str]:
    """Bind portable observations to their actual subject and visible input."""
    visible = case['input']
    binding = {'subject_scope_sha256': digest(visible['portable_comparison']),
               'material_identity_sha256': digest(visible)}
    judge_issuance._portable_comparison_input(visible, binding)
    return binding


def _native_presentation_case(case: Mapping[str, Any]) -> bool:
    return _judgment_kind(case) == "presentation" and (
        "presentation_task_ref" in case or
        {"component_scopes", "criteria", "material_refs"} <= set(case["input"]))


def _presentation_categories(case: Mapping[str, Any], output: Mapping[str, Any]) -> set[str]:
    assessment = output.get("presentation_assessment")
    if not isinstance(assessment, Mapping):
        raise JudgeEvaluationError(f"{case['id']}: native reader needs its typed presentation assessment")
    if assessment.get("status") != "completed" or case["input"].get("subject_id", "result_table") != "result_table":
        return set()
    return {category for category, field in (("exact_cell", "exact_assessments"),
        ("non_exact_explanation", "non_exact_assessments")) if assessment.get(field)}


def _presentation_binding(case: Mapping[str, Any], root: Path) -> dict[str, Any]:
    """Authenticate the portable reader's frozen owner material and subject."""
    from scripts import audit_learning_observations as retention, presentation_audit as reader
    try:
        pin = case["presentation_task_ref"]
        path = retention.retained_path(root, pin["path"])
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != pin["sha256"]:
            raise JudgeEvaluationError("stale presentation task reference")
        task, material, bundle = reader.verify_task(path, task_bytes=raw)
        if (task["paper"] != case["paper_family"] or bundle["judge_visible_input"] != case["input"]
                or digest(case["input"]) != case["input_sha256"]):
            raise JudgeEvaluationError("presentation input differs from its exact native task")
        return {**bundle["assessment_binding"], "subject_id": material["subject_id"],
                "presentation_task_ref": dict(pin)}
    except (ValueError, KeyError, TypeError, OSError) as exc:
        raise JudgeEvaluationError(f"{case['id']}: invalid native presentation input: {exc}") from exc


def _reference_gold_field(case: Mapping[str, Any]) -> str:
    if _native_presentation_case(case):
        return "presentation_adjudication_ref"
    return "result_relationship_adjudication_ref" if _native_comparison_case(case) else "supplement_adjudication_ref"


def _comparison_binding(case: Mapping[str, Any], root: Path) -> dict[str, Any]:
    from scripts import result_classification_v2 as owner
    try:
        if root.resolve() != owner.rc.ROOT.resolve():
            raise JudgeEvaluationError("comparison evaluation root differs from the native Git owner")
        paper = case["paper_family"]
        if case["input"]["paper"] != paper or Path(paper).parts != (paper,) or paper in {".", ".."}:
            raise JudgeEvaluationError("comparison paper/family differs from its native owner")
        return owner.managed_comparison_binding(case["input"], repository_root=root)
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as exc:
        raise JudgeEvaluationError(f"{case['id']}: invalid native comparison input: {exc}") from exc


def _proof_relationship_binding(case: Mapping[str, Any], root: Path) -> dict[str, Any]:
    """Reuse the Git-pinned proof owner, never a corpus-derived subject."""
    from scripts import result_proof_relationship as proof
    visible = case["input"]
    try:
        if root.resolve() != proof.rc.ROOT.resolve():
            raise JudgeEvaluationError(f"{case['id']}: proof evaluation root differs from the native Git owner")
        if (case["lane"] != "result_relationship" or visible["paper"] != case["paper_family"]
                or Path(case["paper_family"]).name != case["paper_family"]):
            raise JudgeEvaluationError(f"{case['id']}: proof paper/family differs from its native owner")
        binding = {"subject_scope_sha256": proof.managed_subject_identity(visible),
                   "material_identity_sha256": visible["unit_material_identity_sha256"]}
        proof.validate_managed_input(visible, binding)
        return binding
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as exc:
        if isinstance(exc, JudgeEvaluationError):
            raise
        raise JudgeEvaluationError(f"{case['id']}: invalid native proof input: {exc}") from exc


def _supplement_binding(case: Mapping[str, Any], root: Path) -> dict[str, Any]:
    """Bind retained scalar reviews through the current classification owner.

    Only the current native decision's exact input and receipt qualify. This
    checks recorded scope and material without reissuing its mathematical review.
    """
    from scripts import result_classification as rc, result_classification_v2 as owner

    visible, paper, kind = case["input"], case["paper_family"], _judgment_kind(case)
    try:
        if (visible["paper"] != paper or Path(paper).name != paper or paper in {".", ".."}):
            raise JudgeEvaluationError("supplement paper/family differs from its native owner")
        # Only the native task verifier selects the inventory-only basis.
        # Do not let an adverse-status input take the legacy direct-decision
        # branch, whose positive-result owner does not authenticate that lane.
        if kind == "supplement_inventory":
            status_fields = {"source_status_ledger", "inventory_native_basis_sha256"}
            present_status_fields = status_fields & set(visible)
            if present_status_fields:
                if present_status_fields != status_fields:
                    raise JudgeEvaluationError(
                        "status-aware supplement inventory needs both source-status fields"
                    )
                if "supplement_task_ref" not in case:
                    raise JudgeEvaluationError(
                        "status-aware supplement inventory requires a verified native supplement task"
                    )
        if "supplement_task_ref" in case:
            from scripts import audit_learning_observations as retention
            pin = case["supplement_task_ref"]
            task_path = retention.retained_path(root, pin["path"])
            task_raw = task_path.read_bytes()
            if hashlib.sha256(task_raw).hexdigest() != pin["sha256"]:
                raise JudgeEvaluationError("stale supplement task reference")
            task, _frozen, bundle, binding = owner.verify_supplement_task(
                task_path, task_bytes=task_raw, repository_root=root)
            if (task["paper"] != paper or task["judgment_kind"] != kind
                    or bundle["judge_visible_input"] != visible
                    or digest(visible) != case["input_sha256"]):
                raise JudgeEvaluationError("supplement input differs from its exact native task")
            return {**binding, "supplement_task_ref": dict(pin)}
        path = judge_issuance._bounded_file(root, f"papers/{paper}/{rc.CLASSIFICATION_PATH}",
                                           label="supplement classification")
        payload = read_json(path)
        problems = rc.shape_errors(payload)
        if payload.get("schema") not in {2, 3} or payload.get("paper") != paper or problems:
            raise JudgeEvaluationError("supplement needs the matching native classification record")
        if kind == "supplement_relationship":
            sid = visible["supplement_id"]
            claim = payload["supplements"][sid]
            decision = claim["claim_review"]["decision"]
            outcome = claim["claim_review"]["state"]
            identity = owner.supplement_material_identity(payload, claim)
            comparison = owner.supplement_claim_identity(claim)
            if visible["claim"].get("proof_status", "proved") != claim["proof_status"]:
                raise JudgeEvaluationError("supplement proof status differs from its native owner")
        else:
            sid = "all_candidates"
            inventory = payload["supplement_inventory_review"]
            if inventory.get("candidate_universe_state", "available") != "available":
                raise JudgeEvaluationError("supplement candidate inventory is unavailable")
            decision = inventory["decision"]
            outcome = "accepted" if inventory["complete"] else "pending"
            identity = owner.inventory_material_identity(payload)
            comparison = owner.inventory_identity(payload)
        if (owner.decision_errors(decision, kind=kind,
                input_sha256=identity if kind == "supplement_relationship" else comparison, outcome=outcome)
                or decision["actor_kind"] != "llm"
                or decision.get("visible_input_sha256") != case["input_sha256"]
                or digest(visible) != case["input_sha256"]):
            raise JudgeEvaluationError("supplement input differs from the current native managed decision")
        return {"subject_scope_sha256": owner.decision_scope_identity(paper, kind, sid),
                "material_identity_sha256": identity, "issuance_ref": decision["issuance_ref"],
                "comparison_identity_sha256": comparison, "outcome": outcome}
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as exc:
        raise JudgeEvaluationError(f"{case['id']}: invalid native supplement input: {exc}") from exc


def _source_error_categories(case: Mapping[str, Any]) -> set[str]:
    visible = case.get("input")
    scope = visible.get("assessment_scope") if isinstance(visible, Mapping) else None
    if not isinstance(scope, Mapping) or scope.get("difference_scope") != "statement":
        raise JudgeEvaluationError(f"{case['id']}: source-only input needs exact statement assessment scope")
    categories = _string_list(scope.get("assessed_categories"), f"{case['id']} assessed categories")
    if not categories or set(categories) - SOURCE_ERROR_CATEGORIES:
        raise JudgeEvaluationError(f"{case['id']}: unsupported or empty source-only category scope")
    return set(categories)


def _source_error_evaluation_snapshot(folder: Path, units: Sequence[Mapping[str, Any]], root: Path,
                                      additional_refs: Sequence[Mapping[str, Any]] = ()):
    """Resolve an evaluation's pinned source inputs, without granting acceptance."""
    from scripts import retained_artifact_bytes as artifacts
    from scripts.source_review_scope import source_region_file_snapshot

    root = root.resolve()
    sources = [unit["source_input"] for unit in units]
    if not sources or any(source["source_map_ref"] != sources[0]["source_map_ref"] for source in sources):
        raise JudgeEvaluationError("source-only units need the same pinned source map")
    source_map = json.loads(artifacts.read_historical_artifact(root, sources[0]["source_map_ref"], durable=True))
    if not isinstance(source_map, Mapping):
        raise JudgeEvaluationError("source-only source map must be an object")
    frozen = source_region_file_snapshot(folder.resolve(), source_map, repository_root=root)
    pins_by_path = {}

    def retain(pin):
        if pin["path"] in pins_by_path and pins_by_path[pin["path"]] != pin:
            raise JudgeEvaluationError("source-only units bind different bytes at the same path")
        pins_by_path[pin["path"]] = pin
        frozen[(root / pin["path"]).resolve()] = artifacts.read_historical_artifact(root, pin, durable=True)

    for unit in units:
        source = unit["source_input"]
        if source["source_map_ref"] not in source["source_material_refs"]:
            raise JudgeEvaluationError("source-only material must include its pinned source map")
        for pin in [*source["source_material_refs"], *unit["material_refs"]]:
            retain(pin)
    for pin in additional_refs:
        retain(pin)
    return frozen


def _source_error_binding(case: Mapping[str, Any], root: Path) -> dict[str, Any]:
    """Recheck source-only material through its existing native owner, without Lean."""
    from scripts import audit_learning_observations as observations
    from scripts import result_classification_v2 as owner
    from scripts import retained_artifact_bytes as artifacts

    reference = case["source_error_material_ref"]
    try:
        path = observations.retained_path(root, reference["path"])
        content = path.read_bytes()
        if hashlib.sha256(content).hexdigest() != reference["sha256"]:
            raise JudgeEvaluationError(f"{case['id']}: stale source-only material reference")
        materials = read_json(path)
        _assert_fields(materials, required={"source_input", "difference_scope", "assessed_categories", "material_refs"},
            label=f"{case['id']} native source-only material")
        source = materials["source_input"]
        if not isinstance(source, Mapping):
            raise JudgeEvaluationError(f"{case['id']}: source-only material needs source input")
        sid = _text(source.get("source_item_id"), f"{case['id']} source item")
        if Path(str(case["paper_family"])).parts != (case["paper_family"],):
            raise JudgeEvaluationError(f"{case['id']}: source-only paper family needs one paper directory")
        folder = root / "papers" / str(case["paper_family"])
        frozen = _source_error_evaluation_snapshot(folder, [materials], root)
        basis = owner.source_error_review_basis(folder, [sid], repository_root=root, file_bytes_override=frozen)
        pending = owner.write_pending_source_error_review(basis,
            assessed_categories=materials["assessed_categories"], material_refs=materials["material_refs"])
        unit = pending["units"][sid]
        atoms = source.get("source_claim_atom_ids")
        if not isinstance(atoms, list) or not atoms or len(atoms) != len(set(atoms)) or not set(atoms) <= set(
                unit["source_input"]["source_claim_atom_ids"]):
            raise JudgeEvaluationError(f"{case['id']}: source-only atoms are outside their native source item")
        unit["source_input"]["source_claim_atom_ids"] = atoms
        unit["source_input"]["source_component_sha256s"] = {
            atom: unit["source_input"]["source_component_sha256s"][atom] for atom in atoms}
        unit["review"]["review_identity_sha256"] = owner.source_error_review_identity(unit)
        if any(materials[key] != unit[key] for key in materials):
            raise JudgeEvaluationError(f"{case['id']}: native source-only material differs from authenticated source")
        problems = owner.source_error_review_errors(folder, pending, require_complete=False,
                                                    repository_root=root, file_bytes_override=frozen)
        if problems:
            raise JudgeEvaluationError(f"{case['id']}: invalid source-only material: {'; '.join(problems)}")
        visible = case["input"]
        expected_source = {**basis["packet_inputs"][sid], "source_input": unit["source_input"]}
        if visible.get("source_material") != expected_source or visible.get("assessment_scope") != {
                "difference_scope": materials["difference_scope"], "assessed_categories": materials["assessed_categories"]}:
            raise JudgeEvaluationError(f"{case['id']}: visible source-only material/scope mismatch")
        visible_refs = list(observations._refs(visible))
        if any(pin not in visible_refs for pin in materials["material_refs"]):
            raise JudgeEvaluationError(f"{case['id']}: source-only extra material is absent from visible input")
        pins = [reference, *source["source_material_refs"], *materials["material_refs"]]
        if path.read_bytes() != content:
            raise JudgeEvaluationError(f"{case['id']}: source-only material changed during validation")
        for pin in pins[1:]:
            artifacts.read_historical_artifact(root, pin, durable=True)
        return {"subject_scope_sha256": owner.decision_scope_identity(folder.name, "source_error_review", sid),
                "material_identity_sha256": owner.source_error_material_identity(materials),
                "materials": materials, "source_item_id": sid, "input_refs": pins}
    except (OSError, ValueError, KeyError, TypeError) as exc:
        if isinstance(exc, JudgeEvaluationError):
            raise
        raise JudgeEvaluationError(f"{case['id']}: invalid native source-only binding: {exc}") from exc


def validate_inputs(payload: object) -> dict[str, dict[str, Any]]:
    raw = _assert_fields(
        payload,
        required={
            "schema",
            "artifact_kind",
            "corpus_id",
            "created_at",
            "acceptance_credential",
            "cases",
            "input_set_sha256",
        },
        label="evaluation inputs",
    )
    if (
        raw["schema"] not in {1, 2, 3}
        or raw["artifact_kind"] != "judge_evaluation_inputs"
        or raw["acceptance_credential"] is not False
    ):
        raise JudgeEvaluationError("evaluation inputs have wrong schema, kind, or authority")
    _text(raw["corpus_id"], "corpus id")
    _timestamp(raw["created_at"], "input creation timestamp")
    if not isinstance(raw["cases"], list):
        raise JudgeEvaluationError("evaluation input cases must be a list")
    cases: dict[str, dict[str, Any]] = {}
    for index, value in enumerate(raw["cases"]):
        case = _assert_fields(
            value,
            required={
                "id",
                "lane",
                "split",
                "paper_family",
                "case_origin",
                "task_tags",
                "input",
                "input_sha256",
            },
            optional=({"paired_case_id", "judgment_kind", "source_error_material_ref", "presentation_task_ref",
                       "supplement_task_ref"}
                      if raw["schema"] in {2, 3} else {"paired_case_id"}),
            label=f"evaluation input case {index}",
        )
        case_id = _text(case["id"], "case id")
        if case_id in cases:
            raise JudgeEvaluationError(f"duplicate evaluation case `{case_id}`")
        lane = _text(case["lane"], f"{case_id} lane")
        if lane not in LANE_DECISIONS:
            raise JudgeEvaluationError(f"{case_id}: unsupported lane `{lane}`")
        if raw["schema"] in {2, 3}:
            kind = _text(case.get("judgment_kind"), f"{case_id} judgment kind")
            extra_kinds = {"source_error_review"} | (
                {"proof_relationship", *SUPPLEMENT_KINDS} if raw["schema"] == 3 else set())
            if kind != lane and not (lane == "result_relationship" and kind in extra_kinds):
                raise JudgeEvaluationError(f"{case_id}: unsupported judgment kind/lane pairing")
            if kind == "source_error_review":
                reference = _assert_fields(case.get("source_error_material_ref"),
                    required={"path", "sha256"}, label=f"{case_id} source-only material ref")
                _text(reference["path"], f"{case_id} material path")
                _sha256(reference["sha256"], f"{case_id} material digest")
                _source_error_categories(case)
            elif "source_error_material_ref" in case:
                raise JudgeEvaluationError(f"{case_id}: source-only material belongs to source_error_review")
            if "presentation_task_ref" in case:
                if kind != "presentation" or raw["schema"] != 3:
                    raise JudgeEvaluationError(f"{case_id}: native reader task needs schema-3 presentation input")
                pin = _assert_fields(case["presentation_task_ref"], required={"path", "sha256"},
                    label=f"{case_id} presentation task ref")
                path = Path(_text(pin["path"], f"{case_id} presentation task path"))
                if path.is_absolute() or ".." in path.parts:
                    raise JudgeEvaluationError(f"{case_id}: presentation task must be repository bounded")
                _sha256(pin["sha256"], f"{case_id} presentation task digest")
            if "supplement_task_ref" in case:
                if kind not in SUPPLEMENT_KINDS or raw["schema"] != 3:
                    raise JudgeEvaluationError(f"{case_id}: supplement task needs a schema-3 supplement input")
                pin = _assert_fields(case["supplement_task_ref"], required={"path", "sha256"},
                    label=f"{case_id} supplement task ref")
                path = Path(_text(pin["path"], f"{case_id} supplement task path"))
                if path.is_absolute() or ".." in path.parts:
                    raise JudgeEvaluationError(f"{case_id}: supplement task must be repository bounded")
                _sha256(pin["sha256"], f"{case_id} supplement task digest")
        split = _text(case["split"], f"{case_id} split")
        if split not in SPLITS or split != case["split"]:
            raise JudgeEvaluationError(f"{case_id}: unsupported split `{split}`")
        origin = _text(case["case_origin"], f"{case_id} origin")
        if origin not in CASE_ORIGINS or origin != case["case_origin"]:
            raise JudgeEvaluationError(f"{case_id}: unsupported origin `{origin}`")
        _text(case["paper_family"], f"{case_id} paper family")
        _string_list(case["task_tags"], f"{case_id} task tags")
        if not isinstance(case["input"], Mapping) or not case["input"]:
            raise JudgeEvaluationError(f"{case_id}: input must be a nonempty object")
        if (raw["schema"] == 3 and _judgment_kind(case) == "presentation") or _native_presentation_case(case):
            if raw["schema"] != 3 or "presentation_task_ref" not in case:
                raise JudgeEvaluationError(f"{case_id}: native presentation input requires its schema-3 task reference")
        assert_input_only(
            case["input"],
            label=f"{case_id} judge-visible input",
            judgment_kind=_judgment_kind(case),
        )
        if _sha256(case["input_sha256"], f"{case_id} input digest") != digest(case["input"]):
            raise JudgeEvaluationError(f"{case_id}: stale judge-visible input digest")
        if "paired_case_id" in case:
            paired = _text(case["paired_case_id"], f"{case_id} paired case")
            if paired == case_id:
                raise JudgeEvaluationError(f"{case_id}: a case cannot pair with itself")
        cases[case_id] = dict(case)
    proof_subjects = set()
    supplement_subjects = set()
    comparison_subjects, comparison_materials, presentation_subjects = set(), set(), set()
    for case in cases.values():
        if _native_presentation_case(case):
            visible = case["input"]
            subject = (case["paper_family"], visible.get("subject_id", "result_table"))
            if subject in presentation_subjects:
                raise JudgeEvaluationError("duplicate native presentation subject under different case IDs")
            presentation_subjects.add(subject)
        if _native_comparison_case(case):
            from scripts import result_classification_v2 as owner
            visible = case["input"]
            try:
                subject = (visible["paper"], visible["component_id"])
                material = (visible["paper"], owner.component_material_identity(visible["comparison_subject"]))
            except (KeyError, TypeError, ValueError) as exc:
                raise JudgeEvaluationError(f"{case['id']}: missing native comparison identity") from exc
            if subject in comparison_subjects or material in comparison_materials:
                raise JudgeEvaluationError("duplicate native comparison subject under different case IDs")
            comparison_subjects.add(subject)
            comparison_materials.add(material)
        if _judgment_kind(case) in SUPPLEMENT_KINDS:
            visible = case["input"]
            subject = (_text(visible.get("paper"), f"{case['id']} native paper"), _judgment_kind(case),
                       _text(visible.get("supplement_id"), f"{case['id']} supplement id")
                       if _judgment_kind(case) == "supplement_relationship" else "all_candidates")
            if subject in supplement_subjects:
                raise JudgeEvaluationError("duplicate native supplement subject under different case IDs")
            supplement_subjects.add(subject)
        if _judgment_kind(case) == "proof_relationship":
            visible = case["input"]
            try:
                identity = digest({k: visible[k] for k in ("paper", "unit_id", "owner_ref",
                                                           "unit_material_identity_sha256")})
            except KeyError as exc:
                raise JudgeEvaluationError(f"{case['id']}: missing native proof identity") from exc
            if identity in proof_subjects:
                raise JudgeEvaluationError("duplicate native proof unit under different case IDs")
            proof_subjects.add(identity)
    for case in cases.values():
        paired = case.get("paired_case_id")
        if paired is not None:
            other = cases.get(str(paired))
            if other is None or other.get("paired_case_id") != case["id"]:
                raise JudgeEvaluationError(f"{case['id']}: paired case link is not reciprocal")
            if other["lane"] != case["lane"]:
                raise JudgeEvaluationError(f"{case['id']}: paired cases cross judge lanes")
            if _judgment_kind(other) != _judgment_kind(case):
                raise JudgeEvaluationError(f"{case['id']}: paired cases cross judgment kinds")
    expected_set = digest([_input_case_core(cases[key]) for key in sorted(cases)])
    if _sha256(raw["input_set_sha256"], "input set digest") != expected_set:
        raise JudgeEvaluationError("stale evaluation input-set digest")
    return cases


def _gold_case_core(case: Mapping[str, Any]) -> dict[str, Any]:
    return {key: value for key, value in case.items() if key != "gold_sha256"}


def _decision_and_labels(
    output: Mapping[str, Any], lane: str, *, label: str,
    judgment_kind: str | None = None, assessed_categories: set[str] | None = None,
) -> tuple[str, frozenset[str]]:
    if judgment_kind in SUPPLEMENT_KINDS:
        try:
            checked, _ = judge_issuance._validate_judge_output(output, judgment_kind=judgment_kind)
        except (ValueError, KeyError, TypeError) as exc:
            raise JudgeEvaluationError(f"{label}: invalid native supplement output: {exc}") from exc
        # Rejection and uncertainty have the same pending adoption state, but
        # remain different predictions. Neither assigns statement labels.
        return checked["decision"], frozenset()
    if judgment_kind == "proof_relationship":
        try:
            _, outcome = judge_issuance._validate_judge_output(output, judgment_kind=judgment_kind)
        except (ValueError, KeyError, TypeError) as exc:
            raise JudgeEvaluationError(f"{label}: invalid native proof output: {exc}") from exc
        return outcome, frozenset()
    if judgment_kind == "source_error_review":
        try:
            checked, outcome = judge_issuance._validate_judge_output(output, judgment_kind=judgment_kind)
        except judge_issuance.JudgeIssuanceError as exc:
            raise JudgeEvaluationError(f"{label}: invalid native source-only output: {exc}") from exc
        if set(outcome["category_outcomes"]) != assessed_categories:
            raise JudgeEvaluationError(f"{label}: source-only outcomes differ from assessed categories")
        return checked["decision"], frozenset(
            category for category, present in outcome["category_outcomes"].items() if present is True)
    decision = _text(output.get("decision"), f"{label} decision")
    raw_labels = output.get("findings")
    if lane == "result_relationship" and decision == "uncertain":
        if raw_labels != []:
            raise JudgeEvaluationError(
                f"{label}: relationship uncertainty requires explicit empty findings"
            )
        if any("incorrect" in candidate for candidate in output.get("uncertainty", {}).get("candidate_outcomes", [])):
            try:
                judge_issuance._validate_judge_output(output, judgment_kind="result_relationship")
            except (ValueError, KeyError, TypeError) as exc:
                raise JudgeEvaluationError(f"{label}: Incorrect uncertainty needs its native assessment: {exc}") from exc
        return decision, frozenset()
    if decision not in LANE_DECISIONS[lane]:
        raise JudgeEvaluationError(
            f"{label}: `{decision}` is not a controlled {lane} decision"
        )
    if lane != "result_relationship":
        if raw_labels not in (None, [decision]):
            raise JudgeEvaluationError(
                f"{label}: semantic/presentation decisions are scalar"
            )
        return decision, frozenset({decision})
    if isinstance(raw_labels, list) and raw_labels and all(
        isinstance(item, Mapping) for item in raw_labels
    ):
        labels = []
        for index, item in enumerate(raw_labels):
            finding = _assert_fields(
                item,
                required={"label", "rationale"},
                label=f"{label} finding {index}",
            )
            labels.append(
                _text(finding["label"], f"{label} finding {index} label")
            )
            _text(finding["rationale"], f"{label} finding {index} rationale")
        if len(set(labels)) != len(labels):
            raise JudgeEvaluationError(f"{label} findings contains duplicates")
    else:
        labels = _string_list(
            [decision] if raw_labels is None else raw_labels,
            f"{label} findings",
        )
    unknown = set(labels) - LANE_DECISIONS[lane]
    if unknown:
        raise JudgeEvaluationError(
            f"{label}: unknown findings: {', '.join(sorted(unknown))}"
        )
    if decision not in labels:
        raise JudgeEvaluationError(
            f"{label}: primary decision must be present in findings"
        )
    if "incorrect" in labels:
        if judgment_kind != "result_relationship" or labels != ["incorrect"]:
            raise JudgeEvaluationError(f"{label}: Incorrect requires a native primary-unit assessment")
        try:
            judge_issuance._validate_judge_output(output, judgment_kind=judgment_kind)
        except (ValueError, KeyError, TypeError) as exc:
            raise JudgeEvaluationError(f"{label}: Incorrect needs its policy-bound native assessment: {exc}") from exc
    return decision, frozenset(labels)


def validate_gold(
    payload: object,
    *,
    inputs: Mapping[str, Mapping[str, Any]],
    corpus_id: str,
    input_set_sha256: str,
) -> dict[str, dict[str, Any]]:
    raw = _assert_fields(
        payload,
        required={
            "schema",
            "artifact_kind",
            "corpus_id",
            "adjudicated_at",
            "adjudicator",
            "acceptance_credential",
            "input_set_sha256",
            "required_categories",
            "cases",
            "gold_set_sha256",
        },
        label="evaluation gold",
    )
    if (
        raw["schema"] not in {1, 2, 3, 4}
        or raw["artifact_kind"] != "judge_evaluation_gold"
        or raw["acceptance_credential"] is not False
    ):
        raise JudgeEvaluationError("evaluation gold has wrong schema, kind, or authority")
    if raw["corpus_id"] != corpus_id or raw["input_set_sha256"] != input_set_sha256:
        raise JudgeEvaluationError("gold is bound to another evaluation input set")
    if any(_judgment_kind(case) == "source_error_review" for case in inputs.values()) and raw["schema"] not in {2, 3}:
        if raw["schema"] != 4:
            raise JudgeEvaluationError("source-only gold requires schema 2, 3 or 4")
    if any(_judgment_kind(case) == "proof_relationship" for case in inputs.values()) and raw["schema"] != 4:
        raise JudgeEvaluationError("proof gold requires schema 4")
    _timestamp(raw["adjudicated_at"], "gold adjudication timestamp")
    _text(raw["adjudicator"], "gold adjudicator")
    if not isinstance(raw["required_categories"], Mapping):
        raise JudgeEvaluationError("required_categories must be an object")
    for lane, categories in raw["required_categories"].items():
        if lane not in LANE_DECISIONS and not (
                raw["schema"] == 4 and lane in {"proof_relationship", *SUPPLEMENT_KINDS}
                and any(_judgment_kind(case) == lane for case in inputs.values())):
            raise JudgeEvaluationError(f"required categories name unknown lane `{lane}`")
        _string_list(categories, f"{lane} required categories")
        if lane == "presentation" and any(_native_presentation_case(case) for case in inputs.values()):
            if set(categories) - {"exact_cell", "non_exact_explanation"}:
                raise JudgeEvaluationError("native presentation coverage has unknown categories")
        if lane in {"proof_relationship", *SUPPLEMENT_KINDS} and categories:
            raise JudgeEvaluationError("native diagnostic coverage taxonomy is not implemented; required categories must stay empty")
    if not isinstance(raw["cases"], Mapping):
        raise JudgeEvaluationError("evaluation gold cases must be an object")
    if set(raw["cases"]) != set(inputs):
        raise JudgeEvaluationError("gold must explicitly cover every input case")
    cases: dict[str, dict[str, Any]] = {}
    for case_id in sorted(inputs):
        value = raw["cases"][case_id]
        case = _assert_fields(
            value,
            required={
                "input_sha256",
                "review_state",
                "exposure_state",
                "categories",
                "expected_output",
                "reader_expectations",
                "evidence_refs",
                "gold_sha256",
            },
            optional=({"source_error_review_ref", "proof_relationship_review_ref", "supplement_adjudication_ref", "result_relationship_adjudication_ref", "presentation_adjudication_ref"} if raw["schema"] == 4
                      else {"source_error_review_ref"} if raw["schema"] == 3 else set()),
            label=f"gold case {case_id}",
        )
        if case["input_sha256"] != inputs[case_id]["input_sha256"]:
            raise JudgeEvaluationError(f"{case_id}: gold cites another input snapshot")
        state = _text(case["review_state"], f"{case_id} review state")
        if state not in REVIEW_STATES:
            raise JudgeEvaluationError(f"{case_id}: unsupported review state `{state}`")
        native_comparison = _native_comparison_case(inputs[case_id])
        if "result_relationship_adjudication_ref" in case and (not native_comparison or state != "accepted"):
            raise JudgeEvaluationError(f"{case_id}: comparison adjudication reference requires accepted native comparison gold")
        if native_comparison and state == "accepted" and not isinstance(case.get("result_relationship_adjudication_ref"), Mapping):
            raise JudgeEvaluationError(f"{case_id}: accepted native comparison gold needs its separate managed adjudication reference")
        presentation_case = _native_presentation_case(inputs[case_id])
        if "presentation_adjudication_ref" in case and (not presentation_case or state != "accepted"):
            raise JudgeEvaluationError(f"{case_id}: reader adjudication requires accepted native presentation gold")
        if presentation_case and state == "accepted" and not isinstance(case.get("presentation_adjudication_ref"), Mapping):
            raise JudgeEvaluationError(f"{case_id}: accepted native presentation gold needs its separate managed adjudication reference")
        supplement_case = _judgment_kind(inputs[case_id]) in SUPPLEMENT_KINDS
        adjudication_ref = case.get("supplement_adjudication_ref")
        if "supplement_adjudication_ref" in case and (not supplement_case or state != "accepted"):
            raise JudgeEvaluationError(f"{case_id}: supplement adjudication reference requires accepted supplement gold")
        if supplement_case and state == "accepted" and not isinstance(adjudication_ref, Mapping):
            raise JudgeEvaluationError(f"{case_id}: accepted supplement gold needs its separate managed adjudication reference")
        native_ref = case.get("source_error_review_ref")
        source_only = _judgment_kind(inputs[case_id]) == "source_error_review"
        if native_ref is not None:
            if not source_only:
                raise JudgeEvaluationError(f"{case_id}: native source-only gold reference belongs to another judgment kind")
            pin = _assert_fields(native_ref, required={"path", "sha256"}, label=f"{case_id} native gold reference")
            path = Path(_text(pin["path"], f"{case_id} native gold path"))
            if path.is_absolute() or ".." in path.parts:
                raise JudgeEvaluationError(f"{case_id}: native gold reference must be repository bounded")
            _sha256(pin["sha256"], f"{case_id} native gold raw digest")
        if raw["schema"] in {3, 4} and source_only and state == "accepted" and native_ref is None:
            raise JudgeEvaluationError(f"{case_id}: accepted schema-3 source-only gold needs its exact native review reference")
        proof_ref = case.get("proof_relationship_review_ref")
        proof_case = _judgment_kind(inputs[case_id]) == "proof_relationship"
        if "proof_relationship_review_ref" in case:
            if not proof_case or state != "accepted":
                raise JudgeEvaluationError(f"{case_id}: proof gold reference requires an accepted proof case")
            pin = _assert_fields(proof_ref, required={"path", "sha256"}, label=f"{case_id} native proof gold reference")
            _text(pin["path"], f"{case_id} native proof gold path")
            _sha256(pin["sha256"], f"{case_id} native proof gold digest")
        if proof_case and state == "accepted" and proof_ref is None:
            raise JudgeEvaluationError(f"{case_id}: accepted proof gold needs its exact native review reference")
        exposure = _text(case["exposure_state"], f"{case_id} exposure state")
        if exposure not in EXPOSURE_STATES:
            raise JudgeEvaluationError(f"{case_id}: unsupported exposure state `{exposure}`")
        split = inputs[case_id]["split"]
        if state == "accepted" and split == "evaluation" and exposure != "untouched":
            raise JudgeEvaluationError(
                f"{case_id}: an inspected/tuned evaluation case must move to regression"
            )
        if state == "accepted" and split != "evaluation" and exposure != "known":
            raise JudgeEvaluationError(
                f"{case_id}: development/regression cases must be marked known"
            )
        categories = _string_list(case["categories"], f"{case_id} categories")
        if (proof_case or _judgment_kind(inputs[case_id]) in SUPPLEMENT_KINDS) and categories:
            raise JudgeEvaluationError(f"{case_id}: native diagnostic categories must stay empty")
        expected = case["expected_output"]
        if state == "pending":
            if expected is not None:
                raise JudgeEvaluationError(f"{case_id}: pending review cannot supply gold")
        else:
            if not isinstance(expected, Mapping):
                raise JudgeEvaluationError(f"{case_id}: accepted review needs expected output")
            lane = inputs[case_id]["lane"]
            _decision_and_labels(expected, lane, label=f"{case_id} expected output",
                judgment_kind=_judgment_kind(inputs[case_id]),
                assessed_categories=_source_error_categories(inputs[case_id])
                if _judgment_kind(inputs[case_id]) == "source_error_review" else None)
            if presentation_case and set(categories) != _presentation_categories(inputs[case_id], expected):
                raise JudgeEvaluationError(f"{case_id}: presentation categories differ from its typed reviewed criteria")
        reader = _assert_fields(
            case["reader_expectations"],
            required={
                "required_material_point_ids",
                "required_source_error_claim_ids",
                "allowed_source_error_claim_ids",
            },
            label=f"{case_id} reader expectations",
        )
        for field in (
            "required_material_point_ids",
            "required_source_error_claim_ids",
            "allowed_source_error_claim_ids",
        ):
            _string_list(reader[field], f"{case_id} {field}")
        if not set(reader["required_source_error_claim_ids"]) <= set(
            reader["allowed_source_error_claim_ids"]
        ):
            raise JudgeEvaluationError(
                f"{case_id}: required source-error claims must also be allowed"
            )
        _string_list(case["evidence_refs"], f"{case_id} evidence refs")
        if _sha256(case["gold_sha256"], f"{case_id} gold digest") != digest(
            _gold_case_core(case)
        ):
            raise JudgeEvaluationError(f"{case_id}: stale gold digest")
        cases[case_id] = dict(case)
    expected_set = digest(
        {case_id: cases[case_id]["gold_sha256"] for case_id in sorted(cases)}
    )
    if _sha256(raw["gold_set_sha256"], "gold set digest") != expected_set:
        raise JudgeEvaluationError("stale evaluation gold-set digest")
    return cases


def _refuse_lean_proof_references(value: object, case_id: str) -> None:
    """Refuse proof-bearing reviews before their native owner acquires Lean.

    Such records require the proof owner's validation route. A source-only
    evaluation cannot silently skip that validation or acquire a Lean cache.
    Check the whole record because its native owner validates all units.
    """
    if isinstance(value, Mapping):
        if value.get("lean_proof_refs"):
            raise JudgeEvaluationError(f"{case_id}: source-only evaluation refuses Lean proof references before evidence acquisition")
        for child in value.values():
            _refuse_lean_proof_references(child, case_id)
    elif isinstance(value, list):
        for child in value:
            _refuse_lean_proof_references(child, case_id)


def _managed_reference_gold_binding(case, gold_case, binding, root, *, adjudicated_at):
    """Bind adopted reference answers to a separate recorded managed review.

    The gold envelope adopts the reference answer. Managed artifacts establish
    its exact input, output and recorded attribution, not human identity,
    context isolation, mathematical truth or production acceptance.
    """
    try:
        native_comparison = _native_comparison_case(case)
        presentation_case = _native_presentation_case(case)
        field = _reference_gold_field(case)
        expected, outcome = judge_issuance._validate_judge_output(
            gold_case["expected_output"], judgment_kind=_judgment_kind(case))
        comparison = binding.get("comparison_identity_sha256")
        if native_comparison:
            from scripts import result_classification_v2 as owner
            comparison = owner.managed_comparison_identity({"judge_visible_input": case["input"]},
                expected["result_relationship_assessment"])
        if presentation_case:
            from scripts import presentation_audit as reader
            comparison = reader.comparison_identity(case["input"], expected["presentation_assessment"])
        resolved = judge_issuance.validate_issuance_ref(root, gold_case[field],
            expected_lane=case["lane"], expected_judgment_kind=_judgment_kind(case),
            expected_subject_scope_sha256=binding["subject_scope_sha256"],
            expected_material_identity_sha256=binding["material_identity_sha256"],
            expected_visible_input_sha256=case["input_sha256"],
            expected_comparison_identity_sha256=comparison, expected_outcome=outcome)
        receipt, bundle = resolved["output_receipt"], resolved["bundle"]
        if not receipt["assessment_payload"].get("raw_response_utf8"):
            raise JudgeEvaluationError("reference review must retain its raw response bytes")
        if bundle["judge_visible_input"] != case["input"] or receipt["output"] != expected:
            raise JudgeEvaluationError("reference gold differs from its exact adjudication input/output")
        manifest = bundle["run_manifest"]
        if (manifest["mode"] != "development" or manifest["judge_version_status"] != "candidate"
                or manifest.get("version_judgment_kind") != _judgment_kind(case)
                or manifest["task_split"] != case["split"]
                or manifest["paper_family_sha256"] != digest(case["paper_family"])
                or manifest["structural_tags"] != sorted(case["task_tags"])):
            raise JudgeEvaluationError("reference adjudication needs its exact kind-scoped development provenance")
        if manifest["selected_lesson_ids"] or manifest["selected_example_ids"] or bundle["lesson_packet"]["lessons"]:
            raise JudgeEvaluationError("reference adjudication must exclude learned answers and examples")
        issued = _aware_datetime(receipt["issued_at"], "reference adjudication time")
        if (_judgment_kind(case) in SUPPLEMENT_KINDS
                and "supplement_task_ref" not in case):
            original = judge_issuance.validate_issuance_ref(root, binding["issuance_ref"],
                expected_lane="result_relationship", expected_judgment_kind=_judgment_kind(case),
                expected_subject_scope_sha256=binding["subject_scope_sha256"],
                expected_material_identity_sha256=binding["material_identity_sha256"],
                expected_visible_input_sha256=case["input_sha256"],
                expected_comparison_identity_sha256=binding["comparison_identity_sha256"],
                expected_outcome=binding["outcome"])
            if (bundle["bundle_id"] == original["bundle"]["bundle_id"]
                    or receipt["run_id"] == original["output_receipt"]["run_id"]
                    or receipt["receipt_id"] == original["output_receipt"]["receipt_id"]):
                raise JudgeEvaluationError("supplement prediction cannot supply its own adjudication")
            if issued <= _aware_datetime(original["output_receipt"]["issued_at"], "supplement prediction time"):
                raise JudgeEvaluationError("supplement adjudication must follow the original prediction")
        if issued > _aware_datetime(adjudicated_at, "gold adoption time"):
            raise JudgeEvaluationError("reference adjudication must precede gold adoption")
        return {"case": case["id"], "paper": case["paper_family"],
            "judgment_kind": _judgment_kind(case),
            **({"subject_id": binding["subject_id"], "presentation_task_ref": binding["presentation_task_ref"]}
               if presentation_case else {}),
            **({"supplement_task_ref": binding["supplement_task_ref"]}
               if "supplement_task_ref" in binding else {}),
            field: dict(gold_case[field]),
            **{k: binding[k] for k in ("subject_scope_sha256", "material_identity_sha256")},
            "comparison_identity_sha256": comparison,
            "visible_input_sha256": case["input_sha256"], "decision": expected["decision"],
            "recorded_runtime_identity": receipt["model_runtime_identity"],
            "judge_version_id": receipt["judge_version_id"], "run_id": receipt["run_id"],
            "output_sha256": receipt["output_sha256"], "issued_at": receipt["issued_at"],
            "recorded_method": "managed_reference_review", "actor_kind": "unknown",
            "runtime_identity_authenticated": False, "context_isolation_authenticated": False,
            "temporal_sequence_authenticated": False, "gold_adjudicator_authenticated": False,
            "mathematical_adjudication_authenticated": False, "human_identity_authenticated": False,
            "production_acceptance": False}
    except (ValueError, OSError, KeyError, TypeError) as exc:
        raise JudgeEvaluationError(f"{case['id']}: invalid managed gold adjudication: {exc}") from exc


def _proof_gold_binding(case, gold_case, root):
    """Gold requires an accepted native review of exactly the supplied material."""
    from scripts import audit_learning_observations as retention
    from scripts import result_classification as rc
    from scripts import result_proof_relationship as proof
    pin = gold_case["proof_relationship_review_ref"]
    try:
        path = retention.retained_path(root, pin["path"])
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != pin["sha256"]:
            raise JudgeEvaluationError(f"{case['id']}: stale native proof gold reference")
        payload = read_json(path)
        problems = rc.shape_errors(payload)
        if problems or payload.get("schema") != 3 or payload.get("paper") != case["paper_family"]:
            raise JudgeEvaluationError(f"{case['id']}: native proof gold has another owner or invalid shape")
        visible = case["input"]
        unit = payload["proof_relationship_units"].get(visible["unit_id"])
        if (not unit or unit["review"]["state"] != "accepted"
                or unit["review"]["decision"] is None
                or unit["review"]["decision"]["actor_kind"] != "human"):
            raise JudgeEvaluationError(f"{case['id']}: native proof gold needs a recorded accepted human review")
        if (visible["material"] != {k: unit[k] for k in proof.MATERIAL_FIELDS}
                or visible["unit_material_identity_sha256"] != unit["material_identity_sha256"]
                or visible["source_proof_presentation"] != payload["source_proof_presentations"].get(unit["source_proof_id"])
                or visible["target_inputs"] != proof._target_input_projection(payload, unit)
                or unit["documentary_assertion_ref"] is not None):
            raise JudgeEvaluationError(f"{case['id']}: native proof gold binds another material or scope")
        basis = rc.current_basis(root / "papers" / case["paper_family"])
        problems = proof.material_errors(payload, repository_root=root, basis=basis)
        if problems:
            raise JudgeEvaluationError(f"{case['id']}: invalid accepted native proof gold: {'; '.join(problems)}")
        binding = _proof_relationship_binding(case, root)
        assessment = proof.validate_managed_assessment(
            {"judge_visible_input": visible, "assessment_binding": binding}, gold_case["expected_output"])
        if any(assessment[k] != unit[k] for k in proof.FACT_FIELDS):
            raise JudgeEvaluationError(f"{case['id']}: expected proof facts differ from accepted native gold")
        if path.read_bytes() != raw:
            raise JudgeEvaluationError(f"{case['id']}: native proof gold changed during validation")
        return {"case": case["id"], "proof_relationship_review_ref": dict(pin),
                "paper": payload["paper"], "unit_id": visible["unit_id"],
                "material_identity_sha256": unit["material_identity_sha256"],
                "review_input_sha256": unit["review_input_sha256"],
                "relationship": unit["relationship"]}
    except (ValueError, OSError, KeyError, TypeError) as exc:
        if isinstance(exc, JudgeEvaluationError):
            raise
        raise JudgeEvaluationError(f"{case['id']}: invalid native proof gold: {exc}") from exc


def _source_error_gold_binding(case, gold_case, source_binding, root: Path) -> dict[str, Any]:
    """Check the adopted gold's source scope and outcome, not its mathematics.

    A separate adjudicator may independently derive a statement-domain answer
    without seeing the original prediction's candidate arguments. Source,
    governing context, clause scope and assessed categories must remain exact.
    Optional supplied arguments do not define the archival statement domain.
    """
    from scripts import audit_learning_observations as retention
    from scripts import result_classification_v2 as owner
    from scripts import retained_artifact_bytes as artifacts

    pin = gold_case["source_error_review_ref"]
    try:
        path = retention.retained_path(root, pin["path"])
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != pin["sha256"]:
            raise JudgeEvaluationError(f"{case['id']}: stale native gold review reference")
        review = read_json(path)
        _refuse_lean_proof_references(review, case["id"])
        folder = root / "papers" / str(case["paper_family"])
        if not isinstance(review.get("units"), Mapping) or not isinstance(review.get("history"), list):
            raise JudgeEvaluationError(f"{case['id']}: native gold review needs units and history")
        frozen = _source_error_evaluation_snapshot(folder, list(review["units"].values()), root,
            [entry["predecessor_record_ref"] for entry in review["history"]])
        problems = owner.source_error_review_errors(folder, review, require_complete=False,
            require_production=False, repository_root=root, file_bytes_override=frozen)
        if problems:
            raise JudgeEvaluationError(f"{case['id']}: native gold review invalid: {'; '.join(problems)}")
        sid = source_binding["source_item_id"]
        unit = review.get("units", {}).get(sid)
        if not unit or any(unit[key] != source_binding["materials"][key]
                           for key in ("source_input", "difference_scope", "assessed_categories")):
            raise JudgeEvaluationError(f"{case['id']}: native gold binds another source/context/clause/category scope")
        if unit["review"]["decision"] is None:
            raise JudgeEvaluationError(f"{case['id']}: native gold review has no issued or human decision")
        _, expected = judge_issuance._validate_judge_output(gold_case["expected_output"], judgment_kind="source_error_review")
        if owner.source_error_review_outcome(unit) != expected:
            raise JudgeEvaluationError(f"{case['id']}: expected gold outcome differs from its native review")
        if path.read_bytes() != raw:
            raise JudgeEvaluationError(f"{case['id']}: native gold review changed while checking its scope")
        for reviewed in review["units"].values():
            for reference in [*reviewed["source_input"]["source_material_refs"], *reviewed["material_refs"]]:
                artifacts.read_historical_artifact(root, reference, durable=True)
        for entry in review["history"]:
            artifacts.read_historical_artifact(root, entry["predecessor_record_ref"], durable=True)
        return {"case": case["id"], "paper_family": case["paper_family"], "source_item_id": sid,
            "gold_source_error_review_ref": dict(pin), "unit_origin_pointer": "/units/" + sid.replace("~", "~0").replace("/", "~1"),
            "native_review_identity_sha256": owner.source_error_review_identity(unit),
            "native_review_state": unit["review"]["state"], "category_outcomes": expected["category_outcomes"],
            "source_scope_binding_state": "exact_source_context_and_category_scope",
            "candidate_material_identity_equal": unit["material_refs"] == source_binding["materials"]["material_refs"],
            "mathematical_adjudication_authenticated": False, "production_acceptance": False}
    except (OSError, ValueError, TypeError, KeyError) as exc:
        raise JudgeEvaluationError(f"{case['id']}: native gold binding: {exc}") from exc


def _recheck_source_error_gold_bindings(inputs, gold, sources, bindings, root):
    for binding in bindings:
        case_id = binding["case"]
        if _source_error_gold_binding(inputs[case_id], gold[case_id], sources[case_id], root) != binding:
            raise JudgeEvaluationError(f"{case_id}: native gold binding changed during evaluation")


_MANIFEST_FIELDS = {
    "schema",
    "acceptance_credential",
    "pre_prediction",
    "mode",
    "task_id",
    "task_split",
    "paper_family",
    "lane",
    "task_tags",
    "judge_version_id",
    "judge_version_status",
    "model_runtime_identity",
    "prompt_version",
    "decision_policy_version",
    "lesson_catalog_sha256",
    "lesson_set_sha256",
    "lesson_packet_sha256",
    "selection_rule_version",
    "input_sha256",
    "selected_lesson_ids",
    "selected_lesson_sha256s",
    "selected_example_ids",
    "selected_example_sha256s",
    "run_id",
    "created_at",
}








def _development_binding_case(case: Mapping[str, Any]) -> dict[str, Any]:
    """Project only the fields in the public development-binding contract."""

    return {
        key: case[key]
        for key in (
            "id",
            "lane",
            "split",
            "paper_family",
            "case_origin",
            "task_tags",
            "input",
            "input_sha256",
        )
    }


def managed_prediction_receipt_set_digest(items: object) -> str:
    """Digest the byte-exact output-receipt references in managed items."""

    if not isinstance(items, Mapping):
        raise JudgeEvaluationError("managed prediction items must be an object")
    receipt_digests: dict[str, str] = {}
    for raw_case_id in sorted(items):
        case_id = _text(raw_case_id, "managed prediction case id")
        item = _assert_fields(
            items[raw_case_id],
            required={"input_sha256", "issuance_ref"}, optional={"source_error_review_ref"},
            label=f"managed prediction {case_id}",
        )
        _sha256(item["input_sha256"], f"{case_id} input digest")
        reference = _assert_fields(
            item["issuance_ref"],
            required={
                "schema",
                "kind",
                "acceptance_credential",
                "bundle",
                "output_receipt",
            },
            label=f"{case_id} managed issuance reference",
        )
        receipt_reference = _assert_fields(
            reference["output_receipt"],
            required={"path", "sha256"},
            label=f"{case_id} managed output-receipt reference",
        )
        receipt_digests[case_id] = _sha256(
            receipt_reference["sha256"],
            f"{case_id} managed output-receipt byte digest",
        )
    return digest(receipt_digests)


def managed_prediction_set_digest(items: object, sequencing_provenance: object) -> str:
    """Digest the exact managed item refs and their sequencing attestation."""

    if not isinstance(items, Mapping):
        raise JudgeEvaluationError("managed prediction items must be an object")
    if not isinstance(sequencing_provenance, Mapping):
        raise JudgeEvaluationError("sequencing provenance must be an object")
    return digest(
        {"items": dict(items), "sequencing_provenance": dict(sequencing_provenance)}
    )


def cohort_prediction_set_digest(payload: Mapping[str, Any]) -> str:
    """Commit the combined input binding and the exact, flat leaf partition."""
    return digest({key: value for key, value in payload.items()
                   if key != "prediction_set_sha256"})


def prediction_cohort_pins(payload: Mapping[str, Any], root: Path) -> list[tuple[Path, str]]:
    """Collect transitive replay pins; legacy envelopes have no child files."""
    if payload.get("schema") != 5:
        return []
    from scripts import audit_learning_observations as retention
    groups = payload.get("cohorts")
    if not isinstance(groups, list) or not groups:
        raise JudgeEvaluationError("prediction cohorts must be a nonempty flat list")
    pins = []
    for group in groups:
        row = _assert_fields(group, required={"case_ids", "predictions_ref"}, label="prediction cohort")
        pin = _assert_fields(row["predictions_ref"], required={"path", "sha256"}, label="cohort prediction ref")
        pins.append((retention.retained_path(root, _text(pin["path"], "cohort prediction path")),
                     _sha256(pin["sha256"], "cohort prediction digest")))
    return pins


def _recheck_prediction_cohort_pins(pins: Sequence[tuple[Path, str]]) -> None:
    if any(hashlib.sha256(path.read_bytes()).hexdigest() != sha for path, sha in pins):
        raise JudgeEvaluationError("prediction cohort leaf changed during replay")


def _validate_cohort_predictions(payload, *, inputs, corpus_id, input_set_sha256, root):
    """Validate existing blind leaves, then pool their unchanged items in memory."""
    raw = _assert_fields(payload, required={"schema", "artifact_kind", "prediction_format_version",
        "corpus_id", "prediction_kind", "acceptance_credential", "input_set_sha256", "cohorts",
        "prediction_set_sha256"}, label="cohort predictions")
    if (raw["schema"] != 5 or raw["artifact_kind"] != "judge_evaluation_predictions"
            or raw["prediction_format_version"] != COHORT_PREDICTION_FORMAT
            or raw["prediction_kind"] != "recorded_blind_run" or raw["acceptance_credential"] is not False):
        raise JudgeEvaluationError("cohort predictions have wrong schema, format, kind or authority")
    if raw["corpus_id"] != corpus_id or raw["input_set_sha256"] != input_set_sha256:
        raise JudgeEvaluationError("cohort predictions are bound to another input set")
    if _sha256(raw["prediction_set_sha256"], "cohort prediction set") != cohort_prediction_set_digest(raw):
        raise JudgeEvaluationError("stale cohort prediction-set digest")
    kinds = {_judgment_kind(case) for case in inputs.values()}
    if len(kinds) != 1 or not kinds <= SUPPLEMENT_KINDS:
        raise JudgeEvaluationError("cohort predictions require one exact supplement judgment kind")
    pins = prediction_cohort_pins(raw, root)
    items, sequences, order = {}, {}, []
    for group, (path, sha) in zip(raw["cohorts"], pins):
        ids = _string_list(group["case_ids"], "cohort case ids")
        if not ids or ids != sorted(ids) or set(ids) - set(inputs) or set(ids) & set(items):
            raise JudgeEvaluationError("prediction cohorts must partition known cases exactly once")
        order.append(tuple(ids))
        content = path.read_bytes()
        if hashlib.sha256(content).hexdigest() != sha:
            raise JudgeEvaluationError("stale cohort prediction leaf")
        leaf = json.loads(content, object_pairs_hook=_unique_object)
        if (not isinstance(leaf, Mapping) or leaf.get("schema") != 4
                or leaf.get("prediction_format_version") != PROOF_PREDICTION_FORMAT
                or leaf.get("prediction_kind") != "recorded_blind_run"):
            raise JudgeEvaluationError("cohort leaves must be flat schema-4 recorded blind runs")
        if not isinstance(leaf.get("items"), Mapping) or set(leaf["items"]) != set(ids):
            raise JudgeEvaluationError("cohort case roster differs from its leaf items")
        leaf_corpus_id = _text(leaf.get("corpus_id"), "cohort leaf corpus id")
        subset = {case_id: inputs[case_id] for case_id in ids}
        subset_sha = digest([_input_case_core(subset[case_id]) for case_id in ids])
        if leaf.get("input_set_sha256") != subset_sha:
            raise JudgeEvaluationError("cohort input digest differs from its combined-case subset")
        validated, metadata = validate_managed_predictions(leaf, inputs=subset,
            corpus_id=leaf_corpus_id, input_set_sha256=subset_sha, root=root)
        for case_id in validated:
            sequences[case_id] = metadata["sequencing_provenance"]
        items.update(validated)
    if order != sorted(order) or set(items) != set(inputs):
        raise JudgeEvaluationError("prediction cohorts need canonical order and complete case coverage")
    _recheck_prediction_cohort_pins(pins)
    original_items = {case_id: {key: item[key] for key in ("input_sha256", "issuance_ref")}
                      for case_id, item in items.items()}
    return items, {"prediction_format_version": COHORT_PREDICTION_FORMAT,
        "prediction_kind": "recorded_blind_run", "prediction_set_sha256": raw["prediction_set_sha256"],
        "prediction_receipt_set_sha256": managed_prediction_receipt_set_digest(original_items),
        "sequencing_provenance": {"kind": "per_cohort_prediction_sequencing", "case_sequences": sequences},
        "gold_hidden_during_prediction": True, "original_predictions_preserved": True}


def validate_managed_predictions(
    payload: object,
    *,
    inputs: Mapping[str, Mapping[str, Any]],
    corpus_id: str,
    input_set_sha256: str,
    root: Path,
) -> tuple[dict[str, dict[str, Any]], dict[str, Any]]:
    """Validate managed-v2 references without translating them into v1 receipts."""

    if isinstance(payload, Mapping) and payload.get("schema") == 5:
        return _validate_cohort_predictions(payload, inputs=inputs, corpus_id=corpus_id,
            input_set_sha256=input_set_sha256, root=root)
    raw = _assert_fields(
        payload,
        required={
            "schema",
            "artifact_kind",
            "prediction_format_version",
            "corpus_id",
            "prediction_kind",
            "acceptance_credential",
            "input_set_sha256",
            "sequencing_provenance",
            "items",
            "prediction_set_sha256",
        },
        label="managed evaluation predictions",
    )
    if (
        raw["schema"] not in {2, 3, 4}
        or raw["artifact_kind"] != "judge_evaluation_predictions"
        or raw["prediction_format_version"] != (
            PROOF_PREDICTION_FORMAT if raw["schema"] == 4 else
            SOURCE_ERROR_PREDICTION_FORMAT if raw["schema"] == 3 else MANAGED_PREDICTION_FORMAT)
        or raw["acceptance_credential"] is not False
    ):
        raise JudgeEvaluationError(
            "managed predictions have wrong schema, format, kind, or authority"
        )
    kind = _text(raw["prediction_kind"], "managed prediction kind")
    if kind not in PREDICTION_KINDS and not (
        raw["schema"] in {3, 4} and kind == "retained_development_run"):
        raise JudgeEvaluationError(f"unsupported prediction kind `{kind}`")
    if raw["corpus_id"] != corpus_id or raw["input_set_sha256"] != input_set_sha256:
        raise JudgeEvaluationError(
            "managed predictions are bound to another evaluation input set"
        )
    if not isinstance(raw["items"], Mapping):
        raise JudgeEvaluationError("managed prediction items must be an object")
    if set(raw["items"]) - set(inputs):
        raise JudgeEvaluationError("managed predictions contain unknown cases")

    root = root.resolve()
    items: dict[str, dict[str, Any]] = {}
    receipt_times: list[datetime] = []
    proof_receipts = set()
    comparison_receipts = set()
    for case_id in sorted(raw["items"]):
        case = inputs[case_id]
        source_only = _judgment_kind(case) == "source_error_review"
        proof_case = _judgment_kind(case) == "proof_relationship"
        supplement_case = _judgment_kind(case) in SUPPLEMENT_KINDS
        native_comparison = _native_comparison_case(case)
        portable_comparison = _portable_comparison_case(case) and not native_comparison
        presentation_case = _native_presentation_case(case)
        if presentation_case and raw["schema"] != 4:
            raise JudgeEvaluationError(f"{case_id}: native presentation predictions require managed schema 4")
        if native_comparison and raw["schema"] != 4:
            raise JudgeEvaluationError(f"{case_id}: native comparison predictions require managed schema 4")
        if proof_case and raw["schema"] != 4:
            raise JudgeEvaluationError(f"{case_id}: proof predictions require managed schema 4")
        if source_only and raw["schema"] not in {3, 4}:
            raise JudgeEvaluationError(f"{case_id}: source-only predictions require native managed schema 3")
        item = _assert_fields(
            raw["items"][case_id],
            required={"input_sha256", "issuance_ref"} | ({"source_error_review_ref"} if source_only else set()),
            label=f"managed prediction {case_id}",
        )
        if item["input_sha256"] != case["input_sha256"]:
            raise JudgeEvaluationError(f"{case_id}: managed prediction cites another input")
        issuance_ref = item["issuance_ref"]
        try:
            derived = (_source_error_binding(case, root) if source_only else
                _proof_relationship_binding(case, root) if proof_case else
                _supplement_binding(case, root) if supplement_case else
                _comparison_binding(case, root) if native_comparison else
                _portable_comparison_binding(case) if portable_comparison else
                _presentation_binding(case, root) if presentation_case else
                judge_issuance.derive_development_case_binding(corpus_id, _development_binding_case(case)))
            if supplement_case and kind == "retained_development_run":
                if "issuance_ref" not in derived:
                    raise JudgeEvaluationError(
                        f"{case_id}: immutable supplement tasks require a recorded blind prediction run")
                if issuance_ref != derived["issuance_ref"]:
                    raise JudgeEvaluationError(f"{case_id}: supplement prediction is not the current native issuance")
            resolved = judge_issuance.resolve_issuance_ref(root, issuance_ref)
            receipt = resolved["output_receipt"]
            comparison = receipt["comparison_identity_sha256"]
            if presentation_case:
                from scripts import presentation_audit as reader
                comparison = reader.comparison_identity(case["input"], receipt["output"]["presentation_assessment"])
            validated = judge_issuance.validate_issuance_ref(
                root,
                issuance_ref,
                expected_lane=str(case["lane"]),
                expected_judgment_kind=_judgment_kind(case),
                expected_subject_scope_sha256=derived["subject_scope_sha256"],
                expected_material_identity_sha256=derived[
                    "material_identity_sha256"
                ],
                expected_visible_input_sha256=str(case["input_sha256"]),
                expected_comparison_identity_sha256=(derived["comparison_identity_sha256"]
                    if supplement_case else comparison),
                expected_outcome=(derived["outcome"] if supplement_case and kind == "retained_development_run"
                    else receipt["normalized_outcome"]),
            )
        except (judge_issuance.JudgeIssuanceError, KeyError, TypeError) as exc:
            raise JudgeEvaluationError(
                f"{case_id}: invalid managed issuance: {exc}"
            ) from exc
        if (
            validated["bundle"] != resolved["bundle"]
            or validated["output_receipt"] != receipt
        ):
            raise JudgeEvaluationError(
                f"{case_id}: managed issuance changed during validation"
            )
        bundle = validated["bundle"]
        manifest = bundle["run_manifest"]
        if native_comparison or portable_comparison:
            receipt_sha = issuance_ref["output_receipt"]["sha256"]
            if receipt_sha in comparison_receipts:
                raise JudgeEvaluationError("duplicate comparison receipt under different case IDs")
            comparison_receipts.add(receipt_sha)
        if proof_case:
            receipt_sha = issuance_ref["output_receipt"]["sha256"]
            if receipt_sha in proof_receipts:
                raise JudgeEvaluationError("duplicate native proof receipt under different case IDs")
            proof_receipts.add(receipt_sha)
        if source_only:
            from scripts import audit_learning_observations as retention
            from scripts import result_classification_v2 as owner
            pin = _assert_fields(item["source_error_review_ref"], required={"path", "sha256"},
                label=f"{case_id} native source-only review reference")
            review_path = retention.retained_path(root, pin["path"])
            if hashlib.sha256(review_path.read_bytes()).hexdigest() != pin["sha256"]:
                raise JudgeEvaluationError(f"{case_id}: stale native source-only review reference")
            review = read_json(review_path)
            _refuse_lean_proof_references(review, case_id)
            problems = owner.source_error_review_errors(root / "papers" / str(case["paper_family"]), review,
                require_complete=False, require_production=False, repository_root=root)
            if problems:
                raise JudgeEvaluationError(f"{case_id}: native source-only review invalid: {'; '.join(problems)}")
            sid = derived["source_item_id"]
            unit = review.get("units", {}).get(sid)
            if not unit or any(unit[key] != value for key, value in derived["materials"].items()):
                raise JudgeEvaluationError(f"{case_id}: native review binds another source/category/material scope")
            native_decision = unit["review"]["decision"]
            if (not native_decision or native_decision.get("issuance_ref") != issuance_ref
                    or owner.source_error_review_identity(unit) != receipt["comparison_identity_sha256"]
                    or owner.source_error_review_outcome(unit) != receipt["normalized_outcome"]):
                raise JudgeEvaluationError(f"{case_id}: native review and prediction issuance differ")
            _decision_and_labels(receipt["output"], str(case["lane"]), label=f"{case_id} native output",
                judgment_kind="source_error_review", assessed_categories=_source_error_categories(case))
        if bundle["judge_visible_input"] != case["input"]:
            raise JudgeEvaluationError(
                f"{case_id}: managed bundle does not preserve the exact visible input"
            )
        if manifest["task_split"] != case["split"]:
            raise JudgeEvaluationError(f"{case_id}: managed manifest split mismatch")
        if manifest["paper_family_sha256"] != digest(case["paper_family"]):
            raise JudgeEvaluationError(
                f"{case_id}: managed manifest paper-family mismatch"
            )
        target_family = str(case["paper_family"]).strip().casefold()
        if any(
            example["paper_family"].strip().casefold() == target_family
            for lesson in bundle["lesson_packet"]["lessons"]
            for field in ("positive_examples", "negative_examples")
            for example in lesson[field]
        ):
            raise JudgeEvaluationError(f"{case_id}: managed packet contains a same-family example")
        if manifest["structural_tags"] != sorted(case["task_tags"]):
            raise JudgeEvaluationError(
                f"{case_id}: managed manifest structural-tag mismatch"
            )
        receipt_times.append(
            _aware_datetime(receipt["issued_at"], f"{case_id} receipt issued_at")
        )
        items[case_id] = {
            "input_sha256": case["input_sha256"],
            "issuance_ref": issuance_ref,
            "bundle": bundle,
            "output_receipt": receipt,
            "output": receipt["output"],
            **({"source_error_review_ref": item["source_error_review_ref"]} if source_only else {}),
        }

    receipt_set_sha256 = managed_prediction_receipt_set_digest(raw["items"])
    sequencing = _assert_fields(
        raw["sequencing_provenance"],
        required={
            "schema",
            "kind",
            "acceptance_credential",
            "corpus_id",
            "input_set_sha256",
            "prediction_receipt_set_sha256",
            "predictions_closed_at",
            "gold_first_accessed_at",
            "method",
            "attested_by",
            "attestation_ref",
        },
        label="prediction-before-gold sequencing provenance",
    )
    if (
        sequencing["schema"] != 1
        or sequencing["kind"] != "prediction_before_gold_attestation"
        or sequencing["acceptance_credential"] is not False
    ):
        raise JudgeEvaluationError("sequencing provenance has wrong schema or authority")
    if (
        sequencing["corpus_id"] != corpus_id
        or sequencing["input_set_sha256"] != input_set_sha256
    ):
        raise JudgeEvaluationError("sequencing provenance cites another input set")
    if (
        _sha256(
            sequencing["prediction_receipt_set_sha256"],
            "sequencing prediction receipt-set digest",
        )
        != receipt_set_sha256
    ):
        raise JudgeEvaluationError("sequencing provenance cites another receipt set")
    method = _text(sequencing["method"], "sequencing method")
    if method not in SEQUENCING_METHODS and not (
        raw["schema"] in {3, 4} and kind == "retained_development_run"
        and method == "retained_development_outputs_v1"):
        raise JudgeEvaluationError(f"unsupported sequencing method `{method}`")
    _text(sequencing["attested_by"], "sequencing attestor")
    _text(sequencing["attestation_ref"], "sequencing attestation reference")
    closed_at = _aware_datetime(
        sequencing["predictions_closed_at"], "predictions closed timestamp"
    )
    gold_accessed_at = _aware_datetime(
        sequencing["gold_first_accessed_at"], "gold first-access timestamp"
    )
    if any(receipt_time > closed_at for receipt_time in receipt_times):
        raise JudgeEvaluationError(
            "prediction set was closed before all managed receipts were issued"
        )
    if gold_accessed_at <= closed_at:
        raise JudgeEvaluationError(
            "gold must first be accessed after the prediction set is closed"
        )
    sequencing_value = dict(sequencing)
    expected_prediction_set = managed_prediction_set_digest(
        raw["items"], sequencing_value
    )
    if (
        _sha256(raw["prediction_set_sha256"], "managed prediction-set digest")
        != expected_prediction_set
    ):
        raise JudgeEvaluationError("stale managed prediction-set digest")
    metadata = {
        "prediction_format_version": raw["prediction_format_version"],
        "prediction_kind": kind,
        "prediction_set_sha256": expected_prediction_set,
        "prediction_receipt_set_sha256": receipt_set_sha256,
        "sequencing_provenance": sequencing_value,
        "gold_hidden_during_prediction": kind != "retained_development_run",
        "original_predictions_preserved": True,
    }
    return items, metadata


def _family_disjoint(inputs: Mapping[str, Mapping[str, Any]]) -> bool:
    evaluation = {
        str(case["paper_family"]).strip().casefold()
        for case in inputs.values()
        if case["split"] == "evaluation"
    }
    known = {
        str(case["paper_family"]).strip().casefold()
        for case in inputs.values()
        if case["split"] in {"development", "regression"}
    }
    return not bool(evaluation & known)


def _scoped_comparison_grading(reference: Mapping[str, Any], prediction: Mapping[str, Any] | None,
        *, comparison_input: Mapping[str, Any] | None = None) -> dict[str, Any] | None:
    """Compare controlled grades at authenticated source/Lean coordinates."""
    from scripts import result_classification_v2 as owner
    try:
        reference_findings = owner.located_comparison_findings(reference)
        prediction_findings = owner.located_comparison_findings(prediction) if prediction is not None else {}
    except owner.rc.ClassificationError as exc:
        raise JudgeEvaluationError("scoped comparison grading: " + str(exc)) from exc

    def qualification_keys(assessment):
        keys = set()
        for facts in [assessment["facts"], *[f["facts"] for f in assessment["additional_findings"]]]:
            # The normal native owner distinguishes source-implying Exact
            # strengthenings from qualifications. Use the authenticated input's
            # actual scope/coverage and the full facts, never the relationship
            # string alone. Without that context, retain conservative grading.
            strengthening = (comparison_input is not None and facts["relationship"] == "strengthening"
                and owner._verified_archival_implication(
                {"proof_evidence": {"coverage": comparison_input.get("checked_proof_coverage")}},
                comparison_input["comparison_subject"], facts))
            findings = owner.located_comparison_findings({"facts": facts, "additional_findings": []})
            keys.update(key for key, entry in findings.items()
                if (key[0] == "material_difference" and not strengthening)
                or (key[0] == "premise" and entry["provenance"] in {
                    "additional", "supported_interpretation", "conclusion_equivalent", "unresolved_source_implication"}))
        return keys

    reference_qualifications = qualification_keys(reference)
    prediction_qualifications = qualification_keys(prediction) if prediction is not None else set()

    # Ordinary source-premise annotations are optional, not a closed inventory.
    # Select from both sides so changing provenance cannot erase a qualification.
    selected = reference_qualifications | prediction_qualifications
    expected = {key: entry for key, entry in reference_findings.items() if key in selected}
    observed = {key: entry for key, entry in prediction_findings.items() if key in selected}
    if not expected and not observed:
        return None
    reference_complete = all("finding_locator" in entry
        for facts in [reference["facts"], *[finding["facts"] for finding in reference["additional_findings"]]]
        for entry in [*facts["premise_findings"], *facts["material_differences"]])

    def values(key, entry, qualifications):
        grade = entry.get("qualification_evidence", {})
        field = "necessity" if key[0] == "premise" else "source_refuted"
        return {**({"provenance": entry["provenance"]} if key[0] == "premise"
                   else {"qualification": key in qualifications}),
                field: entry[field], "certainty": grade.get("certainty", "unassessed"),
                "evidence_level": grade.get("evidence_level")}

    differences = []
    # Unlocated historical gold cannot judge presence/absence of scoped facts.
    if reference_findings:
        for key in sorted(expected.keys() | observed.keys()):
            if key not in expected and not reference_complete:
                continue  # An unlocated historical finding cannot be aligned.
            left = values(key, expected[key], reference_qualifications) if key in expected else None
            right = values(key, observed[key], prediction_qualifications) if key in observed else None
            if left == right:
                continue
            differences.append({"family": key[0],
                **({"scope": key[1], "kind": key[2]} if key[0] == "material_difference" else {}),
                "finding_locator": {"source_claim_atom_ids": list(key[-2]),
                                    "target_claim_atom_refs": list(key[-1])},
                "state": "extra" if left is None else "missing" if right is None else "mismatch",
                "expected": left, "observed": right,
                "differing_fields": sorted(set(left or right) if left is None or right is None
                                           else [field for field in left if left[field] != right[field]])})
    return {"reference_finding_count": len(expected),
            "reference_assessed_grade_count": sum(key in reference_qualifications
                and entry.get("qualification_evidence", {}).get("certainty", "unassessed") != "unassessed"
                for key, entry in expected.items()),
            "prediction_finding_count": len(observed),
            "correct": not differences if reference_findings and (expected or reference_complete) else None,
            "differences": differences}


def _impact_grading(reference: Mapping[str, Any], prediction: Mapping[str, Any] | None,
                    *, expected_labels: frozenset[str], observed_labels: frozenset[str]) -> list[dict[str, Any]]:
    """Score assessed impact separately from category and evidence qualification."""
    fields = (('gap_impact', 'formalization_gap'), ('classification_impact', 'statement'))
    if not any(field in reference for field, _ in fields):
        return []
    for label, output in (('reference', reference), ('prediction', prediction)):
        if output is not None and any(field in output for field, _ in fields):
            try:
                judge_issuance._validate_judge_output(output, judgment_kind='result_relationship')
            except (ValueError, KeyError, TypeError) as exc:
                raise JudgeEvaluationError(f'{label} impact is invalid: {exc}') from exc
    order = {'very_minor': 0, 'minor': 1, 'substantive': 2}
    results = []
    for field, kind in fields:
        grade = reference.get(field, {}).get('grade')
        if grade is None:
            continue  # Unassessed gold does not establish a severity target.
        expected = ({'formalization_gap'} & expected_labels if field == 'gap_impact'
                    else expected_labels - {'exact', 'formalization_gap'})
        observed = ({'formalization_gap'} & observed_labels if field == 'gap_impact'
                    else observed_labels - {'exact', 'formalization_gap'})
        target_label, = expected  # The shared output validator requires one matching finding.
        observed_grade = prediction.get(field, {}).get('grade') if prediction is not None else None
        observed_confidence = prediction.get(field, {}).get('grade_confidence') if prediction is not None else None
        if prediction is None or prediction.get('decision') in {'abstain', 'uncertain', 'unknown'}:
            state = 'unassessed'
        elif observed != expected:
            state = 'different_classification'
        elif observed_grade is None:
            state = 'unassessed'
        elif observed_grade == grade:
            state = 'match'
        else:
            state = 'overstatement' if order[observed_grade] > order[grade] else 'understatement'
        results.append({'kind': kind, 'label': target_label, 'expected_grade': grade,
                        'expected_grade_confidence': reference[field].get('grade_confidence'),
                        'observed_grade': observed_grade, 'observed_grade_confidence': observed_confidence,
                        'state': state})
    return results


def _summary(rows: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    count = len(rows)
    scored = sum(not row["abstained"] for row in rows)
    correct = sum(row["correct"] and not row["abstained"] for row in rows)
    material_rows = [row for row in rows if not _diagnostic_uncertainty(row)]
    resolved_material = sum(not row["abstained"] for row in material_rows)
    result = {
        "eligible_cases": count,
        "scored_cases": scored,
        "correct_cases": correct,
        "accuracy": (correct / scored) if scored else None,
        "abstentions": sum(row["abstained"] for row in rows),
        "hard_abstentions": sum(row["hard_abstain"] for row in rows),
        "uncertain_abstentions": sum(row["uncertain_abstention"] for row in rows),
        "diagnostic_uncertainty_cases": sum(
            _diagnostic_uncertainty(row) for row in rows
        ),
        "correct_uncertainty_abstentions": sum(
            _diagnostic_uncertainty(row) and row["uncertain_abstention"]
            for row in rows
        ),
        "unexpected_uncertainty_abstentions": sum(
            not _diagnostic_uncertainty(row) and row["uncertain_abstention"]
            for row in rows
        ),
        "missed_uncertainty_diagnostics": sum(
            _diagnostic_uncertainty(row)
            and not row["uncertain_abstention"]
            and not row["hard_abstain"]
            for row in rows
        ),
        "material_decision_cases": len(material_rows),
        "resolved_material_decisions": resolved_material,
        "material_decision_coverage": (
            resolved_material / len(material_rows) if material_rows else None
        ),
        "disagreements": sum(not row["correct"] and not row["hard_abstain"] for row in rows),
        "primary_decision_disagreements": sum(
            not row["decision_correct"] and not row["hard_abstain"] for row in rows
        ),
        "finding_set_disagreements": sum(
            not row["label_set_correct"] and not row["hard_abstain"] for row in rows
        ),
        "false_matches": sum(row["false_match"] for row in rows),
        "uncertain_predictions": sum(row["uncertain_abstention"] for row in rows),
        "false_exact": sum(row["false_exact"] for row in rows),
        "unnecessary_qualifications": sum(row["unnecessary_qualification"] for row in rows),
        "reader_violations": sum(bool(row["reader_violations"]) for row in rows),
    }
    grading = [row["scoped_grading"] for row in rows if "scoped_grading" in row]
    if grading:
        result.update(scoped_grade_cases=sum(g["reference_finding_count"] > 0 for g in grading),
            scoped_grade_reference_findings=sum(g["reference_finding_count"] for g in grading),
            scoped_grade_assessed_reference_findings=sum(g["reference_assessed_grade_count"] for g in grading),
            scoped_grade_prediction_findings=sum(g["prediction_finding_count"] for g in grading),
            scoped_grade_disagreements=sum(g["correct"] is False for g in grading))
    impact = [grade for row in rows for grade in row.get('impact_grading', [])]
    if impact:
        compared = sum(g['state'] in {'match', 'overstatement', 'understatement'} for g in impact)
        matches = sum(g['state'] == 'match' for g in impact)
        result.update(impact_reference_grades=len(impact), impact_comparable_grades=compared,
            impact_reference_grade_confidence={confidence: sum(
                (g['expected_grade_confidence'] or 'unrecorded') == confidence for g in impact)
                for confidence in ('firm', 'tentative', 'unrecorded')},
            impact_matches=matches, impact_accuracy=matches / compared if compared else None,
            impact_unassessed=sum(g['state'] == 'unassessed' for g in impact),
            impact_different_classification=sum(g['state'] == 'different_classification' for g in impact),
            impact_overstatements=sum(g['state'] == 'overstatement' for g in impact),
            impact_understatements=sum(g['state'] == 'understatement' for g in impact))
    return result


def _group_metrics(
    scored_rows: Sequence[Mapping[str, Any]], key: str
) -> dict[str, dict[str, Any]]:
    grouped: dict[str, list[Mapping[str, Any]]] = collections.defaultdict(list)
    for row in scored_rows:
        values = row[key] if isinstance(row[key], list) else [row[key]]
        for value in values:
            grouped[str(value)].append(row)
    return {value: _summary(rows) for value, rows in sorted(grouped.items())}


def _lane_split_metrics(
    rows: Sequence[Mapping[str, Any]],
) -> dict[str, dict[str, dict[str, Any]]]:
    result: dict[str, dict[str, dict[str, Any]]] = {}
    lanes = sorted({str(row["lane"]) for row in rows})
    for lane in lanes:
        lane_rows = [row for row in rows if row["lane"] == lane]
        result[lane] = _group_metrics(lane_rows, "split")
    return result


def _relationship_membership_metrics(
    rows: Sequence[Mapping[str, Any]],
) -> dict[str, dict[str, int]]:
    relationship_rows = [row for row in rows if row["lane"] == "result_relationship"
                         and row.get("judgment_kind", "result_relationship") == "result_relationship"]
    result: dict[str, dict[str, int]] = {}
    for label in sorted(LANE_DECISIONS["result_relationship"]):
        tp = fp = fn = tn = 0
        for row in relationship_rows:
            expected = label in row["expected_labels"]
            observed = label in row["observed_labels"]
            if expected and observed:
                tp += 1
            elif observed:
                fp += 1
            elif expected:
                fn += 1
            else:
                tn += 1
        result[label] = {
            "true_positive": tp,
            "false_positive": fp,
            "false_negative": fn,
            "true_negative": tn,
        }
    return result


def _diagnostic_uncertainty(row: Mapping[str, Any]) -> bool:
    return row["expected"] == "uncertain" or (
        row.get("judgment_kind") == "source_error_review" and row["expected"] == "rejected")


def _source_error_metrics(rows: Sequence[Mapping[str, Any]]) -> dict[str, dict[str, Any]]:
    """Boolean confusion counts use only resolved, explicitly assessed categories."""
    result = {}
    for category in sorted(SOURCE_ERROR_CATEGORIES):
        counts = dict.fromkeys(("assessed_cases", "unassessed_cases", "expected_unresolved",
            "prediction_unresolved", "scored_cases", "true_positive", "false_positive",
            "false_negative", "true_negative"), 0)
        for row in rows:
            if row.get("judgment_kind") != "source_error_review":
                continue
            if category not in row["assessed_categories"]:
                counts["unassessed_cases"] += 1
                continue
            counts["assessed_cases"] += 1
            expected = row["expected_category_outcomes"][category]
            observed = row["observed_category_outcomes"][category]
            if expected is None:
                counts["expected_unresolved"] += 1
            if observed is None:
                counts["prediction_unresolved"] += 1
            if expected is None or observed is None:
                continue
            counts["scored_cases"] += 1
            key = ("true_positive" if observed else "false_negative") if expected else (
                "false_positive" if observed else "true_negative")
            counts[key] += 1
        counts["accuracy"] = ((counts["true_positive"] + counts["true_negative"]) /
                              counts["scored_cases"] if counts["scored_cases"] else None)
        result[category] = counts
    return result


def _recheck_source_error_bindings(inputs: Mapping[str, Mapping[str, Any]], root: Path,
                                 bindings: Mapping[str, Mapping[str, Any]]) -> None:
    for case_id, original in bindings.items():
        if _source_error_binding(inputs[case_id], root) != original:
            raise JudgeEvaluationError(f"{case_id}: source-only inputs changed during evaluation")


def _run_provenance_by_lane(
    predictions: Mapping[str, Mapping[str, Any]],
    inputs: Mapping[str, Mapping[str, Any]],
    *, by_kind: bool = False, prediction_format_version: str,
) -> dict[str, dict[str, Any]]:
    grouped: dict[str, list[tuple[str, Mapping[str, Any]]]] = collections.defaultdict(list)
    for case_id, item in predictions.items():
        group = _judgment_kind(inputs[case_id]) if by_kind else str(inputs[case_id]["lane"])
        grouped[group].append((case_id, item))
    result: dict[str, dict[str, Any]] = {}
    scalar_fields = (
        "judge_version_id",
        "model_runtime_identity",
        "lesson_set_sha256",
        "prompt_version",
        "decision_policy_version",
    )
    for lane, rows in sorted(grouped.items()):
        scalars: dict[str, str] = {}
        for field in scalar_fields:
            values = {
                str(item["output_receipt"][field])
                for _, item in rows
            }
            if len(values) != 1:
                raise JudgeEvaluationError(
                    f"{lane}: prediction receipts use multiple `{field}` values"
                )
            scalars[field] = values.pop()
        run_manifest_digests = {
            case_id: item["output_receipt"]["run_manifest_sha256"]
            for case_id, item in sorted(rows)
        }
        prediction_receipt_digests = {
            case_id: item["issuance_ref"]["output_receipt"]["sha256"]
            for case_id, item in sorted(rows)
        }
        result[lane] = {
            **scalars,
            "provenance_format_version": prediction_format_version,
            "run_manifest_set_sha256": digest(run_manifest_digests),
            "prediction_receipt_set_sha256": digest(prediction_receipt_digests),
        }
        prompt_refs = [item["output_receipt"].get("execution_prompt_ref") for _, item in rows]
        if any(ref is not None for ref in prompt_refs):
            if any(ref is None for ref in prompt_refs) or len({digest(ref) for ref in prompt_refs}) != 1:
                raise JudgeEvaluationError(f"{lane}: runs have missing or inconsistent execution prompt bindings")
            result[lane]["execution_prompt_ref"] = prompt_refs[0]
            if any(item["output_receipt"]["schema"] != 3 for _, item in rows):
                raise JudgeEvaluationError(f"{lane}: bound execution prompt requires managed schema-3 provenance")
            result[lane]["managed_schema"] = 3
        if by_kind:
            kinds = {item.get("bundle", {}).get("run_manifest", item.get("run_manifest", {})).get(
                "version_judgment_kind") for _, item in rows}
            result[lane]["version_judgment_kind"] = kinds.pop() if len(kinds) == 1 else None
    return result


def _source_error_coverage(rows: Sequence[Mapping[str, Any]]) -> dict[str, int]:
    """Coverage comes from assessed gold booleans, never freeform category tags."""
    return judge_issuance.learning.source_error_coverage_counts(_source_error_evaluation_gold_rows(rows))


def _source_error_evaluation_gold_rows(rows: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
    return sorted([{key: row[key] for key in ("case", "assessed_categories", "expected_category_outcomes")}
        for row in rows if row.get("judgment_kind") == "source_error_review" and row["split"] == "evaluation"],
        key=lambda row: row["case"])


def evaluate(
    inputs_payload: Mapping[str, Any],
    gold_payload: Mapping[str, Any],
    predictions_payload: Mapping[str, Any] | None = None,
    *,
    root: Path = ROOT,
) -> dict[str, Any]:
    """Validate a corpus and score only immutable pre-adjudication outputs."""

    inputs = validate_inputs(inputs_payload)
    source_bindings = {case_id: _source_error_binding(case, root)
                       for case_id, case in inputs.items()
                       if _judgment_kind(case) == "source_error_review"}
    proof_bindings = {case_id: _proof_relationship_binding(case, root)
                      for case_id, case in inputs.items() if _judgment_kind(case) == "proof_relationship"}
    supplement_bindings = {case_id: _supplement_binding(case, root)
        for case_id, case in inputs.items() if _judgment_kind(case) in SUPPLEMENT_KINDS}
    comparison_bindings = {case_id: _comparison_binding(case, root)
        for case_id, case in inputs.items() if _native_comparison_case(case)}
    presentation_bindings = {case_id: _presentation_binding(case, root)
        for case_id, case in inputs.items() if _native_presentation_case(case)}
    def recheck_native_inputs():
        for case_id, binding in proof_bindings.items():
            if _proof_relationship_binding(inputs[case_id], root) != binding:
                raise JudgeEvaluationError(f"{case_id}: native proof inputs changed during evaluation")
        for original in proof_gold_bindings:
            case_id = original["case"]
            if _proof_gold_binding(inputs[case_id], gold[case_id], root) != original:
                raise JudgeEvaluationError(f"{case_id}: native proof gold changed during evaluation")
        for case_id, binding in supplement_bindings.items():
            if _supplement_binding(inputs[case_id], root) != binding:
                raise JudgeEvaluationError(f"{case_id}: native supplement inputs changed during evaluation")
        for original in supplement_gold_bindings:
            case_id = original["case"]
            if _managed_reference_gold_binding(inputs[case_id], gold[case_id], supplement_bindings[case_id], root,
                    adjudicated_at=gold_payload["adjudicated_at"]) != original:
                raise JudgeEvaluationError(f"{case_id}: supplement gold changed during evaluation")
        for case_id, binding in comparison_bindings.items():
            if _comparison_binding(inputs[case_id], root) != binding:
                raise JudgeEvaluationError(f"{case_id}: native comparison inputs changed during evaluation")
        for original in comparison_gold_bindings:
            case_id = original["case"]
            if _managed_reference_gold_binding(inputs[case_id], gold[case_id], comparison_bindings[case_id], root,
                    adjudicated_at=gold_payload["adjudicated_at"]) != original:
                raise JudgeEvaluationError(f"{case_id}: native comparison gold changed during evaluation")
        for case_id, binding in presentation_bindings.items():
            if _presentation_binding(inputs[case_id], root) != binding:
                raise JudgeEvaluationError(f"{case_id}: native presentation inputs changed during evaluation")
        for original in presentation_gold_bindings:
            case_id = original["case"]
            if _managed_reference_gold_binding(inputs[case_id], gold[case_id], presentation_bindings[case_id], root,
                    adjudicated_at=gold_payload["adjudicated_at"]) != original:
                raise JudgeEvaluationError(f"{case_id}: native presentation gold changed during evaluation")
    corpus_id = str(inputs_payload["corpus_id"])
    input_set_sha256 = str(inputs_payload["input_set_sha256"])
    predictions: dict[str, dict[str, Any]] | None = None
    prediction_metadata: dict[str, Any] | None = None
    if predictions_payload is not None:
        if predictions_payload.get("schema") in {2, 3, 4, 5}:
            predictions, prediction_metadata = validate_managed_predictions(
                predictions_payload,
                inputs=inputs,
                corpus_id=corpus_id,
                input_set_sha256=input_set_sha256,
                root=root,
            )
        else:
            raise JudgeEvaluationError("prediction artifacts must use managed schema 2, 3, 4 or 5")
    gold = validate_gold(
        gold_payload,
        inputs=inputs,
        corpus_id=corpus_id,
        input_set_sha256=input_set_sha256,
    )
    gold_bindings = [
        _source_error_gold_binding(inputs[case_id], gold[case_id], source_bindings[case_id], root)
        for case_id in sorted(gold)
        if gold[case_id]["review_state"] == "accepted" and "source_error_review_ref" in gold[case_id]
    ]
    proof_gold_bindings = [_proof_gold_binding(inputs[case_id], gold[case_id], root)
        for case_id in sorted(gold) if _judgment_kind(inputs[case_id]) == "proof_relationship"
        and gold[case_id]["review_state"] == "accepted"]
    supplement_gold_bindings = [_managed_reference_gold_binding(inputs[case_id], gold[case_id], supplement_bindings[case_id], root,
            adjudicated_at=gold_payload["adjudicated_at"])
        for case_id in sorted(gold) if _judgment_kind(inputs[case_id]) in SUPPLEMENT_KINDS
        and gold[case_id]["review_state"] == "accepted"]
    comparison_gold_bindings = [_managed_reference_gold_binding(inputs[case_id], gold[case_id], comparison_bindings[case_id], root,
            adjudicated_at=gold_payload["adjudicated_at"])
        for case_id in sorted(gold) if _native_comparison_case(inputs[case_id])
        and gold[case_id]["review_state"] == "accepted"]
    presentation_gold_bindings = [_managed_reference_gold_binding(inputs[case_id], gold[case_id], presentation_bindings[case_id], root,
            adjudicated_at=gold_payload["adjudicated_at"])
        for case_id in sorted(gold) if _native_presentation_case(inputs[case_id])
        and gold[case_id]["review_state"] == "accepted"]
    reference_gold_bindings = supplement_gold_bindings + comparison_gold_bindings + presentation_gold_bindings
    if reference_gold_bindings and predictions_payload is not None:
        if predictions_payload["schema"] not in {4, 5}:
            raise JudgeEvaluationError("native reference scoring needs managed schema-4 or schema-5 predictions")
        for binding in reference_gold_bindings:
            sequence = prediction_metadata["sequencing_provenance"]
            if predictions_payload["schema"] == 5:
                sequence = sequence["case_sequences"][binding["case"]]
            closed = _aware_datetime(sequence["predictions_closed_at"], "native prediction set close")
            if _aware_datetime(binding["issued_at"], "reference adjudication time") <= closed:
                raise JudgeEvaluationError("native adjudication must follow the prediction set close")
            item = predictions.get(binding["case"])
            if item is None:
                continue
            field = _reference_gold_field(inputs[binding["case"]])
            reference = binding[field]
            if (any(reference[role]["sha256"] == item["issuance_ref"][role]["sha256"]
                    for role in ("bundle", "output_receipt"))
                    or binding["run_id"] == item["output_receipt"]["run_id"]):
                raise JudgeEvaluationError("native prediction cannot adjudicate itself")
    eligible = [case_id for case_id in sorted(inputs) if gold[case_id]["review_state"] == "accepted"]
    pending = [case_id for case_id in sorted(inputs) if gold[case_id]["review_state"] == "pending"]
    family_disjoint = _family_disjoint(inputs)
    required = {
        lane: list(categories)
        for lane, categories in gold_payload["required_categories"].items()
    }
    covered_by_lane: dict[str, set[str]] = collections.defaultdict(set)
    covered_by_split: dict[str, dict[str, set[str]]] = collections.defaultdict(
        lambda: collections.defaultdict(set)
    )
    for case_id in eligible:
        case = inputs[case_id]
        lane = _judgment_kind(case) if inputs_payload["schema"] == 3 else str(case["lane"])
        split = str(case["split"])
        covered_by_lane[lane].update(gold[case_id]["categories"])
        covered_by_split[split][lane].update(gold[case_id]["categories"])
    missing_categories = {
        lane: sorted(set(categories) - covered_by_lane.get(lane, set()))
        for lane, categories in required.items()
        if set(categories) - covered_by_lane.get(lane, set())
    }
    evaluation_coverage = covered_by_split.get("evaluation", {})
    missing_evaluation_categories = {
        lane: sorted(set(categories) - evaluation_coverage.get(lane, set()))
        for lane, categories in required.items()
        if set(categories) - evaluation_coverage.get(lane, set())
    }
    eligible_evaluation = [
        case_id for case_id in eligible if inputs[case_id]["split"] == "evaluation"
    ]
    # Preserve a displayed family name while counting case/spacing variants once.
    families = sorted(str(inputs[case_id]["paper_family"]) for case_id in eligible_evaluation)
    family_names = {}
    for family in families:
        family_names.setdefault(family.strip().casefold(), family)
    eligible_evaluation_families = sorted(family_names.values())
    result: dict[str, Any] = {
        "schema": inputs_payload["schema"],
        "artifact_kind": "judge_evaluation_result",
        "corpus_id": corpus_id,
        "acceptance_credential": False,
        "input_set_sha256": input_set_sha256,
        "gold_set_sha256": gold_payload["gold_set_sha256"],
        "case_count": len(inputs),
        "eligible_cases": len(eligible),
        "eligible_evaluation_cases": len(eligible_evaluation),
        "eligible_evaluation_case_ids": eligible_evaluation,
        "eligible_evaluation_families": eligible_evaluation_families,
        "pending_cases": len(pending),
        "pending_case_ids": pending,
        "family_disjoint": family_disjoint,
        "required_categories": required,
        "covered_categories": {
            lane: sorted(categories) for lane, categories in sorted(covered_by_lane.items())
        },
        "covered_categories_by_split": {
            split: {
                lane: sorted(categories)
                for lane, categories in sorted(lanes.items())
            }
            for split, lanes in sorted(covered_by_split.items())
        },
        "covered_evaluation_categories": {
            lane: sorted(categories)
            for lane, categories in sorted(evaluation_coverage.items())
        },
        "missing_required_categories": missing_categories,
        "missing_required_evaluation_categories": missing_evaluation_categories,
        "model_evaluation": "not_run",
        "pre_adjudication": None,
        "post_adjudication": None,
        "post_adjudication_metrics_separate": True,
        "gate_passed": False,
        "promotion_eligible": False,
        "limitations": [
            "Agreement on a bounded corpus is not proof of judge reliability.",
            "Pending cases are corpus inventory only and are never scored as gold.",
            "Development and regression cases score diagnostics but do not supply required production-evaluation coverage.",
            "Overall accuracy and promotion assess decisions, labels and scoped qualifications; impact severity is reported separately and is not a promotion criterion.",
        ],
    }
    if inputs_payload["schema"] in {2, 3}:
        result["judgment_kinds"] = sorted({_judgment_kind(case) for case in inputs.values()})
        result["source_error_inventory"] = [
            {"case": case_id, "paper_family": inputs[case_id]["paper_family"],
             "source_item_id": binding["source_item_id"],
             "source_error_material_ref": inputs[case_id]["source_error_material_ref"],
             "source_input": binding["materials"]["source_input"],
             "assessed_categories": sorted(_source_error_categories(inputs[case_id])),
             "gold_review_state": gold[case_id]["review_state"],
             "prediction_present": predictions is not None and case_id in predictions,
             "prediction_category_outcomes": (predictions[case_id]["output"]["source_error_outcomes"]
                 if predictions is not None and case_id in predictions else None),
             "source_error_review_ref": (predictions[case_id]["source_error_review_ref"]
                 if predictions is not None and case_id in predictions else None)}
            for case_id, binding in sorted(source_bindings.items())]
        if source_bindings:
            result["limitations"].append(
                "Source-only evaluation is diagnostic; judgment-kind-scoped promotion is not implemented.")
    if proof_bindings:
        result["proof_relationship_inventory"] = [
            {"case": case_id, "paper": inputs[case_id]["paper_family"],
             "unit_id": inputs[case_id]["input"]["unit_id"],
             "owner_ref": inputs[case_id]["input"]["owner_ref"],
             "input_commit": inputs[case_id]["input"]["input_commit"],
             **binding, "source_scope": inputs[case_id]["input"]["material"]["source_scope"],
             "proof_scope": inputs[case_id]["input"]["material"]["proof_scope"],
             "selected_targets": inputs[case_id]["input"]["material"]["selected_targets"],
             "gold_review_state": gold[case_id]["review_state"],
             "prediction_present": predictions is not None and case_id in predictions,
             "issuance_ref": predictions[case_id]["issuance_ref"] if predictions is not None and case_id in predictions else None,
             "prediction_relationship": predictions[case_id]["output_receipt"]["normalized_outcome"] if predictions is not None and case_id in predictions else None,
             "prediction_assessment": predictions[case_id]["output"]["proof_relationship_assessment"] if predictions is not None and case_id in predictions else None,
             "scored": (gold[case_id]["review_state"] == "accepted"
                        and predictions is not None and case_id in predictions
                        and predictions[case_id]["output_receipt"]["normalized_outcome"] != "unknown"),
             "production_acceptance": False}
            for case_id, binding in sorted(proof_bindings.items())]
        result["proof_relationship_gold_bindings"] = proof_gold_bindings
        result["proof_promotion_eligible"] = False
        result["limitations"].append("Proof evaluation is diagnostic; proof-kind production promotion is not implemented.")
    if supplement_bindings:
        result["supplement_review_inventory"] = [
            {"case": case_id, "paper": inputs[case_id]["paper_family"],
             "judgment_kind": _judgment_kind(inputs[case_id]),
             **{key: binding[key] for key in ("subject_scope_sha256", "material_identity_sha256")},
             **({"supplement_task_ref": binding["supplement_task_ref"]}
                if "supplement_task_ref" in binding else {}),
             "supplement_id": inputs[case_id]["input"].get("supplement_id"),
             "gold_review_state": gold[case_id]["review_state"],
             "issuance_ref": predictions[case_id]["issuance_ref"] if predictions and case_id in predictions else None,
             "prediction_decision": predictions[case_id]["output"]["decision"] if predictions and case_id in predictions else None}
            for case_id, binding in sorted(supplement_bindings.items())]
        result["limitations"].append("Supplement promotion requires exact-kind native gold, all three decision outcomes on untouched families, regression coverage and retained evaluation artifacts.")
        if supplement_gold_bindings:
            result["supplement_gold_bindings"] = supplement_gold_bindings
    if comparison_bindings:
        result["result_comparison_inventory"] = [
            {"case": case_id, "paper": inputs[case_id]["paper_family"],
             "component_id": inputs[case_id]["input"]["component_id"],
             "comparison_input_protocol": inputs[case_id]["input"]["comparison_input_protocol"],
             **binding,
             "gold_review_state": gold[case_id]["review_state"],
             "issuance_ref": predictions[case_id]["issuance_ref"] if predictions and case_id in predictions else None,
             "production_acceptance": False}
            for case_id, binding in sorted(comparison_bindings.items())]
        result["result_comparison_gold_bindings"] = comparison_gold_bindings
    if presentation_bindings:
        result["presentation_inventory"] = [
            {"case": case_id, "paper": inputs[case_id]["paper_family"], **binding,
             "gold_review_state": gold[case_id]["review_state"], "production_acceptance": False}
            for case_id, binding in sorted(presentation_bindings.items())]
        result["presentation_gold_bindings"] = presentation_gold_bindings
        result["limitations"].append(
            "Native reader reference agreement records content and declared provenance; reviewer identity, information isolation, sequencing truth and mathematical truth are not authenticated.")
    if gold_payload["schema"] in {3, 4}:
        result["source_error_gold_bindings"] = gold_bindings
    if predictions_payload is None:
        result["gate_failures"] = [
            *( ["proof-kind production promotion is not implemented"] if proof_bindings else [] ),
            *( ["supplement promotion requires predictions and exact-kind outcome coverage"] if supplement_bindings else [] ),
            *( ["zero eligible reviewed cases"] if not eligible else [] ),
            *(
                ["no eligible untouched evaluation cases"]
                if not eligible_evaluation
                else []
            ),
            "no immutable predictions supplied",
            *( ["evaluation families overlap known families"] if not family_disjoint else [] ),
            *( ["required category coverage is incomplete"] if missing_categories else [] ),
            *(
                ["required category coverage is incomplete within evaluation split"]
                if missing_evaluation_categories
                else []
            ),
        ]
        _recheck_source_error_bindings(inputs, root, source_bindings)
        _recheck_source_error_gold_bindings(inputs, gold, source_bindings, gold_bindings, root)
        recheck_native_inputs()
        return result

    assert predictions is not None
    assert prediction_metadata is not None
    typed_source_run = bool(source_bindings or proof_bindings or supplement_bindings or comparison_bindings or presentation_bindings) and any(
        item.get("bundle", {}).get("run_manifest", {}).get("version_judgment_kind")
        for item in predictions.values())
    provenance_args = {"prediction_format_version": prediction_metadata["prediction_format_version"]}
    kind_provenance = _run_provenance_by_lane(predictions, inputs, by_kind=True, **provenance_args) if typed_source_run else None
    if kind_provenance is not None:
        result["run_provenance_by_judgment_kind"] = kind_provenance
        run_provenance = {}
        for lane in {case["lane"] for case in inputs.values()}:
            selected = {c: item for c, item in predictions.items() if inputs[c]["lane"] == lane}
            if len({_judgment_kind(inputs[c]) for c in selected}) <= 1:
                run_provenance.update(_run_provenance_by_lane(selected, inputs, **provenance_args))
    else:
        run_provenance = _run_provenance_by_lane(predictions, inputs, **provenance_args)
    scoped_source = bool(predictions) and bool(source_bindings) and len(source_bindings) == len(inputs) and all(
        item["bundle"]["run_manifest"].get("version_judgment_kind") == "source_error_review"
        for item in predictions.values())
    scored_rows: list[dict[str, Any]] = []
    confusion: collections.Counter[tuple[str, str]] = collections.Counter()
    disagreements: list[dict[str, str]] = []
    abstentions: list[str] = []
    reader_violations: list[dict[str, Any]] = []
    for case_id in eligible:
        case = inputs[case_id]
        expected_output = gold[case_id]["expected_output"]
        source_only = _judgment_kind(case) == "source_error_review"
        proof_case = _judgment_kind(case) == "proof_relationship"
        assessed_categories = _source_error_categories(case) if source_only else None
        expected, expected_labels = _decision_and_labels(
            expected_output, case["lane"], label=f"{case_id} expected output",
            judgment_kind=_judgment_kind(case), assessed_categories=assessed_categories,
        )
        item = predictions.get(case_id)
        if item is None:
            observed = "abstain"
            observed_labels: frozenset[str] = frozenset()
            material_points: set[str] = set()
            source_errors: set[str] = set()
        else:
            output = item["output"]
            observed = str(output["decision"])
            if observed == "abstain":
                observed_labels = frozenset()
            else:
                observed, observed_labels = _decision_and_labels(
                    output, case["lane"], label=f"{case_id} predicted output",
                    judgment_kind=_judgment_kind(case), assessed_categories=assessed_categories,
                )
            material_points = set(output.get("material_point_ids", []))
            source_errors = set(output.get("source_error_claim_ids", []))
        hard_abstain = observed == "abstain"
        uncertain_abstention = observed in {"uncertain", "unknown"} or (source_only and observed == "rejected")
        abstained = hard_abstain or uncertain_abstention
        decision_correct = not hard_abstain and observed == expected
        label_set_correct = not hard_abstain and observed_labels == expected_labels
        grading = None
        if _native_comparison_case(case):
            grading = _scoped_comparison_grading(expected_output["result_relationship_assessment"],
                item["output"].get("result_relationship_assessment") if item else None,
                comparison_input=case["input"])
        impact_grading = (_impact_grading(expected_output, item['output'] if item else None,
            expected_labels=expected_labels, observed_labels=observed_labels)
            if _judgment_kind(case) == 'result_relationship' else [])
        grading_correct = grading is None or grading["correct"] is not False
        if abstained:
            abstentions.append(case_id)
        if not hard_abstain:
            confusion[(expected, observed)] += 1
            if not decision_correct or not label_set_correct or not grading_correct:
                disagreement: dict[str, Any] = {
                    "case": case_id,
                    "expected": expected,
                    "observed": observed,
                }
                if _judgment_kind(case) == "result_relationship":
                    disagreement.update(
                        expected_findings=sorted(expected_labels),
                        observed_findings=sorted(observed_labels),
                        missing_findings=sorted(expected_labels - observed_labels),
                        extra_findings=sorted(observed_labels - expected_labels),
                    )
                if grading is not None:
                    disagreement["scoped_grading_differences"] = grading["differences"]
                disagreements.append(disagreement)
        expectations = gold[case_id]["reader_expectations"]
        violations = {
            "missing_material_point_ids": sorted(
                set(expectations["required_material_point_ids"]) - material_points
            ),
            "missing_source_error_claim_ids": sorted(
                set(expectations["required_source_error_claim_ids"]) - source_errors
            ),
            "unsupported_source_error_claim_ids": sorted(
                source_errors - set(expectations["allowed_source_error_claim_ids"])
            ),
        }
        violations = {key: value for key, value in violations.items() if value}
        if violations and not abstained:
            reader_violations.append({"case": case_id, **violations})
        row = {
            "case": case_id,
            "lane": case["lane"],
            "split": case["split"],
            "paper_family": case["paper_family"],
            "categories": gold[case_id]["categories"],
            "expected": expected,
            "observed": observed,
            "expected_labels": expected_labels,
            "observed_labels": observed_labels,
            "abstained": abstained,
            "hard_abstain": hard_abstain,
            "uncertain_abstention": uncertain_abstention,
            "decision_correct": decision_correct,
            "label_set_correct": label_set_correct,
            "correct": decision_correct and label_set_correct and grading_correct,
            "false_match": case["lane"] == "semantic_match"
            and observed in {"matches", "matches_approved_corrected_target"}
            and expected == "mismatch",
            "false_exact": case["lane"] == "result_relationship"
            and not proof_case
            and observed_labels == {"exact"}
            and expected_labels != {"exact"},
            "unnecessary_qualification": case["lane"] == "result_relationship"
            and not proof_case
            and expected_labels == {"exact"}
            and not abstained
            and observed_labels != {"exact"},
            "reader_violations": violations,
        }
        if inputs_payload["schema"] in {2, 3}:
            row["judgment_kind"] = _judgment_kind(case)
        if grading is not None:
            row["scoped_grading"] = grading
        if impact_grading:
            row['impact_grading'] = impact_grading
        if source_only:
            row.update(assessed_categories=sorted(assessed_categories),
                expected_category_outcomes=expected_output["source_error_outcomes"],
                observed_category_outcomes=(item["output"]["source_error_outcomes"] if item else
                                            dict.fromkeys(assessed_categories)))
        scored_rows.append(row)
    summary = _summary(scored_rows)
    pre = {
        **summary,
        "case_outcomes": [
            {
                "case": row["case"],
                "lane": row["lane"],
                "split": row["split"],
                "paper_family": row["paper_family"],
                "categories": list(row["categories"]),
                "expected": row["expected"],
                "observed": row["observed"],
                "expected_findings": sorted(row["expected_labels"]),
                "observed_findings": sorted(row["observed_labels"]),
                "correct": row["correct"],
                "hard_abstain": row["hard_abstain"],
                "uncertain_abstention": row["uncertain_abstention"],
                "material_unresolved": not _diagnostic_uncertainty(row)
                and row["abstained"],
                "material_failure": not _diagnostic_uncertainty(row)
                and (
                    not row["correct"]
                    or row["abstained"]
                    or bool(row["reader_violations"])
                ),
                "false_match": row["false_match"],
                "false_exact": row["false_exact"],
                "reader_violation": bool(row["reader_violations"]),
                **({"judgment_kind": row["judgment_kind"]} if "judgment_kind" in row else {}),
                **({"scoped_grading": row["scoped_grading"]} if "scoped_grading" in row else {}),
                **({'impact_grading': row['impact_grading']} if 'impact_grading' in row else {}),
                **({key: row[key] for key in ("assessed_categories", "expected_category_outcomes",
                                             "observed_category_outcomes")}
                   if row.get("judgment_kind") == "source_error_review" else {}),
            }
            for row in scored_rows
        ],
        "disagreement_items": disagreements,
        "abstention_items": abstentions,
        "hard_abstention_items": [
            row["case"] for row in scored_rows if row["hard_abstain"]
        ],
        "uncertain_abstention_items": [
            row["case"] for row in scored_rows if row["uncertain_abstention"]
        ],
        "reader_violation_items": reader_violations,
        "confusion": [
            {"expected": expected, "observed": observed, "count": count}
            for (expected, observed), count in sorted(confusion.items())
        ],
        "by_lane": _group_metrics(scored_rows, "lane"),
        "by_lane_split": _lane_split_metrics(scored_rows),
        "by_split": _group_metrics(scored_rows, "split"),
        "by_family": _group_metrics(scored_rows, "paper_family"),
        "by_category": _group_metrics(scored_rows, "categories"),
        "relationship_membership_by_label": _relationship_membership_metrics(
            scored_rows
        ),
    }
    if inputs_payload["schema"] in {2, 3}:
        pre["by_judgment_kind"] = _group_metrics(scored_rows, "judgment_kind")
        pre["source_error_by_category"] = _source_error_metrics(scored_rows)
    failures = []
    if any(_portable_comparison_case(case) for case in inputs.values()):
        failures.append('portable comparison evaluation is diagnostic and cannot authorize promotion')
    if comparison_bindings:
        if not any(
                row["split"] == "evaluation" and row["expected"] != "uncertain" and row.get("scoped_grading", {}).get(
                    "reference_assessed_grade_count", 0) > 0 for row in scored_rows):
            failures.append("scoped qualification grading requires assessed locator-bound gold in untouched evaluation")
    if proof_bindings:
        failures.append("proof-kind production promotion is not implemented")
    if supplement_bindings:
        kinds = {_judgment_kind(inputs[c]) for c in supplement_bindings}
        exact_kind = len(kinds) == 1 and len(supplement_bindings) == len(inputs)
        if not exact_kind or any(item["bundle"]["run_manifest"].get("version_judgment_kind") not in kinds
                                 for item in predictions.values()):
            failures.append("supplement promotion requires one exact version-scoped judgment kind")
        coverage = _supplement_evaluation_decisions(scored_rows)
        result["supplement_promotion_coverage"] = coverage
        if len(supplement_gold_bindings) != len(eligible):
            failures.append("supplement promotion requires native gold for every eligible case")
        if not all(coverage.values()):
            failures.append("supplement untouched decision-outcome coverage is incomplete")
        if not any(row["split"] == "regression" for row in scored_rows):
            failures.append("supplement promotion requires reviewed regression cases")
    if source_bindings and not scoped_source:
        failures.append("source-only judgment-kind-scoped promotion is not implemented")
    if scoped_source:
        coverage = _source_error_coverage(scored_rows)
        result["source_error_promotion_coverage"] = coverage
        result["limitations"].remove(
            "Source-only evaluation is diagnostic; judgment-kind-scoped promotion is not implemented.")
        result["limitations"].append("Source-only promotion requires native gold, typed category coverage and untouched families.")
        if len(gold_bindings) != len(eligible):
            failures.append("source-only promotion requires native gold for every eligible case")
        if not all(coverage.values()):
            failures.append("source-only typed evaluation category coverage is incomplete")
    if not eligible:
        failures.append("zero eligible reviewed cases")
    if not eligible_evaluation:
        failures.append("no eligible untouched evaluation cases")
    if not family_disjoint:
        failures.append("evaluation families overlap known families")
    if missing_categories and not scoped_source:
        failures.append("required category coverage is incomplete")
    if missing_evaluation_categories and not scoped_source:
        failures.append(
            "required category coverage is incomplete within evaluation split"
        )
    if summary["hard_abstentions"]:
        failures.append("eligible cases are missing predictions or hard-abstained")
    if summary["unexpected_uncertainty_abstentions"]:
        failures.append("material relationship or match decisions remain uncertain")
    if summary["disagreements"]:
        failures.append("pre-adjudication predictions disagree with reviewed gold")
    if summary["reader_violations"]:
        failures.append("independent reader expectations are not met")
    if prediction_metadata["prediction_kind"] != "recorded_blind_run":
        failures.append("only recorded blind predictions can support promotion")
    if eligible and all(
        inputs[case_id]["case_origin"] == "synthetic_contract_fixture"
        for case_id in eligible
    ):
        failures.append("synthetic-only corpus cannot support promotion")
    if prediction_metadata["gold_hidden_during_prediction"] is not True:
        failures.append("gold was not recorded as hidden during prediction")
    result.update(
        model_evaluation="supplied_immutable_predictions",
        prediction_format_version=prediction_metadata["prediction_format_version"],
        prediction_kind=prediction_metadata["prediction_kind"],
        prediction_set_sha256=prediction_metadata["prediction_set_sha256"],
        prediction_receipt_set_sha256=prediction_metadata[
            "prediction_receipt_set_sha256"
        ],
        sequencing_provenance=prediction_metadata["sequencing_provenance"],
        run_provenance_by_lane=run_provenance,
        gold_hidden_during_prediction=prediction_metadata[
            "gold_hidden_during_prediction"
        ],
        original_predictions_preserved=prediction_metadata[
            "original_predictions_preserved"
        ],
        pre_adjudication=pre,
        gate_failures=failures,
        gate_passed=not failures,
        promotion_eligible=not failures,
    )
    if source_bindings or proof_bindings or supplement_bindings or comparison_bindings or presentation_bindings:
        rechecked, metadata = validate_managed_predictions(predictions_payload, inputs=inputs,
            corpus_id=corpus_id, input_set_sha256=input_set_sha256, root=root)
        if rechecked != predictions or metadata != prediction_metadata:
            raise JudgeEvaluationError("native predictions changed during evaluation")
    _recheck_source_error_bindings(inputs, root, source_bindings)
    _recheck_source_error_gold_bindings(inputs, gold, source_bindings, gold_bindings, root)
    recheck_native_inputs()
    _recheck_prediction_cohort_pins(prediction_cohort_pins(predictions_payload or {}, root))
    return result


def _promotion_case_outcomes(
    result: Mapping[str, Any], lane: str, *, label: str
) -> dict[str, Mapping[str, Any]]:
    rows = (result.get("pre_adjudication") or {}).get("case_outcomes")
    if not isinstance(rows, list):
        raise JudgeEvaluationError(
            f"{label} lacks per-case outcomes; rerun evaluation before promotion comparison"
        )
    indexed: dict[str, Mapping[str, Any]] = {}
    for value in rows:
        if not isinstance(value, Mapping):
            raise JudgeEvaluationError(f"{label} has a malformed per-case outcome")
        if value.get("lane") != lane:
            continue
        case_id = _text(value.get("case"), f"{label} outcome case id")
        if case_id in indexed:
            raise JudgeEvaluationError(f"{label} repeats per-case outcome `{case_id}`")
        indexed[case_id] = value
    if not indexed:
        raise JudgeEvaluationError(f"{label} has no per-case outcomes for `{lane}`")
    return indexed


def _supplement_evaluation_decisions(rows: Sequence[Mapping[str, Any]]) -> dict[str, int]:
    """Count exact scalar gold outcomes on evaluation cases, never lane labels."""
    return {decision: sum(row["split"] == "evaluation" and row["expected"] == decision
                          for row in rows) for decision in sorted(SUPPLEMENT_DECISIONS)}


def promotion_evaluation(
    candidate: Mapping[str, Any],
    baseline: Mapping[str, Any] | None,
    *,
    candidate_version_id: str,
    baseline_version_id: str | None,
    lane: str,
    judgment_kind: str | None = None,
    candidate_evaluation_refs: Mapping[str, Any] | None = None,
    baseline_evaluation_refs: Mapping[str, Any] | None = None,
    evaluated_at: str,
    evaluator: str,
    authorization_ref: str,
    limitations: str,
) -> dict[str, Any]:
    """Build the promotion envelope consumed by judge-feedback learning."""

    if lane not in LANE_DECISIONS:
        raise JudgeEvaluationError(f"unknown promotion lane `{lane}`")
    kind = judgment_kind or lane
    if judge_issuance.JUDGMENT_KIND_LANES.get(kind) != lane:
        raise JudgeEvaluationError("promotion judgment kind does not belong to its lane")
    if kind == "source_error_review":
        return _source_error_promotion_evaluation(candidate, baseline,
            candidate_version_id=candidate_version_id, baseline_version_id=baseline_version_id,
            evaluated_at=evaluated_at, evaluator=evaluator, authorization_ref=authorization_ref,
            limitations=limitations, candidate_evaluation_refs=candidate_evaluation_refs,
            baseline_evaluation_refs=baseline_evaluation_refs)
    supplement = kind in SUPPLEMENT_KINDS
    native_result = kind == "result_relationship" and bool(candidate.get("result_comparison_inventory"))
    native_presentation = kind == "presentation"
    native = supplement or native_result or native_presentation
    if kind != lane and not supplement:
        raise JudgeEvaluationError("promotion profile is not implemented for this judgment kind")
    if native and any(result.get("judgment_kinds") != [kind]
                          for result in (candidate, baseline) if result is not None):
        raise JudgeEvaluationError("native promotion needs a single exact judgment kind")
    if not supplement and lane == "result_relationship" and any(
        set(result.get("judgment_kinds", [])) & {"source_error_review", "proof_relationship", *SUPPLEMENT_KINDS}
        for result in (candidate, baseline) if result is not None
    ):
        raise JudgeEvaluationError("native diagnostic results cannot supply report-label promotion coverage")
    _timestamp(evaluated_at, "promotion evaluation timestamp")
    candidate_lane = (candidate.get("pre_adjudication") or {}).get("by_lane", {}).get(lane)
    if not isinstance(candidate_lane, Mapping):
        raise JudgeEvaluationError("candidate result has no scored cases for promotion lane")
    candidate_run = (candidate.get("run_provenance_by_judgment_kind", {}).get(kind) if native
                     else candidate.get("run_provenance_by_lane", {}).get(lane))
    if not isinstance(candidate_run, Mapping):
        raise JudgeEvaluationError("candidate result lacks run provenance for promotion lane")
    if candidate_run.get("judge_version_id") != candidate_version_id:
        raise JudgeEvaluationError(
            "candidate version id differs from immutable run provenance"
        )
    baseline_run: Mapping[str, Any] | None = None
    candidate_outcomes = _promotion_case_outcomes(
        candidate, lane, label="candidate evaluation"
    )
    baseline_outcomes: dict[str, Mapping[str, Any]] = {}
    if baseline is not None:
        if baseline.get("input_set_sha256") != candidate.get("input_set_sha256"):
            raise JudgeEvaluationError("candidate and baseline use different frozen inputs")
        if baseline.get("gold_set_sha256") != candidate.get("gold_set_sha256"):
            raise JudgeEvaluationError("candidate and baseline use different reviewed gold")
        baseline_run = (baseline.get("run_provenance_by_judgment_kind", {}).get(kind) if native
                        else baseline.get("run_provenance_by_lane", {}).get(lane))
        if not isinstance(baseline_run, Mapping):
            raise JudgeEvaluationError("baseline result lacks run provenance for promotion lane")
        if baseline_run.get("judge_version_id") != baseline_version_id:
            raise JudgeEvaluationError(
                "baseline version id differs from immutable run provenance"
            )
        baseline_outcomes = _promotion_case_outcomes(
            baseline, lane, label="baseline evaluation"
        )
        if set(candidate_outcomes) != set(baseline_outcomes):
            raise JudgeEvaluationError(
                "candidate and baseline have different eligible cases for promotion lane"
            )
    elif baseline_version_id is not None:
        raise JudgeEvaluationError("baseline version id supplied without a baseline run")
    covered = set(candidate.get("covered_evaluation_categories", {}).get(lane, []))
    regression = (
        (candidate.get("pre_adjudication") or {})
        .get("by_lane_split", {})
        .get(lane, {})
        .get("regression", {})
    )
    def introduced(field: str) -> list[str]:
        return [
            case_id
            for case_id, outcome in candidate_outcomes.items()
            if outcome.get(field) is True
            and (
                not baseline_outcomes
                or baseline_outcomes[case_id].get(field) is not True
            )
        ]

    new_false_matches = len(introduced("false_match"))
    new_false_exact = len(introduced("false_exact"))
    new_material_unresolved = introduced("material_unresolved")
    new_material_failures = introduced("material_failure")
    new_reader_violations = introduced("reader_violation")
    abstention_regression = bool(new_material_unresolved)
    material_explanation_regression = bool(new_reader_violations)
    critical = (
        new_false_matches
        + new_false_exact
        + int(candidate_lane.get("reader_violations", 0))
        + int(candidate_lane.get("disagreements", 0))
        + int(candidate_lane.get("hard_abstentions", 0))
        + int(candidate_lane.get("unexpected_uncertainty_abstentions", 0))
    )
    core = {
        "schema": 1,
        "candidate_version_id": _text(candidate_version_id, "candidate version id"),
        "baseline_version_id": baseline_version_id,
        "lane": lane,
        "evaluated_at": evaluated_at,
        "evaluator": _text(evaluator, "promotion evaluator"),
        "authorization_ref": _text(authorization_ref, "promotion authorization"),
        "frozen_input_set_sha256": candidate["input_set_sha256"],
        "run_manifest_set_sha256": candidate_run["run_manifest_set_sha256"],
        "prediction_receipt_set_sha256": candidate_run[
            "prediction_receipt_set_sha256"
        ],
        "lesson_set_sha256": candidate_run["lesson_set_sha256"],
        "prompt_version": candidate_run["prompt_version"],
        "decision_policy_version": candidate_run["decision_policy_version"],
        "baseline_run_manifest_set_sha256": (
            baseline_run["run_manifest_set_sha256"] if baseline_run else None
        ),
        "baseline_prediction_receipt_set_sha256": (
            baseline_run["prediction_receipt_set_sha256"] if baseline_run else None
        ),
        "baseline_lesson_set_sha256": (
            baseline_run["lesson_set_sha256"] if baseline_run else None
        ),
        "baseline_prompt_version": (
            baseline_run["prompt_version"] if baseline_run else None
        ),
        "baseline_decision_policy_version": (
            baseline_run["decision_policy_version"] if baseline_run else None
        ),
        "scored_case_count": int(candidate_lane["scored_cases"]),
        "covered_categories": sorted(covered),
        "motivating_regressions_pass": bool(regression)
        and not regression.get("disagreements")
        and not regression.get("hard_abstentions")
        and not regression.get("unexpected_uncertainty_abstentions")
        and not regression.get("reader_violations"),
        "new_false_matches": new_false_matches,
        "new_false_exact": new_false_exact,
        "unresolved_material_regressions": len(new_material_failures),
        "abstention_regression": abstention_regression,
        "material_explanation_regression": material_explanation_regression,
        "family_disjoint": candidate.get("family_disjoint") is True,
        "gold_hidden_during_prediction": candidate.get("gold_hidden_during_prediction") is True,
        "original_predictions_preserved": candidate.get("original_predictions_preserved") is True,
        "post_adjudication_metrics_separate": candidate.get(
            "post_adjudication_metrics_separate"
        )
        is True,
        "recommendation": "release"
        if candidate.get("promotion_eligible") is True and critical == 0
        and (kind != "result_relationship" or native_result)
        else "do_not_release",
        "limitations": (_text(limitations, "promotion limitations") +
            (" Impact severity is diagnostic and is not qualified by this release."
             if kind == "result_relationship" else "")),
    }
    if "execution_prompt_ref" in candidate_run:
        core["execution_prompt_ref"] = candidate_run["execution_prompt_ref"]
        core["baseline_execution_prompt_ref"] = baseline_run.get("execution_prompt_ref") if baseline_run else None
        if baseline_run is not None and core["baseline_execution_prompt_ref"] is None:
            core["recommendation"] = "do_not_release"
    if native_result:
        count = sum(row.get("scoped_grading", {}).get("reference_assessed_grade_count", 0)
                    for row in candidate_outcomes.values()
                    if row["split"] == "evaluation" and row["expected"] != "uncertain")
        core["scoped_grade_evaluation_finding_count"] = count
        if not count:
            core["recommendation"] = "do_not_release"
        if "execution_prompt_ref" in candidate_run and any(
                run.get("managed_schema") != 3 for run in (candidate_run, baseline_run) if run is not None):
            core["recommendation"] = "do_not_release"
    if native:
        if any(row.get("judgment_kind") != kind for row in candidate_outcomes.values()):
            raise JudgeEvaluationError("native promotion outcomes have another judgment kind")
        run_scoped = candidate_run.get("version_judgment_kind") == kind and (
            baseline_run is None or baseline_run.get("version_judgment_kind") == kind)
        binding_key = ("presentation_gold_bindings" if native_presentation else
                       "result_comparison_gold_bindings" if native_result else "supplement_gold_bindings")
        bindings = candidate.get(binding_key, [])
        by_case = {binding["case"]: binding for binding in bindings}
        bound = len(by_case) == len(bindings) and set(by_case) == set(candidate_outcomes)
        bound = bound and all(binding["judgment_kind"] == kind
            and binding["decision"] == candidate_outcomes[case]["expected"]
            for case, binding in by_case.items())
        refs = (judge_issuance.learning.evaluation_material_refs(candidate_evaluation_refs)
                if candidate_evaluation_refs is not None else None)
        baseline_refs = (judge_issuance.learning.evaluation_material_refs(baseline_evaluation_refs)
                         if baseline_evaluation_refs is not None else None)
        coverage = _supplement_evaluation_decisions(list(candidate_outcomes.values())) if supplement else None
        gold_rows = sorted([{"case": case, "expected": row["expected"]}
            for case, row in candidate_outcomes.items() if row["split"] == "evaluation"],
            key=lambda row: row["case"])
        core.update(schema=4 if native_result or native_presentation else 3, judgment_kind=kind, scored_case_count=len(candidate_outcomes),
            eligible_evaluation_case_count=len(gold_rows), native_gold_binding_count=len(bindings) if bound else 0,
            gold_set_sha256=candidate["gold_set_sha256"],
            native_gold_binding_set_sha256=digest(sorted(bindings, key=lambda row: row["case"])),
            version_scope_bound=run_scoped, candidate_evaluation_refs=refs,
            baseline_evaluation_refs=baseline_refs)
        if supplement:
            core.update(evaluation_gold_decisions=gold_rows, decision_coverage_counts=coverage,
                covered_categories=sorted(key for key, count in coverage.items() if count))
        if native_presentation:
            subjects = {binding["subject_id"] for case, binding in by_case.items()
                        if candidate_outcomes[case]["split"] == "evaluation"}
            core["evaluation_subject_ids"] = sorted(subjects)
        managed = supplement or all(run.get("provenance_format_version") == PROOF_PREDICTION_FORMAT
            for run in (candidate_run, baseline_run) if run is not None)
        eligible = core["recommendation"] == "release" and run_scoped and bound and managed
        eligible = eligible and (not supplement or all(coverage.values()))
        eligible = eligible and (not native_presentation or subjects == {"result_table", "complete_report"})
        eligible = eligible and refs is not None and (baseline is None or baseline_refs is not None)
        core["recommendation"] = "release" if eligible else "do_not_release"
    return {"evaluation_id": "judge-evaluation-" + digest(core), **core}


def _source_error_promotion_evaluation(
    candidate: Mapping[str, Any], baseline: Mapping[str, Any] | None, *,
    candidate_version_id: str, baseline_version_id: str | None, evaluated_at: str,
    evaluator: str, authorization_ref: str, limitations: str,
    candidate_evaluation_refs: Mapping[str, Any] | None,
    baseline_evaluation_refs: Mapping[str, Any] | None,
) -> dict[str, Any]:
    """Build a source-category envelope; historical runs stay diagnostic."""
    kind, lane = "source_error_review", "result_relationship"
    _timestamp(evaluated_at, "promotion evaluation timestamp")
    def rows_and_run(result: Mapping[str, Any], version_id: str | None, label: str):
        if result.get("judgment_kinds") != [kind]:
            raise JudgeEvaluationError("source-error promotion needs a single exact judgment kind")
        rows = _promotion_case_outcomes(result, lane, label=label)
        if any(row.get("judgment_kind") != kind for row in rows.values()):
            raise JudgeEvaluationError("source-error promotion cannot include report-label outcomes")
        runs = result.get("run_provenance_by_judgment_kind", {})
        run = runs.get(kind) or result.get("run_provenance_by_lane", {}).get(lane)
        if not isinstance(run, Mapping) or run.get("judge_version_id") != version_id:
            raise JudgeEvaluationError("source-error version differs from immutable run provenance")
        return rows, run
    candidate_rows, candidate_run = rows_and_run(candidate, candidate_version_id, "candidate evaluation")
    baseline_rows, baseline_run = {}, None
    if baseline is not None:
        if any(candidate.get(key) != baseline.get(key) for key in ("input_set_sha256", "gold_set_sha256")):
            raise JudgeEvaluationError("source-error candidate and baseline use different frozen inputs or gold")
        baseline_rows, baseline_run = rows_and_run(baseline, baseline_version_id, "baseline evaluation")
        if set(baseline_rows) != set(candidate_rows) or any(
            any(candidate_rows[c][k] != baseline_rows[c][k] for k in (
                "expected", "expected_category_outcomes", "assessed_categories", "split", "paper_family"))
            for c in candidate_rows):
            raise JudgeEvaluationError("source-error candidate and baseline have different eligible scopes")
    elif baseline_version_id is not None:
        raise JudgeEvaluationError("baseline version supplied without source-error baseline run")
    coverage = _source_error_coverage(list(candidate_rows.values()))
    metrics = _source_error_metrics(list(candidate_rows.values()))
    baseline_metrics = _source_error_metrics(list(baseline_rows.values())) if baseline_run else None
    def error_edges(rows, *, positive):
        return {(c, category) for c, row in rows.items() for category in row["assessed_categories"]
            if row["expected_category_outcomes"][category] is (False if positive else True)
            and row["observed_category_outcomes"][category] is (True if positive else False)}
    fp = len(error_edges(candidate_rows, positive=True) - error_edges(baseline_rows, positive=True))
    fn = len(error_edges(candidate_rows, positive=False) - error_edges(baseline_rows, positive=False))
    def introduced(field):
        return sum(row.get(field) is True and baseline_rows.get(c, {}).get(field) is not True
                   for c, row in candidate_rows.items())
    regression = [row for row in candidate_rows.values() if row["split"] == "regression"]
    regression_pass = bool(regression) and all(row["correct"] and not row["hard_abstain"]
        and not row["material_unresolved"] and not row["reader_violation"] for row in regression)
    scope_bound = candidate_run.get("version_judgment_kind") == kind and (
        baseline_run is None or baseline_run.get("version_judgment_kind") == kind)
    native_bindings = candidate.get("source_error_gold_bindings", [])
    native_cases = {row["case"] for row in native_bindings}
    native_count = len(native_bindings) if native_cases == set(candidate_rows) else 0
    if native_count and any(binding.get("category_outcomes") != candidate_rows[binding["case"]]["expected_category_outcomes"]
                            for binding in native_bindings):
        raise JudgeEvaluationError("source-error native gold outcomes differ from promotion case outcomes")
    errors = sum(row["false_positive"] + row["false_negative"] for row in metrics.values())
    eligible = candidate.get("promotion_eligible") is True and scope_bound and native_count == len(candidate_rows)
    eligible = eligible and all(coverage.values()) and regression_pass and errors == 0
    refs = (judge_issuance.learning.evaluation_material_refs(candidate_evaluation_refs)
            if candidate_evaluation_refs is not None else None)
    baseline_refs = (judge_issuance.learning.evaluation_material_refs(baseline_evaluation_refs)
                     if baseline_evaluation_refs is not None else None)
    eligible = eligible and refs is not None and (baseline is None or baseline_refs is not None)
    core = {
        "schema": 2, "judgment_kind": kind,
        "candidate_version_id": _text(candidate_version_id, "candidate version id"),
        "baseline_version_id": baseline_version_id, "lane": lane,
        "evaluated_at": evaluated_at, "evaluator": _text(evaluator, "promotion evaluator"),
        "authorization_ref": _text(authorization_ref, "promotion authorization"),
        "frozen_input_set_sha256": candidate["input_set_sha256"],
        **{key: candidate_run[key] for key in ("run_manifest_set_sha256", "prediction_receipt_set_sha256",
            "lesson_set_sha256", "prompt_version", "decision_policy_version")},
        **{"baseline_" + key: baseline_run[key] if baseline_run else None for key in (
            "run_manifest_set_sha256", "prediction_receipt_set_sha256", "lesson_set_sha256",
            "prompt_version", "decision_policy_version")},
        "scored_case_count": len(candidate_rows),
        "eligible_evaluation_case_count": sum(row["split"] == "evaluation" for row in candidate_rows.values()),
        "native_gold_binding_count": native_count,
        "candidate_evaluation_refs": refs, "baseline_evaluation_refs": baseline_refs,
        "evaluation_gold_category_outcomes": _source_error_evaluation_gold_rows(list(candidate_rows.values())),
        "gold_set_sha256": _sha256(candidate["gold_set_sha256"], "source-error promotion gold set"),
        "native_gold_binding_set_sha256": digest(sorted(native_bindings, key=lambda row: (row["case"], digest(row)))),
        "category_coverage_counts": coverage, "covered_categories": sorted(k for k, v in coverage.items() if v),
        "source_error_metrics": metrics, "baseline_source_error_metrics": baseline_metrics,
        "version_scope_bound": scope_bound, "motivating_regressions_pass": regression_pass,
        "new_source_error_false_positives": fp, "new_source_error_false_negatives": fn,
        "new_false_matches": 0, "new_false_exact": 0,
        "unresolved_material_regressions": introduced("material_failure"),
        "abstention_regression": bool(introduced("material_unresolved")),
        "material_explanation_regression": bool(introduced("reader_violation")),
        **{key: candidate.get(key) is True for key in ("family_disjoint", "gold_hidden_during_prediction",
            "original_predictions_preserved", "post_adjudication_metrics_separate")},
        "recommendation": "release" if eligible else "do_not_release",
        "limitations": _text(limitations, "promotion limitations"),
    }
    return {"evaluation_id": "judge-evaluation-" + digest(core), **core}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--gold", type=Path, required=True)
    parser.add_argument("--predictions", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    inputs_payload = read_json(args.inputs)
    predictions_payload = read_json(args.predictions) if args.predictions else None
    gold_payload = read_json(args.gold)
    result = evaluate(
        inputs_payload,
        gold_payload,
        predictions_payload,
        root=args.root,
    )
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(rendered)
    else:
        print(rendered, end="")
    return 0 if result["gate_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Issue and verify non-accepting, managed judge dispatch artifacts.

Managed v2 dispatches bind the exact input shown to a judge, a separate
canonical material identity, and the released/candidate learning version used
to select lessons.  Outcomes and comparison identities first appear in an
immutable output receipt.  None of these artifacts confer semantic, proof,
classification, or release acceptance.

"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import re
from collections.abc import Mapping, Sequence
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from scripts import judge_feedback_learning as learning

ROOT = learning.ROOT
digest = learning.digest

MANAGED_BUNDLE_FORMAT = "managed-judge-dispatch-v2"
MANAGED_PACKET_FORMAT = "managed-judge-lesson-packet-v2"
MANAGED_MANIFEST_FORMAT = "managed-judge-run-manifest-v2"
MANAGED_RECEIPT_FORMAT = "managed-judge-output-receipt-v2"
PROMPT_BOUND_FORMATS = {
    MANAGED_BUNDLE_FORMAT: "managed-judge-dispatch-v3",
    MANAGED_PACKET_FORMAT: "managed-judge-lesson-packet-v3",
    MANAGED_MANIFEST_FORMAT: "managed-judge-run-manifest-v3",
    MANAGED_RECEIPT_FORMAT: "managed-judge-output-receipt-v3",
}
METADATA_POLICY_VERSION = "neutral-judge-task-metadata-v1"

RELATIONSHIP_LABEL_ORDER = (
    "incorrect",
    "formalization_gap",
    "corrected_result",
    "additional_assumptions",
    "typos",
    "source_clarification",
    "exact",
)
RELATIONSHIP_LABELS = frozenset(RELATIONSHIP_LABEL_ORDER)
SEMANTIC_DECISIONS = frozenset(
    {"matches", "matches_approved_corrected_target", "mismatch", "uncertain"}
)
JUDGMENT_KIND_LANES = learning.JUDGMENT_KIND_LANES
ACCEPTANCE_DECISIONS = frozenset({"accepted", "rejected", "uncertain"})
PRESENTATION_DECISIONS = frozenset({"passes", "revise", "uncertain"})
OUTPUT_ADAPTER_VERSION = "managed-judge-output-adapter-v1"
IDENTITY_ADAPTER_VERSION = "managed-judge-output-identity-v1"
PRESENTATION_OUTPUT_ADAPTER_VERSION = "presentation-worker-output-v1"

# These tags describe the shape of the material.  They cannot state or hint at
# the answer.  New structural vocabulary must be reviewed here before use.
NEUTRAL_STRUCTURAL_TAGS = frozenset(
    {
        "statement",
        "theorem",
        "lemma",
        "proposition",
        "corollary",
        "definition",
        "single-clause",
        "multi-clause",
        "two-clause-result",
        "conjunction",
        "biconditional",
        "equivalence",
        "implication",
        "quantified",
        "closed-form",
        "domain-condition",
        "endpoint-boundary",
        "source-domain",
        "source-context",
        "source-assumptions",
        "source-target-comparison",
        "target-projection",
        "specialization",
        "finite-strengthening",
        "finite-bound",
        "asymptotic",
        "asymptotic-rate",
        "algorithm-runtime",
        "analytic-model",
        "chi-square",
        "compound-conclusion",
        "covering-number",
        "cycle-decomposition",
        "finite-support",
        "iteration-index",
        "market-clearing",
        "measure-boundary",
        "mixture-model",
        "optimizer-cone",
        "parameter-domain",
        "parameter-regime",
        "perturbation",
        "randomized-algorithm",
        "rate-constants",
        "stochastic-gradient",
        "strict-inequality",
        "testing-risk",
        "uniqueness",
        "proof-metadata-present",
        "supporting-declarations-present",
        "inventory",
        "supplement",
    }
)

_FORBIDDEN_METADATA_PHRASES = (
    ("expected",),
    ("gold",),
    ("answer",),
    ("verdict",),
    ("diagnosis",),
    ("diagnostic",),
    ("outcome",),
    ("matches",),
    ("mismatch",),
    ("uncertain",),
    ("exact",),
    ("formalization", "gap"),
    ("corrected", "result"),
    ("additional", "assumptions"),
    ("source", "clarification"),
    ("approved", "corrected", "target"),
    ("corrected", "target"),
    ("proof", "repair"),
)

_FORBIDDEN_PRE_PREDICTION_KEYS = frozenset(
    {
        "accepted_outcome",
        "additional_findings",
        "adjudicated_decision",
        "adjudicated_label",
        "comparison_identity",
        "comparison_identity_sha256",
        "decision",
        "diagnosis",
        "expected_decision",
        "expected_judgment",
        "expected_label",
        "expected_outcome",
        "facts",
        "findings",
        "gold",
        "gold_answer",
        "gold_decision",
        "gold_judgment",
        "gold_label",
        "judgment",
        "normalized_outcome",
        "outcome",
        "premise_findings",
        "prior_answer",
        "prior_decision",
        "prior_judgment",
        "prior_label",
        "proposed_label",
        "relationship_decision",
        "result_classification_facts",
        "result_classification_proposed_label",
        "reviewer_decision",
        "semantic_match_verdict",
    }
)

# ``supplement_inventory`` v5 exposes the source-to-Lean status ledger as
# authenticated context for a different, inventory-only decision.  Its
# ``judgment`` is therefore a source-status value, not a prior answer to the
# inventory task.  Keep the generic answer-field guard for every other
# location, including arbitrary nested metadata.
_INVENTORY_SOURCE_STATUS_JUDGMENTS = frozenset(
    {"matches", "matches_approved_corrected_target", "mismatch", "uncertain"}
)


def _is_inventory_source_status_judgment(
    key: str, value: object, *, components: tuple[str | int, ...],
    judgment_kind: str | None,
) -> bool:
    """Allow only a direct source-status field on an inventory judgment."""

    if judgment_kind != "supplement_inventory":
        return False
    if key != "judgment" or not isinstance(value, str):
        return False
    if value not in _INVENTORY_SOURCE_STATUS_JUDGMENTS or len(components) != 3:
        return False
    return (
        components[0] == "source_routes"
        and type(components[1]) is int
        and components[2] == "source_status"
    ) or (
        components[0] == "source_status_ledger"
        and components[1] == "items"
        and isinstance(components[2], str)
    )


class JudgeIssuanceError(ValueError):
    """Raised when a managed judge artifact is unsafe or inconsistent."""


def _now() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()


def _fields(
    value: object,
    *,
    required: set[str],
    optional: set[str] = frozenset(),
    label: str,
) -> Mapping[str, Any]:
    if not isinstance(value, Mapping):
        raise JudgeIssuanceError(f"{label} must be an object")
    missing = required - set(value)
    unknown = set(value) - required - optional
    if missing or unknown:
        details: list[str] = []
        if missing:
            details.append("missing " + ", ".join(sorted(missing)))
        if unknown:
            details.append("unknown " + ", ".join(sorted(unknown)))
        raise JudgeIssuanceError(f"{label} has " + "; ".join(details))
    return value


def _text(value: object, label: str, *, allow_empty: bool = False) -> str:
    if (
        not isinstance(value, str)
        or value != value.strip()
        or (not allow_empty and not value)
    ):
        kind = "canonical text" if allow_empty else "canonical nonempty text"
        raise JudgeIssuanceError(f"{label} must be {kind}")
    return value


def _sha256(value: object, label: str) -> str:
    if not isinstance(value, str) or not learning.SHA256_RE.fullmatch(value):
        raise JudgeIssuanceError(f"{label} must be a lowercase SHA-256 digest")
    return value


def _timestamp(value: object, label: str) -> datetime:
    text = _text(value, label)
    try:
        parsed = datetime.fromisoformat(text.replace("Z", "+00:00"))
    except ValueError as exc:
        raise JudgeIssuanceError(f"{label} is not an ISO timestamp") from exc
    if parsed.tzinfo is None:
        raise JudgeIssuanceError(f"{label} must include a timezone")
    return parsed


def _string_list(
    value: object,
    label: str,
    *,
    nonempty: bool = False,
) -> list[str]:
    if not isinstance(value, list) or (nonempty and not value):
        raise JudgeIssuanceError(
            f"{label} must be a{' nonempty' if nonempty else ''} string list"
        )
    result = [_text(item, f"{label} item") for item in value]
    if len(result) != len(set(result)):
        raise JudgeIssuanceError(f"{label} contains duplicates")
    return result


def _metadata_tokens(value: str) -> tuple[str, ...]:
    return tuple(re.findall(r"[a-z0-9]+", value.lower()))


def _contains_phrase(tokens: Sequence[str], phrase: Sequence[str]) -> bool:
    length = len(phrase)
    return any(tuple(tokens[index : index + length]) == tuple(phrase) for index in range(len(tokens) - length + 1))


def _guard_metadata_text(value: object, label: str) -> None:
    """Reject answer-bearing text from fields visible as task metadata."""

    if isinstance(value, Mapping):
        for key, item in value.items():
            _guard_metadata_text(item, f"{label}.{key}")
        return
    if isinstance(value, list):
        for index, item in enumerate(value):
            _guard_metadata_text(item, f"{label}[{index}]")
        return
    if not isinstance(value, str):
        return
    tokens = _metadata_tokens(value)
    for phrase in _FORBIDDEN_METADATA_PHRASES:
        if _contains_phrase(tokens, phrase):
            raise JudgeIssuanceError(
                f"{label} contains answer-bearing task metadata: {' '.join(phrase)}"
            )


def _guard_structural_tags(value: Sequence[str]) -> list[str]:
    tags = sorted(_string_list(list(value), "structural tags"))
    unsupported = set(tags) - NEUTRAL_STRUCTURAL_TAGS
    if unsupported:
        raise JudgeIssuanceError(
            "structural tags are not neutral/approved: " + ", ".join(sorted(unsupported))
        )
    return tags


def _walk_input_keys(
    value: object, *, path: str = "judge_visible_input",
    components: tuple[str | int, ...] = (), judgment_kind: str | None = None,
) -> None:
    if isinstance(value, Mapping):
        for raw_key, item in value.items():
            key = _text(raw_key, f"{path} key")
            lowered = key.lower().replace("-", "_")
            if (lowered in _FORBIDDEN_PRE_PREDICTION_KEYS
                    and not _is_inventory_source_status_judgment(
                        key, item, components=components, judgment_kind=judgment_kind)):
                raise JudgeIssuanceError(
                    f"{path}.{key} is forbidden in pre-prediction input"
                )
            _walk_input_keys(item, path=f"{path}.{key}",
                             components=(*components, key), judgment_kind=judgment_kind)
    elif isinstance(value, list):
        for index, item in enumerate(value):
            _walk_input_keys(item, path=f"{path}[{index}]",
                             components=(*components, index), judgment_kind=judgment_kind)


def assert_managed_input_only(
    value: object, *, lane: str, judgment_kind: str | None = None,
) -> dict[str, Any]:
    """Check that a visible input has no current-task answer fields."""

    if not isinstance(value, Mapping) or not value:
        raise JudgeIssuanceError("judge-visible input must be a nonempty object")
    try:
        learning.assert_input_only(value, lane=lane, label="judge-visible input")
    except learning.JudgeLearningError as exc:
        raise JudgeIssuanceError(str(exc)) from exc
    _walk_input_keys(value, judgment_kind=judgment_kind)
    return dict(value)


def _collect_evidence_sha256_refs(
    value: object, *, path: str = "input"
) -> list[dict[str, str]]:
    rows: list[dict[str, str]] = []
    if isinstance(value, Mapping):
        for key in sorted(value):
            child = value[key]
            child_path = f"{path}.{key}"
            if (
                key.endswith("_sha256")
                and isinstance(child, str)
                and learning.SHA256_RE.fullmatch(child)
            ):
                rows.append({"path": child_path, "sha256": child})
            rows.extend(_collect_evidence_sha256_refs(child, path=child_path))
    elif isinstance(value, list):
        for index, child in enumerate(value):
            rows.extend(
                _collect_evidence_sha256_refs(child, path=f"{path}[{index}]")
            )
    return rows


def derive_development_case_binding(
    corpus_id: str, case: object
) -> dict[str, Any]:
    """Derive neutral scope/material bindings for a frozen development case.

    The material identity uses only retained evidence digests in the visible
    input.  It does not include a decision, diagnosis, comparison identity, or
    desired answer.  Canonical classification ingestion should instead supply
    its own authoritative subject and material identities.
    """

    corpus = _text(corpus_id, "development corpus id")
    raw = _fields(
        case,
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
        label="development evaluation case",
    )
    case_id = _text(raw["id"], "development case id")
    lane = _lane(raw["lane"])
    _text(raw["split"], "development case split")
    family = _text(raw["paper_family"], "development case paper family")
    _text(raw["case_origin"], "development case origin")
    _guard_structural_tags(raw["task_tags"])
    visible = assert_managed_input_only(raw["input"], lane=lane)
    visible_sha = _sha256(raw["input_sha256"], "development case input digest")
    if visible_sha != digest(visible):
        raise JudgeIssuanceError("development case has a stale visible-input digest")
    paper = _text(visible.get("paper"), "development case input paper")
    if paper != family:
        raise JudgeIssuanceError(
            "development case paper family differs from its visible input paper"
        )
    source_item_id = _text(
        visible.get("source_item_id"), "development case source item id"
    )
    evidence_refs = _collect_evidence_sha256_refs(visible)
    if not evidence_refs:
        raise JudgeIssuanceError(
            "development case has no retained evidence digest identities"
        )
    subject_scope = {
        "schema": 1,
        "kind": "development_preflight_case_scope",
        "corpus_id": corpus,
        "case_id": case_id,
        "lane": lane,
        "paper_family": family,
        "source_item_id": source_item_id,
    }
    material_basis = {
        "schema": 1,
        "kind": "retained_development_input_evidence",
        "paper": paper,
        "source_item_id": source_item_id,
        "evidence_sha256_refs": evidence_refs,
    }
    return {
        "subject_scope": subject_scope,
        "subject_scope_sha256": digest(subject_scope),
        "material_identity_basis": material_basis,
        "material_identity_sha256": digest(material_basis),
        "visible_input_sha256": visible_sha,
    }


def _lane(value: object) -> str:
    try:
        return learning._lane(value)
    except learning.JudgeLearningError as exc:
        raise JudgeIssuanceError(str(exc)) from exc


def _judgment_kind(value: object, *, lane: str) -> str:
    kind = _text(value, "judgment kind")
    expected_lane = JUDGMENT_KIND_LANES.get(kind)
    if expected_lane is None:
        raise JudgeIssuanceError(f"unsupported judgment kind `{kind}`")
    if expected_lane != lane:
        raise JudgeIssuanceError(
            f"judgment kind `{kind}` does not use the `{lane}` learning lane"
        )
    return kind


def _binding(value: object, *, label: str = "assessment binding") -> dict[str, str]:
    raw = _fields(
        value,
        required={"subject_scope_sha256", "material_identity_sha256"},
        label=label,
    )
    return {
        "subject_scope_sha256": _sha256(
            raw["subject_scope_sha256"], f"{label} subject scope"
        ),
        "material_identity_sha256": _sha256(
            raw["material_identity_sha256"], f"{label} material identity"
        ),
    }


def _managed_format(schema: int, historical: str) -> str | None:
    return {2: historical, 3: PROMPT_BOUND_FORMATS[historical]}.get(schema)


def _validate_prompt_schema(raw: Mapping[str, Any]) -> None:
    if ("execution_prompt_ref" in raw) != (raw["schema"] == 3):
        raise JudgeIssuanceError("prompt-bound managed format requires exactly one execution prompt ref")
    if raw["schema"] == 3:
        try:
            learning.validate_execution_prompt_ref(raw["execution_prompt_ref"])
        except learning.JudgeLearningError as exc:
            raise JudgeIssuanceError(str(exc)) from exc


def _project_managed_lesson_packet(
    packet: Mapping[str, Any],
    *,
    judgment_kind: str,
    paper_family_sha256: str,
) -> dict[str, Any]:
    core = {
        "schema": 3 if "execution_prompt_ref" in packet else 2,
        "artifact_kind": "managed_judge_lesson_packet",
        "packet_format_version": _managed_format(3 if "execution_prompt_ref" in packet else 2, MANAGED_PACKET_FORMAT),
        "acceptance_credential": False,
        "lane": packet["lane"],
        "judgment_kind": judgment_kind,
        "judge_version_id": packet["judge_version_id"],
        "judge_version_status": packet["judge_version_status"],
        "prompt_version": packet["prompt_version"],
        "decision_policy_version": packet["decision_policy_version"],
        "lesson_catalog_sha256": packet["lesson_catalog_sha256"],
        "lesson_set_sha256": packet["lesson_set_sha256"],
        "selection_rule_version": packet["selection_rule_version"],
        "task_id": packet["task_id"],
        "task_split": packet["task_split"],
        "paper_family_sha256": paper_family_sha256,
        "structural_tags": packet["task_tags"],
        "lessons": packet["lessons"],
    }
    if "version_judgment_kind" in packet:
        core["version_judgment_kind"] = packet["version_judgment_kind"]
    if "execution_prompt_ref" in packet:
        core["execution_prompt_ref"] = copy.deepcopy(packet["execution_prompt_ref"])
    return {**core, "packet_sha256": digest(core)}


def _project_managed_manifest(
    manifest: Mapping[str, Any],
    *,
    judgment_kind: str,
    binding: Mapping[str, str],
    paper_family_sha256: str,
    visible_input_sha256: str,
    packet_sha256: str,
) -> dict[str, Any]:
    core = {
        "schema": 3 if "execution_prompt_ref" in manifest else 2,
        "artifact_kind": "managed_judge_run_manifest",
        "manifest_format_version": _managed_format(3 if "execution_prompt_ref" in manifest else 2, MANAGED_MANIFEST_FORMAT),
        "metadata_policy_version": METADATA_POLICY_VERSION,
        "acceptance_credential": False,
        "pre_prediction": True,
        "mode": manifest["mode"],
        "task_id": manifest["task_id"],
        "task_split": manifest["task_split"],
        "paper_family_sha256": paper_family_sha256,
        "structural_tags": manifest["task_tags"],
        "lane": manifest["lane"],
        "judgment_kind": judgment_kind,
        "assessment_binding": dict(binding),
        "visible_input_sha256": visible_input_sha256,
        "judge_version_id": manifest["judge_version_id"],
        "judge_version_status": manifest["judge_version_status"],
        "model_runtime_identity": manifest["model_runtime_identity"],
        "prompt_version": manifest["prompt_version"],
        "decision_policy_version": manifest["decision_policy_version"],
        "lesson_catalog_sha256": manifest["lesson_catalog_sha256"],
        "lesson_set_sha256": manifest["lesson_set_sha256"],
        "lesson_packet_sha256": packet_sha256,
        "selection_rule_version": manifest["selection_rule_version"],
        "selected_lesson_ids": manifest["selected_lesson_ids"],
        "selected_lesson_sha256s": manifest["selected_lesson_sha256s"],
        "selected_example_ids": manifest["selected_example_ids"],
        "selected_example_sha256s": manifest["selected_example_sha256s"],
    }
    if "version_judgment_kind" in manifest:
        core["version_judgment_kind"] = manifest["version_judgment_kind"]
    if "execution_prompt_ref" in manifest:
        core["execution_prompt_ref"] = copy.deepcopy(manifest["execution_prompt_ref"])
    return {
        **core,
        "run_id": "managed-judge-run-" + digest(core),
        "created_at": manifest["created_at"],
    }


def _validate_fresh_comparison_inputs(root: Path, visible: Mapping[str, Any]) -> None:
    """Require live bytes for fresh dispatch; historical replay stays content-based."""
    from scripts.retained_artifact_bytes import read_literal_artifact

    references = [visible["predecessor_ref"], *visible["source_material_refs"]]
    for reference in references:
        pin = {key: reference[key] for key in ("path", "sha256")}
        try:
            read_literal_artifact(Path(root).resolve(), pin)
        except (OSError, ValueError) as exc:
            raise JudgeIssuanceError(
                "fresh comparison input changed or is unavailable: " + pin["path"]
            ) from exc


def _portable_comparison_input(visible: Mapping[str, Any], binding: Mapping[str, str]) -> dict:
    """Bind a non-accepting portable review to its supplied content and scope."""
    subject = _fields(visible.get("portable_comparison"), required={"paper", "source_map_sha256",
        "source_item_id", "source_claim_atom_ids", "target_id"}, label="portable comparison subject")
    for key in ("paper", "source_item_id", "target_id"):
        _text(subject[key], "portable comparison " + key)
    _sha256(subject["source_map_sha256"], "portable source-map digest")
    _string_list(subject["source_claim_atom_ids"], "portable source clauses", nonempty=True)
    for field in ("source_statement", "lean_statement"):
        if not isinstance(visible.get(field), str) or not visible[field].strip():
            raise JudgeIssuanceError(f"portable comparison needs a nonempty {field}")
    from scripts import result_classification as rc
    if visible.get("checked_proof_coverage") not in rc.policy("result-comparison-2026-10-12")["proof_coverage"]:
        raise JudgeIssuanceError("portable comparison needs its reported proof coverage")
    if binding["subject_scope_sha256"] != digest(subject) or binding["material_identity_sha256"] != digest(visible):
        raise JudgeIssuanceError("portable comparison scope or material differs from its input")
    return subject


def portable_comparison_identity(bundle: Mapping[str, Any], assessment: Mapping[str, Any]) -> str:
    return digest({"subject": bundle["judge_visible_input"]["portable_comparison"],
        "material_identity_sha256": bundle["assessment_binding"]["material_identity_sha256"],
        "facts": assessment["facts"], "additional_findings": assessment["additional_findings"]})


def _validate_portable_comparison_assessment(bundle: Mapping[str, Any], output: Mapping[str, Any]) -> dict:
    """Check recorded facts, not source fidelity, review independence, or proof acceptance."""
    from scripts import result_classification as rc
    from scripts.result_classification_v2 import validate_comparison_assessment_shape
    visible, binding = bundle["judge_visible_input"], bundle["assessment_binding"]
    _portable_comparison_input(visible, binding)
    assessment = output["result_relationship_assessment"]
    validate_comparison_assessment_shape(assessment)
    try:
        policy = rc.policy(bundle["run_manifest"]["decision_policy_version"])
    except (rc.ClassificationError, OSError) as exc:
        raise JudgeIssuanceError("portable assessment policy is unavailable: " + str(exc)) from exc
    if assessment["material_identity_sha256"] != binding["material_identity_sha256"]:
        raise JudgeIssuanceError("portable assessment binds another material")
    outer, inner = output["uncertainty"], assessment["uncertainty"]
    kinds = {"none": "none", "missing_evidence": "missing_evidence",
             "borderline_classification": "borderline_policy", "conflicting_evidence": "other"}
    if (inner["state"] not in {"resolved", "uncertain"}
            or outer["state"] != ("resolved" if inner["state"] == "resolved" else "unresolved")
            or outer["kind"] != kinds[inner["kind"]]
            or outer["candidate_outcomes"] != inner["candidate_label_sets"]
            or any(outer[k] != inner[k] for k in ("reason", "resolution_needed"))):
        raise JudgeIssuanceError("portable assessment uncertainties differ")
    if any(not set(candidate) <= set(policy["labels"]) for candidate in outer["candidate_outcomes"]):
        raise JudgeIssuanceError("portable uncertainty contains labels outside the bound policy")
    additions = assessment["additional_findings"]
    if len({item["id"] for item in additions}) != len(additions):
        raise JudgeIssuanceError("portable assessment finding IDs must be unique")
    if output["decision"] != "uncertain" and any(item["uncertainty"]["state"] != "resolved" for item in additions):
        raise JudgeIssuanceError("resolved portable assessment needs resolved findings")
    labels = []
    for facts in (assessment["facts"], *[f["facts"] for f in additions]):
        if any(d["scope"] == "proof" or d["kind"] == "proof" or "proof_change" in d
               for d in facts["material_differences"]):
            raise JudgeIssuanceError("statement assessment cannot contain proof findings")
        try:
            label = rc.resolve_facts({**facts, "proof_coverage": visible["checked_proof_coverage"]},
                                     comparison_policy=policy)
        except rc.ClassificationError as exc:
            raise JudgeIssuanceError("portable assessment facts: " + str(exc)) from exc
        if label == "incorrect":
            for difference in facts["material_differences"]:
                evidence = difference.get("source_error_evidence", {})
                atoms = evidence.get("source_claim_atom_ids", [])
                if (difference["scope"] == "statement" and
                        (not set(atoms) <= set(visible["portable_comparison"]["source_claim_atom_ids"])
                         or set(evidence.get("source_component_sha256s", {})) != set(atoms))):
                    raise JudgeIssuanceError("portable refutation exceeds the reviewed source clauses")
        if label not in labels:
            labels.append(label)
    if output["decision"] != "uncertain":
        labels = _normalize_relationship_labels(labels)
        if output["decision"] != labels[0] or [f["label"] for f in output["findings"]] != labels:
            raise JudgeIssuanceError("portable decisions differ from their recorded facts")
    return assessment


def prepare_managed_dispatch_bundle(
    root: Path,
    *,
    lane: str,
    judgment_kind: str | None = None,
    subject_scope_sha256: str,
    material_identity_sha256: str,
    task_split: str,
    paper_family: str,
    structural_tags: Sequence[str],
    judge_visible_input: object,
    model_runtime_identity: str,
    version_id: str | None = None,
    mode: str = "production",
    lesson_catalog_path: Path = learning.DEFAULT_LESSON_CATALOG,
    feedback_log_path: Path = learning.DEFAULT_FEEDBACK_LOG,
    registry_path: Path = learning.DEFAULT_REGISTRY,
    _native_current_context: object | None = None,
) -> dict[str, Any]:
    """Create a managed pre-prediction bundle with no outcome information."""

    lane = _lane(lane)
    kind = _judgment_kind(judgment_kind or lane, lane=lane)
    binding = _binding(
        {
            "subject_scope_sha256": subject_scope_sha256,
            "material_identity_sha256": material_identity_sha256,
        }
    )
    tags = _guard_structural_tags(structural_tags)
    visible_input = assert_managed_input_only(judge_visible_input, lane=lane, judgment_kind=kind)
    if kind == "proof_relationship":
        from scripts.result_proof_relationship import validate_managed_input
        validate_managed_input(visible_input, binding, repository_root=root)
    fresh_comparison = False
    if kind == "result_relationship":
        from scripts.result_classification_v2 import (
            FRESH_COMPARISON_PROTOCOL_PROMPTS, is_native_comparison_input, validate_managed_comparison_input,
            validate_current_comparison_evidence_context, COMPARISON_INPUT_PROTOCOL_V6,
            COMPARISON_INPUT_PROTOCOL_V7,
        )
        if is_native_comparison_input(visible_input):
            if not any(visible_input["comparison_input_protocol"] == protocol
                       for protocol, _prompt in FRESH_COMPARISON_PROTOCOL_PROMPTS):
                raise JudgeIssuanceError("fresh native comparison dispatch requires a current input protocol")
            validate_managed_comparison_input(visible_input, binding, repository_root=root,
                                              _native_current_context=_native_current_context)
            validate_current_comparison_evidence_context(root, visible_input)
            fresh_comparison = visible_input["comparison_input_protocol"] in {
                COMPARISON_INPUT_PROTOCOL_V6, COMPARISON_INPUT_PROTOCOL_V7}
            if fresh_comparison:
                _validate_fresh_comparison_inputs(root, visible_input)
        elif "portable_comparison" in visible_input:
            _portable_comparison_input(visible_input, binding)
    visible_sha = digest(visible_input)
    family = _text(paper_family, "paper family")
    family_sha = digest(family)
    task_core = {
        "lane": lane,
        "judgment_kind": kind,
        "assessment_binding": binding,
        "visible_input_sha256": visible_sha,
    }
    task_id = "managed-judge-task-" + digest(task_core)
    try:
        old_packet, old_manifest = learning.prepare_run(
            root,
            lane=lane,
            judgment_kind=kind,
            task_id=task_id,
            task_split=task_split,
            paper_family=family,
            task_tags=tags,
            judge_visible_input=visible_input,
            model_runtime_identity=model_runtime_identity,
            version_id=version_id,
            mode=mode,
            lesson_catalog_path=lesson_catalog_path,
            feedback_log_path=feedback_log_path,
            registry_path=registry_path,
            include_execution_prompt=True,
        )
    except learning.JudgeLearningError as exc:
        raise JudgeIssuanceError(str(exc)) from exc
    packet = _project_managed_lesson_packet(
        old_packet, judgment_kind=kind, paper_family_sha256=family_sha
    )
    if packet["schema"] == 3 and learning._resolve(root, registry_path).resolve() != (root / learning.DEFAULT_REGISTRY).resolve():
        raise JudgeIssuanceError("prompt-bound managed issuance requires the canonical version registry")
    manifest = _project_managed_manifest(
        old_manifest,
        judgment_kind=kind,
        binding=binding,
        paper_family_sha256=family_sha,
        visible_input_sha256=visible_sha,
        packet_sha256=packet["packet_sha256"],
    )
    core = {
        "schema": manifest["schema"],
        "artifact_kind": "managed_judge_dispatch_bundle",
        "bundle_format_version": _managed_format(manifest["schema"], MANAGED_BUNDLE_FORMAT),
        "metadata_policy_version": METADATA_POLICY_VERSION,
        "acceptance_credential": False,
        "pre_prediction": True,
        "lane": lane,
        "judgment_kind": kind,
        "task_id": task_id,
        "assessment_binding": binding,
        "judge_visible_input": visible_input,
        "visible_input_sha256": visible_sha,
        "lesson_packet": packet,
        "run_manifest": manifest,
    }
    bundle = {**core, "bundle_id": "managed-judge-dispatch-" + digest(core)}
    validated = _validate_managed_dispatch_bundle_with_native_predecessor(
        bundle, native_repository_root=root, native_current_context=_native_current_context)[0]
    if fresh_comparison:
        _validate_fresh_comparison_inputs(root, visible_input)
    return validated


def _validate_managed_packet(
    value: object,
    *,
    lane: str,
    judgment_kind: str,
    task_id: str,
) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "schema",
            "artifact_kind",
            "packet_format_version",
            "acceptance_credential",
            "lane",
            "judgment_kind",
            "judge_version_id",
            "judge_version_status",
            "prompt_version",
            "decision_policy_version",
            "lesson_catalog_sha256",
            "lesson_set_sha256",
            "selection_rule_version",
            "task_id",
            "task_split",
            "paper_family_sha256",
            "structural_tags",
            "lessons",
            "packet_sha256",
        },
        optional={"version_judgment_kind", "execution_prompt_ref"},
        label="managed lesson packet",
    )
    _validate_prompt_schema(raw)
    if (
        raw["schema"] not in {2, 3}
        or raw["artifact_kind"] != "managed_judge_lesson_packet"
        or raw["packet_format_version"] != _managed_format(raw["schema"], MANAGED_PACKET_FORMAT)
        or raw["acceptance_credential"] is not False
    ):
        raise JudgeIssuanceError("managed lesson packet has wrong format or authority")
    if "version_judgment_kind" in raw and raw["version_judgment_kind"] != judgment_kind:
        raise JudgeIssuanceError("managed packet version belongs to another judgment kind")
    if (
        raw["lane"] != lane
        or raw["judgment_kind"] != judgment_kind
        or raw["task_id"] != task_id
    ):
        raise JudgeIssuanceError(
            "managed lesson packet has another lane, judgment kind, or task"
        )
    if raw["judge_version_status"] not in {"candidate", "released"}:
        raise JudgeIssuanceError("managed lesson packet has unsupported version status")
    for field in (
        "judge_version_id",
        "prompt_version",
        "decision_policy_version",
        "selection_rule_version",
        "task_split",
    ):
        _text(raw[field], f"managed lesson packet {field}")
    for field in (
        "lesson_catalog_sha256",
        "lesson_set_sha256",
        "paper_family_sha256",
        "packet_sha256",
    ):
        _sha256(raw[field], f"managed lesson packet {field}")
    tags = _guard_structural_tags(raw["structural_tags"])
    if tags != raw["structural_tags"]:
        raise JudgeIssuanceError("managed lesson packet structural tags are not sorted")
    if not isinstance(raw["lessons"], list):
        raise JudgeIssuanceError("managed lesson packet lessons must be a list")
    lessons: list[dict[str, Any]] = []
    for index, item in enumerate(raw["lessons"]):
        try:
            lesson = learning._validate_projected_lesson(
                item,
                lane=lane,
                current_paper_family="__managed_hidden_family__",
                label=f"managed lesson {index}",
                judgment_kind=judgment_kind,
            )
        except learning.JudgeLearningError as exc:
            raise JudgeIssuanceError(str(exc)) from exc
        for example in lesson["positive_examples"] + lesson["negative_examples"]:
            if digest(example["paper_family"]) == raw["paper_family_sha256"]:
                raise JudgeIssuanceError(
                    "managed lesson packet includes a same-family example"
                )
        lessons.append(lesson)
    core = {key: item for key, item in raw.items() if key != "packet_sha256"}
    if raw["packet_sha256"] != digest(core):
        raise JudgeIssuanceError("managed lesson packet has a stale digest")
    return dict(raw)


def _validate_selected_rows(
    manifest: Mapping[str, Any], packet: Mapping[str, Any]
) -> None:
    lessons = packet["lessons"]
    expected_lesson_ids = [learning.lesson_ref(item) for item in lessons]
    expected_lesson_sha256s = [digest(item) for item in lessons]
    examples = [
        example
        for lesson in lessons
        for polarity in ("positive_examples", "negative_examples")
        for example in lesson[polarity]
    ]
    expected_example_ids = [example["id"] for example in examples]
    expected_example_sha256s = [digest(example) for example in examples]
    checks = (
        ("selected_lesson_ids", expected_lesson_ids),
        ("selected_lesson_sha256s", expected_lesson_sha256s),
        ("selected_example_ids", expected_example_ids),
        ("selected_example_sha256s", expected_example_sha256s),
    )
    for field, expected in checks:
        actual = _string_list(manifest[field], f"managed run manifest {field}")
        if actual != expected:
            raise JudgeIssuanceError(
                f"managed run manifest has stale or mismatched {field}"
            )


def _validate_managed_manifest(
    value: object,
    *,
    lane: str,
    judgment_kind: str,
    task_id: str,
    binding: Mapping[str, str],
    visible_input_sha256: str,
    packet: Mapping[str, Any],
) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "schema",
            "artifact_kind",
            "manifest_format_version",
            "metadata_policy_version",
            "acceptance_credential",
            "pre_prediction",
            "mode",
            "task_id",
            "task_split",
            "paper_family_sha256",
            "structural_tags",
            "lane",
            "judgment_kind",
            "assessment_binding",
            "visible_input_sha256",
            "judge_version_id",
            "judge_version_status",
            "model_runtime_identity",
            "prompt_version",
            "decision_policy_version",
            "lesson_catalog_sha256",
            "lesson_set_sha256",
            "lesson_packet_sha256",
            "selection_rule_version",
            "selected_lesson_ids",
            "selected_lesson_sha256s",
            "selected_example_ids",
            "selected_example_sha256s",
            "run_id",
            "created_at",
        },
        optional={"version_judgment_kind", "execution_prompt_ref"},
        label="managed run manifest",
    )
    _validate_prompt_schema(raw)
    if (
        raw["schema"] not in {2, 3}
        or raw["artifact_kind"] != "managed_judge_run_manifest"
        or raw["manifest_format_version"] != _managed_format(raw["schema"], MANAGED_MANIFEST_FORMAT)
        or raw["metadata_policy_version"] != METADATA_POLICY_VERSION
        or raw["acceptance_credential"] is not False
        or raw["pre_prediction"] is not True
    ):
        raise JudgeIssuanceError("managed run manifest has wrong format or authority")
    if raw.get("version_judgment_kind") != packet.get("version_judgment_kind"):
        raise JudgeIssuanceError("managed packet and manifest have different version judgment scopes")
    if raw["schema"] != packet["schema"] or raw.get("execution_prompt_ref") != packet.get("execution_prompt_ref"):
        raise JudgeIssuanceError("managed packet and manifest differ on execution prompt binding")
    if "version_judgment_kind" in raw and raw["version_judgment_kind"] != judgment_kind:
        raise JudgeIssuanceError("managed manifest version belongs to another judgment kind")
    if (
        raw["lane"] != lane
        or raw["judgment_kind"] != judgment_kind
        or raw["task_id"] != task_id
    ):
        raise JudgeIssuanceError(
            "managed run manifest has another lane, judgment kind, or task"
        )
    if _binding(raw["assessment_binding"], label="manifest assessment binding") != binding:
        raise JudgeIssuanceError("managed run manifest has another assessment binding")
    if raw["visible_input_sha256"] != visible_input_sha256:
        raise JudgeIssuanceError("managed run manifest has another visible input")
    if raw["mode"] not in {"production", "development"}:
        raise JudgeIssuanceError("managed run manifest has unsupported mode")
    if raw["judge_version_status"] not in {"candidate", "released"}:
        raise JudgeIssuanceError("managed run manifest has unsupported version status")
    if raw["mode"] == "production" and raw["judge_version_status"] != "released":
        raise JudgeIssuanceError("production issuance needs a released judge version")
    for field in (
        "task_split",
        "judge_version_id",
        "model_runtime_identity",
        "prompt_version",
        "decision_policy_version",
        "selection_rule_version",
    ):
        _text(raw[field], f"managed run manifest {field}")
    for field in (
        "paper_family_sha256",
        "visible_input_sha256",
        "lesson_catalog_sha256",
        "lesson_set_sha256",
        "lesson_packet_sha256",
    ):
        _sha256(raw[field], f"managed run manifest {field}")
    tags = _guard_structural_tags(raw["structural_tags"])
    if tags != raw["structural_tags"]:
        raise JudgeIssuanceError("managed run manifest structural tags are not sorted")
    for field in (
        "lane",
        "judgment_kind",
        "task_id",
        "task_split",
        "paper_family_sha256",
        "structural_tags",
        "judge_version_id",
        "judge_version_status",
        "prompt_version",
        "decision_policy_version",
        "lesson_catalog_sha256",
        "lesson_set_sha256",
        "selection_rule_version",
    ):
        if raw[field] != packet[field]:
            raise JudgeIssuanceError(
                f"managed packet and manifest differ on {field}"
            )
    if raw["lesson_packet_sha256"] != packet["packet_sha256"]:
        raise JudgeIssuanceError("managed manifest binds another lesson packet")
    _validate_selected_rows(raw, packet)
    _timestamp(raw["created_at"], "managed run manifest created_at")
    core = {
        key: item for key, item in raw.items() if key not in {"run_id", "created_at"}
    }
    if raw["run_id"] != "managed-judge-run-" + digest(core):
        raise JudgeIssuanceError("managed run manifest has a stale run id")
    metadata = {
        key: item
        for key, item in raw.items()
        if key
        not in {
            "selected_lesson_ids",
            "selected_lesson_sha256s",
            "selected_example_ids",
            "selected_example_sha256s",
        }
    }
    _guard_metadata_text(metadata, "managed run manifest metadata")
    return dict(raw)


def validate_managed_dispatch_bundle(value: object, *, repository_root: Path | None = None) -> dict[str, Any]:
    """Validate managed formats v2-v3 without changing historical artifacts."""

    return _validate_managed_dispatch_bundle_with_native_predecessor(
        value, native_repository_root=repository_root)[0]


def _validate_managed_dispatch_bundle_with_native_predecessor(
    value: object, *, native_repository_root: Path | None = None,
    native_current_context: object | None = None,
    retained_source_id: str | None = None,
    recorded_proof: bool = False,
) -> tuple[dict[str, Any], object | None]:
    """Validate a bundle and retain the native predecessor for this call only."""

    raw = _fields(
        value,
        required={
            "schema",
            "artifact_kind",
            "bundle_format_version",
            "metadata_policy_version",
            "bundle_id",
            "acceptance_credential",
            "pre_prediction",
            "lane",
            "judgment_kind",
            "task_id",
            "assessment_binding",
            "judge_visible_input",
            "visible_input_sha256",
            "lesson_packet",
            "run_manifest",
        },
        label="managed judge dispatch bundle",
    )
    if (
        raw["schema"] not in {2, 3}
        or raw["artifact_kind"] != "managed_judge_dispatch_bundle"
        or raw["bundle_format_version"] != _managed_format(raw["schema"], MANAGED_BUNDLE_FORMAT)
        or raw["metadata_policy_version"] != METADATA_POLICY_VERSION
        or raw["acceptance_credential"] is not False
        or raw["pre_prediction"] is not True
    ):
        raise JudgeIssuanceError("managed dispatch bundle has wrong format or authority")
    lane = _lane(raw["lane"])
    judgment_kind = _judgment_kind(raw["judgment_kind"], lane=lane)
    task_id = _text(raw["task_id"], "managed dispatch task id")
    binding = _binding(raw["assessment_binding"])
    visible_input = assert_managed_input_only(raw["judge_visible_input"], lane=lane,
                                                judgment_kind=judgment_kind)
    if judgment_kind == "proof_relationship":
        from scripts.result_proof_relationship import validate_managed_input
        validate_managed_input(visible_input, binding, repository_root=native_repository_root, _recorded=recorded_proof)
    if judgment_kind == "result_relationship":
        from scripts.result_classification_v2 import is_native_comparison_input, validate_managed_comparison_input
        if is_native_comparison_input(visible_input):
            native_predecessor = validate_managed_comparison_input(
                visible_input, binding, repository_root=native_repository_root,
                _native_current_context=native_current_context,
                **({"_retained_source_id": retained_source_id} if retained_source_id is not None else {}),
            )
        else:
            native_predecessor = None
            if "portable_comparison" in visible_input:
                _portable_comparison_input(visible_input, binding)
    else:
        native_predecessor = None
    visible_sha = _sha256(
        raw["visible_input_sha256"], "managed dispatch visible-input digest"
    )
    if visible_sha != digest(visible_input):
        raise JudgeIssuanceError("managed dispatch has a stale visible-input digest")
    expected_task = "managed-judge-task-" + digest(
        {
            "lane": lane,
            "judgment_kind": judgment_kind,
            "assessment_binding": binding,
            "visible_input_sha256": visible_sha,
        }
    )
    if task_id != expected_task:
        raise JudgeIssuanceError("managed dispatch task id does not bind its input")
    packet = _validate_managed_packet(
        raw["lesson_packet"],
        lane=lane,
        judgment_kind=judgment_kind,
        task_id=task_id,
    )
    if raw["schema"] != packet["schema"] or raw["schema"] != raw["run_manifest"].get("schema"):
        raise JudgeIssuanceError("managed bundle, packet and manifest formats differ")
    _validate_managed_manifest(
        raw["run_manifest"],
        lane=lane,
        judgment_kind=judgment_kind,
        task_id=task_id,
        binding=binding,
        visible_input_sha256=visible_sha,
        packet=packet,
    )
    if judgment_kind == "result_relationship":
        from scripts.result_classification_v2 import validate_comparison_prompt_version
        validate_comparison_prompt_version(visible_input, raw["run_manifest"])
    metadata = {
        key: item
        for key, item in raw.items()
        if key not in {"judge_visible_input", "lesson_packet", "run_manifest"}
    }
    _guard_metadata_text(metadata, "managed dispatch metadata")
    core = {key: item for key, item in raw.items() if key != "bundle_id"}
    if raw["bundle_id"] != "managed-judge-dispatch-" + digest(core):
        raise JudgeIssuanceError("managed dispatch bundle has a stale bundle id")
    # These fields are intentionally absent from every pre-prediction layer.
    rendered = json.dumps(raw, sort_keys=True)
    for forbidden_key in (
        '"comparison_identity"',
        '"comparison_identity_sha256"',
        '"accepted_outcome"',
        '"normalized_outcome"',
    ):
        if forbidden_key in rendered:
            raise JudgeIssuanceError(
                "managed dispatch includes a post-prediction binding"
            )
    return dict(raw), native_predecessor


def read_dispatch_bundle(path: Path, *, repository_root: Path | None = None) -> dict[str, Any]:
    """Read a managed judge dispatch bundle."""
    value = learning.read_json(path)
    if value.get("bundle_format_version") not in {MANAGED_BUNDLE_FORMAT, PROMPT_BOUND_FORMATS[MANAGED_BUNDLE_FORMAT]}:
        raise JudgeIssuanceError("unsupported managed dispatch format")
    return {
        "format": value["bundle_format_version"],
        "historical_read_only": False,
        "bundle": validate_managed_dispatch_bundle(value, repository_root=repository_root),
    }


def _validate_uncertainty(
    value: object,
    *,
    judgment_kind: str,
    decision: str,
) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "state",
            "kind",
            "candidate_outcomes",
            "reason",
            "resolution_needed",
        },
        label="judge output uncertainty",
    )
    state = _text(raw["state"], "judge output uncertainty state")
    kind = _text(raw["kind"], "judge output uncertainty kind")
    reason = _text(raw["reason"], "judge output uncertainty reason", allow_empty=True)
    resolution = _string_list(
        raw["resolution_needed"], "judge output uncertainty resolution needed"
    )
    candidates = raw["candidate_outcomes"]
    if not isinstance(candidates, list):
        raise JudgeIssuanceError("uncertainty candidate_outcomes must be a list")
    if state == "resolved":
        if kind != "none" or candidates or reason or resolution:
            raise JudgeIssuanceError(
                "resolved uncertainty cannot retain alternatives or a resolution request"
            )
        if decision == "uncertain":
            raise JudgeIssuanceError("an uncertain decision cannot claim resolved uncertainty")
    elif state == "unresolved":
        if kind not in {"missing_evidence", "borderline_policy", "other"}:
            raise JudgeIssuanceError("unresolved uncertainty has an unsupported kind")
        if decision != "uncertain" or not candidates or not reason or not resolution:
            raise JudgeIssuanceError(
                "unresolved uncertainty needs an uncertain decision, alternatives, reason, and resolution request"
            )
    else:
        raise JudgeIssuanceError("uncertainty state must be resolved or unresolved")
    if judgment_kind == "result_relationship":
        normalized: list[list[str]] = []
        for index, candidate in enumerate(candidates):
            labels = _normalize_relationship_labels(
                candidate, label=f"uncertainty candidate outcome {index}"
            )
            if not labels:
                raise JudgeIssuanceError("uncertainty candidate outcomes cannot be empty")
            normalized.append(labels)
        if normalized != candidates:
            raise JudgeIssuanceError(
                "relationship uncertainty candidates must use canonical label order"
            )
    elif judgment_kind == "proof_relationship":
        from scripts.result_proof_relationship import RELATIONSHIPS
        proof_candidates = _string_list(candidates, "proof uncertainty candidate outcomes")
        if set(proof_candidates) - (set(RELATIONSHIPS) - {"unknown", "not_applicable"}):
            raise JudgeIssuanceError("proof uncertainty candidates must use native proof relationships")
    else:
        for candidate in candidates:
            _text(candidate, "uncertainty candidate outcome")
    return dict(raw)


def _normalize_relationship_labels(
    value: object,
    *,
    label: str = "relationship findings",
) -> list[str]:
    labels = _string_list(value, label)
    unsupported = set(labels) - RELATIONSHIP_LABELS
    if unsupported:
        raise JudgeIssuanceError(
            f"{label} has unsupported labels: " + ", ".join(sorted(unsupported))
        )
    normalized = [item for item in RELATIONSHIP_LABEL_ORDER if item in labels]
    if "exact" in normalized and len(normalized) != 1:
        raise JudgeIssuanceError("Exact cannot coexist with a material qualification")
    if "incorrect" in normalized and len(normalized) != 1:
        raise JudgeIssuanceError("Incorrect is a primary unit assessment; split independently scoped clauses")
    return normalized


def _validate_relationship_findings(value: object) -> list[dict[str, str]]:
    if not isinstance(value, list):
        raise JudgeIssuanceError("relationship findings must be a list")
    findings: list[dict[str, str]] = []
    for index, item in enumerate(value):
        raw = _fields(
            item,
            required={"label", "rationale"},
            label=f"relationship finding {index}",
        )
        label = _text(raw["label"], f"relationship finding {index} label")
        if label not in RELATIONSHIP_LABELS:
            raise JudgeIssuanceError(
                f"relationship finding {index} has unsupported label `{label}`"
            )
        rationale = _text(
            raw["rationale"], f"relationship finding {index} rationale"
        )
        findings.append({"label": label, "rationale": rationale})
    labels = [finding["label"] for finding in findings]
    normalized = _normalize_relationship_labels(labels)
    if labels != normalized:
        raise JudgeIssuanceError(
            "relationship findings must be unique and use canonical label order"
        )
    return findings


def _source_error_outcome(decision, outcomes):
    if (not isinstance(outcomes, dict) or not outcomes
            or set(outcomes) - {"typos", "corrected_result_needed"}
            or any(type(value) is not bool if decision == "accepted" else value is not None
                   for value in outcomes.values())):
        raise JudgeIssuanceError("source-error outcomes need exact assessed categories and Boolean accepted outcomes; pending outcomes are null")
    return {
        "review_state": {"accepted": "accepted", "rejected": "disputed", "uncertain": "pending"}[decision],
        "category_outcomes": dict(outcomes),
    }


def _validate_judge_output(
    value: object, *, judgment_kind: str
) -> tuple[dict[str, Any], Any]:
    raw = _fields(
        value,
        required={"decision", "rationale", "uncertainty"},
        optional={
            "findings",
            "material_point_ids",
            "source_error_claim_ids",
            "public_explanation",
            "memo_ref",
            "source_error_outcomes",
            "presentation_assessment",
            "proof_relationship_assessment",
            "result_relationship_assessment",
            "gap_impact",
            "classification_impact",
        },
        label="judge output",
    )
    decision = _text(raw["decision"], "judge output decision")
    _text(raw["rationale"], "judge output rationale")
    if "result_relationship_assessment" in raw:
        if judgment_kind != "result_relationship":
            raise JudgeIssuanceError("typed result assessment belongs only to result_relationship")
        if any(field in raw for field in ("public_explanation", "memo_ref", "material_point_ids", "source_error_claim_ids")):
            raise JudgeIssuanceError("typed result assessment owns its native facts and public wording")
        from scripts.result_classification_v2 import validate_comparison_assessment_shape
        validate_comparison_assessment_shape(raw["result_relationship_assessment"])
    if "proof_relationship_assessment" in raw:
        if judgment_kind != "proof_relationship":
            raise JudgeIssuanceError("typed proof assessment belongs only to proof_relationship")
        from scripts.result_proof_relationship import validate_assessment_shape
        validate_assessment_shape(raw["proof_relationship_assessment"])
    if "presentation_assessment" in raw:
        if judgment_kind != "presentation":
            raise JudgeIssuanceError("typed reader assessment belongs only to presentation")
        from scripts.presentation_audit import validate_assessment_shape
        validate_assessment_shape(raw["presentation_assessment"])
    if judgment_kind != "source_error_review" and "source_error_outcomes" in raw:
        raise JudgeIssuanceError("source-error outcomes belong only to a source-error review")
    if judgment_kind != "result_relationship" and ({"gap_impact", "classification_impact"} & raw.keys()):
        raise JudgeIssuanceError("statement impact belongs only to a result-relationship review")
    for field in ("material_point_ids", "source_error_claim_ids"):
        if field in raw:
            _string_list(raw[field], f"judge output {field}")
    if judgment_kind == "result_relationship":
        if decision not in RELATIONSHIP_LABELS | {"uncertain"}:
            raise JudgeIssuanceError("result-relationship output has an unsupported decision")
        findings = _validate_relationship_findings(raw.get("findings", []))
        labels = [finding["label"] for finding in findings]
        if {"gap_impact", "classification_impact"} & raw.keys():
            import jsonschema
            from scripts.result_classification import read_object
            schema = read_object(ROOT / "config/classification_impact_annotations.schema.json")
            validator = jsonschema.Draft7Validator({"$ref": "#/definitions/gap_impact",
                                                   "definitions": schema["definitions"]})
            for field in ("gap_impact", "classification_impact"):
                if field not in raw:
                    continue
                errors = list(validator.iter_errors(raw[field]))
                if errors:
                    raise JudgeIssuanceError(f"{field}: {errors[0].message}")
                allowed = ([label for label in labels if label == "formalization_gap"] if field == "gap_impact"
                           else [label for label in labels if label not in {"exact", "formalization_gap"}])
                if len(allowed) != 1:
                    raise JudgeIssuanceError(f"{field} needs exactly one matching result finding")
        if "incorrect" in labels and "result_relationship_assessment" not in raw:
            raise JudgeIssuanceError("Incorrect requires its policy-bound native assessment")
        if decision == "uncertain":
            if findings:
                raise JudgeIssuanceError(
                    "an uncertain relationship decision cannot assert findings"
                )
            normalized_outcome: Any = []
        else:
            if decision not in labels:
                raise JudgeIssuanceError(
                    "relationship findings must include the proposed decision"
                )
            normalized_outcome = labels
        for field in ("public_explanation", "memo_ref"):
            if field in raw:
                _text(raw[field], f"judge output {field}")
        if decision in {"exact", "uncertain"} and (
            "public_explanation" in raw or "memo_ref" in raw
        ):
            raise JudgeIssuanceError(
                "Exact or uncertain relationship output cannot claim public wording"
            )
    elif judgment_kind == "proof_relationship":
        from scripts.result_proof_relationship import RELATIONSHIPS
        assessment = raw.get("proof_relationship_assessment")
        if not assessment or decision not in (set(RELATIONSHIPS) - {"unknown", "not_applicable"}) | {"uncertain"}:
            raise JudgeIssuanceError("proof comparison needs a typed assessment and supported decision")
        if any(field in raw for field in ("findings", "public_explanation", "memo_ref", "material_point_ids", "source_error_claim_ids")):
            raise JudgeIssuanceError("proof comparison uses native proof facts and structured observations")
        expected = "uncertain" if assessment["relationship"] == "unknown" else assessment["relationship"]
        if decision != expected:
            raise JudgeIssuanceError("proof decision differs from its typed relationship")
        normalized_outcome = assessment["relationship"]
    elif judgment_kind == "source_error_review":
        if decision not in ACCEPTANCE_DECISIONS:
            raise JudgeIssuanceError("source-error review output has an unsupported decision")
        if any(field in raw for field in ("findings", "public_explanation", "memo_ref")):
            raise JudgeIssuanceError("source-error review cannot assign relationship findings or public wording")
        normalized_outcome = _source_error_outcome(decision, raw.get("source_error_outcomes"))
    elif judgment_kind == "semantic_match":
        if decision not in SEMANTIC_DECISIONS:
            raise JudgeIssuanceError("semantic-match output has an unsupported decision")
        if "findings" in raw:
            raise JudgeIssuanceError("semantic-match output does not use relationship findings")
        normalized_outcome = decision
        if "public_explanation" in raw or "memo_ref" in raw:
            raise JudgeIssuanceError(
                "semantic-match output cannot claim relationship public wording"
            )
    elif judgment_kind in {"supplement_relationship", "supplement_inventory"}:
        if decision not in ACCEPTANCE_DECISIONS:
            raise JudgeIssuanceError(
                f"{judgment_kind} output has an unsupported decision"
            )
        if "findings" in raw:
            raise JudgeIssuanceError(
                f"{judgment_kind} output does not use relationship findings"
            )
        normalized_outcome = "accepted" if decision == "accepted" else "pending"
        if "public_explanation" in raw or "memo_ref" in raw:
            raise JudgeIssuanceError(
                f"{judgment_kind} output cannot claim relationship public wording"
            )
    else:
        if decision not in PRESENTATION_DECISIONS:
            raise JudgeIssuanceError("presentation output has an unsupported decision")
        if "findings" in raw:
            raise JudgeIssuanceError(
                "presentation output does not use relationship findings"
            )
        normalized_outcome = "passes" if decision == "passes" else "pending"
        if "public_explanation" in raw or "memo_ref" in raw:
            raise JudgeIssuanceError(
                "presentation output cannot claim relationship public wording"
            )
    _validate_uncertainty(
        raw["uncertainty"], judgment_kind=judgment_kind, decision=decision
    )
    if (judgment_kind == "result_relationship"
            and any("incorrect" in candidate for candidate in raw["uncertainty"]["candidate_outcomes"])
            and "result_relationship_assessment" not in raw):
        raise JudgeIssuanceError("Incorrect uncertainty requires its policy-bound native assessment")
    return dict(raw), normalized_outcome


def _normalization(path: str, operation: str, detail: str) -> dict[str, str]:
    return {"path": path, "operation": operation, "detail": detail}


def _adapt_assessment_payload(
    value: object, *, judgment_kind: str
) -> dict[str, Any]:
    raw = _fields(
        value,
        required={"output"},
        optional={"public_explanation", "memo_ref"},
        label="raw judge assessment payload",
    )
    if not isinstance(raw["output"], Mapping):
        raise JudgeIssuanceError("raw judge output must be an object")
    output = copy.deepcopy(dict(raw["output"]))
    normalizations: list[dict[str, str]] = []
    if judgment_kind == "result_relationship":
        findings = output.get("findings")
        if not isinstance(findings, list):
            raise JudgeIssuanceError("raw relationship findings must be a list")
        canonical_findings: list[dict[str, str]] = []
        for index, item in enumerate(findings):
            if not isinstance(item, Mapping):
                raise JudgeIssuanceError(
                    "raw relationship findings must be typed objects"
                )
            if set(item) == {"category", "rationale"}:
                label = item["category"]
                normalizations.append(
                    _normalization(
                        f"output.findings[{index}].category",
                        "rename_field",
                        "category to label",
                    )
                )
            elif set(item) == {"label", "rationale"}:
                label = item["label"]
            else:
                raise JudgeIssuanceError(
                    "raw relationship finding must have exactly label/category and rationale"
                )
            canonical_findings.append(
                {
                    "label": _text(label, f"raw relationship finding {index} label"),
                    "rationale": _text(
                        item["rationale"],
                        f"raw relationship finding {index} rationale",
                    ),
                }
            )
        order = {label: index for index, label in enumerate(RELATIONSHIP_LABEL_ORDER)}
        before = [finding["label"] for finding in canonical_findings]
        try:
            canonical_findings.sort(key=lambda finding: order[finding["label"]])
        except KeyError as exc:
            raise JudgeIssuanceError(
                f"raw relationship finding has unsupported label `{exc.args[0]}`"
            ) from exc
        after = [finding["label"] for finding in canonical_findings]
        if before != after:
            normalizations.append(
                _normalization(
                    "output.findings",
                    "canonical_order",
                    "ordered by the controlled relationship-label precedence",
                )
            )
        output["findings"] = canonical_findings
    uncertainty = output.get("uncertainty")
    if not isinstance(uncertainty, Mapping):
        raise JudgeIssuanceError("raw judge output uncertainty must be an object")
    canonical_uncertainty = copy.deepcopy(dict(uncertainty))
    if canonical_uncertainty.get("state") == "uncertain":
        canonical_uncertainty["state"] = "unresolved"
        normalizations.append(
            _normalization(
                "output.uncertainty.state",
                "vocabulary_mapping",
                "uncertain to unresolved",
            )
        )
    if judgment_kind == "result_relationship":
        candidates = canonical_uncertainty.get("candidate_outcomes")
        if not isinstance(candidates, list):
            raise JudgeIssuanceError(
                "raw relationship uncertainty candidate_outcomes must be a list"
            )
        converted: list[object] = []
        for index, candidate in enumerate(candidates):
            if isinstance(candidate, str):
                converted.append([candidate])
                normalizations.append(
                    _normalization(
                        f"output.uncertainty.candidate_outcomes[{index}]",
                        "singleton_label_set",
                        "scalar category to one-category alternative",
                    )
                )
            else:
                converted.append(candidate)
        canonical_uncertainty["candidate_outcomes"] = converted
    output["uncertainty"] = canonical_uncertainty
    for field in ("public_explanation", "memo_ref"):
        if field in raw:
            if field in output:
                raise JudgeIssuanceError(
                    f"raw assessment repeats {field} inside and outside output"
                )
            output[field] = copy.deepcopy(raw[field])
            normalizations.append(
                _normalization(
                    field,
                    "bind_assessment_wording",
                    f"bound outer {field} to canonical relationship output",
                )
            )
    _validate_judge_output(output, judgment_kind=judgment_kind)
    assessment_payload = copy.deepcopy(dict(raw))
    payload_sha = digest(assessment_payload)
    output_sha = digest(output)
    core = {
        "schema": 1,
        "artifact_kind": "managed_judge_output_adaptation",
        "adapter_version": OUTPUT_ADAPTER_VERSION,
        "acceptance_credential": False,
        "judgment_kind": judgment_kind,
        "assessment_payload": assessment_payload,
        "assessment_payload_sha256": payload_sha,
        "canonical_output": output,
        "canonical_output_sha256": output_sha,
        "normalizations": normalizations,
    }
    return {**core, "adaptation_id": "judge-output-adaptation-" + digest(core)}


def adapt_judge_output(
    raw_output: object,
    *,
    judgment_kind: str,
    public_explanation: str | None = None,
    memo_ref: str | None = None,
) -> dict[str, Any]:
    """Normalize a raw judge output while retaining its exact assessment payload."""

    if judgment_kind not in JUDGMENT_KIND_LANES:
        raise JudgeIssuanceError(f"unsupported judgment kind `{judgment_kind}`")
    payload: dict[str, Any] = {"output": copy.deepcopy(raw_output)}
    if public_explanation is not None:
        payload["public_explanation"] = public_explanation
    if memo_ref is not None:
        payload["memo_ref"] = memo_ref
    return _adapt_assessment_payload(payload, judgment_kind=judgment_kind)


def validate_output_adaptation(value: object) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "schema",
            "artifact_kind",
            "adapter_version",
            "adaptation_id",
            "acceptance_credential",
            "judgment_kind",
            "assessment_payload",
            "assessment_payload_sha256",
            "canonical_output",
            "canonical_output_sha256",
            "normalizations",
        },
        label="managed judge output adaptation",
    )
    if (
        raw["schema"] != 1
        or raw["artifact_kind"] != "managed_judge_output_adaptation"
        or raw["adapter_version"] != OUTPUT_ADAPTER_VERSION
        or raw["acceptance_credential"] is not False
    ):
        raise JudgeIssuanceError("judge output adaptation has wrong format or authority")
    kind = _text(raw["judgment_kind"], "adaptation judgment kind")
    if kind not in JUDGMENT_KIND_LANES:
        raise JudgeIssuanceError(f"unsupported judgment kind `{kind}`")
    expected = _adapt_assessment_payload(raw["assessment_payload"], judgment_kind=kind)
    if dict(raw) != expected:
        raise JudgeIssuanceError("judge output adaptation is stale or inconsistent")
    return dict(raw)


def _create_output_receipt(
    bundle: object,
    output: object,
    *,
    assessment_payload: object,
    adapter_version: str,
    normalizations: object,
    comparison_identity_sha256: str,
    model_runtime_identity: str,
    issued_at: str | None = None,
    _native_repository_root: Path | None = None, _native_current_context: object | None = None,
) -> dict[str, Any]:
    managed, _ = _validate_managed_dispatch_bundle_with_native_predecessor(
        bundle, native_repository_root=_native_repository_root, native_current_context=_native_current_context)
    if managed["judgment_kind"] == "result_relationship":
        from scripts.result_classification_v2 import FRESH_COMPARISON_PROTOCOL_PROMPTS, is_native_comparison_input
        visible = managed["judge_visible_input"]
        if (is_native_comparison_input(visible)
                and not any(visible["comparison_input_protocol"] == protocol
                            for protocol, _prompt in FRESH_COMPARISON_PROTOCOL_PROMPTS)):
            raise JudgeIssuanceError("fresh native comparison receipt requires a current input protocol")
    manifest = managed["run_manifest"]
    runtime = _text(model_runtime_identity, "output model/runtime identity")
    if runtime != manifest["model_runtime_identity"]:
        raise JudgeIssuanceError("output model/runtime differs from dispatch")
    reviewed_output, normalized_outcome = _validate_judge_output(
        output, judgment_kind=managed["judgment_kind"]
    )
    output_sha = digest(reviewed_output)
    if not isinstance(assessment_payload, Mapping) or not assessment_payload:
        raise JudgeIssuanceError("receipt assessment payload must be a nonempty object")
    preserved_payload = copy.deepcopy(dict(assessment_payload))
    payload_sha = digest(preserved_payload)
    if adapter_version not in {IDENTITY_ADAPTER_VERSION, OUTPUT_ADAPTER_VERSION, PRESENTATION_OUTPUT_ADAPTER_VERSION}:
        raise JudgeIssuanceError("receipt output adapter version is unsupported")
    if not isinstance(normalizations, list):
        raise JudgeIssuanceError("receipt output normalizations must be a list")
    adapter = {
        "version": adapter_version,
        "assessment_payload_sha256": payload_sha,
        "canonical_output_sha256": output_sha,
        "normalizations": copy.deepcopy(normalizations),
    }
    timestamp = issued_at or _now()
    receipt_time = _timestamp(timestamp, "output receipt issued_at")
    manifest_time = _timestamp(manifest["created_at"], "dispatch manifest created_at")
    if receipt_time < manifest_time:
        raise JudgeIssuanceError("output receipt predates its dispatch manifest")
    core = {
        "schema": managed["schema"],
        "artifact_kind": "managed_judge_output_receipt",
        "receipt_format_version": _managed_format(managed["schema"], MANAGED_RECEIPT_FORMAT),
        "acceptance_credential": False,
        "lane": managed["lane"],
        "judgment_kind": managed["judgment_kind"],
        "task_id": managed["task_id"],
        "bundle_id": managed["bundle_id"],
        "bundle_sha256": digest(managed),
        "run_id": manifest["run_id"],
        "run_manifest_sha256": digest(manifest),
        "assessment_binding": managed["assessment_binding"],
        "visible_input_sha256": managed["visible_input_sha256"],
        "comparison_identity_sha256": _sha256(
            comparison_identity_sha256, "output comparison identity"
        ),
        "judge_version_id": manifest["judge_version_id"],
        "model_runtime_identity": runtime,
        "prompt_version": manifest["prompt_version"],
        "decision_policy_version": manifest["decision_policy_version"],
        "lesson_set_sha256": manifest["lesson_set_sha256"],
        "lesson_packet_sha256": manifest["lesson_packet_sha256"],
        "assessment_payload": preserved_payload,
        "assessment_payload_sha256": payload_sha,
        "output_adapter": adapter,
        "output": reviewed_output,
        "output_sha256": output_sha,
        "normalized_outcome": normalized_outcome,
        "issued_at": timestamp,
    }
    if "execution_prompt_ref" in manifest:
        core["execution_prompt_ref"] = copy.deepcopy(manifest["execution_prompt_ref"])
    receipt = {**core, "receipt_id": "managed-judge-output-" + digest(core)}
    return validate_output_receipt(receipt, managed, _native_repository_root=_native_repository_root,
                                   _native_current_context=_native_current_context)


def _presentation_response(raw_text):
    def unique_object(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise JudgeIssuanceError("raw reader response contains duplicate JSON keys")
            result[key] = value
        return result
    try:
        return json.loads(raw_text, object_pairs_hook=unique_object)
    except (TypeError, ValueError) as exc:
        raise JudgeIssuanceError("raw reader response is not one valid JSON object: " + str(exc)) from exc


def _presentation_adaptation(raw_text):
    output = _presentation_response(raw_text)
    normalizations = []
    if (isinstance(output, dict) and isinstance(output.get("uncertainty"), dict)
            and output["uncertainty"].get("state") == "resolved"
            and output["uncertainty"].get("resolution_needed") == ""):
        output["uncertainty"]["resolution_needed"] = []
        normalizations.append(_normalization("output.uncertainty.resolution_needed", "empty_collection",
            "resolved empty string to empty resolution list"))
    return output, normalizations


def create_presentation_output_receipt(bundle, raw_response, *, model_runtime_identity, issued_at=None):
    """Preserve exact response bytes; derive comparison from validated criteria."""
    from scripts.presentation_audit import comparison_identity, validate_assessment
    if not isinstance(raw_response, bytes):
        raise JudgeIssuanceError("reader response must be exact UTF-8 bytes")
    try:
        raw_text = raw_response.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise JudgeIssuanceError("reader response is not UTF-8") from exc
    managed = validate_managed_dispatch_bundle(bundle)
    output, normalizations = _presentation_adaptation(raw_text)
    output, _ = _validate_judge_output(output, judgment_kind="presentation")
    assessment = validate_assessment(managed, output)
    return _create_output_receipt(managed, output,
        assessment_payload={"raw_response_utf8": raw_text}, adapter_version=PRESENTATION_OUTPUT_ADAPTER_VERSION,
        normalizations=normalizations, comparison_identity_sha256=comparison_identity(managed["judge_visible_input"], assessment),
        model_runtime_identity=model_runtime_identity, issued_at=issued_at)


def create_output_receipt(
    bundle: object,
    output: object,
    *,
    comparison_identity_sha256: str,
    model_runtime_identity: str,
    issued_at: str | None = None,
    raw_response_utf8: str | None = None,
    _native_repository_root: Path | None = None, _native_current_context: object | None = None,
) -> dict[str, Any]:
    """Bind an already canonical output and preserve it as the raw payload."""

    payload = {"output": copy.deepcopy(output)}
    if raw_response_utf8 is not None:
        payload["raw_response_utf8"] = raw_response_utf8
    return _create_output_receipt(
        bundle,
        output,
        assessment_payload=payload,
        adapter_version=IDENTITY_ADAPTER_VERSION,
        normalizations=[],
        comparison_identity_sha256=comparison_identity_sha256,
        model_runtime_identity=model_runtime_identity,
        issued_at=issued_at,
        _native_repository_root=_native_repository_root,
        _native_current_context=_native_current_context,
    )


def create_adapted_output_receipt(
    bundle: object,
    adaptation: object,
    *,
    comparison_identity_sha256: str,
    model_runtime_identity: str,
    issued_at: str | None = None,
    repository_root: Path | None = None,
) -> dict[str, Any]:
    """Bind a reviewed normalization while preserving its exact raw payload."""

    reviewed = validate_output_adaptation(adaptation)
    managed = validate_managed_dispatch_bundle(bundle, repository_root=repository_root)
    if reviewed["judgment_kind"] != managed["judgment_kind"]:
        raise JudgeIssuanceError("output adaptation concerns another judgment kind")
    return _create_output_receipt(
        managed,
        reviewed["canonical_output"],
        assessment_payload=reviewed["assessment_payload"],
        adapter_version=reviewed["adapter_version"],
        normalizations=reviewed["normalizations"],
        comparison_identity_sha256=comparison_identity_sha256,
        model_runtime_identity=model_runtime_identity,
        issued_at=issued_at,
        _native_repository_root=repository_root,
    )


def validate_output_receipt(
    receipt: object, bundle: object, *, _include_native_predecessor: bool = False,
    _native_repository_root: Path | None = None, _native_current_context: object | None = None,
    _retained_component_id: str | None = None, _retained_issuance_ref: object | None = None,
    _recorded_proof: bool = False,
) -> dict[str, Any] | tuple[dict[str, Any], object | None]:
    """Validate one receipt, optionally retaining its already-authenticated predecessor.

    The optional return is private to a same-call capture path.  It avoids
    replaying an identical native projection immediately after this validator
    has checked it; consumers still re-resolve the receipt at their own gate.
    """
    retained_source_id = None
    retained_owner_path = None
    retained_owner_raw = None
    if _retained_component_id is not None:
        retained_source_id, retained_owner_path, retained_owner_raw = _retained_comparison_authority(
            Path(_native_repository_root or learning.ROOT), _retained_issuance_ref,
            _retained_component_id, bundle, receipt)
    elif _retained_issuance_ref is not None:
        raise JudgeIssuanceError("retained comparison reference lacks its component")
    managed, native_predecessor = _validate_managed_dispatch_bundle_with_native_predecessor(
        bundle, native_repository_root=_native_repository_root,
        native_current_context=_native_current_context,
        recorded_proof=_recorded_proof,
        **({"retained_source_id": retained_source_id} if retained_source_id is not None else {}),
    )
    raw = _fields(
        receipt,
        required={
            "schema",
            "artifact_kind",
            "receipt_format_version",
            "receipt_id",
            "acceptance_credential",
            "lane",
            "judgment_kind",
            "task_id",
            "bundle_id",
            "bundle_sha256",
            "run_id",
            "run_manifest_sha256",
            "assessment_binding",
            "visible_input_sha256",
            "comparison_identity_sha256",
            "judge_version_id",
            "model_runtime_identity",
            "prompt_version",
            "decision_policy_version",
            "lesson_set_sha256",
            "lesson_packet_sha256",
            "assessment_payload",
            "assessment_payload_sha256",
            "output_adapter",
            "output",
            "output_sha256",
            "normalized_outcome",
            "issued_at",
        },
        optional={"execution_prompt_ref"},
        label="managed judge output receipt",
    )
    _validate_prompt_schema(raw)
    if (
        raw["schema"] != managed["schema"]
        or raw["artifact_kind"] != "managed_judge_output_receipt"
        or raw["receipt_format_version"] != _managed_format(raw["schema"], MANAGED_RECEIPT_FORMAT)
        or raw["acceptance_credential"] is not False
    ):
        raise JudgeIssuanceError("managed output receipt has wrong format or authority")
    manifest = managed["run_manifest"]
    expected = {
        "lane": managed["lane"],
        "judgment_kind": managed["judgment_kind"],
        "task_id": managed["task_id"],
        "bundle_id": managed["bundle_id"],
        "bundle_sha256": digest(managed),
        "run_id": manifest["run_id"],
        "run_manifest_sha256": digest(manifest),
        "assessment_binding": managed["assessment_binding"],
        "visible_input_sha256": managed["visible_input_sha256"],
        "judge_version_id": manifest["judge_version_id"],
        "model_runtime_identity": manifest["model_runtime_identity"],
        "prompt_version": manifest["prompt_version"],
        "decision_policy_version": manifest["decision_policy_version"],
        "lesson_set_sha256": manifest["lesson_set_sha256"],
        "lesson_packet_sha256": manifest["lesson_packet_sha256"],
    }
    if "execution_prompt_ref" in manifest:
        expected["execution_prompt_ref"] = manifest["execution_prompt_ref"]
    for field, expected_value in expected.items():
        if raw[field] != expected_value:
            raise JudgeIssuanceError(f"output receipt differs from dispatch on {field}")
    for field in (
        "bundle_sha256",
        "run_manifest_sha256",
        "visible_input_sha256",
        "comparison_identity_sha256",
        "lesson_set_sha256",
        "lesson_packet_sha256",
        "assessment_payload_sha256",
        "output_sha256",
    ):
        _sha256(raw[field], f"output receipt {field}")
    output, normalized = _validate_judge_output(
        raw["output"], judgment_kind=managed["judgment_kind"]
    )
    if raw["output_sha256"] != digest(output):
        raise JudgeIssuanceError("output receipt has a stale output digest")
    if not isinstance(raw["assessment_payload"], Mapping) or not raw[
        "assessment_payload"
    ]:
        raise JudgeIssuanceError("output receipt assessment payload must be nonempty")
    payload_sha = digest(raw["assessment_payload"])
    if raw["assessment_payload_sha256"] != payload_sha:
        raise JudgeIssuanceError("output receipt has a stale assessment-payload digest")
    adapter = _fields(
        raw["output_adapter"],
        required={
            "version",
            "assessment_payload_sha256",
            "canonical_output_sha256",
            "normalizations",
        },
        label="output receipt adapter",
    )
    if (
        adapter["assessment_payload_sha256"] != payload_sha
        or adapter["canonical_output_sha256"] != raw["output_sha256"]
    ):
        raise JudgeIssuanceError("output receipt adapter has stale input/output digests")
    if adapter["version"] == IDENTITY_ADAPTER_VERSION:
        payload = _fields(raw["assessment_payload"], required={"output"},
                          optional={"raw_response_utf8"}, label="identity assessment payload")
        if adapter["normalizations"] != [] or payload["output"] != raw["output"]:
            raise JudgeIssuanceError(
                "identity output adapter must preserve the canonical output exactly"
            )
        if "raw_response_utf8" in payload:
            if not isinstance(payload["raw_response_utf8"], str) or _presentation_response(payload["raw_response_utf8"]) != raw["output"]:
                raise JudgeIssuanceError("identity receipt raw response differs from its canonical output")
    elif adapter["version"] == OUTPUT_ADAPTER_VERSION:
        adapted = _adapt_assessment_payload(
            raw["assessment_payload"], judgment_kind=managed["judgment_kind"]
        )
        if (
            adapted["canonical_output"] != raw["output"]
            or adapted["normalizations"] != adapter["normalizations"]
        ):
            raise JudgeIssuanceError(
                "output receipt adapter does not reproduce the canonical output"
            )
    elif adapter["version"] == PRESENTATION_OUTPUT_ADAPTER_VERSION:
        payload = raw["assessment_payload"]
        if (managed["judgment_kind"] != "presentation" or set(payload) != {"raw_response_utf8"}
                or not isinstance(payload["raw_response_utf8"], str)):
            raise JudgeIssuanceError("reader receipt does not preserve its exact raw response")
        adapted, normalizations = _presentation_adaptation(payload["raw_response_utf8"])
        if adapted != raw["output"] or normalizations != adapter["normalizations"]:
            raise JudgeIssuanceError("reader receipt does not preserve its exact raw response adaptation")
    else:
        raise JudgeIssuanceError("output receipt adapter version is unsupported")
    if "presentation_assessment" in raw["output"]:
        from scripts.presentation_audit import comparison_identity, validate_assessment
        assessment = validate_assessment(managed, raw["output"])
        if raw["comparison_identity_sha256"] != comparison_identity(managed["judge_visible_input"], assessment):
            raise JudgeIssuanceError("reader comparison identity differs from its actual criteria")
    if managed["judgment_kind"] == "proof_relationship":
        from scripts.result_proof_relationship import validate_managed_assessment, managed_comparison_identity
        assessment = validate_managed_assessment(managed, raw["output"], repository_root=_native_repository_root,
                                                 _recorded=_recorded_proof)
        if raw["comparison_identity_sha256"] != managed_comparison_identity(managed, assessment):
            raise JudgeIssuanceError("proof comparison identity differs from its exact native facts")
    from scripts.result_classification_v2 import is_native_comparison_input
    if (managed["judgment_kind"] == "result_relationship"
            and is_native_comparison_input(managed["judge_visible_input"])
            and "result_relationship_assessment" not in raw["output"]):
        raise JudgeIssuanceError("native comparison dispatch requires its structured assessment output")
    if "result_relationship_assessment" in raw["output"]:
        from scripts.result_classification_v2 import (
            _validate_managed_comparison_assessment_from_predecessor,
            managed_comparison_identity,
            validate_managed_comparison_assessment,
        )
        if not is_native_comparison_input(managed["judge_visible_input"]):
            assessment = _validate_portable_comparison_assessment(managed, raw["output"])
            if raw["comparison_identity_sha256"] != portable_comparison_identity(managed, assessment):
                raise JudgeIssuanceError("portable comparison identity differs from its recorded facts")
        else:
            assessment = (validate_managed_comparison_assessment(
                          managed, raw["output"], repository_root=_native_repository_root,
                          _native_current_context=_native_current_context)
                      if native_predecessor is None else
                      _validate_managed_comparison_assessment_from_predecessor(
                          managed, raw["output"], native_predecessor,
                          repository_root=_native_repository_root,
                          _native_current_context=_native_current_context,
                          **({"_retained_source_id": retained_source_id}
                             if retained_source_id is not None else {})))
            if raw["comparison_identity_sha256"] != managed_comparison_identity(managed, assessment):
                raise JudgeIssuanceError("result comparison identity differs from its exact native facts")
    if raw["normalized_outcome"] != normalized:
        raise JudgeIssuanceError("output receipt has a stale normalized outcome")
    receipt_time = _timestamp(raw["issued_at"], "output receipt issued_at")
    manifest_time = _timestamp(manifest["created_at"], "dispatch manifest created_at")
    if receipt_time < manifest_time:
        raise JudgeIssuanceError("output receipt predates its dispatch manifest")
    core = {key: item for key, item in raw.items() if key != "receipt_id"}
    if raw["receipt_id"] != "managed-judge-output-" + digest(core):
        raise JudgeIssuanceError("output receipt has a stale receipt id")
    validated = dict(raw)
    if retained_owner_path is not None and retained_owner_path.read_bytes() != retained_owner_raw:
        raise JudgeIssuanceError("retained comparison owner changed during validation")
    if _include_native_predecessor:
        return validated, native_predecessor
    return validated


def _bounded_file(root: Path, relative: object, *, label: str) -> Path:
    text = _text(relative, f"{label} path")
    requested = Path(text)
    if requested.is_absolute() or ".." in requested.parts or text.startswith("./"):
        raise JudgeIssuanceError(f"{label} path must be a canonical repository-relative path")
    root_resolved = root.resolve()
    resolved = (root_resolved / requested).resolve()
    try:
        resolved.relative_to(root_resolved)
    except ValueError as exc:
        raise JudgeIssuanceError(f"{label} path escapes the repository root") from exc
    if not resolved.is_file():
        raise JudgeIssuanceError(f"{label} artifact is missing or not a regular file")
    return resolved


def _artifact_ref(value: object, *, label: str) -> dict[str, str]:
    raw = _fields(value, required={"path", "sha256"}, label=label)
    return {
        "path": _text(raw["path"], f"{label} path"),
        "sha256": _sha256(raw["sha256"], f"{label} digest"),
    }


def _repo_relative(root: Path, path: Path, *, label: str) -> str:
    root_resolved = root.resolve()
    resolved = path.resolve()
    try:
        relative = resolved.relative_to(root_resolved)
    except ValueError as exc:
        raise JudgeIssuanceError(f"{label} is outside the repository root") from exc
    if not resolved.is_file():
        raise JudgeIssuanceError(f"{label} is missing or not a regular file")
    return relative.as_posix()


def make_issuance_ref(
    root: Path, bundle_path: Path, output_receipt_path: Path, *,
    independent_case_review: object | None = None,
    _native_current_context: object | None = None,
) -> dict[str, Any]:
    """Create a bounded, byte-exact reference after validating both artifacts."""

    bundle_relative = _repo_relative(root, bundle_path, label="dispatch bundle")
    receipt_relative = _repo_relative(
        root, output_receipt_path, label="output receipt"
    )
    root_path = Path(root).resolve()
    bundle_file, receipt_file = root_path / bundle_relative, root_path / receipt_relative
    bundle_raw, receipt_raw = bundle_file.read_bytes(), receipt_file.read_bytes()
    bundle = _presentation_response(bundle_raw.decode("utf-8"))
    receipt = _presentation_response(receipt_raw.decode("utf-8"))
    validated_receipt = validate_output_receipt(receipt, bundle, _native_repository_root=root_path,
                                                _native_current_context=_native_current_context)
    reference = {
        "schema": 1,
        "kind": "managed_judge_issuance_v2",
        "acceptance_credential": False,
        "bundle": {
            "path": bundle_relative,
            "sha256": hashlib.sha256(bundle_raw).hexdigest(),
        },
        "output_receipt": {
            "path": receipt_relative,
            "sha256": hashlib.sha256(receipt_raw).hexdigest(),
        },
    }
    if independent_case_review is not None:
        reference["independent_case_review"] = copy.deepcopy(independent_case_review)
        # The exact receipt and bundle are already validated above.  Reuse those
        # in-memory facts for this construction, then recheck their bytes before
        # returning the persisted pins.  Public resolution remains self-contained.
        _validate_issuance_runtime_metadata(root_path, bundle, reference["bundle"],
                                            reference["output_receipt"])
        _validate_independent_case_review(
            root_path, reference["independent_case_review"], reference["bundle"],
            reference["output_receipt"], bundle, validated_receipt)
    final_bundle = _bounded_file(root_path, bundle_relative, label="dispatch bundle")
    final_receipt = _bounded_file(root_path, receipt_relative, label="output receipt")
    if final_bundle.read_bytes() != bundle_raw or final_receipt.read_bytes() != receipt_raw:
        raise JudgeIssuanceError("issuance artifacts changed during validation")
    return reference


def _normalize_expected_outcome(value: object, *, judgment_kind: str) -> Any:
    if judgment_kind == "source_error_review":
        raw = _fields(value, required={"review_state", "category_outcomes"}, label="expected source-error outcome")
        decisions = {"accepted": "accepted", "disputed": "rejected", "pending": "uncertain"}
        if raw["review_state"] not in decisions:
            raise JudgeIssuanceError("expected source-error outcome has unsupported review state")
        return _source_error_outcome(decisions[raw["review_state"]], raw["category_outcomes"])
    if judgment_kind == "result_relationship":
        return _normalize_relationship_labels(value, label="expected relationship outcome")
    outcome = _text(value, "expected outcome")
    if judgment_kind == "proof_relationship":
        from scripts.result_proof_relationship import RELATIONSHIPS
        if outcome not in set(RELATIONSHIPS) - {"not_applicable"}:
            raise JudgeIssuanceError("proof expected outcome is unsupported")
    if judgment_kind in {
        "supplement_relationship",
        "supplement_inventory",
    } and outcome not in {"accepted", "pending"}:
        raise JudgeIssuanceError(
            f"{judgment_kind} expected outcome must be accepted or pending"
        )
    if judgment_kind == "presentation" and outcome not in {"passes", "pending"}:
        raise JudgeIssuanceError(
            "presentation expected outcome must be passes or pending"
        )
    return outcome


def _validate_independent_case_review(root, value, bundle_ref, receipt_ref, bundle, receipt):
    """Validate controller-observed case provenance; grant no acceptance itself.

    The commissioner retains actual terminal metadata. Like the existing receipt's
    runtime identity, that observation is a trusted input, not model self-report or
    a cryptographic identity proof. No requested model is substituted for runtime.
    """
    refs = _fields(value, required={"commission", "terminal_return"}, label="independent case review")
    records = {}
    for name in ("commission", "terminal_return"):
        pin = _artifact_ref(refs[name], label="independent case " + name)
        path = _bounded_file(root, pin["path"], label="independent case " + name)
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != pin["sha256"]:
            raise JudgeIssuanceError("independent case " + name + " byte digest is stale")
        records[name] = _presentation_response(raw.decode("utf-8"))
    # Use the native schema; no separate case-review schema/engine.
    import jsonschema
    schema = learning.read_json(root / "config/result_classification_v2.schema.json")
    for name, record in records.items():
        errors = list(jsonschema.Draft7Validator({"$ref": "#/definitions/independent_case_" + name,
            "definitions": schema["definitions"]}).iter_errors(record))
        if errors:
            raise JudgeIssuanceError("independent case " + name + ": " + errors[0].message)
    commission, terminal = records["commission"], records["terminal_return"]
    manifest = bundle["run_manifest"]
    kind = bundle["judgment_kind"]
    if kind not in {"result_relationship", "proof_relationship", "supplement_inventory",
                    "supplement_relationship", "presentation", "source_error_review"}:
        raise JudgeIssuanceError("independent case review has no implemented reporting purpose")
    if kind in {"result_relationship", "proof_relationship", "presentation"}:
        native_field = kind + "_assessment"
        if native_field not in receipt["output"]:
            raise JudgeIssuanceError("independent case review requires its native typed assessment")
    native_task = None
    native_task_binding = None
    if kind in {"supplement_inventory", "supplement_relationship", "presentation"}:
        task_ref = _artifact_ref(commission.get("native_task_ref"), label="independent case native task")
        task_path = _bounded_file(root, task_ref["path"], label="independent case native task")
        task_raw = task_path.read_bytes()
        if hashlib.sha256(task_raw).hexdigest() != task_ref["sha256"]:
            raise JudgeIssuanceError("independent case native task byte digest is stale")
        if kind == "presentation":
            from scripts.presentation_audit import verify_task
            _task, _material, task_bundle = verify_task(task_path, task_bytes=task_raw)
        else:
            from scripts.result_classification_v2 import (CONTENT_INVENTORY_TASK_KIND,
                CONTENT_RELATIONSHIP_TASK_KIND, verify_supplement_task)
            native_task, _frozen, task_bundle, native_task_binding = verify_supplement_task(
                task_path, task_bytes=task_raw, repository_root=root)
            if receipt["comparison_identity_sha256"] != native_task_binding["comparison_identity_sha256"]:
                raise JudgeIssuanceError("independent case output differs from native supplement comparison")
            if (native_task.get("artifact_kind") in {CONTENT_INVENTORY_TASK_KIND, CONTENT_RELATIONSHIP_TASK_KIND}
                    and native_task["dispatch_bundle_ref"] != bundle_ref):
                raise JudgeIssuanceError("content supplement task binds another dispatch artifact")
        if task_bundle != bundle:
            raise JudgeIssuanceError("independent case receipt belongs to another native task")
    if "native_task_ref" in commission and kind not in {"supplement_inventory", "supplement_relationship", "presentation"}:
        raise JudgeIssuanceError("independent case task reference belongs to another purpose")
    if "source_error_material_ref" in commission and kind != "source_error_review":
        raise JudgeIssuanceError("independent case source-only material belongs to another purpose")
    if kind == "source_error_review":
        # Reuse the existing source-only material binder, not evaluation gold or
        # a learned-judge qualification. The native consumer still checks every
        # domain/falsity/finding requirement before source-error credit.
        from scripts.judge_evaluation import _source_error_binding
        material_ref = _artifact_ref(commission.get("source_error_material_ref"), label="native source-only material")
        material_path = _bounded_file(root, material_ref["path"], label="native source-only material")
        material = learning.read_json(material_path)
        source_parts = Path(material["source_input"]["source_map_ref"]["path"]).parts
        if len(source_parts) < 3 or source_parts[0] != "papers" or source_parts[1] in {".", ".."}:
            raise JudgeIssuanceError("native source-only material has no canonical paper")
        binding = _source_error_binding({"id": bundle["task_id"], "paper_family": source_parts[1],
            "input": bundle["judge_visible_input"], "source_error_material_ref": material_ref}, root)
        if bundle["assessment_binding"] != {k: binding[k] for k in
                ("subject_scope_sha256", "material_identity_sha256")}:
            raise JudgeIssuanceError("independent source-only review differs from its native binding")
    if manifest["mode"] != "development" or manifest["task_split"] != "development":
        raise JudgeIssuanceError("independent case review is separate from automated production issuance")
    if (commission["bundle"] != bundle_ref or terminal["commission"] != refs["commission"]
            or terminal["output_receipt"] != receipt_ref):
        raise JudgeIssuanceError("independent case review binds another dispatch, commission or output")
    reviewer = terminal["reviewer"]
    for principal in [reviewer, commission["assigned_reviewer"], commission["creation_observed_by"],
                      terminal["observed_by"], *commission["known_authors"]]:
        _text(principal["agent_path"], "independent case agent path")
        if principal["session_id"] is not None:
            _text(principal["session_id"], "independent case session identity")
        if principal.get("thread_id") is not None:
            _text(principal["thread_id"], "independent case thread identity")
        if principal.get("model_version") is not None:
            _text(principal["model_version"], "independent case actual model version")
    # A null model is explicitly unexposed. Bind the existing runtime field to
    # the observed task path instead of inventing a model/version identifier.
    runtime = reviewer["model_version"] if reviewer["model_version"] is not None else reviewer["agent_path"]
    assigned = commission["assigned_reviewer"]
    if (reviewer["agent_path"] != assigned["agent_path"]
            or (assigned["session_id"] is not None and reviewer["session_id"] != assigned["session_id"])
            or (assigned.get("thread_id") is not None and reviewer.get("thread_id") != assigned["thread_id"])
            or runtime != receipt["model_runtime_identity"]
            or terminal["raw_response_utf8"] != receipt["assessment_payload"].get("raw_response_utf8")):
        raise JudgeIssuanceError("independent case return differs from actual reviewer, runtime or raw output")
    # A session can contain distinct agent threads. Permit a shared session
    # only when actual thread identities establish distinct known principals.
    # These are trusted controller observations, not cryptographic attestations.
    # Legacy records permit unexposed identities; opaque evidence cannot prove
    # whether a null identity withheld an observed session or thread.
    creator, observer = commission["creation_observed_by"], terminal["observed_by"]
    if (creator["agent_path"] != observer["agent_path"]
            or creator["session_id"] != observer["session_id"]
            or (creator.get("thread_id") is not None and creator["thread_id"] != observer.get("thread_id"))):
        raise JudgeIssuanceError("independent case creation and terminal observers disagree")
    for author in [*commission["known_authors"], observer]:
        same_session = reviewer["session_id"] is not None and reviewer["session_id"] == author["session_id"]
        author_thread = author.get("thread_id")
        if author["agent_path"] == observer["agent_path"] and author["session_id"] == observer["session_id"]:
            observed_thread = observer.get("thread_id")
            if author_thread is not None and observed_thread is not None and author_thread != observed_thread:
                raise JudgeIssuanceError("independent case author and observer thread identities disagree")
            if author_thread is None:
                author_thread = observed_thread
        if (reviewer["agent_path"] == author["agent_path"]
                or (reviewer.get("thread_id") is not None and reviewer["thread_id"] == author_thread)
                or (same_session and (reviewer.get("thread_id") is None or author_thread is None))):
            raise JudgeIssuanceError("independent case reviewer is an author or its own observing commissioner")
    if (reviewer["deployment_id"] is None) != (reviewer["deployment_identity_basis"] == "unexposed"):
        raise JudgeIssuanceError("independent case deployment identity must preserve unexposed status")
    # Producer clocks may differ. Exact dependency pins and the controller's
    # observed fresh creation/terminal states carry provenance, not wall clocks.
    _timestamp(commission["issued_at"], "case commission issued_at")
    _timestamp(terminal["completed_at"], "case completed_at")
    # These are verified, in-memory resolver facts.  They are not added to the
    # persisted independent-case schema; a downstream consumer can therefore
    # reuse the native task's authoritative binding without reconstructing a
    # different one from its own record representation.
    if native_task is not None:
        records["native_task"] = native_task
        records["native_task_binding"] = native_task_binding
    return records


def _validate_issuance_runtime_metadata(root, bundle, bundle_ref, receipt_ref, *, allow_retained=False):
    """Check the registered-run metadata that an issuance reference carries."""

    if bundle["schema"] == 3:
        try:
            learning.validate_run_execution_prompt(root, bundle["run_manifest"], allow_retained=allow_retained)
        except learning.JudgeLearningError as exc:
            raise JudgeIssuanceError(str(exc)) from exc
    else:
        try:
            version = learning.validate_registered_run_metadata(root, bundle["run_manifest"])
            if "execution_prompt_ref" in version:
                raise JudgeIssuanceError("a prompt-bound version requires a current schema-3 dispatch")
        except learning.JudgeLearningError as exc:
            raise JudgeIssuanceError(str(exc)) from exc


def _retained_comparison_authority(root, value, component_id, bundle, receipt):
    """Use the accepted live opinion for replay, without attesting its history.

    As elsewhere in the classification owner, the live record supplies the
    review state; this check does not prove an earlier adoption event.
    """
    from scripts import result_classification as classification
    from scripts.result_classification_v2 import (
        COMPARISON_INPUT_PROTOCOL_V7, comparison_identity, component_material_identity,
    )

    reference = _fields(value, required={"schema", "kind", "acceptance_credential", "bundle", "output_receipt"},
                        optional={"independent_case_review"}, label="retained comparison issuance")
    if (reference["schema"] != 1 or reference["kind"] != "managed_judge_issuance_v2"
            or reference["acceptance_credential"] is not False):
        raise JudgeIssuanceError("retained comparison issuance has wrong authority")
    for key, supplied in (("bundle", bundle), ("output_receipt", receipt)):
        pin = _artifact_ref(reference[key], label="retained comparison " + key)
        raw = _bounded_file(root, pin["path"], label="retained comparison " + key).read_bytes()
        if hashlib.sha256(raw).hexdigest() != pin["sha256"] or _presentation_response(raw.decode("utf-8")) != supplied:
            raise JudgeIssuanceError("retained comparison receipt or bundle differs from its exact issued bytes")
    visible = bundle.get("judge_visible_input", {}) if isinstance(bundle, dict) else {}
    if (not isinstance(visible, dict) or visible.get("comparison_input_protocol") != COMPARISON_INPUT_PROTOCOL_V7
            or visible.get("component_id") != component_id):
        raise JudgeIssuanceError("retained comparison names a different V7 component")
    paper = visible.get("paper")
    if not isinstance(paper, str) or Path(paper).parts != (paper,) or paper in {".", ".."}:
        raise JudgeIssuanceError("retained comparison has an invalid paper")
    owner_path = _bounded_file(root, f"papers/{paper}/{classification.CLASSIFICATION_PATH}",
                               label="retained comparison owner")
    owner_raw = owner_path.read_bytes()
    owner = classification._object_from_bytes(owner_raw, owner_path)
    component = owner.get("components", {}).get(component_id, {})
    review = component.get("review", {}) if isinstance(component, dict) else {}
    decision = review.get("decision") if isinstance(review, dict) else None
    subject = visible.get("comparison_subject")
    if (owner.get("paper") != paper or classification.shape_errors(owner)
            or review.get("state") != "accepted"
            or not isinstance(decision, dict) or decision.get("issuance_ref") != value
            or not isinstance(subject, dict)
            or component.get("source_item_id") != subject.get("source_item_id")
            or component_material_identity(component) != component_material_identity(subject)
            or not isinstance(receipt, dict)
            or comparison_identity(component) != receipt.get("comparison_identity_sha256")):
        raise JudgeIssuanceError("retained comparison is not an accepted opinion of the current owner")
    return component["source_item_id"], owner_path, owner_raw


def resolve_issuance_ref(
    root: Path, value: object, *, _include_native_predecessor: bool = False,
    _native_repository_root: Path | None = None, _native_current_context: object | None = None,
    _retained_component_id: str | None = None,
) -> dict[str, Any]:
    """Safely resolve and internally validate a managed issuance reference.

    Private capture callers may retain the predecessor validated while reading
    this exact bundle.  That value is not a substitute for a later receipt
    resolution or for a consumer's independent validation.
    """

    if (_native_repository_root is not None
            and Path(_native_repository_root).resolve() != Path(root).resolve()):
        raise JudgeIssuanceError("private native validation root differs from issuance root")

    raw = _fields(
        value,
        required={
            "schema",
            "kind",
            "acceptance_credential",
            "bundle",
            "output_receipt",
        },
        optional={"independent_case_review"},
        label="managed judge issuance ref",
    )
    if (
        raw["schema"] != 1
        or raw["kind"] != "managed_judge_issuance_v2"
        or raw["acceptance_credential"] is not False
    ):
        raise JudgeIssuanceError("issuance ref has wrong format or authority")
    bundle_ref = _artifact_ref(raw["bundle"], label="issuance bundle ref")
    receipt_ref = _artifact_ref(
        raw["output_receipt"], label="issuance output-receipt ref"
    )
    bundle_path = _bounded_file(root, bundle_ref["path"], label="dispatch bundle")
    receipt_path = _bounded_file(
        root, receipt_ref["path"], label="output receipt"
    )
    bundle_raw, receipt_raw = bundle_path.read_bytes(), receipt_path.read_bytes()
    if hashlib.sha256(bundle_raw).hexdigest() != bundle_ref["sha256"]:
        raise JudgeIssuanceError("dispatch bundle byte digest is stale")
    if hashlib.sha256(receipt_raw).hexdigest() != receipt_ref["sha256"]:
        raise JudgeIssuanceError("output receipt byte digest is stale")
    bundle = _presentation_response(bundle_raw.decode("utf-8"))
    receipt = _presentation_response(receipt_raw.decode("utf-8"))
    visible = bundle.get("judge_visible_input", {})
    from scripts.result_classification_v2 import COMPARISON_INPUT_PROTOCOL_V7
    if (_retained_component_id is not None and isinstance(visible, dict)
            and visible.get("comparison_input_protocol") == COMPARISON_INPUT_PROTOCOL_V7
            and visible.get("component_id") == _retained_component_id):
        retained = {"_retained_component_id": _retained_component_id, "_retained_issuance_ref": value}
    else:
        retained = {}
    # Receipt validation also validates this exact parsed dispatch bundle.
    validated_receipt = validate_output_receipt(
        receipt, bundle,
        _include_native_predecessor=_include_native_predecessor,
        _native_repository_root=(_native_repository_root or Path(root))
            if retained or bundle.get("judgment_kind") == "proof_relationship" else _native_repository_root,
        _native_current_context=_native_current_context,
        _recorded_proof=bundle.get("judgment_kind") == "proof_relationship",
        **retained,
    )
    native_predecessor = None
    if _include_native_predecessor:
        validated_receipt, native_predecessor = validated_receipt
    _validate_issuance_runtime_metadata(root, bundle, bundle_ref, receipt_ref, allow_retained=True)
    case_review = None
    if "independent_case_review" in raw:
        case_review = _validate_independent_case_review(
            root, raw["independent_case_review"], bundle_ref, receipt_ref, bundle, validated_receipt)
    resolved = {
        "bundle": bundle,
        "output_receipt": validated_receipt,
        "independent_case_review": case_review,
        "artifact_paths": {
            "bundle": bundle_ref["path"],
            "output_receipt": receipt_ref["path"],
        },
    }
    if _include_native_predecessor:
        resolved["_native_predecessor"] = native_predecessor
    return resolved


def validate_issuance_ref(
    root: Path,
    value: object,
    *,
    expected_lane: str,
    expected_judgment_kind: str,
    expected_subject_scope_sha256: str,
    expected_material_identity_sha256: str,
    expected_visible_input_sha256: str,
    expected_comparison_identity_sha256: str,
    expected_outcome: object,
    _native_repository_root: Path | None = None, _native_current_context: object | None = None,
    _retained_component_id: str | None = None,
) -> dict[str, Any]:
    """Validate a managed issuance against a consuming decision or case."""

    resolved = resolve_issuance_ref(
        root, value, _native_repository_root=_native_repository_root,
        _native_current_context=_native_current_context,
        **({"_retained_component_id": _retained_component_id}
           if _retained_component_id is not None else {}),
    )
    return validate_resolved_issuance(
        resolved,
        expected_lane=expected_lane,
        expected_judgment_kind=expected_judgment_kind,
        expected_subject_scope_sha256=expected_subject_scope_sha256,
        expected_material_identity_sha256=expected_material_identity_sha256,
        expected_visible_input_sha256=expected_visible_input_sha256,
        expected_comparison_identity_sha256=expected_comparison_identity_sha256,
        expected_outcome=expected_outcome,
    )


def validate_resolved_issuance(
    resolved: dict[str, Any],
    *,
    expected_lane: str,
    expected_judgment_kind: str,
    expected_subject_scope_sha256: str,
    expected_material_identity_sha256: str,
    expected_visible_input_sha256: str,
    expected_comparison_identity_sha256: str,
    expected_outcome: object,
) -> dict[str, Any]:
    """Check a previously resolved issuance against one consumer binding."""

    managed = resolved["bundle"]
    validated_receipt = resolved["output_receipt"]
    lane = _lane(expected_lane)
    if managed["lane"] != lane:
        raise JudgeIssuanceError("issuance has another judge lane")
    judgment_kind = _judgment_kind(expected_judgment_kind, lane=lane)
    if managed["judgment_kind"] != judgment_kind:
        raise JudgeIssuanceError("issuance has another judgment kind")
    expected_binding = {
        "subject_scope_sha256": _sha256(
            expected_subject_scope_sha256, "expected subject scope"
        ),
        "material_identity_sha256": _sha256(
            expected_material_identity_sha256, "expected material identity"
        ),
    }
    if managed["assessment_binding"] != expected_binding:
        raise JudgeIssuanceError("issuance has another assessment binding")
    visible_sha = _sha256(expected_visible_input_sha256, "expected visible input")
    if managed["visible_input_sha256"] != visible_sha:
        raise JudgeIssuanceError("issuance has another visible input")
    comparison_sha = _sha256(
        expected_comparison_identity_sha256, "expected comparison identity"
    )
    if validated_receipt["comparison_identity_sha256"] != comparison_sha:
        raise JudgeIssuanceError("issuance has another comparison identity")
    normalized_outcome = _normalize_expected_outcome(
        expected_outcome, judgment_kind=judgment_kind
    )
    if validated_receipt["normalized_outcome"] != normalized_outcome:
        raise JudgeIssuanceError("issuance output differs from the accepted outcome")
    manifest = managed["run_manifest"]
    return {
        "bundle": managed,
        "output_receipt": validated_receipt,
        "artifact_paths": resolved["artifact_paths"],
        "independent_case_review": resolved.get("independent_case_review"),
        "binding": {
            "lane": lane,
            "judgment_kind": judgment_kind,
            "task_id": managed["task_id"],
            "subject_scope_sha256": expected_binding["subject_scope_sha256"],
            "material_identity_sha256": expected_binding["material_identity_sha256"],
            "visible_input_sha256": visible_sha,
            "comparison_identity_sha256": comparison_sha,
            "normalized_outcome": normalized_outcome,
            "judge_version_id": manifest["judge_version_id"],
            "model_runtime_identity": manifest["model_runtime_identity"],
            "prompt_version": manifest["prompt_version"],
            "decision_policy_version": manifest["decision_policy_version"],
            "lesson_set_sha256": manifest["lesson_set_sha256"],
            "lesson_packet_sha256": manifest["lesson_packet_sha256"],
            "run_id": manifest["run_id"],
        },
    }


def _write_new_json(path: Path, value: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        with path.open("x") as handle:
            handle.write(json.dumps(value, indent=2, sort_keys=True) + "\n")
    except FileExistsError as exc:
        raise JudgeIssuanceError(f"refusing to overwrite artifact: {path}") from exc


def _path(value: str) -> Path:
    return Path(value)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    subparsers = parser.add_subparsers(dest="command", required=True)

    prepare = subparsers.add_parser("prepare")
    prepare.add_argument("--lane", choices=sorted(learning.LANES), required=True)
    prepare.add_argument("--judgment-kind", choices=sorted(JUDGMENT_KIND_LANES))
    prepare.add_argument("--subject-scope-sha256", required=True)
    prepare.add_argument("--material-identity-sha256", required=True)
    prepare.add_argument(
        "--task-split",
        choices=("production", "development", "regression", "evaluation"),
        required=True,
    )
    prepare.add_argument("--paper-family", required=True)
    prepare.add_argument("--structural-tag", action="append", default=[])
    prepare.add_argument("--input", type=Path, required=True)
    prepare.add_argument("--model-runtime-identity", required=True)
    prepare.add_argument("--version")
    prepare.add_argument(
        "--mode", choices=("production", "development"), default="production"
    )
    prepare.add_argument(
        "--feedback-log", type=_path, default=learning.DEFAULT_FEEDBACK_LOG
    )
    prepare.add_argument(
        "--lesson-catalog", type=_path, default=learning.DEFAULT_LESSON_CATALOG
    )
    prepare.add_argument("--registry", type=_path, default=learning.DEFAULT_REGISTRY)
    prepare.add_argument("--output", type=Path, required=True)

    issue = subparsers.add_parser("issue-output")
    issue.add_argument("--bundle", type=Path, required=True)
    issue.add_argument("--output-json", type=Path, required=True)
    issue.add_argument("--comparison-identity-sha256", required=True)
    issue.add_argument("--model-runtime-identity", required=True)
    issue.add_argument("--issued-at")
    issue.add_argument("--receipt", type=Path, required=True)

    reference = subparsers.add_parser("make-ref")
    reference.add_argument("--bundle", type=Path, required=True)
    reference.add_argument("--receipt", type=Path, required=True)
    reference.add_argument("--output", type=Path, required=True)

    validate = subparsers.add_parser("validate-ref")
    validate.add_argument("--reference", type=Path, required=True)
    validate.add_argument("--expected", type=Path, required=True)
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    root = args.root.resolve()
    if args.command == "prepare":
        bundle = prepare_managed_dispatch_bundle(
            root,
            lane=args.lane,
            judgment_kind=args.judgment_kind,
            subject_scope_sha256=args.subject_scope_sha256,
            material_identity_sha256=args.material_identity_sha256,
            task_split=args.task_split,
            paper_family=args.paper_family,
            structural_tags=args.structural_tag,
            judge_visible_input=learning.read_json(args.input),
            model_runtime_identity=args.model_runtime_identity,
            version_id=args.version,
            mode=args.mode,
            feedback_log_path=args.feedback_log,
            lesson_catalog_path=args.lesson_catalog,
            registry_path=args.registry,
        )
        _write_new_json(args.output, bundle)
        print(bundle["bundle_id"])
        return 0
    if args.command == "issue-output":
        bundle = learning.read_json(args.bundle)
        receipt = create_output_receipt(
            bundle,
            learning.read_json(args.output_json),
            comparison_identity_sha256=args.comparison_identity_sha256,
            model_runtime_identity=args.model_runtime_identity,
            issued_at=args.issued_at,
            _native_repository_root=root,
        )
        _write_new_json(args.receipt, receipt)
        print(receipt["receipt_id"])
        return 0
    if args.command == "make-ref":
        reference = make_issuance_ref(root, args.bundle, args.receipt)
        _write_new_json(args.output, reference)
        print(digest(reference))
        return 0
    if args.command == "validate-ref":
        expected = learning.read_json(args.expected)
        raw = _fields(
            expected,
            required={
                "lane",
                "judgment_kind",
                "subject_scope_sha256",
                "material_identity_sha256",
                "visible_input_sha256",
                "comparison_identity_sha256",
                "outcome",
            },
            label="expected issuance binding",
        )
        result = validate_issuance_ref(
            root,
            learning.read_json(args.reference),
            expected_lane=raw["lane"],
            expected_judgment_kind=raw["judgment_kind"],
            expected_subject_scope_sha256=raw["subject_scope_sha256"],
            expected_material_identity_sha256=raw["material_identity_sha256"],
            expected_visible_input_sha256=raw["visible_input_sha256"],
            expected_comparison_identity_sha256=raw[
                "comparison_identity_sha256"
            ],
            expected_outcome=raw["outcome"],
        )
        print(json.dumps(result["binding"], sort_keys=True))
        return 0
    raise JudgeIssuanceError(f"unsupported command `{args.command}`")


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (JudgeIssuanceError, learning.JudgeLearningError) as exc:
        raise SystemExit(f"judge issuance: {exc}") from exc

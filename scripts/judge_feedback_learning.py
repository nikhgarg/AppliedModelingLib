#!/usr/bin/env python3
"""Private, non-accepting learning substrate for repository judge workflows.

This module records immutable feedback events, validates adjudicated lessons,
selects bounded lesson packets before prediction, and maintains an append-only
candidate/released/retired judge-version registry.  It never reads Lean,
creates paper evidence, invents a gold answer, or changes an existing judgment.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import re
import sys
from collections.abc import Mapping, Sequence
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts.classification_rules import ROOT, digest


FEEDBACK_SCHEMA_PATH = ROOT / "config/judge_feedback.schema.json"
LESSON_SCHEMA_PATH = ROOT / "config/judge_lesson.schema.json"
DEFAULT_FEEDBACK_LOG = Path("wiki/feedback/judge_learning.jsonl")
DEFAULT_LESSON_CATALOG = Path("wiki/feedback/judge_learning_lessons.json")
DEFAULT_REGISTRY = Path("wiki/feedback/judge_learning_registry.json")

LANES = frozenset({"semantic_match", "result_relationship", "presentation"})
JUDGMENT_KIND_LANES = {
    "semantic_match": "semantic_match",
    "result_relationship": "result_relationship",
    "source_error_review": "result_relationship",
    "proof_relationship": "result_relationship",
    "supplement_relationship": "result_relationship",
    "supplement_inventory": "result_relationship",
    "presentation": "presentation",
}
FEEDBACK_KINDS = frozenset(
    {
        "editorial",
        "general_rule",
        "source_interpretation",
        "statement_endorsement",
        "judge_adjudication",
    }
)
EVENT_KINDS = frozenset({"feedback", "adjudication", "supersession"})
LESSON_SPLITS = frozenset({"development", "regression"})
VERSION_STATES = frozenset({"candidate", "released", "retired"})
SELECTION_RULE_VERSION = "judge-lesson-tag-overlap-family-exclusion-v1"
SHA256_RE = re.compile(r"[0-9a-f]{64}\Z")
ID_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._:-]*\Z")
LESSON_ID_RE = re.compile(r"[a-z0-9][a-z0-9._-]*\Z")

_FORBIDDEN_INPUT_KEYS = frozenset(
    {
        "expected_label",
        "expected_judgment",
        "expected_decision",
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
    }
)
_LANE_DECISION_INPUT_KEYS = {
    "semantic_match": frozenset(
        {"judgment", "semantic_match_verdict", "reviewer_decision"}
    ),
    "result_relationship": frozenset(
        {
            "proposed_label",
            "relationship_decision",
            "result_classification_facts",
            "result_classification_proposed_label",
            "reviewer_decision",
        }
    ),
    "presentation": frozenset(
        {
            "presentation_review",
            "reader_decision",
            "non_exact_assessments",
            "reviewer_decision",
        }
    ),
}

_PROMOTION_CATEGORY_REQUIREMENTS = {
    "semantic_match": frozenset(
        {"matches", "mismatch", "uncertain", "corrected_target"}
    ),
    "result_relationship": frozenset({"exact", "non_exact", "premise_or_scope"}),
    "presentation": frozenset({"exact_cell", "non_exact_explanation"}),
}
SUPPLEMENT_PROMOTION_KINDS = frozenset({"supplement_relationship", "supplement_inventory"})
SUPPLEMENT_PROMOTION_DECISIONS = frozenset({"accepted", "rejected", "uncertain"})

SOURCE_ERROR_PROMOTION_COVERAGE = frozenset({
    "corrected_result_needed_present", "corrected_result_needed_absent",
    "typos_present", "typos_absent", "unresolved_scope",
})
SOURCE_ERROR_METRIC_COUNTS = frozenset({
    "assessed_cases", "unassessed_cases", "expected_unresolved",
    "prediction_unresolved", "scored_cases", "true_positive", "false_positive",
    "false_negative", "true_negative",
})

_LANE_AUTHORITIES = {
    "semantic_match": frozenset(
        {
            "semantic_adjudication",
            "approved_review_context",
            "approved_corrected_target",
            "statement_endorsement",
            "general_rule_authority",
        }
    ),
    "result_relationship": frozenset(
        {"relationship_adjudication", "general_rule_authority"}
    ),
    "presentation": frozenset({"presentation_adjudication", "general_rule_authority"}),
}


class JudgeLearningError(ValueError):
    """Raised when feedback, lessons, selection, or promotion is unsafe."""


def _now() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise JudgeLearningError(f"duplicate JSON field `{key}`")
        result[key] = value
    return result


def read_json(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(), object_pairs_hook=_unique_object)
    except (OSError, json.JSONDecodeError) as exc:
        raise JudgeLearningError(f"cannot read JSON object {path}: {exc}") from exc
    if not isinstance(value, dict):
        raise JudgeLearningError(f"expected one JSON object: {path}")
    return value


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    result: list[dict[str, Any]] = []
    # JSONL uses physical LF/CRLF boundaries. Unicode separators can occur
    # inside valid JSON strings and must not split an event.
    for line_number, line in enumerate(path.read_bytes().decode("utf-8").split("\n"), start=1):
        if not line.strip():
            continue
        try:
            row = json.loads(line, object_pairs_hook=_unique_object)
        except json.JSONDecodeError as exc:
            raise JudgeLearningError(
                f"{path}:{line_number}: invalid JSON: {exc}"
            ) from exc
        if not isinstance(row, dict):
            raise JudgeLearningError(f"{path}:{line_number}: event is not an object")
        result.append(row)
    return result


def _resolve(root: Path, path: Path) -> Path:
    return path if path.is_absolute() else root / path


def _write_json(path: Path, value: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def _write_new_json(path: Path, value: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        with path.open("x") as handle:
            handle.write(json.dumps(value, indent=2, sort_keys=True) + "\n")
    except FileExistsError as exc:
        raise JudgeLearningError(
            f"refusing to overwrite existing judge-run artifact: {path}"
        ) from exc


@contextmanager
def _exclusive_lock(path: Path):
    """Serialize append-only updates without treating a lock as evidence."""

    lock_path = path.with_name("." + path.name + ".lock")
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with lock_path.open("a+") as handle:
        fcntl.flock(handle.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(handle.fileno(), fcntl.LOCK_UN)


def _fields(
    value: object,
    *,
    required: set[str],
    optional: set[str] = frozenset(),
    label: str,
) -> Mapping[str, Any]:
    if not isinstance(value, Mapping):
        raise JudgeLearningError(f"{label} must be an object")
    missing = required - set(value)
    unknown = set(value) - required - optional
    if missing or unknown:
        detail = []
        if missing:
            detail.append("missing " + ", ".join(sorted(missing)))
        if unknown:
            detail.append("unknown " + ", ".join(sorted(unknown)))
        raise JudgeLearningError(f"{label} has " + "; ".join(detail))
    return value


def _text(value: object, label: str, *, allow_empty: bool = False) -> str:
    if (
        not isinstance(value, str)
        or value != value.strip()
        or (not allow_empty and not value)
    ):
        raise JudgeLearningError(
            f"{label} must be canonical {'text' if allow_empty else 'nonempty text'}"
        )
    return value


def _sha256(value: object, label: str, *, allow_none: bool = False) -> str | None:
    if value is None and allow_none:
        return None
    if not isinstance(value, str) or not SHA256_RE.fullmatch(value):
        raise JudgeLearningError(f"{label} must be a lowercase SHA-256 digest")
    return value


def _string_list(
    value: object,
    label: str,
    *,
    nonempty: bool = False,
) -> tuple[str, ...]:
    if not isinstance(value, list) or (nonempty and not value):
        raise JudgeLearningError(
            f"{label} must be a{' nonempty' if nonempty else ''} string list"
        )
    result = tuple(_text(item, f"{label} item") for item in value)
    if len(set(result)) != len(result):
        raise JudgeLearningError(f"{label} contains duplicates")
    return result


def _timestamp(value: object, label: str) -> str:
    text = _text(value, label)
    try:
        datetime.fromisoformat(text.replace("Z", "+00:00"))
    except ValueError as exc:
        raise JudgeLearningError(f"{label} is not an ISO timestamp") from exc
    return text


def _lane(value: object) -> str:
    lane = _text(value, "judge lane")
    if lane not in LANES:
        raise JudgeLearningError(f"unsupported judge lane `{lane}`")
    return lane


def _decision(
    value: object, label: str, *, allow_none: bool = False
) -> dict[str, Any] | None:
    if value is None and allow_none:
        return None
    if not isinstance(value, Mapping):
        raise JudgeLearningError(f"{label} must be an object")
    if not value and not allow_none:
        raise JudgeLearningError(f"{label} must not be empty")
    return dict(value)


def _scope(value: object, lane: str, feedback_kind: str) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "scope_kind",
            "paper_family",
            "paper",
            "source_item_ids",
            "source_claim_atom_ids",
            "component_ids",
            "evidence_snapshot_sha256",
            "scope_note",
        },
        label="feedback scope",
    )
    scope_kind = _text(raw["scope_kind"], "scope kind")
    if scope_kind not in {"source_component", "paper", "cross_paper"}:
        raise JudgeLearningError(f"unsupported scope kind `{scope_kind}`")
    family = _text(raw["paper_family"], "paper family")
    paper = _text(raw["paper"], "paper", allow_empty=True)
    source_items = _string_list(raw["source_item_ids"], "source item ids")
    atoms = _string_list(raw["source_claim_atom_ids"], "source claim atom ids")
    components = _string_list(raw["component_ids"], "component ids")
    evidence = _sha256(
        raw["evidence_snapshot_sha256"],
        "feedback evidence snapshot",
        allow_none=True,
    )
    note = _text(raw["scope_note"], "scope note")
    if scope_kind == "cross_paper":
        if paper or source_items or atoms or components or evidence is not None:
            raise JudgeLearningError(
                "cross-paper feedback cannot claim a paper evidence scope"
            )
    else:
        if not paper:
            raise JudgeLearningError("paper-scoped feedback must identify the paper")
    if scope_kind == "source_component" and not (source_items or atoms or components):
        raise JudgeLearningError(
            "source-component feedback needs an item, atom, or component id"
        )
    if feedback_kind == "general_rule":
        if scope_kind != "cross_paper":
            raise JudgeLearningError("general-rule feedback must use cross-paper scope")
    elif lane in {"semantic_match", "result_relationship"}:
        if scope_kind != "source_component":
            raise JudgeLearningError(f"{lane} feedback must use source-component scope")
        if not (source_items or atoms):
            raise JudgeLearningError(f"{lane} feedback needs a source item or atom id")
        if evidence is None:
            raise JudgeLearningError(
                f"{lane} feedback needs an exact evidence snapshot"
            )
    return {
        "scope_kind": scope_kind,
        "paper_family": family,
        "paper": paper,
        "source_item_ids": list(source_items),
        "source_claim_atom_ids": list(atoms),
        "component_ids": list(components),
        "evidence_snapshot_sha256": evidence,
        "scope_note": note,
    }


def _event_content(event: Mapping[str, Any]) -> dict[str, Any]:
    return {
        key: value
        for key, value in event.items()
        if key not in {"schema", "id", "recorded_at", "acceptance_credential"}
    }


def _authority(value: object, lane: str) -> dict[str, str]:
    raw = _fields(
        value,
        required={"kind", "reference", "generalization_scope"},
        label="adjudication authority",
    )
    kind = _text(raw["kind"], "adjudication authority kind")
    if kind not in _LANE_AUTHORITIES[lane]:
        raise JudgeLearningError(f"authority `{kind}` cannot govern the {lane} lane")
    reference = _text(raw["reference"], "adjudication authority reference")
    scope = _text(raw["generalization_scope"], "adjudication generalization scope")
    if scope not in {"case_only", "candidate_lesson"}:
        raise JudgeLearningError("adjudication has an unsupported generalization scope")
    return {"kind": kind, "reference": reference, "generalization_scope": scope}


def _feedback_actor(value: object) -> dict[str, str]:
    raw = _fields(value, required={"kind", "identity_assurance"}, label="feedback actor")
    _text(raw["kind"], "feedback actor kind")
    _text(raw["identity_assurance"], "feedback actor identity assurance")
    if raw["kind"] not in {"human", "agent", "unknown"}:
        raise JudgeLearningError("unsupported feedback actor kind")
    if raw["identity_assurance"] not in {
        "session_message", "retained_record_attribution", "self_declared", "unknown"
    }:
        raise JudgeLearningError("unsupported feedback actor identity assurance")
    if raw["identity_assurance"] == "session_message" and raw["kind"] != "human":
        raise JudgeLearningError("session-user attribution requires a human actor")
    return dict(raw)


def _feedback_subject_coordinate(reference: object, origin: object) -> None:
    if (reference is None) != (origin is None):
        raise JudgeLearningError("feedback needs both a record and unit coordinate, or explicit unknowns")
    if reference is None:
        return
    reference = _fields(reference, required={"path", "sha256"}, label="feedback subject record")
    path = _text(reference["path"], "feedback subject record path")
    parts = Path(path).parts
    if (Path(path).is_absolute() or ".." in parts or "\\" in path
        or any(p in {".git", ".lake", ".cache", "__pycache__", ".review_traces"} for p in parts)
        or path.endswith((".pyc", ".pyo"))):
        raise JudgeLearningError("feedback subject must be a bounded retained artifact")
    _sha256(reference["sha256"], "feedback subject record digest")
    origin = _text(origin, "feedback unit origin pointer")
    if not origin.startswith("/") or re.search(r"~(?![01])", origin):
        raise JudgeLearningError("feedback unit needs an escaped JSON pointer")


def _label_correction(value: object, feedback: Mapping[str, Any], *,
                      label_policy: Mapping[str, Any] | None = None) -> dict[str, Any]:
    raw = _fields(value, required={"prior_labels", "proposed_labels", "subject_record_ref", "unit_origin_pointer"},
                  label="label correction")
    if (feedback["lane"] not in {"result_relationship", "presentation"}
        or feedback["feedback_kind"] not in {"editorial", "judge_adjudication"}
        or feedback["scope"]["scope_kind"] == "cross_paper"):
        raise JudgeLearningError("label correction needs a scoped relationship or presentation feedback record")
    # Feedback proposes labels; the subject record's owner decides adoption
    # under its own exact policy. The feedback schema owns this vocabulary.
    labels = (set(label_policy["labels"]) if label_policy is not None else
              set(read_json(FEEDBACK_SCHEMA_PATH)["$defs"]["classificationLabels"]["items"]["enum"]))
    for field, decision in (("prior_labels", "prior_decision"), ("proposed_labels", "proposed_decision")):
        values = _string_list(raw[field], field, nonempty=True)
        if not set(values) <= labels:
            raise JudgeLearningError("label correction contains an unsupported classification label")
        if feedback[decision].get("labels") != list(values):
            raise JudgeLearningError("label correction differs from its original/proposed decision")
    if set(raw["prior_labels"]) == set(raw["proposed_labels"]):
        raise JudgeLearningError("label correction must change the classification label set")
    _feedback_subject_coordinate(raw["subject_record_ref"], raw["unit_origin_pointer"])
    return dict(raw)


def _impact_feedback(value: object, feedback: Mapping[str, Any]) -> dict[str, Any]:
    raw = _fields(value, required={"kind", "prior_grade", "proposed_grade", "subject_record_ref", "unit_origin_pointer"},
                  optional={"grade_confidence"},
                  label="impact feedback")
    if (feedback["lane"] not in {"result_relationship", "presentation"}
        or feedback["feedback_kind"] not in {"editorial", "judge_adjudication"}
        or feedback["scope"]["scope_kind"] == "cross_paper"):
        raise JudgeLearningError("impact feedback needs a scoped relationship or presentation record")
    if _text(raw["kind"], "impact feedback kind") not in {"statement", "proof", "formalization_gap"}:
        raise JudgeLearningError("unsupported impact feedback kind")
    grades = read_json(ROOT / "config/classification_impact_annotations.schema.json")["definitions"]["grade"]["enum"]
    confidence = raw.get("grade_confidence")
    if confidence not in (None, "tentative", "firm"):
        raise JudgeLearningError("impact feedback contains an unsupported grade confidence")
    for field, decision in (("prior_grade", "prior_decision"), ("proposed_grade", "proposed_decision")):
        grade = raw[field]
        if grade not in grades:
            raise JudgeLearningError("impact feedback contains an unsupported grade")
        recorded = feedback[decision].get("impact")
        expected = {"kind": raw["kind"], "grade": grade}
        if field == "proposed_grade":
            if confidence is not None:
                expected["grade_confidence"] = confidence
            elif isinstance(recorded, Mapping) and "grade_confidence" in recorded:
                expected["grade_confidence"] = None
        if recorded != expected:
            # A category change can switch from statement to gap impact, or
            # conversely. The old kind has no prior grade in the new kind.
            different_kind = (field == "prior_grade" and grade is None
                              and isinstance(recorded, Mapping)
                              and recorded.get("kind") in {"statement", "formalization_gap"}
                              and recorded.get("grade") in grades
                              and recorded.get("kind") != raw["kind"]
                              and feedback.get("label_correction") is not None
                              and feedback["prior_decision"].get("labels") != ["exact"]
                              and (feedback["prior_decision"].get("labels") == ["formalization_gap"])
                                  == (recorded.get("kind") == "formalization_gap")
                              and (feedback["proposed_decision"].get("labels") == ["formalization_gap"])
                                  == (raw["kind"] == "formalization_gap"))
            if not different_kind:
                raise JudgeLearningError("impact feedback differs from its original/proposed decision")
    if confidence is not None and raw["proposed_grade"] is None:
        raise JudgeLearningError("grade confidence requires a proposed impact grade")
    if (raw["prior_grade"] == raw["proposed_grade"] and raw["proposed_grade"] is not None
            and confidence is None):
        raise JudgeLearningError("impact feedback must change or assess the grade")
    _feedback_subject_coordinate(raw["subject_record_ref"], raw["unit_origin_pointer"])
    return dict(raw)


def _check_feedback_subject(root: Path, event: Mapping[str, Any], correction: object, *,
                            file_bytes_override: Mapping[Path, bytes | None] | None = None) -> Mapping[str, Any] | None:
    """Check retained coordinates only; no judgment adoption or mathematical credit."""
    if correction is None or correction["subject_record_ref"] is None:
        return
    reference = correction["subject_record_ref"]
    relative = Path(reference["path"])
    if any((root / Path(*relative.parts[:i])).is_symlink() for i in range(1, len(relative.parts) + 1)):
        raise JudgeLearningError("label subject must not traverse symlinks")
    path = root / relative
    if not path.resolve().is_relative_to(root.resolve()):
        raise JudgeLearningError("label subject escapes repository")
    if file_bytes_override is None:
        raw = path.read_bytes()
    else:
        raw = file_bytes_override.get(path.resolve())
        if not isinstance(raw, bytes):
            raise JudgeLearningError("label subject is absent from the frozen retained inputs")
    if hashlib.sha256(raw).hexdigest() != reference["sha256"]:
        raise JudgeLearningError("label subject record bytes changed")
    record = json.loads(raw, object_pairs_hook=_unique_object)
    if not isinstance(record, (dict, list)) or (isinstance(record, dict) and record.get("paper") != event["scope"]["paper"]):
        raise JudgeLearningError("label subject belongs to a different paper")
    unit = record
    for part in correction["unit_origin_pointer"].split("/")[1:]:
        part = part.replace("~1", "/").replace("~0", "~")
        try:
            if isinstance(unit, list):
                if not re.fullmatch(r"0|[1-9][0-9]*", part):
                    raise KeyError(part)
                unit = unit[int(part)]
            else:
                unit = unit[part]
        except (KeyError, IndexError, TypeError) as exc:
            raise JudgeLearningError("label subject unit coordinate is absent") from exc
    if not isinstance(unit, dict):
        raise JudgeLearningError("label subject coordinate must identify a judgment unit object")
    pointer_parts = correction["unit_origin_pointer"].split("/")[1:]
    if (isinstance(record, dict)
            and (record.get("projection") == "public_result_classification_v2"
                 or "public_content_sha256" in record)
            and pointer_parts and pointer_parts[0] == "components"):
        # A public component carries an accepted statement label, not an impact
        # decision. Verify its public owner and the scope actually claimed by
        # the feedback without inferring an unrecorded prior grade.
        if len(pointer_parts) != 2:
            raise JudgeLearningError("public component feedback needs one component coordinate")
        try:
            from scripts.result_classification_v2 import public_record_errors
        except ModuleNotFoundError as exc:
            if exc.name != "scripts.result_classification_v2":
                raise
            raise JudgeLearningError(
                "accepted public-component feedback requires the native public projection owner"
            ) from exc
        problems = public_record_errors(record)
        if problems:
            raise JudgeLearningError("invalid public component projection: " + "; ".join(problems))
        component_id = pointer_parts[1].replace("~1", "/").replace("~0", "~")
        scope = event["scope"]
        items = scope.get("source_item_ids", [])
        atoms = scope.get("source_claim_atom_ids", [])
        if (scope.get("component_ids") != [component_id]
                or not isinstance(items, list) or (items and set(items) != {unit["source_item_id"]})
                or not isinstance(atoms, list) or not set(atoms) <= set(unit["source_claim_atom_ids"])):
            raise JudgeLearningError("feedback scope differs from its public component")
        prior = event.get("prior_decision", {})
        if isinstance(prior, Mapping) and (
                ("labels" in prior and prior["labels"] != unit["labels"])
                or ("label" in prior and prior["label"] != unit["label"])
                or ("classification" in prior and prior["classification"] != unit["label"])):
            raise JudgeLearningError("prior label differs from its public component")
    if isinstance(record, list) and unit.get("paper") != event["scope"]["paper"]:
        raise JudgeLearningError("label subject belongs to a different paper")
    if isinstance(record, list):
        scope = event["scope"]
        if scope["source_item_ids"] and unit.get("source_item_id") not in scope["source_item_ids"]:
            raise JudgeLearningError("feedback subject belongs to a different source item")
        atoms = unit.get("source_claim_atom_ids")
        if scope["source_claim_atom_ids"] and (
            not isinstance(atoms, list) or not set(scope["source_claim_atom_ids"]).issubset(atoms)
        ):
            raise JudgeLearningError("feedback subject belongs to different source claims")
        if "comparison_id" in unit:
            if (scope.get("component_ids") != [unit["comparison_id"]]
                    or scope.get("evidence_snapshot_sha256") != reference["sha256"]):
                raise JudgeLearningError("feedback scope differs from its portable comparison")
            for name in ("prior_decision", "proposed_decision"):
                decision = event.get(name, {})
                if isinstance(decision, Mapping) and "target_id" in decision and decision["target_id"] != unit.get("target_id"):
                    raise JudgeLearningError("feedback target differs from its portable comparison")
    return unit


def _check_unresolved_assessment(root: Path, event: Mapping[str, Any]) -> None:
    prior, proposed = event.get("prior_decision", {}), event.get("proposed_decision", {})
    impact = event.get("impact_feedback")
    if (event.get("lane") != "result_relationship" or prior.get("classification") != "unresolved"
            or (isinstance(impact, Mapping) and impact.get("kind") == "proof")):
        return
    subject = impact if impact is not None else proposed
    _feedback_subject_coordinate(subject.get("subject_record_ref"), subject.get("unit_origin_pointer"))
    if subject.get("subject_record_ref") is None:
        raise JudgeLearningError("an unresolved assessment needs its retained comparison")
    if impact is not None and "subject_record_ref" in proposed and any(
            proposed.get(key) != impact.get(key) for key in ("subject_record_ref", "unit_origin_pointer")):
        raise JudgeLearningError("assessment and impact identify different comparisons")
    unit = _check_feedback_subject(root, event, subject)
    if unit is None or unit.get("proposed_classification") != "unresolved":
        raise JudgeLearningError("assessment subject is not an unresolved comparison")
    if impact is not None:
        recorded = unit.get("classification_impact", {}) if impact["kind"] == "statement" else {}
        if not isinstance(recorded, Mapping) or impact["prior_grade"] != recorded.get("grade"):
            raise JudgeLearningError("assessment prior impact differs from its comparison")


def _check_portable_confirmation(root: Path, event: Mapping[str, Any]) -> None:
    decision = event.get("proposed_decision")
    if not isinstance(decision, Mapping) or decision.get("confirmed") is not True:
        return
    ref, pointer = decision.get("subject_record_ref"), decision.get("unit_origin_pointer")
    _feedback_subject_coordinate(ref, pointer)
    if ref is None:
        raise JudgeLearningError("confirmation requires a retained comparison")
    unit = _check_feedback_subject(root, event, decision)
    prior = event.get("prior_decision", {})
    if (not isinstance(unit, Mapping) or not isinstance(prior, Mapping)
        or event.get("label_correction") is not None or event.get("impact_feedback") is not None
        or event["scope"].get("evidence_snapshot_sha256") != ref["sha256"]
        or event["scope"].get("component_ids") != [unit.get("comparison_id")]
        or prior.get("labels") != [unit.get("proposed_classification")]
        or decision.get("labels") != prior.get("labels")
        or not unit.get("target_id") or decision.get("target_id") != unit.get("target_id")
        or prior.get("target_id") != unit.get("target_id")):
        raise JudgeLearningError("confirmation differs from the retained comparison")
    label = unit["proposed_classification"]
    labels = read_json(FEEDBACK_SCHEMA_PATH)["$defs"]["classificationLabels"]["items"]["enum"]
    if label not in labels:
        raise JudgeLearningError("confirmation has an unsupported classification")
    if label != "exact":
        kind = "formalization_gap" if label == "formalization_gap" else "statement"
        impact = unit.get("gap_impact" if kind == "formalization_gap" else "classification_impact", {})
        if not isinstance(impact, Mapping) or impact.get("grade") not in (None, "very_minor", "minor", "substantive"):
            raise JudgeLearningError("confirmation has an unsupported impact grade")
        expected = {"kind": kind, "grade": impact.get("grade")}
        if prior.get("impact") != expected or decision.get("impact") != expected:
            raise JudgeLearningError("confirmation impact differs from the retained comparison")
    elif "impact" in prior or "impact" in decision:
        raise JudgeLearningError("an Exact confirmation has no impact grade")


def _check_label_subject(root: Path, event: Mapping[str, Any], *,
                         file_bytes_override: Mapping[Path, bytes | None] | None = None) -> None:
    unit = _check_feedback_subject(root, event, event.get("label_correction"), file_bytes_override=file_bytes_override)
    if not isinstance(unit, Mapping) or "comparison_id" not in unit:
        return
    prior = event["prior_decision"]
    label = unit.get("proposed_classification")
    if prior.get("labels") != [label]:
        raise JudgeLearningError("prior label differs from its portable comparison")
    if label != "exact" and "impact" in prior:
        kind = "formalization_gap" if label == "formalization_gap" else "statement"
        recorded = unit.get("gap_impact" if kind == "formalization_gap" else "classification_impact", {})
        if not isinstance(recorded, Mapping) or prior["impact"] != {"kind": kind, "grade": recorded.get("grade")}:
            raise JudgeLearningError("prior impact differs from its portable comparison")


FINDING_IMPACT = {
    "source_error_claim": ("statement", "source_impact"),
    "source_clarification": ("statement", "source_impact"),
    "source_proof_issue": ("proof", "source_impact"),
    "formalization_mismatch": ("formalization_gap", "gap_impact"),
    "unproved_obligation": ("formalization_gap", "gap_impact"),
}


def _finding_coordinates(finding: Mapping[str, Any], paper: str) -> tuple[list[str], list[str]]:
    """Return navigation IDs; exact item-clause pairs remain in the pinned finding."""
    scopes = finding.get("affected_scopes")
    if (not isinstance(scopes, list) or not scopes or any(
            not isinstance(scope, Mapping) or scope.get("paper") != paper for scope in scopes)):
        raise JudgeLearningError("finding-impact feedback requires same-paper scopes")
    items, clauses = set(), set()
    for scope in scopes:
        items.update(_string_list(scope.get("source_item_ids"), "finding source items"))
        clauses.update(_string_list(scope.get("clause_ids"), "finding clauses"))
    return sorted(items), sorted(clauses)


def _check_impact_subject(root: Path, event: Mapping[str, Any]) -> None:
    impact = event.get("impact_feedback")
    if impact is None:
        return
    unit = _check_feedback_subject(root, event, impact)
    finding_feedback = any("finding_id" in event.get(name, {})
                           for name in ("prior_decision", "proposed_decision"))
    if finding_feedback and (not isinstance(unit, Mapping) or unit.get("kind") not in FINDING_IMPACT):
        raise JudgeLearningError("finding-impact feedback requires its retained finding")
    if isinstance(unit, Mapping) and unit.get("kind") in FINDING_IMPACT:
        scope = event["scope"]
        items, clauses = _finding_coordinates(unit, scope["paper"])
        expected_kind, impact_field = FINDING_IMPACT[unit["kind"]]
        if (impact["kind"] != expected_kind
                or set(items) != set(scope["source_item_ids"])
                or set(clauses) != set(scope["source_claim_atom_ids"])
                or scope["component_ids"] != [unit.get("id")]
                or scope["evidence_snapshot_sha256"] != impact["subject_record_ref"]["sha256"]
                or any(event[name].get("finding_id") != unit.get("id")
                       for name in ("prior_decision", "proposed_decision"))):
            raise JudgeLearningError("source-impact feedback differs from its finding scope")
        recorded = unit.get(impact_field, {})
        if not isinstance(recorded, Mapping) or impact["prior_grade"] != recorded.get("grade"):
            raise JudgeLearningError("prior impact differs from its finding")
        return
    if not isinstance(unit, Mapping) or "comparison_id" not in unit:
        return
    if impact["kind"] == "proof":
        raise JudgeLearningError("proof impact needs its own retained proof finding or comparison")
    label = unit.get("proposed_classification")
    prior = event["prior_decision"]
    if label == "unresolved":
        if prior.get("classification") != "unresolved":
            raise JudgeLearningError("prior label differs from its portable comparison")
    elif prior.get("labels") != [label]:
        raise JudgeLearningError("prior label differs from its portable comparison")
    if label == "exact" and event.get("label_correction") is None:
        raise JudgeLearningError("an unchanged Exact comparison has no impact grade")
    kind = "formalization_gap" if label == "formalization_gap" else "statement"
    if (label != "unresolved" and impact["kind"] != kind
            and event.get("label_correction") is None):
        raise JudgeLearningError("impact kind differs from its unchanged portable classification")
    field = "gap_impact" if kind == "formalization_gap" else "classification_impact"
    recorded = unit.get(field, {}) if kind == impact["kind"] and label != "exact" else {}
    if not isinstance(recorded, Mapping) or impact["prior_grade"] != recorded.get("grade"):
        raise JudgeLearningError("prior impact differs from its portable comparison")


def validate_feedback_event(
    event: object,
    *,
    prior_events: Sequence[Mapping[str, Any]] = (),
    label_policy: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    if not isinstance(event, Mapping):
        raise JudgeLearningError("feedback event must be an object")
    common = {
        "schema",
        "id",
        "recorded_at",
        "acceptance_credential",
        "event_kind",
        "lane",
    }
    schema = event.get("schema")
    if schema == 2:
        common.add("actor")
    kind = str(event.get("event_kind") or "").strip()
    if kind not in EVENT_KINDS:
        raise JudgeLearningError(f"unsupported feedback event kind `{kind}`")
    extras = {
        "feedback": {
            "feedback_kind",
            "scope",
            "prior_decision",
            "proposed_decision",
            "reason",
            "evidence_refs",
            "reviewer",
            "candidate_lesson_ids",
        },
        "adjudication": {
            "subject_feedback_id",
            "disposition",
            "adjudicated_decision",
            "authority",
            "reason",
            "evidence_refs",
            "adjudicator",
            "evaluation_split",
        },
        "supersession": {
            "subject_event_id",
            "replacement_event_id",
            "reason",
            "reviewer",
        },
    }[kind]
    optional = {"label_correction", "impact_feedback"} if schema == 2 and kind == "feedback" else set()
    raw = _fields(event, required=common | extras, optional=optional, label=f"{kind} event")
    if type(schema) is not int or schema not in {1, 2} or raw["acceptance_credential"] is not False:
        raise JudgeLearningError("feedback event has wrong schema or claims acceptance")
    identifier = _text(raw["id"], "feedback event id")
    content = _event_content(raw)
    expected_id = "judge-feedback-" + digest(content)
    if identifier != expected_id:
        raise JudgeLearningError(
            "feedback event id does not bind its immutable content"
        )
    _timestamp(raw["recorded_at"], "feedback recorded_at")
    lane = _lane(raw["lane"])
    prior_index = {str(item.get("id") or ""): item for item in prior_events}
    if len(prior_index) != len(prior_events):
        raise JudgeLearningError("prior feedback events contain duplicate ids")

    normalized = dict(raw)
    if schema == 2:
        normalized["actor"] = _feedback_actor(raw["actor"])
    if kind == "feedback":
        feedback_kind = _text(raw["feedback_kind"], "feedback kind")
        if feedback_kind not in FEEDBACK_KINDS:
            raise JudgeLearningError(f"unsupported feedback kind `{feedback_kind}`")
        if lane == "semantic_match" and feedback_kind == "editorial":
            raise JudgeLearningError(
                "editorial feedback belongs in relationship or presentation, not semantic match"
            )
        normalized["scope"] = _scope(raw["scope"], lane, feedback_kind)
        normalized["prior_decision"] = _decision(
            raw["prior_decision"], "prior decision"
        )
        normalized["proposed_decision"] = _decision(
            raw["proposed_decision"], "proposed decision"
        )
        _text(raw["reason"], "feedback reason")
        _string_list(raw["evidence_refs"], "feedback evidence refs", nonempty=True)
        _text(raw["reviewer"], "feedback reviewer")
        _string_list(raw["candidate_lesson_ids"], "candidate lesson ids")
        if "label_correction" in raw:
            normalized["label_correction"] = _label_correction(raw["label_correction"], normalized,
                                                               label_policy=label_policy)
        if "impact_feedback" in raw:
            normalized["impact_feedback"] = _impact_feedback(raw["impact_feedback"], normalized)
        impact = normalized.get("impact_feedback")
        if (schema == 2 and lane == "result_relationship"
                and normalized["prior_decision"].get("classification") == "unresolved"
                and (impact is None or impact["kind"] != "proof")):
            labels = (set(label_policy["labels"]) if label_policy is not None else
                      set(read_json(FEEDBACK_SCHEMA_PATH)["$defs"]["classificationLabels"]["items"]["enum"]))
            label = normalized["proposed_decision"].get("classification")
            if label not in labels:
                raise JudgeLearningError("unresolved assessment needs a supported classification")
            if impact is not None and (label == "exact"
                    or impact["kind"] != ("formalization_gap" if label == "formalization_gap" else "statement")):
                raise JudgeLearningError("unresolved assessment impact differs from its classification")
        if "label_correction" in raw and "impact_feedback" in raw:
            if any(raw["label_correction"][key] != raw["impact_feedback"][key]
                   for key in ("subject_record_ref", "unit_origin_pointer")):
                raise JudgeLearningError("category and impact feedback must identify the same subject")
    elif kind == "adjudication":
        subject_id = _text(raw["subject_feedback_id"], "adjudication subject")
        subject = prior_index.get(subject_id)
        if subject is None or subject.get("event_kind") != "feedback":
            raise JudgeLearningError(
                "adjudication must reference an earlier feedback event"
            )
        if subject.get("lane") != lane:
            raise JudgeLearningError(
                "adjudication lane differs from its feedback event"
            )
        disposition = _text(raw["disposition"], "adjudication disposition")
        if disposition not in {"accepted", "pending", "rejected"}:
            raise JudgeLearningError(
                f"unsupported adjudication disposition `{disposition}`"
            )
        decision = _decision(
            raw["adjudicated_decision"],
            "adjudicated decision",
            allow_none=disposition != "accepted",
        )
        if disposition == "accepted" and not decision:
            raise JudgeLearningError(
                "accepted adjudication requires a nonempty decision"
            )
        normalized["authority"] = _authority(raw["authority"], lane)
        _text(raw["reason"], "adjudication reason")
        _string_list(raw["evidence_refs"], "adjudication evidence refs", nonempty=True)
        _text(raw["adjudicator"], "adjudicator")
        split = _text(raw["evaluation_split"], "adjudication evaluation split")
        if split not in {"not_evaluation", *LESSON_SPLITS}:
            raise JudgeLearningError(
                "held-out/evaluation answers cannot enter the learning ledger"
            )
    else:
        subject_id = _text(raw["subject_event_id"], "superseded event")
        replacement_id = _text(raw["replacement_event_id"], "replacement event")
        if subject_id == replacement_id:
            raise JudgeLearningError("an event cannot supersede itself")
        subject = prior_index.get(subject_id)
        replacement = prior_index.get(replacement_id)
        if subject is None or replacement is None:
            raise JudgeLearningError("supersession must reference two earlier events")
        if subject.get("lane") != lane or replacement.get("lane") != lane:
            raise JudgeLearningError("supersession cannot cross judge lanes")
        if subject.get("event_kind") != replacement.get("event_kind"):
            raise JudgeLearningError(
                "supersession replacement must have the same event kind"
            )
        superseded_ids = {
            str(prior.get("subject_event_id"))
            for prior in prior_events
            if prior.get("event_kind") == "supersession"
        }
        if replacement_id in superseded_ids:
            raise JudgeLearningError("supersession replacement is itself superseded")
        for prior in prior_events:
            if (
                prior.get("event_kind") == "supersession"
                and prior.get("subject_event_id") == subject_id
            ):
                raise JudgeLearningError(
                    "feedback event already has a superseding event"
                )
        _text(raw["reason"], "supersession reason")
        _text(raw["reviewer"], "supersession reviewer")
    return normalized


def validate_feedback_log(
    events: Sequence[Mapping[str, Any]],
    *, label_policy: Mapping[str, Any] | None = None,
) -> dict[str, dict[str, Any]]:
    validated: list[dict[str, Any]] = []
    seen: set[str] = set()
    for event in events:
        normalized = validate_feedback_event(event, prior_events=validated, label_policy=label_policy)
        if normalized["id"] in seen:
            raise JudgeLearningError("feedback log contains duplicate event ids")
        seen.add(normalized["id"])
        validated.append(normalized)
    return {event["id"]: event for event in validated}


def feedback_analysis_state(events: Sequence[Mapping[str, Any]], *,
                            label_policy: Mapping[str, Any] | None = None) -> dict[str, Any]:
    """Native immutable event links; no label adoption or reviewer inference."""
    index = validate_feedback_log(events, label_policy=label_policy)
    superseded = {event["subject_event_id"] for event in index.values()
                  if event["event_kind"] == "supersession"}
    adjudications = {}
    for event in index.values():
        if event["event_kind"] == "adjudication":
            adjudications.setdefault(event["subject_feedback_id"], []).append(event)
    return {"events": index, "superseded_ids": superseded,
            "adjudications_by_feedback": adjudications}


def append_feedback_event(
    root: Path,
    entry: Mapping[str, Any],
    *,
    event_kind: str,
    log_path: Path = DEFAULT_FEEDBACK_LOG,
    subject_guard: Mapping[str, Any] | None = None,
    evidence_guard: Sequence[str] = (),
) -> str:
    if event_kind not in EVENT_KINDS:
        raise JudgeLearningError(f"unsupported event kind `{event_kind}`")
    path = _resolve(root, log_path)
    raw = dict(entry)
    if set(raw) & {
        "schema",
        "id",
        "recorded_at",
        "acceptance_credential",
        "event_kind",
    }:
        raise JudgeLearningError("entry must omit system-owned feedback fields")
    content = {"event_kind": event_kind, **raw}
    identifier = "judge-feedback-" + digest(content)
    with _exclusive_lock(path):
        for reference in evidence_guard:
            if reference not in content.get("evidence_refs", ()):
                raise JudgeLearningError("guarded evidence is not in the feedback event")
            relative, separator, expected = reference.rpartition("#sha256=")
            evidence_path = (root / relative).resolve()
            if (not separator or Path(relative).is_absolute() or not evidence_path.is_relative_to(root.resolve())
                    or hashlib.sha256(evidence_path.read_bytes()).hexdigest() != _sha256(expected, "evidence digest")):
                raise JudgeLearningError("feedback snapshot bytes changed")
        prior = read_jsonl(path)
        validate_feedback_log(prior)
        event = {
            "schema": 2 if "actor" in content else 1,
            "id": identifier,
            "recorded_at": _now(),
            "acceptance_credential": False,
            **content,
        }
        if subject_guard is not None:
            _check_feedback_subject(root, event, subject_guard)
        _check_portable_confirmation(root, event)
        if any(existing.get("id") == identifier for existing in prior):
            if event_kind == "feedback":
                validate_feedback_event(event, prior_events=prior)
                _check_unresolved_assessment(root, event)
                _check_label_subject(root, event)
                _check_impact_subject(root, event)
            return identifier
        validate_feedback_event(event, prior_events=prior)
        _check_unresolved_assessment(root, event)
        _check_label_subject(root, event)
        _check_impact_subject(root, event)
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("a") as handle:
            handle.write(json.dumps(event, sort_keys=True) + "\n")
    return identifier


def portable_comparison_feedback(root: Path, comparison_path: Path, comparison_id: str, *,
                                 expected_sha256: str, reviewer: str, reason: str, paper_family: str,
                                 new_label: str | None = None, new_grade: str | None = None,
                                 grade_confidence: str | None = None,
                                 evidence_refs: Sequence[str] = (), confirm: bool = False) -> dict:
    """Prepare ordinary human feedback from one retained portable comparison.

    The expected digest is supplied by the reviewer-facing caller, not inferred
    after the decision. Appending still goes through the existing feedback owner.
    """
    path = comparison_path.as_posix()
    _feedback_subject_coordinate({"path": path, "sha256": expected_sha256}, "/0")
    subject = (root / comparison_path).resolve()
    if not subject.is_relative_to(root.resolve()):
        raise JudgeLearningError("feedback subject escapes repository")
    raw = subject.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected_sha256:
        raise JudgeLearningError("reviewed comparison bytes changed")
    rows = json.loads(raw, object_pairs_hook=_unique_object)
    if not isinstance(rows, list):
        raise JudgeLearningError("portable comparisons must be a list")
    matches = [(i, row) for i, row in enumerate(rows)
               if isinstance(row, dict) and row.get("comparison_id") == comparison_id]
    if len(matches) != 1:
        raise JudgeLearningError("comparison ID must identify exactly one comparison")
    index, row = matches[0]
    prior = row.get("proposed_classification")
    target_id = _text(row.get("target_id"), "portable comparison target id")
    labels = set(read_json(FEEDBACK_SCHEMA_PATH)["$defs"]["classificationLabels"]["items"]["enum"])
    if prior not in labels | {"unresolved"} or (new_label is not None and new_label not in labels):
        raise JudgeLearningError("a correction requires a supported existing and proposed label")
    if prior == "unresolved" and (new_label is None or confirm):
        raise JudgeLearningError("an unresolved comparison needs a proposed classification")
    proposed = prior if new_label is None else new_label
    if grade_confidence not in (None, "tentative", "firm"):
        raise JudgeLearningError("unsupported grade confidence")
    if (new_grade is not None or grade_confidence is not None) and proposed == "exact":
        raise JudgeLearningError("an Exact classification has no impact grade")
    if confirm and (new_label is not None or new_grade is not None or grade_confidence is not None):
        raise JudgeLearningError("confirmation cannot include a changed label, grade or grade confidence")
    if proposed == prior and new_grade is None and grade_confidence is None and not confirm:
        raise JudgeLearningError("supply a changed label, impact grade or grade confidence")
    ref = {"path": path, "sha256": expected_sha256}
    coordinate = f"/{index}"
    entry = {
        "actor": {"kind": "human", "identity_assurance": "self_declared"},
        "reviewer": reviewer, "reason": reason, "lane": "result_relationship",
        "feedback_kind": "judge_adjudication", "candidate_lesson_ids": [],
        "evidence_refs": [f"{path}#{coordinate}", *evidence_refs],
        "scope": {"paper": row["paper"], "paper_family": paper_family,
                  "scope_kind": "source_component", "source_item_ids": [row["source_item_id"]],
                  "source_claim_atom_ids": row["source_claim_atom_ids"],
                  "component_ids": [comparison_id], "evidence_snapshot_sha256": expected_sha256,
                  "scope_note": "Human feedback on a retained portable source-to-target comparison."},
        "prior_decision": {"labels": [prior], "target_id": target_id},
        "proposed_decision": {"labels": [proposed], "target_id": target_id},
    }
    if prior not in {"exact", "unresolved"}:
        kind = "formalization_gap" if prior == "formalization_gap" else "statement"
        impact = row.get("gap_impact" if kind == "formalization_gap" else "classification_impact", {})
        grade = impact.get("grade")
        if grade not in (None, "very_minor", "minor", "substantive"):
            raise JudgeLearningError("unsupported existing impact grade")
        entry["prior_decision"]["impact"] = {"kind": kind, "grade": grade}
    if prior == "unresolved":
        entry["prior_decision"] = {"classification": "unresolved", "target_id": target_id}
        entry["proposed_decision"] = {"classification": proposed, "target_id": target_id,
                                      "subject_record_ref": ref, "unit_origin_pointer": coordinate}
    if confirm:
        entry["proposed_decision"]["confirmed"] = True
        entry["proposed_decision"]["subject_record_ref"] = ref
        entry["proposed_decision"]["unit_origin_pointer"] = coordinate
        if prior != "exact":
            entry["proposed_decision"]["impact"] = dict(entry["prior_decision"]["impact"])
    if proposed != prior and prior != "unresolved":
        entry["label_correction"] = {"prior_labels": [prior], "proposed_labels": [proposed],
                                     "subject_record_ref": ref, "unit_origin_pointer": coordinate}
    if new_grade is not None or grade_confidence is not None:
        kind = "formalization_gap" if proposed == "formalization_gap" else "statement"
        prior_kind = "formalization_gap" if prior == "formalization_gap" else "statement"
        impact = row.get("gap_impact" if kind == "formalization_gap" else "classification_impact", {})
        prior_grade = impact.get("grade") if kind == prior_kind else None
        if new_grade == "unassessed":
            if grade_confidence is not None:
                raise JudgeLearningError("an unassessed grade cannot have grade confidence")
            new_grade = None
        elif new_grade is None:
            if prior in {"exact", "unresolved"} or prior_grade is None:
                raise JudgeLearningError("grade confidence requires an existing or proposed impact grade")
            new_grade = prior_grade
        entry["prior_decision"].setdefault("impact", {"kind": kind, "grade": prior_grade})
        entry["proposed_decision"]["impact"] = {"kind": kind, "grade": new_grade}
        entry["impact_feedback"] = {"kind": kind, "prior_grade": prior_grade, "proposed_grade": new_grade,
                                    "subject_record_ref": ref, "unit_origin_pointer": coordinate}
        if grade_confidence is not None:
            entry["impact_feedback"]["grade_confidence"] = grade_confidence
            entry["proposed_decision"]["impact"]["grade_confidence"] = grade_confidence
    return entry


def finding_impact_feedback(root: Path, intake_path: Path, finding_id: str, *,
                                   expected_sha256: str, reviewer: str, reason: str, paper_family: str,
                                   new_grade: str | None = None, grade_confidence: str | None = None,
                                   evidence_refs: Sequence[str] = ()) -> dict:
    """Prepare an impact assessment of a retained source or formalization finding."""
    path = intake_path.as_posix()
    ref = {"path": path, "sha256": expected_sha256}
    _feedback_subject_coordinate(ref, "/findings/0")
    subject = (root / intake_path).resolve()
    if not subject.is_relative_to(root.resolve()):
        raise JudgeLearningError("feedback subject escapes repository")
    raw = subject.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected_sha256:
        raise JudgeLearningError("reviewed finding bytes changed")
    intake = json.loads(raw, object_pairs_hook=_unique_object)
    if not isinstance(intake, dict) or not isinstance(intake.get("findings"), list):
        raise JudgeLearningError("source impact needs an intake finding record")
    matches = [(i, row) for i, row in enumerate(intake["findings"])
               if isinstance(row, dict) and row.get("id") == finding_id]
    if len(matches) != 1 or matches[0][1].get("kind") not in FINDING_IMPACT:
        raise JudgeLearningError("finding ID must identify one supported finding")
    index, finding = matches[0]
    paper = _text(intake.get("paper"), "finding paper")
    items, clauses = _finding_coordinates(finding, paper)
    impact_kind, impact_field = FINDING_IMPACT[finding["kind"]]
    existing = finding.get(impact_field, {})
    if not isinstance(existing, Mapping):
        raise JudgeLearningError("finding has malformed impact")
    prior = existing.get("grade")
    if grade_confidence not in (None, "tentative", "firm"):
        raise JudgeLearningError("unsupported grade confidence")
    unassessed = new_grade == "unassessed"
    if unassessed:
        if grade_confidence is not None:
            raise JudgeLearningError("an unassessed grade cannot have grade confidence")
        new_grade = None
    elif new_grade is None and grade_confidence is not None:
        new_grade = prior
    if (prior not in (None, "very_minor", "minor", "substantive")
            or new_grade not in (None, "very_minor", "minor", "substantive")
            or (new_grade is None and not unassessed)
            or (prior == new_grade and grade_confidence is None and not unassessed)):
        raise JudgeLearningError("source-impact feedback requires a changed or newly assessed grade")
    coordinate = f"/findings/{index}"
    entry = {
        "actor": {"kind": "human", "identity_assurance": "self_declared"},
        "reviewer": reviewer, "reason": reason, "lane": "result_relationship",
        "feedback_kind": "judge_adjudication", "candidate_lesson_ids": [],
        "evidence_refs": [f"{path}#{coordinate}", *evidence_refs],
        "scope": {"paper": paper, "paper_family": paper_family,
                  "scope_kind": "source_component", "source_item_ids": items,
                  "source_claim_atom_ids": clauses, "component_ids": [finding_id],
                  "evidence_snapshot_sha256": expected_sha256,
                  "scope_note": "Human impact feedback on a retained source finding; exact item-clause pairs are in the pinned finding."},
        "prior_decision": {"finding_id": finding_id, "impact": {"kind": impact_kind, "grade": prior}},
        "proposed_decision": {"finding_id": finding_id, "impact": {"kind": impact_kind, "grade": new_grade}},
        "impact_feedback": {"kind": impact_kind, "prior_grade": prior, "proposed_grade": new_grade,
                            "subject_record_ref": ref, "unit_origin_pointer": coordinate},
    }
    if grade_confidence is not None:
        entry["impact_feedback"]["grade_confidence"] = grade_confidence
        entry["proposed_decision"]["impact"]["grade_confidence"] = grade_confidence
    return entry


def _feedback_root_disjoint(root: Path, partner: Path) -> bool:
    return all(not root.is_relative_to(tree) and not tree.is_relative_to(root)
               for tree in (partner, ROOT.resolve()))


def _portable_snapshot_binding(comparison_raw: bytes, source_raw: bytes,
                               target_raw: bytes, bindings_raw: bytes,
                               preamble_raw: bytes | None = None,
                               comparison_id: str | None = None,
                               intake_raw: bytes | None = None) -> None:
    """Check retained portable links and the exact shown target bytes, not a judgment."""
    from scripts.validate_portable_classification import MISSING, parse_json, validate

    try:
        comparisons, bindings = parse_json(comparison_raw), parse_json(bindings_raw)
        intake = parse_json(intake_raw) if intake_raw is not None else MISSING
        problems = validate(source_raw, bindings, comparisons, intake)
    except (ValueError, UnicodeDecodeError) as exc:
        raise JudgeLearningError(f"invalid portable snapshot inputs: {exc}") from exc
    if problems:
        raise JudgeLearningError("invalid portable snapshot links: " + "; ".join(problems[:5]))
    selected = [row for row in comparisons if comparison_id is None or row["comparison_id"] == comparison_id]
    if comparison_id is not None and len(selected) != 1:
        raise JudgeLearningError("comparison ID must identify exactly one comparison")
    target_sha = hashlib.sha256(target_raw).hexdigest()
    preamble_sha = hashlib.sha256(preamble_raw).hexdigest() if preamble_raw is not None else None
    if not any(
        binding["paper"] == row["paper"]
        and binding["source_item_id"] == row["source_item_id"]
        and binding["target_id"] == row["target_id"]
        and set(row["source_claim_atom_ids"]) <= set(binding["source_claim_atom_ids"])
        and binding["target_sha256"] == target_sha
        and binding.get("preamble_sha256") == preamble_sha
        for row in selected for binding in bindings
    ):
        raise JudgeLearningError("shown target or preamble bytes do not match the selected comparison binding")


def snapshot_portable_feedback(root: Path, partner: Path, comparison: Path,
                               source: Path, target: Path, *,
                               bindings: Path | None = None,
                               preamble: Path | None = None,
                               intake: Path | None = None) -> dict[str, str]:
    """Retain exactly the files a human will see, outside the partner checkout."""
    root, partner = root.resolve(), partner.resolve()
    if not partner.is_dir() or not _feedback_root_disjoint(root, partner):
        raise JudgeLearningError("feedback root must be outside both checkouts")
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    if root.stat().st_mode & 0o077:
        raise JudgeLearningError("feedback root must restrict group and other access")

    def retain(raw: bytes, directory: str) -> dict[str, str]:
        sha = hashlib.sha256(raw).hexdigest()
        relative = Path(directory) / (sha + ".json" if directory != "context" else sha)
        path = root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.resolve().is_relative_to(root):
            raise JudgeLearningError("feedback snapshot escapes private root")
        try:
            with path.open("xb") as output:
                output.write(raw)
        except FileExistsError:
            if path.read_bytes() != raw:
                raise JudgeLearningError("retained bytes disagree with their digest")
        return {"path": relative.as_posix(), "sha256": sha}

    comparison_raw, source_raw, target_raw = (path.read_bytes() for path in (comparison, source, target))
    bindings_raw = bindings.read_bytes() if bindings is not None else None
    preamble_raw = preamble.read_bytes() if preamble is not None else None
    intake_raw = intake.read_bytes() if intake is not None else None
    if intake_raw is not None and bindings_raw is None:
        raise JudgeLearningError("an intake snapshot requires target bindings")
    if bindings_raw is not None:
        _portable_snapshot_binding(comparison_raw, source_raw, target_raw, bindings_raw,
                                   preamble_raw, intake_raw=intake_raw)
    payload = {"comparison": retain(comparison_raw, "subjects"),
               "source": retain(source_raw, "context"),
               "target": retain(target_raw, "context")}
    if bindings_raw is not None:
        payload["bindings"] = retain(bindings_raw, "context")
    if preamble_raw is not None:
        payload["preamble"] = retain(preamble_raw, "context")
    if intake_raw is not None:
        payload["intake"] = retain(intake_raw, "context")
    return retain((json.dumps(payload, sort_keys=True, indent=2) + "\n").encode(), "snapshots")


def portable_feedback_from_snapshot(root: Path, snapshot: Path, snapshot_sha256: str,
                                    comparison_id: str | None, *, finding_id: str | None = None, **kwargs) -> dict:
    """Use the existing feedback owner after verifying the pre-review snapshot."""
    root = root.resolve()
    def checked(ref):
        reference = _fields(ref, required={"path", "sha256"}, label="feedback snapshot reference")
        relative = Path(_text(reference["path"], "snapshot path"))
        path = (root / relative).resolve()
        if relative.is_absolute() or not path.is_relative_to(root):
            raise JudgeLearningError("feedback snapshot escapes private root")
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != _sha256(reference["sha256"], "snapshot digest"):
            raise JudgeLearningError("feedback snapshot bytes changed")
        return reference, raw

    receipt, raw = checked({"path": snapshot.as_posix(), "sha256": snapshot_sha256})
    data = json.loads(raw, object_pairs_hook=_unique_object)
    data = _fields(data, required={"comparison", "source", "target"}, optional={"bindings", "preamble", "intake"}, label="feedback snapshot")
    (comparison, comparison_raw), (source, source_raw), (target, target_raw) = (
        checked(data[key]) for key in ("comparison", "source", "target"))
    evidence = [f"{ref['path']}#sha256={ref['sha256']}" for ref in (receipt, source, target)]
    preamble_raw = None
    if "preamble" in data:
        preamble, preamble_raw = checked(data["preamble"])
        evidence.append(f"{preamble['path']}#sha256={preamble['sha256']}")
    intake_raw = None
    if "intake" in data:
        if "bindings" not in data:
            raise JudgeLearningError("an intake snapshot requires target bindings")
        intake, intake_raw = checked(data["intake"])
        evidence.append(f"{intake['path']}#sha256={intake['sha256']}")
    if "bindings" in data:
        if finding_id is not None:
            raise JudgeLearningError("portable target bindings cannot bind a standalone finding")
        binding, bindings_raw = checked(data["bindings"])
        _portable_snapshot_binding(comparison_raw, source_raw, target_raw, bindings_raw,
                                   preamble_raw, comparison_id, intake_raw)
        evidence.append(f"{binding['path']}#sha256={binding['sha256']}")
    if finding_id is not None:
        if comparison_id is not None or kwargs.pop("new_label", None) is not None or kwargs.pop("confirm", False):
            raise JudgeLearningError("finding feedback only assesses its own impact")
        entry = finding_impact_feedback(root, Path(comparison["path"]), finding_id,
                                        expected_sha256=comparison["sha256"], evidence_refs=evidence, **kwargs)
    else:
        entry = portable_comparison_feedback(root, Path(comparison["path"]), comparison_id,
                                             expected_sha256=comparison["sha256"], evidence_refs=evidence, **kwargs)
    entry["scope"]["scope_note"] += (
        " Shown source, target and any bound preamble bytes match the portable bindings; human exposure and mathematical correctness are not verified."
        if "bindings" in data else
        " Correspondence of the retained source and target context to the selected subject has not been verified."
    )
    return entry


def _answer_value_present(value: object) -> bool:
    return value not in (None, "", [], {})


def assert_input_only(
    value: object,
    *,
    lane: str | None = None,
    label: str = "judge-visible input",
) -> None:
    """Reject obvious answer/gold leakage without interpreting mathematical fields."""

    decision_keys = (
        _LANE_DECISION_INPUT_KEYS[_lane(lane)] if lane is not None else frozenset()
    )
    if isinstance(value, Mapping):
        for raw_key, child in value.items():
            key = str(raw_key).strip().lower()
            if key in _FORBIDDEN_INPUT_KEYS or key.startswith(("expected_", "gold_")):
                raise JudgeLearningError(
                    f"{label} contains forbidden answer field `{raw_key}`"
                )
            if key in decision_keys and _answer_value_present(child):
                raise JudgeLearningError(
                    f"{label} contains a filled decision field `{raw_key}`"
                )
            assert_input_only(child, lane=lane, label=label)
    elif isinstance(value, list):
        for child in value:
            assert_input_only(child, lane=lane, label=label)


def lesson_ref(lesson: Mapping[str, Any]) -> str:
    return f"{lesson['id']}@{lesson['version']}"


def _retained_example_json(root: Path, value: object, label: str) -> dict[str, Any]:
    from scripts import audit_learning_observations as retention

    pin = _fields(value, required={"path", "sha256"}, label=label)
    try:
        path = retention.retained_path(root, _text(pin["path"], label))
        content = path.read_bytes()
        if hashlib.sha256(content).hexdigest() != _sha256(pin["sha256"], label):
            raise JudgeLearningError(f"stale {label}")
        result = json.loads(content, object_pairs_hook=_unique_object)
    except (OSError, ValueError) as exc:
        raise JudgeLearningError(f"invalid {label}: {exc}") from exc
    if not isinstance(result, dict):
        raise JudgeLearningError(f"{label} must reference a JSON object")
    return result


def validate_candidate_source_error_example(
    value: object, *, repository_root: Path = ROOT
) -> dict[str, Any]:
    """Bind a candidate example to retained input and native development gold.

    Case adjudication supports the example's recorded answer, not a generalized
    lesson or production release. Reuse the evaluation/native owners instead of
    translating source-error categories into report labels or acquiring Lean.
    """
    from scripts import audit_learning_observations as retention
    from scripts import judge_evaluation as evaluation

    raw = _fields(
        value,
        required={
            "schema", "artifact_kind", "acceptance_credential", "judgment_kind",
            "id", "case_id", "input_set_ref", "gold_set_ref", "reason", "state",
        },
        label="candidate source-error example",
    )
    if (
        type(raw["schema"]) is not int or raw["schema"] != 1
        or raw["artifact_kind"] != "judge_learning_candidate_example"
        or raw["acceptance_credential"] is not False
        or raw["judgment_kind"] != "source_error_review"
        or raw["state"] != "candidate"
    ):
        raise JudgeLearningError("example must be a non-accepting source-error candidate")
    identifier = _text(raw["id"], "candidate example id")
    if not LESSON_ID_RE.fullmatch(identifier):
        raise JudgeLearningError("candidate example needs a stable lowercase id")
    case_id = _text(raw["case_id"], "candidate example case id")
    _text(raw["reason"], "candidate example reason")
    retained = []

    def load(field):
        pin = _fields(raw[field], required={"path", "sha256"}, label=field)
        path = retention.retained_path(repository_root, _text(pin["path"], field))
        content = path.read_bytes()
        if hashlib.sha256(content).hexdigest() != _sha256(pin["sha256"], field):
            raise JudgeLearningError(f"stale candidate example {field}")
        retained.append((path, content))
        result = json.loads(content, object_pairs_hook=_unique_object)
        if not isinstance(result, dict):
            raise JudgeLearningError(f"{field} must reference a JSON object")
        return result

    try:
        input_set = load("input_set_ref")
        gold_set = load("gold_set_ref")
        inputs = evaluation.validate_inputs(input_set)
        gold = evaluation.validate_gold(
            gold_set, inputs=inputs, corpus_id=input_set["corpus_id"],
            input_set_sha256=input_set["input_set_sha256"],
        )
        if case_id not in inputs:
            raise JudgeLearningError("candidate example names an unknown input case")
        case, answer = inputs[case_id], gold[case_id]
        if case.get("judgment_kind") != "source_error_review":
            raise JudgeLearningError("candidate example input has another judgment kind")
        if case["split"] not in LESSON_SPLITS or answer["exposure_state"] != "known":
            raise JudgeLearningError("candidate examples must use known development/regression cases")
        if gold_set["schema"] != 3 or answer["review_state"] != "accepted":
            raise JudgeLearningError("candidate example needs accepted native-linked gold")
        source = evaluation._source_error_binding(case, repository_root)
        binding = evaluation._source_error_gold_binding(case, answer, source, repository_root)
        if evaluation._source_error_binding(case, repository_root) != source or (
            evaluation._source_error_gold_binding(case, answer, source, repository_root) != binding
        ) or any(path.read_bytes() != content for path, content in retained):
            raise JudgeLearningError("candidate example material changed during validation")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise JudgeLearningError(f"invalid candidate source-error example: {exc}") from exc
    return {
        "schema": 1, "artifact_kind": "judge_learning_candidate_example_binding",
        "acceptance_credential": False, "id": identifier, "state": "candidate",
        "judgment_kind": "source_error_review", "case_id": case_id,
        "input_set_ref": dict(raw["input_set_ref"]), "gold_set_ref": dict(raw["gold_set_ref"]),
        "input_set_sha256": input_set["input_set_sha256"],
        "gold_set_sha256": gold_set["gold_set_sha256"],
        "input_sha256": case["input_sha256"], "gold_sha256": answer["gold_sha256"],
        "paper_family": case["paper_family"], "split": case["split"],
        "source_map_ref": dict(source["materials"]["source_input"]["source_map_ref"]),
        "source_item_id": binding["source_item_id"],
        "assessed_categories": sorted(source["materials"]["assessed_categories"]),
        "native_review_ref": binding["gold_source_error_review_ref"],
        "unit_origin_pointer": binding["unit_origin_pointer"],
        "native_review_identity_sha256": binding["native_review_identity_sha256"],
        "category_outcomes": binding["category_outcomes"],
        "decision": answer["expected_output"]["decision"],
        "uncertainty": answer["expected_output"]["uncertainty"],
        "generalization_authorized": False, "production_acceptance": False,
    }


def _validate_lesson_example(value: object, label: str, *, lane: str) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "id",
            "paper_family",
            "split",
            "input",
            "reviewed_decision",
            "reason",
            "evidence_refs",
        },
        label=label,
    )
    identifier = _text(raw["id"], f"{label} id")
    family = _text(raw["paper_family"], f"{label} paper family")
    split = _text(raw["split"], f"{label} split")
    if split not in LESSON_SPLITS:
        raise JudgeLearningError(f"{label} is held out or has an unsupported split")
    if not isinstance(raw["input"], Mapping) or not raw["input"]:
        raise JudgeLearningError(f"{label} input must be a nonempty object")
    assert_input_only(raw["input"], lane=lane, label=f"{label} input")
    decision = _decision(raw["reviewed_decision"], f"{label} reviewed decision")
    _text(raw["reason"], f"{label} reason")
    _string_list(raw["evidence_refs"], f"{label} evidence refs", nonempty=True)
    return {
        "id": identifier,
        "paper_family": family,
        "split": split,
        "input": dict(raw["input"]),
        "reviewed_decision": decision,
        "reason": str(raw["reason"]).strip(),
        "evidence_refs": list(raw["evidence_refs"]),
    }


def _source_lesson_example(value: object, label: str, root: Path) -> dict[str, Any]:
    raw = _fields(value, required={"id", "paper_family", "split", "reason", "candidate_example_ref"}, label=label)
    _text(raw["reason"], f"{label} reason")
    candidate = _retained_example_json(root, raw["candidate_example_ref"], f"{label} candidate reference")
    binding = validate_candidate_source_error_example(candidate, repository_root=root)
    for field in ("id", "paper_family", "split"):
        if raw[field] != binding[field]:
            raise JudgeLearningError(f"{label} {field} differs from its native candidate")
    return binding


def validate_lesson(
    value: object,
    *,
    feedback_events: Mapping[str, Mapping[str, Any]] | None = None,
    require_current_sources: bool = True,
    repository_root: Path = ROOT,
) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "schema",
            "id",
            "version",
            "lane",
            "title",
            "rule",
            "applicability_tags",
            "exclusion_tags",
            "exclusion_rule",
            "source_feedback_ids",
            "adjudication_event_ids",
            "positive_examples",
            "negative_examples",
            "state",
            "privacy",
        },
        optional={"judgment_kind"},
        label="judge lesson",
    )
    if (
        type(raw["schema"]) is not int or raw["schema"] not in {1, 2}
        or raw["state"] != "adjudicated"
        or raw["privacy"] != "private"
    ):
        raise JudgeLearningError("lesson must be private, adjudicated, and schema 1 or 2")
    source_only = raw["schema"] == 2
    if (source_only and (raw.get("judgment_kind") != "source_error_review" or raw["lane"] != "result_relationship")) or (
        not source_only and "judgment_kind" in raw
    ):
        raise JudgeLearningError("schema-2 lessons govern source_error_review; legacy lessons keep their original kind")
    identifier = _text(raw["id"], "lesson id")
    if not LESSON_ID_RE.fullmatch(identifier):
        raise JudgeLearningError("lesson id is not stable lowercase identifier text")
    if type(raw["version"]) is not int or raw["version"] < 1:
        raise JudgeLearningError("lesson version must be a positive integer")
    lane = _lane(raw["lane"])
    _text(raw["title"], "lesson title")
    _text(raw["rule"], "lesson rule")
    include_tags = _string_list(
        raw["applicability_tags"], "lesson applicability tags", nonempty=True
    )
    exclude_tags = _string_list(raw["exclusion_tags"], "lesson exclusion tags")
    if set(include_tags) & set(exclude_tags):
        raise JudgeLearningError(
            "lesson cannot include and exclude the same applicability tag"
        )
    _text(raw["exclusion_rule"], "lesson exclusion rule")
    source_ids = _string_list(
        raw["source_feedback_ids"], "lesson source feedback ids", nonempty=True
    )
    adjudication_ids = _string_list(
        raw["adjudication_event_ids"], "lesson adjudication event ids", nonempty=True
    )
    if not isinstance(raw["positive_examples"], list) or not raw["positive_examples"]:
        raise JudgeLearningError("lesson needs a positive example")
    if not isinstance(raw["negative_examples"], list) or not raw["negative_examples"]:
        raise JudgeLearningError("lesson needs a neighboring negative example")
    positives = [
        _source_lesson_example(example, f"lesson positive example {index}", repository_root) if source_only else
        _validate_lesson_example(example, f"lesson positive example {index}", lane=lane)
        for index, example in enumerate(raw["positive_examples"])
    ]
    negatives = [
        _source_lesson_example(example, f"lesson negative example {index}", repository_root) if source_only else
        _validate_lesson_example(example, f"lesson negative example {index}", lane=lane)
        for index, example in enumerate(raw["negative_examples"])
    ]
    example_ids = [example["id"] for example in positives + negatives]
    if len(set(example_ids)) != len(example_ids):
        raise JudgeLearningError("lesson example ids must be unique")
    if source_only:
        cases = [(example["input_set_sha256"], example["case_id"]) for example in positives + negatives]
        if len(set(cases)) != len(cases):
            raise JudgeLearningError("source-only lesson repeats a native case across its examples")

    if feedback_events is not None:
        example_families = {example["paper_family"] for example in positives + negatives}
        superseded = {
            str(event.get("subject_event_id"))
            for event in feedback_events.values()
            if event.get("event_kind") == "supersession"
        }
        for source_id in source_ids:
            event = feedback_events.get(source_id)
            if event is None or event.get("event_kind") != "feedback":
                raise JudgeLearningError(f"lesson cites unknown feedback `{source_id}`")
            if event.get("lane") != lane:
                raise JudgeLearningError("lesson cites feedback from another lane")
            scope = event.get("scope", {})
            if scope.get("scope_kind") != "cross_paper" and scope.get("paper_family") not in example_families:
                raise JudgeLearningError("lesson examples must include each case-scoped feedback family")
            if source_only and (event.get("feedback_kind") != "general_rule" or event.get("proposed_decision") != {
                "judgment_kind": "source_error_review", "rule": raw["rule"],
            }):
                raise JudgeLearningError("source-only lesson needs explicit kind-bound general-rule feedback")
            if require_current_sources and source_id in superseded:
                raise JudgeLearningError(
                    "lesson cites wrong-lane or superseded feedback"
                )
        cited_adjudications: dict[str, str] = {}
        for adjudication_id in adjudication_ids:
            event = feedback_events.get(adjudication_id)
            if event is None or event.get("event_kind") != "adjudication":
                raise JudgeLearningError(
                    f"lesson cites unknown adjudication `{adjudication_id}`"
                )
            if event.get("lane") != lane or event.get("disposition") != "accepted":
                raise JudgeLearningError(
                    "lesson needs current accepted adjudication events"
                )
            if require_current_sources and adjudication_id in superseded:
                raise JudgeLearningError(
                    "lesson needs current accepted adjudication events"
                )
            authority = event.get("authority")
            if (
                not isinstance(authority, Mapping)
                or authority.get("generalization_scope") != "candidate_lesson"
            ):
                raise JudgeLearningError(
                    "lesson adjudication does not authorize candidate-lesson generalization"
                )
            if source_only and (authority.get("kind") != "general_rule_authority" or event.get("adjudicated_decision") != {
                "judgment_kind": "source_error_review", "rule": raw["rule"],
            }):
                raise JudgeLearningError("source-only lesson needs adjudication of its exact typed general rule")
            subject_id = str(event.get("subject_feedback_id"))
            if subject_id in cited_adjudications:
                raise JudgeLearningError(
                    "lesson cites multiple adjudications for one feedback event"
                )
            cited_adjudications[subject_id] = adjudication_id
        if set(cited_adjudications) != set(source_ids):
            raise JudgeLearningError(
                "every source feedback event needs one cited adjudication"
            )
        if require_current_sources:
            for source_id in source_ids:
                current_adjudications = [
                    event_id
                    for event_id, event in feedback_events.items()
                    if event.get("event_kind") == "adjudication"
                    and event.get("subject_feedback_id") == source_id
                    and event_id not in superseded
                ]
                if current_adjudications != [cited_adjudications[source_id]]:
                    raise JudgeLearningError(
                        "lesson source must have exactly one current adjudication, and it must be the cited acceptance"
                    )
    return dict(raw)


def lesson_catalog_digest(catalog: Mapping[str, Any]) -> str:
    return digest(
        {
            "schema": catalog["schema"],
            "catalog_id": catalog["catalog_id"],
            "privacy": catalog["privacy"],
            "lessons": catalog["lessons"],
        }
    )


def lesson_set_digest(
    lessons: Mapping[str, Mapping[str, Any]], lesson_refs: Sequence[str]
) -> str:
    """Bind one judge version to selected lesson bytes, not unrelated additions."""

    references = _string_list(list(lesson_refs), "lesson-set references")
    unknown = set(references) - set(lessons)
    if unknown:
        raise JudgeLearningError(
            "lesson set cites unknown lessons: " + ", ".join(sorted(unknown))
        )
    return digest(
        {
            "schema": 1,
            "lessons": [
                {"ref": reference, "content_sha256": digest(lessons[reference])}
                for reference in sorted(references)
            ],
        }
    )


def validate_lesson_catalog(
    catalog: object,
    *,
    feedback_events: Mapping[str, Mapping[str, Any]] | None = None,
    require_current_sources: bool = True,
    repository_root: Path = ROOT,
) -> dict[str, dict[str, Any]]:
    raw = _fields(
        catalog,
        required={"schema", "catalog_id", "privacy", "lessons"},
        label="lesson catalog",
    )
    if raw["schema"] != 1 or raw["privacy"] != "private":
        raise JudgeLearningError("lesson catalog must be private schema 1")
    _text(raw["catalog_id"], "lesson catalog id")
    if not isinstance(raw["lessons"], list):
        raise JudgeLearningError("lesson catalog lessons must be a list")
    index: dict[str, dict[str, Any]] = {}
    example_ids: set[str] = set()
    for lesson in raw["lessons"]:
        validated = validate_lesson(
            lesson,
            feedback_events=feedback_events,
            require_current_sources=require_current_sources,
            repository_root=repository_root,
        )
        reference = lesson_ref(validated)
        if reference in index:
            raise JudgeLearningError(f"duplicate lesson reference `{reference}`")
        for example in validated["positive_examples"] + validated["negative_examples"]:
            if example["id"] in example_ids:
                raise JudgeLearningError(
                    f"duplicate catalog example id `{example['id']}`"
                )
            example_ids.add(example["id"])
        index[reference] = validated
    return index


def _require_current_lesson_refs(
    lessons: Mapping[str, Mapping[str, Any]],
    lesson_refs: Sequence[str],
    *,
    feedback_events: Mapping[str, Mapping[str, Any]],
    repository_root: Path = ROOT,
    judgment_kind: str | None = None,
) -> None:
    for reference in lesson_refs:
        lesson = lessons.get(reference)
        if lesson is None:
            raise JudgeLearningError(
                f"judge version cites missing lesson `{reference}`"
            )
        if judgment_kind is not None and lesson.get("judgment_kind", lesson["lane"]) != judgment_kind:
            raise JudgeLearningError("judge version selects a lesson from another judgment kind")
        validate_lesson(
            lesson,
            feedback_events=feedback_events,
            require_current_sources=True,
            repository_root=repository_root,
        )


def empty_registry() -> dict[str, Any]:
    return {"schema": 1, "acceptance_credential": False, "transitions": []}


def version_judgment_kind(definition: Mapping[str, Any]) -> str:
    """Legacy lane-only versions govern their lane's original judgment kind."""
    return str(definition.get("judgment_kind", definition["lane"]))


def _version_scope(definition: Mapping[str, Any]) -> tuple[str, str]:
    return str(definition["lane"]), version_judgment_kind(definition)


def _check_prompt_version(value: object) -> None:
    version = _text(value, "prompt version")
    match = re.fullmatch(r"structured-result-input-v([0-9]+)", version)
    if match and int(match.group(1)) < 8:
        raise JudgeLearningError("retired native comparison prompt version")


def _version_definition(value: object) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "version_id",
            "lane",
            "prompt_version",
            "decision_policy_version",
            "lesson_refs",
            "lesson_catalog_sha256",
            "lesson_set_sha256",
            "selection_rule_version",
            "max_lessons",
            "predecessor_version_id",
        },
        optional={"judgment_kind"},
        label="judge version definition",
    )
    version_id = _text(raw["version_id"], "judge version id")
    if not ID_RE.fullmatch(version_id):
        raise JudgeLearningError("judge version id has unsupported characters")
    _lane(raw["lane"])
    if "judgment_kind" in raw:
        kind = _text(raw["judgment_kind"], "version judgment kind")
        if JUDGMENT_KIND_LANES.get(kind) != raw["lane"]:
            raise JudgeLearningError("judge version kind does not belong to its lane")
        if kind not in {raw["lane"], "source_error_review"} and raw["lesson_refs"]:
            raise JudgeLearningError("non-default judgment kinds need a typed lesson owner before selecting lessons")
    _check_prompt_version(raw["prompt_version"])
    _text(raw["decision_policy_version"], "decision policy version")
    _string_list(raw["lesson_refs"], "judge version lesson refs")
    _sha256(raw["lesson_catalog_sha256"], "lesson catalog digest")
    _sha256(raw["lesson_set_sha256"], "lesson set digest")
    if raw["selection_rule_version"] != SELECTION_RULE_VERSION:
        raise JudgeLearningError("judge version uses an unsupported selection rule")
    if type(raw["max_lessons"]) is not int or raw["max_lessons"] < 0:
        raise JudgeLearningError("max_lessons must be a nonnegative integer")
    predecessor = raw["predecessor_version_id"]
    if predecessor is not None:
        _text(predecessor, "predecessor version id")
    return dict(raw)


def _registry_transition_id(content: Mapping[str, Any]) -> str:
    return "judge-registry-" + digest(content)


def validate_execution_prompt_ref(value: object, *, repository_root: Path | None = None,
                                  allow_retained: bool = False) -> dict[str, str]:
    """Validate a content-pinned prompt, optionally from retained bytes."""
    raw = _fields(value, required={"path", "sha256"}, label="execution prompt ref")
    path = _text(raw["path"], "execution prompt path")
    if (Path(path).is_absolute() or "\\" in path or "\0" in path or "\n" in path or "\r" in path
            or Path(path).as_posix() != path or any(p in {".", ".."} for p in path.split("/"))):
        raise JudgeLearningError("execution prompt needs a literal path")
    _sha256(raw["sha256"], "execution prompt digest")
    from scripts.retained_artifact_bytes import durable_artifact_path
    try:
        durable_artifact_path(path)
    except ValueError as exc:
        raise JudgeLearningError("execution prompt must be durable content") from exc
    if repository_root is not None:
        try:
            from scripts.retained_artifact_bytes import read_historical_artifact, read_literal_artifact
            data = (read_historical_artifact(Path(repository_root), raw, durable=True) if allow_retained
                    else read_literal_artifact(Path(repository_root), raw))
            if not data.decode("utf-8").strip():
                raise JudgeLearningError("execution prompt bytes are missing, empty or stale")
        except (OSError, ValueError) as exc:
            raise JudgeLearningError("execution prompt binding: " + str(exc)) from exc
    return dict(raw)


def validate_registered_run_metadata(root: Path, manifest: Mapping[str, Any], *,
                                     registry_path: Path = DEFAULT_REGISTRY) -> dict[str, Any]:
    """Check managed metadata against its registered definition and lifecycle."""
    registry = read_json(_resolve(root, registry_path))
    return _registered_run_metadata(registry, manifest)


def _registered_run_metadata(registry: object, manifest: Mapping[str, Any]) -> dict[str, Any]:
    versions = validate_registry(registry)
    version = versions.get(manifest["judge_version_id"])
    if version is None:
        raise JudgeLearningError("managed run needs a registered version")
    definition = version["definition"]
    fields = ("lane", "prompt_version", "decision_policy_version", "lesson_set_sha256", "selection_rule_version")
    # Untyped historical development versions permitted other kinds in the same
    # lane. Explicit-kind, production and prompt-bound versions require one kind.
    exact_kind = ("judgment_kind" in definition or manifest.get("mode") == "production"
                  or "execution_prompt_ref" in version)
    if (any(manifest.get(field) != definition[field] for field in fields)
            or JUDGMENT_KIND_LANES.get(manifest.get("judgment_kind")) != definition["lane"]
            or (exact_kind and manifest.get("judgment_kind") != version_judgment_kind(definition))
            or manifest.get("version_judgment_kind") != definition.get("judgment_kind")
            or not set(manifest.get("selected_lesson_ids", [])) <= set(definition["lesson_refs"])
            or len(manifest.get("selected_lesson_ids", [])) > definition["max_lessons"]):
        raise JudgeLearningError("run metadata differs from the selected registered version")
    created = datetime.fromisoformat(_timestamp(manifest["created_at"], "managed creation time").replace("Z", "+00:00"))
    status_at_creation = None
    for transition in registry["transitions"]:
        if (transition["version_id"] == manifest["judge_version_id"]
                and datetime.fromisoformat(transition["recorded_at"].replace("Z", "+00:00")) <= created):
            status_at_creation = {"candidate_registered": "candidate", "released": "released", "retired": "retired"}.get(
                transition["kind"], status_at_creation)
    if manifest["judge_version_status"] != status_at_creation:
        raise JudgeLearningError("managed lifecycle status contradicts the recorded creation time")
    return version


def validate_run_execution_prompt(root: Path, manifest: Mapping[str, Any], *,
                                  registry_path: Path = DEFAULT_REGISTRY,
                                  allow_retained: bool = False) -> dict[str, str]:
    """Authenticate a prospective managed run against its version-owned prompt."""
    version = validate_registered_run_metadata(root, manifest, registry_path=registry_path)
    if ("execution_prompt_ref" not in version
            or manifest.get("execution_prompt_ref") != version["execution_prompt_ref"]
            or manifest.get("judge_version_status") not in version["execution_prompt_statuses"]):
        raise JudgeLearningError("execution prompt differs from the selected registered version")
    created = datetime.fromisoformat(manifest["created_at"].replace("Z", "+00:00"))
    bound = datetime.fromisoformat(version["execution_prompt_bound_at"].replace("Z", "+00:00"))
    if created < bound:
        raise JudgeLearningError("managed run predates its recorded execution prompt binding")
    return validate_execution_prompt_ref(version["execution_prompt_ref"], repository_root=root,
                                         allow_retained=allow_retained)


def validate_registry(registry: object) -> dict[str, dict[str, Any]]:
    raw = _fields(
        registry,
        required={"schema", "acceptance_credential", "transitions"},
        label="judge version registry",
    )
    if raw["schema"] != 1 or raw["acceptance_credential"] is not False:
        raise JudgeLearningError("judge registry has wrong schema or claims acceptance")
    if not isinstance(raw["transitions"], list):
        raise JudgeLearningError("judge registry transitions must be a list")
    versions: dict[str, dict[str, Any]] = {}
    released_by_scope: dict[tuple[str, str], str] = {}
    seen_transitions: set[str] = set()
    for index, transition in enumerate(raw["transitions"]):
        base = _fields(
            transition,
            required={
                "transition_id",
                "kind",
                "version_id",
                "recorded_at",
                "actor",
                "authorization_ref",
            },
            optional={"definition", "evaluation", "reason", "successor_version_id",
                      "prompt_version", "execution_prompt_ref"},
            label=f"registry transition {index}",
        )
        content = {key: value for key, value in base.items() if key != "transition_id"}
        if base["transition_id"] != _registry_transition_id(content):
            raise JudgeLearningError("registry transition id does not bind its content")
        if base["transition_id"] in seen_transitions:
            raise JudgeLearningError("duplicate registry transition")
        seen_transitions.add(str(base["transition_id"]))
        kind = _text(base["kind"], "registry transition kind")
        version_id = _text(base["version_id"], "registry version id")
        _timestamp(base["recorded_at"], "registry transition timestamp")
        _text(base["actor"], "registry transition actor")
        _text(base["authorization_ref"], "registry transition authorization")
        if kind == "candidate_registered":
            if set(base) != {
                "transition_id",
                "kind",
                "version_id",
                "recorded_at",
                "actor",
                "authorization_ref",
                "definition",
            }:
                raise JudgeLearningError("candidate transition has wrong fields")
            definition = _version_definition(base["definition"])
            if definition["version_id"] != version_id or version_id in versions:
                raise JudgeLearningError(
                    "candidate version is duplicated or misidentified"
                )
            versions[version_id] = {"definition": definition, "status": "candidate"}
        elif kind == "execution_prompt_bound":
            if set(base) != {"transition_id", "kind", "version_id", "recorded_at", "actor",
                             "authorization_ref", "prompt_version", "execution_prompt_ref"}:
                raise JudgeLearningError("execution prompt transition has wrong fields")
            version = versions.get(version_id)
            if (version is None or version["status"] not in {"candidate", "released"}
                    or "execution_prompt_ref" in version
                    or base["prompt_version"] != version["definition"]["prompt_version"]):
                raise JudgeLearningError("execution prompt binding must be unique for a current version")
            version["execution_prompt_ref"] = validate_execution_prompt_ref(base["execution_prompt_ref"])
            version.update(execution_prompt_bound_at=base["recorded_at"],
                           execution_prompt_statuses=[version["status"]],
                           execution_prompt_binding_transition_id=base["transition_id"])
        elif kind == "released":
            if set(base) != {
                "transition_id",
                "kind",
                "version_id",
                "recorded_at",
                "actor",
                "authorization_ref",
                "evaluation",
            }:
                raise JudgeLearningError("release transition has wrong fields")
            version = versions.get(version_id)
            if version is None or version["status"] != "candidate":
                raise JudgeLearningError("only a registered candidate may be released")
            scope = _version_scope(version["definition"])
            if scope in released_by_scope:
                raise JudgeLearningError(
                    "judge lane has two simultaneously released versions"
                )
            evaluation = _fields(
                base["evaluation"],
                required={
                    "evaluation_id",
                    "evaluation_sha256",
                    "frozen_input_set_sha256",
                    "run_manifest_set_sha256",
                    "prediction_receipt_set_sha256",
                    "scored_case_count",
                    "limitations",
                },
                optional={"judgment_kind", "gold_set_sha256", "native_gold_binding_set_sha256",
                          "candidate_evaluation_refs", "baseline_evaluation_refs"},
                label="release evaluation provenance",
            )
            definition = version["definition"]
            if ("judgment_kind" in definition
                    and evaluation.get("judgment_kind") != version_judgment_kind(definition)):
                raise JudgeLearningError("release evaluation does not bind the version judgment kind")
            if ("judgment_kind" in evaluation
                    and evaluation["judgment_kind"] != version_judgment_kind(definition)):
                raise JudgeLearningError("release evaluation concerns another judgment kind")
            if version_judgment_kind(definition) in {"result_relationship", "presentation", "source_error_review", *SUPPLEMENT_PROMOTION_KINDS}:
                for field in ("gold_set_sha256", "native_gold_binding_set_sha256"):
                    _sha256(evaluation.get(field), f"release {field}")
                evaluation_material_refs(evaluation.get("candidate_evaluation_refs"))
                baseline_refs = evaluation.get("baseline_evaluation_refs")
                if definition["predecessor_version_id"] is not None:
                    evaluation_material_refs(baseline_refs)
                elif baseline_refs is not None:
                    raise JudgeLearningError("first native release cannot claim baseline evaluation refs")
            elif "gold_set_sha256" in evaluation or "native_gold_binding_set_sha256" in evaluation:
                raise JudgeLearningError("native gold provenance belongs to its exact judgment kind")
            if not _text(
                evaluation["evaluation_id"], "release evaluation id"
            ).startswith("judge-evaluation-"):
                raise JudgeLearningError("release evaluation id has unsupported form")
            for field in (
                "evaluation_sha256",
                "frozen_input_set_sha256",
                "run_manifest_set_sha256",
                "prediction_receipt_set_sha256",
            ):
                _sha256(evaluation[field], f"release {field}")
            if (
                type(evaluation["scored_case_count"]) is not int
                or evaluation["scored_case_count"] <= 0
            ):
                raise JudgeLearningError(
                    "release evaluation must report a positive scored-case count"
                )
            _text(evaluation["limitations"], "release evaluation limitations")
            version.update(status="released", evaluation=dict(evaluation))
            if "execution_prompt_ref" in version:
                version["execution_prompt_statuses"].append("released")
            released_by_scope[scope] = version_id
        elif kind == "retired":
            if set(base) != {
                "transition_id",
                "kind",
                "version_id",
                "recorded_at",
                "actor",
                "authorization_ref",
                "reason",
                "successor_version_id",
            }:
                raise JudgeLearningError("retirement transition has wrong fields")
            version = versions.get(version_id)
            if version is None or version["status"] not in {"candidate", "released"}:
                raise JudgeLearningError(
                    "only a current candidate or release may be retired"
                )
            scope = _version_scope(version["definition"])
            if version["status"] == "released":
                released_by_scope.pop(scope, None)
            _text(base["reason"], "retirement reason")
            successor = base["successor_version_id"]
            if successor is not None:
                _text(successor, "retirement successor")
                if successor not in versions or _version_scope(versions[successor]["definition"]) != scope:
                    raise JudgeLearningError("retirement successor belongs to another judgment kind or is missing")
            version.update(status="retired", successor_version_id=successor)
        else:
            raise JudgeLearningError(f"unsupported registry transition kind `{kind}`")
    return versions


def _append_registry_transitions(
    path: Path,
    transitions: Sequence[Mapping[str, Any]],
    *,
    expected_registry_sha256: str,
) -> None:
    with _exclusive_lock(path):
        registry = read_json(path) if path.exists() else empty_registry()
        validate_registry(registry)
        if digest(registry) != expected_registry_sha256:
            raise JudgeLearningError(
                "judge registry changed during the requested transition"
            )
        updated = dict(registry)
        updated["transitions"] = list(registry["transitions"]) + [
            dict(row) for row in transitions
        ]
        validate_registry(updated)
        _write_json(path, updated)


def _transition(
    kind: str,
    version_id: str,
    *,
    actor: str,
    authorization_ref: str,
    **extra: object,
) -> dict[str, Any]:
    content = {
        "kind": kind,
        "version_id": version_id,
        "recorded_at": _now(),
        "actor": _text(actor, "registry actor"),
        "authorization_ref": _text(authorization_ref, "registry authorization"),
        **extra,
    }
    return {"transition_id": _registry_transition_id(content), **content}


def bind_version_execution_prompt(root: Path, *, version_id: str, execution_prompt_ref: object,
                                  actor: str, authorization_ref: str,
                                  registry_path: Path = DEFAULT_REGISTRY) -> dict[str, Any]:
    """Append a prompt binding without rewriting candidate or release history.

    A released native result version derives its prompt from every retained
    release input. A new candidate's binding is an explicit version configuration,
    rather than evidence of qualification or runtime compliance.
    """
    path = _resolve(root, registry_path)
    registry = read_json(path)
    version = validate_registry(registry).get(version_id)
    if version is None or version["status"] not in {"candidate", "released"}:
        raise JudgeLearningError("execution prompt needs a current registered version")
    ref = validate_execution_prompt_ref(execution_prompt_ref, repository_root=root)
    if version["status"] == "released":
        from scripts import audit_learning_observations as retention
        from scripts import judge_evaluation as evaluation
        release = version.get("evaluation", {})
        refs = evaluation_material_refs(release.get("candidate_evaluation_refs"))
        pin = refs["inputs"]
        retained = retention.retained_path(root, pin["path"])
        data = retained.read_bytes()
        if hashlib.sha256(data).hexdigest() != pin["sha256"]:
            raise JudgeLearningError("released execution prompt has stale retained inputs")
        payload = json.loads(data)
        inputs = evaluation.validate_inputs(payload)
        if payload["input_set_sha256"] != release["frozen_input_set_sha256"]:
            raise JudgeLearningError("released execution prompt uses another frozen input set")
        prompts = []
        for case in inputs.values():
            visible = case["input"]
            source = visible.get("prompt_ref")
            predecessor = visible.get("predecessor_ref")
            if source is None or predecessor is None:
                raise JudgeLearningError("release inputs do not retain an immutable execution prompt")
            prompt = dict(source)
            validate_execution_prompt_ref(prompt, repository_root=root)
            prompts.append(prompt)
        if (not prompts or any((p["path"], p["sha256"]) != (ref["path"], ref["sha256"]) for p in prompts)
                or ref not in prompts):
            raise JudgeLearningError("execution prompt differs from the retained release inputs")
    transition = _transition("execution_prompt_bound", version_id, actor=actor,
        authorization_ref=authorization_ref, prompt_version=version["definition"]["prompt_version"],
        execution_prompt_ref=ref)
    _append_registry_transitions(path, [transition], expected_registry_sha256=digest(registry))
    return transition


def register_candidate(
    root: Path,
    definition: Mapping[str, Any],
    *,
    actor: str,
    authorization_ref: str,
    lesson_catalog_path: Path = DEFAULT_LESSON_CATALOG,
    feedback_log_path: Path = DEFAULT_FEEDBACK_LOG,
    registry_path: Path = DEFAULT_REGISTRY,
) -> str:
    normalized = _version_definition(definition)
    feedback = validate_feedback_log(read_jsonl(_resolve(root, feedback_log_path)))
    catalog = read_json(_resolve(root, lesson_catalog_path))
    lessons = validate_lesson_catalog(
        catalog,
        feedback_events=feedback,
        require_current_sources=False,
        repository_root=root,
    )
    if normalized["lesson_catalog_sha256"] != lesson_catalog_digest(catalog):
        raise JudgeLearningError(
            "candidate definition cites another lesson catalog snapshot"
        )
    unknown = set(normalized["lesson_refs"]) - set(lessons)
    if unknown:
        raise JudgeLearningError(
            "candidate cites unknown lessons: " + ", ".join(sorted(unknown))
        )
    _require_current_lesson_refs(
        lessons,
        normalized["lesson_refs"],
        feedback_events=feedback,
        repository_root=root,
        judgment_kind=version_judgment_kind(normalized),
    )
    wrong_lane = [
        ref
        for ref in normalized["lesson_refs"]
        if lessons[ref]["lane"] != normalized["lane"]
    ]
    if wrong_lane:
        raise JudgeLearningError("candidate contains lessons from another judge lane")
    if normalized["lesson_set_sha256"] != lesson_set_digest(
        lessons, normalized["lesson_refs"]
    ):
        raise JudgeLearningError(
            "candidate definition cites another lesson-set snapshot"
        )
    selected_base_ids = [lessons[ref]["id"] for ref in normalized["lesson_refs"]]
    if len(set(selected_base_ids)) != len(selected_base_ids):
        raise JudgeLearningError("candidate cannot select two versions of one lesson")
    registry_file = _resolve(root, registry_path)
    registry = read_json(registry_file) if registry_file.exists() else empty_registry()
    versions = validate_registry(registry)
    if normalized["version_id"] in versions:
        raise JudgeLearningError("judge version is already registered")
    current = [
        version_id
        for version_id, version in versions.items()
        if version["status"] == "released"
        and _version_scope(version["definition"]) == _version_scope(normalized)
    ]
    predecessor = normalized["predecessor_version_id"]
    if current != ([predecessor] if predecessor else []):
        raise JudgeLearningError(
            "candidate predecessor does not identify the current released version"
        )
    transition = _transition(
        "candidate_registered",
        normalized["version_id"],
        actor=actor,
        authorization_ref=authorization_ref,
        definition=normalized,
    )
    _append_registry_transitions(
        registry_file,
        [transition],
        expected_registry_sha256=digest(registry),
    )
    return normalized["version_id"]


def _validate_promotion_evaluation(
    value: object,
    *,
    definition: Mapping[str, Any],
    baseline_definition: Mapping[str, Any] | None,
    root: Path | None = None,
    artifact_pins: list[tuple[Path, str]] | None = None,
    execution_prompt_ref: Mapping[str, Any] | None = None,
    baseline_execution_prompt_ref: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    _check_prompt_version(definition["prompt_version"])
    required = {
        "schema",
        "evaluation_id",
        "candidate_version_id",
        "baseline_version_id",
        "lane",
        "prompt_version",
        "decision_policy_version",
        "lesson_set_sha256",
        "run_manifest_set_sha256",
        "prediction_receipt_set_sha256",
        "baseline_prompt_version",
        "baseline_decision_policy_version",
        "baseline_lesson_set_sha256",
        "baseline_run_manifest_set_sha256",
        "baseline_prediction_receipt_set_sha256",
        "evaluated_at",
        "evaluator",
        "authorization_ref",
        "frozen_input_set_sha256",
        "scored_case_count",
        "covered_categories",
        "motivating_regressions_pass",
        "new_false_matches",
        "new_false_exact",
        "unresolved_material_regressions",
        "abstention_regression",
        "material_explanation_regression",
        "family_disjoint",
        "gold_hidden_during_prediction",
        "original_predictions_preserved",
        "post_adjudication_metrics_separate",
        "recommendation",
        "limitations",
    }
    source_only = version_judgment_kind(definition) == "source_error_review"
    supplement = version_judgment_kind(definition) in SUPPLEMENT_PROMOTION_KINDS
    native_result = version_judgment_kind(definition) == "result_relationship"
    native_presentation = version_judgment_kind(definition) == "presentation"
    if native_result or native_presentation:
        required.update({"judgment_kind", "eligible_evaluation_case_count", "native_gold_binding_count",
            "gold_set_sha256", "native_gold_binding_set_sha256", "version_scope_bound",
            "candidate_evaluation_refs", "baseline_evaluation_refs"})
    from scripts.result_classification_v2 import COMPARISON_PROMPT_VERSION_COORDINATES
    if definition["prompt_version"] == COMPARISON_PROMPT_VERSION_COORDINATES and not native_result:
        raise JudgeLearningError("Incorrect successor prompt requires native result-comparison qualification")
    if native_result:
        required.add("scoped_grade_evaluation_finding_count")
    if native_presentation:
        required.add("evaluation_subject_ids")
    if supplement:
        required.update({"judgment_kind", "eligible_evaluation_case_count", "native_gold_binding_count",
            "gold_set_sha256", "native_gold_binding_set_sha256", "evaluation_gold_decisions",
            "decision_coverage_counts", "version_scope_bound", "candidate_evaluation_refs",
            "baseline_evaluation_refs"})
    if source_only:
        required.update({"judgment_kind", "eligible_evaluation_case_count",
            "native_gold_binding_count", "category_coverage_counts", "source_error_metrics",
            "baseline_source_error_metrics", "version_scope_bound",
            "new_source_error_false_positives", "new_source_error_false_negatives",
            "gold_set_sha256", "native_gold_binding_set_sha256", "evaluation_gold_category_outcomes",
            "candidate_evaluation_refs", "baseline_evaluation_refs"})
    if execution_prompt_ref is not None:
        required.update({"execution_prompt_ref", "baseline_execution_prompt_ref"})
    raw = _fields(value, required=required, label="judge promotion evaluation")
    if "scoped_grade_evaluation_finding_count" in required and (
            type(raw["scoped_grade_evaluation_finding_count"]) is not int
            or raw["scoped_grade_evaluation_finding_count"] <= 0):
        raise JudgeLearningError("scoped grading promotion requires assessed untouched reference findings")
    if execution_prompt_ref is not None:
        if (raw["execution_prompt_ref"] != execution_prompt_ref
                or raw["baseline_execution_prompt_ref"] != baseline_execution_prompt_ref
                or (baseline_definition is not None and baseline_execution_prompt_ref is None)):
            raise JudgeLearningError("promotion prompt bytes differ from the candidate or registered predecessor")
        validate_execution_prompt_ref(execution_prompt_ref, repository_root=root)
        if baseline_execution_prompt_ref is not None:
            validate_execution_prompt_ref(baseline_execution_prompt_ref, repository_root=root)
    if raw["schema"] != (4 if native_result or native_presentation else 3 if supplement else 2 if source_only else 1):
        raise JudgeLearningError("promotion evaluation schema does not match its judgment kind")
    if version_judgment_kind(definition) not in {*LANES, "source_error_review", *SUPPLEMENT_PROMOTION_KINDS}:
        raise JudgeLearningError("promotion profile is not implemented for this judgment kind")
    if baseline_definition is not None and _version_scope(baseline_definition) != _version_scope(definition):
        raise JudgeLearningError("promotion baseline belongs to another judgment kind")
    _text(raw["evaluation_id"], "evaluation id")
    if raw["candidate_version_id"] != definition["version_id"]:
        raise JudgeLearningError("evaluation concerns another candidate")
    if raw["baseline_version_id"] != definition["predecessor_version_id"]:
        raise JudgeLearningError(
            "evaluation baseline differs from the candidate predecessor"
        )
    if raw["lane"] != definition["lane"]:
        raise JudgeLearningError("evaluation concerns another judge lane")
    if raw["prompt_version"] != definition["prompt_version"]:
        raise JudgeLearningError("evaluation used another prompt version")
    if raw["decision_policy_version"] != definition["decision_policy_version"]:
        raise JudgeLearningError("evaluation used another decision policy version")
    if raw["lesson_set_sha256"] != definition["lesson_set_sha256"]:
        raise JudgeLearningError("evaluation used another lesson set")
    _sha256(raw["run_manifest_set_sha256"], "candidate run-manifest set")
    _sha256(raw["prediction_receipt_set_sha256"], "candidate prediction-receipt set")
    baseline_fields = {
        "baseline_prompt_version": "prompt_version",
        "baseline_decision_policy_version": "decision_policy_version",
        "baseline_lesson_set_sha256": "lesson_set_sha256",
    }
    if baseline_definition is None:
        if any(raw[field] is not None for field in baseline_fields):
            raise JudgeLearningError(
                "first-release evaluation cannot claim baseline judge metadata"
            )
        if (
            raw["baseline_run_manifest_set_sha256"] is not None
            or raw["baseline_prediction_receipt_set_sha256"] is not None
        ):
            raise JudgeLearningError(
                "first-release evaluation cannot claim baseline run provenance"
            )
    else:
        for field, definition_field in baseline_fields.items():
            if raw[field] != baseline_definition[definition_field]:
                raise JudgeLearningError(
                    f"evaluation baseline {field.removeprefix('baseline_')} differs "
                    "from the registered predecessor"
                )
        _sha256(
            raw["baseline_run_manifest_set_sha256"],
            "baseline run-manifest set",
        )
        _sha256(
            raw["baseline_prediction_receipt_set_sha256"],
            "baseline prediction-receipt set",
        )
    _timestamp(raw["evaluated_at"], "evaluation timestamp")
    _text(raw["evaluator"], "evaluation reviewer")
    _text(raw["authorization_ref"], "evaluation authorization")
    _sha256(raw["frozen_input_set_sha256"], "frozen evaluation input set")
    if type(raw["scored_case_count"]) is not int or raw["scored_case_count"] <= 0:
        raise JudgeLearningError("promotion needs at least one explicitly scored case")
    categories = set(
        _string_list(raw["covered_categories"], "evaluation categories", nonempty=True)
    )
    required_categories = (SUPPLEMENT_PROMOTION_DECISIONS if supplement else
                           SOURCE_ERROR_PROMOTION_COVERAGE if source_only
                           else _PROMOTION_CATEGORY_REQUIREMENTS[definition["lane"]])
    missing = required_categories - categories
    if missing:
        raise JudgeLearningError(
            "evaluation lacks required category coverage: " + ", ".join(sorted(missing))
        )
    if source_only:
        _validate_source_error_promotion(raw, baseline_definition=baseline_definition)
    if supplement:
        _validate_supplement_promotion(raw, definition=definition)
    if native_result or native_presentation:
        if raw["judgment_kind"] != version_judgment_kind(definition) or raw["version_scope_bound"] is not True:
            raise JudgeLearningError("native promotion needs exact version-kind binding")
        for field in ("gold_set_sha256", "native_gold_binding_set_sha256"):
            _sha256(raw[field], "result promotion " + field)
        eligible = raw["eligible_evaluation_case_count"]
        if type(eligible) is not int or not 0 < eligible <= raw["scored_case_count"]:
            raise JudgeLearningError("result promotion needs untouched evaluation cases")
        if (type(raw["native_gold_binding_count"]) is not int
                or raw["native_gold_binding_count"] != raw["scored_case_count"]):
            raise JudgeLearningError("result promotion needs native gold for every scored case")
    if native_presentation:
        if set(_string_list(raw["evaluation_subject_ids"], "reader evaluation subjects")) != {"result_table", "complete_report"}:
            raise JudgeLearningError("presentation promotion needs both native reader subjects")
    for field in (
        "new_false_matches",
        "new_false_exact",
        "unresolved_material_regressions",
    ):
        if type(raw[field]) is not int or raw[field] < 0:
            raise JudgeLearningError(f"{field} must be a nonnegative integer")
    required_true = (
        "motivating_regressions_pass",
        "family_disjoint",
        "gold_hidden_during_prediction",
        "original_predictions_preserved",
        "post_adjudication_metrics_separate",
    )
    if any(raw[field] is not True for field in required_true):
        raise JudgeLearningError(
            "promotion evaluation lacks a required true attestation"
        )
    if (
        raw["new_false_matches"]
        or raw["new_false_exact"]
        or raw["unresolved_material_regressions"]
    ):
        raise JudgeLearningError(
            "candidate has a critical or unresolved material regression"
        )
    if (
        raw["abstention_regression"] is not False
        or raw["material_explanation_regression"] is not False
    ):
        raise JudgeLearningError(
            "candidate regresses through abstention or explanation quality"
        )
    if raw["recommendation"] != "release":
        raise JudgeLearningError("explicit evaluation does not recommend release")
    _text(raw["limitations"], "evaluation limitations")
    evaluation_core = {key: item for key, item in raw.items() if key != "evaluation_id"}
    if raw["evaluation_id"] != "judge-evaluation-" + digest(evaluation_core):
        raise JudgeLearningError("evaluation id does not bind its immutable content")
    if source_only or supplement or native_result or native_presentation:
        checked_pins = _validate_native_evaluation_binding(raw, root=root)
        if artifact_pins is not None:
            artifact_pins.extend(checked_pins)
    return dict(raw)


def evaluation_material_refs(value: object) -> dict[str, Any]:
    """Exact retained input/gold/prediction references for native evaluation replay."""
    refs = _fields(value, required={"inputs", "gold", "predictions"}, label="source evaluation material refs")
    for role, pin in refs.items():
        row = _fields(pin, required={"path", "sha256"}, label=f"evaluation {role} ref")
        path = Path(_text(row["path"], f"evaluation {role} path"))
        if path.is_absolute() or ".." in path.parts:
            raise JudgeLearningError("evaluation refs must be repository-relative")
        _sha256(row["sha256"], f"evaluation {role} digest")
    return dict(refs)


def _validate_native_evaluation_binding(raw: Mapping[str, Any], *, root: Path | None) -> list[tuple[Path, str]]:
    """Reproduce exact-kind native promotion through the gold/issuance owners."""
    kind = raw["judgment_kind"]
    if root is None:
        raise JudgeLearningError("native promotion needs a repository root for evaluation replay")
    from scripts import audit_learning_observations as retention
    from scripts import judge_evaluation as evaluation
    pins = []
    def replay(refs):
        payloads = {}
        for role, pin in evaluation_material_refs(refs).items():
            path = retention.retained_path(root, pin["path"])
            if hashlib.sha256(path.read_bytes()).hexdigest() != pin["sha256"]:
                raise JudgeLearningError("stale native promotion evaluation material")
            pins.append((path, pin["sha256"]))
            payloads[role] = evaluation.read_json(path)
        pins.extend(evaluation.prediction_cohort_pins(payloads["predictions"], root))
        if kind == "presentation":
            from scripts import presentation_audit as reader
            for case in evaluation.validate_inputs(payloads["inputs"]).values():
                pin = case["presentation_task_ref"]
                path = retention.retained_path(root, pin["path"])
                pins.append((path, pin["sha256"]))
                task, _, _ = reader.verify_task(path)
                pins.extend((path.parent / ref["path"], ref["sha256"]) for ref in task["artifacts"])
            for rows, field in ((payloads["gold"]["cases"], "presentation_adjudication_ref"),
                                (payloads["predictions"]["items"], "issuance_ref")):
                for row in rows.values():
                    for pin in (row.get(field) or {}).values():
                        if isinstance(pin, Mapping) and set(pin) == {"path", "sha256"}:
                            pins.append((retention.retained_path(root, pin["path"]), pin["sha256"]))
        result = evaluation.evaluate(payloads["inputs"], payloads["gold"], payloads["predictions"], root=root)
        if result.get("judgment_kinds") != [kind]:
            raise JudgeLearningError("native promotion replay needs its exact judgment kind")
        return result
    try:
        candidate = replay(raw["candidate_evaluation_refs"])
        baseline = replay(raw["baseline_evaluation_refs"]) if raw["baseline_version_id"] is not None else None
        if baseline is None and raw["baseline_evaluation_refs"] is not None:
            raise JudgeLearningError("first native release cannot claim baseline evaluation refs")
        expected = evaluation.promotion_evaluation(candidate, baseline,
            candidate_version_id=raw["candidate_version_id"], baseline_version_id=raw["baseline_version_id"],
            lane=raw["lane"], judgment_kind=kind, evaluated_at=raw["evaluated_at"],
            evaluator=raw["evaluator"], authorization_ref=raw["authorization_ref"], limitations=raw["limitations"],
            candidate_evaluation_refs=raw["candidate_evaluation_refs"], baseline_evaluation_refs=raw["baseline_evaluation_refs"])
        if expected != raw:
            raise JudgeLearningError("promotion envelope differs from native evaluation of retained artifacts")
        if any(hashlib.sha256(path.read_bytes()).hexdigest() != sha for path, sha in pins):
            raise JudgeLearningError("native promotion evaluation material changed during replay")
    except (OSError, ValueError, TypeError, KeyError) as exc:
        raise JudgeLearningError(f"native promotion evaluation binding: {exc}") from exc
    return pins


def _validate_supplement_promotion(raw: Mapping[str, Any], *, definition: Mapping[str, Any]) -> None:
    if raw["judgment_kind"] != version_judgment_kind(definition) or raw["version_scope_bound"] is not True:
        raise JudgeLearningError("supplement promotion needs exact version-kind binding")
    for field in ("gold_set_sha256", "native_gold_binding_set_sha256"):
        _sha256(raw[field], "supplement promotion " + field)
    count, eligible = raw["scored_case_count"], raw["eligible_evaluation_case_count"]
    if type(eligible) is not int or not 0 < eligible <= count:
        raise JudgeLearningError("supplement promotion needs untouched evaluation cases")
    if type(raw["native_gold_binding_count"]) is not int or raw["native_gold_binding_count"] != count:
        raise JudgeLearningError("supplement promotion needs native gold for every case")
    coverage = _fields(raw["decision_coverage_counts"], required=set(SUPPLEMENT_PROMOTION_DECISIONS),
                       label="supplement decision coverage")
    rows = raw["evaluation_gold_decisions"]
    if not isinstance(rows, list) or len(rows) != eligible:
        raise JudgeLearningError("supplement evaluation-only gold count differs")
    seen, derived = set(), dict.fromkeys(SUPPLEMENT_PROMOTION_DECISIONS, 0)
    for entry in rows:
        row = _fields(entry, required={"case", "expected"}, label="supplement evaluation gold")
        case = _text(row["case"], "supplement evaluation case")
        expected = _text(row["expected"], "supplement evaluation gold outcome")
        if case in seen or expected not in derived:
            raise JudgeLearningError("supplement evaluation gold repeats a case or has an unknown outcome")
        seen.add(case)
        derived[expected] += 1
    if (any(type(n) is not int or n <= 0 for n in coverage.values()) or coverage != derived
            or set(raw["covered_categories"]) != set(derived)):
        raise JudgeLearningError("supplement promotion needs all three typed evaluation outcomes")


def validate_source_error_metrics(value: object, case_count: int) -> dict[str, Any]:
    """Validate category denominators; unresolved counts may overlap."""
    metrics = _fields(value, required={"typos", "corrected_result_needed"},
                      label="source-error promotion metrics")
    for category, counts in metrics.items():
        row = _fields(counts, required=set(SOURCE_ERROR_METRIC_COUNTS) | {"accuracy"}, label=category)
        if any(type(row[key]) is not int or row[key] < 0 for key in SOURCE_ERROR_METRIC_COUNTS):
            raise JudgeLearningError("source-error metric counts must be nonnegative integers")
        assessed, scored = row["assessed_cases"], row["scored_cases"]
        unresolved = [row["expected_unresolved"], row["prediction_unresolved"]]
        if (assessed + row["unassessed_cases"] != case_count
                or max(unresolved) > assessed
                or not max(0, assessed - sum(unresolved)) <= scored <= assessed - max(unresolved)
                or scored != sum(row[k] for k in ("true_positive", "false_positive", "false_negative", "true_negative"))):
            raise JudgeLearningError("source-error metric denominators are inconsistent")
        accuracy = (row["true_positive"] + row["true_negative"]) / scored if scored else None
        if row["accuracy"] != accuracy or isinstance(row["accuracy"], bool):
            raise JudgeLearningError("source-error metric accuracy differs from its counts")
    return dict(metrics)


def source_error_coverage_counts(value: object) -> dict[str, int]:
    """Derive coverage from minimal evaluation-only case/category gold rows."""
    if not isinstance(value, list):
        raise JudgeLearningError("evaluation gold-category outcomes must be a list")
    counts = dict.fromkeys(SOURCE_ERROR_PROMOTION_COVERAGE, 0)
    seen = set()
    for entry in value:
        row = _fields(entry, required={"case", "assessed_categories", "expected_category_outcomes"},
                      label="evaluation gold-category outcome")
        case = _text(row["case"], "evaluation gold-category case")
        if case in seen:
            raise JudgeLearningError("evaluation gold-category outcomes repeat a case")
        seen.add(case)
        categories = set(_string_list(row["assessed_categories"], "assessed source-error categories", nonempty=True))
        if not categories <= {"typos", "corrected_result_needed"}:
            raise JudgeLearningError("evaluation gold-category outcome uses unsupported categories")
        outcomes = _fields(row["expected_category_outcomes"], required=categories, label="expected source-error categories")
        for category, outcome in outcomes.items():
            if outcome is not None and type(outcome) is not bool:
                raise JudgeLearningError("expected source-error categories require boolean or null outcomes")
            if type(outcome) is bool:
                counts[category + ("_present" if outcome else "_absent")] += 1
        if any(outcome is None for outcome in outcomes.values()):
            counts["unresolved_scope"] += 1
    return {key: counts[key] for key in sorted(counts)}


def _validate_source_error_promotion(raw: Mapping[str, Any], *, baseline_definition: Mapping[str, Any] | None) -> None:
    if raw["judgment_kind"] != "source_error_review" or raw["version_scope_bound"] is not True:
        raise JudgeLearningError("source-error promotion needs exact version-kind binding")
    for field in ("gold_set_sha256", "native_gold_binding_set_sha256"):
        _sha256(raw[field], f"source-error promotion {field}")
    count = raw["scored_case_count"]
    eligible = raw["eligible_evaluation_case_count"]
    if type(eligible) is not int or not 0 < eligible <= count:
        raise JudgeLearningError("source-error promotion needs untouched evaluation cases")
    if type(raw["native_gold_binding_count"]) is not int or raw["native_gold_binding_count"] != count:
        raise JudgeLearningError("source-error promotion needs exact native gold for every scored case")
    coverage = _fields(raw["category_coverage_counts"], required=set(SOURCE_ERROR_PROMOTION_COVERAGE),
                       label="source-error category coverage")
    if any(type(n) is not int or not 0 < n <= eligible for n in coverage.values()):
        raise JudgeLearningError("source-error promotion lacks typed category coverage")
    derived = source_error_coverage_counts(raw["evaluation_gold_category_outcomes"])
    if len(raw["evaluation_gold_category_outcomes"]) != eligible or derived != coverage:
        raise JudgeLearningError("source-error coverage differs from evaluation-only gold-category outcomes")
    if set(raw["covered_categories"]) != set(coverage):
        raise JudgeLearningError("source-error promotion coverage labels differ from typed counts")
    metrics = validate_source_error_metrics(raw["source_error_metrics"], count)
    for category, row in metrics.items():
        present, absent = coverage[category + "_present"], coverage[category + "_absent"]
        if (present + absent > eligible or present > row["true_positive"] + row["false_negative"]
                or absent > row["true_negative"] + row["false_positive"]):
            raise JudgeLearningError("source-error category coverage exceeds its outcome support")
    if coverage["unresolved_scope"] > sum(row["expected_unresolved"] for row in metrics.values()):
        raise JudgeLearningError("source-error unresolved coverage exceeds its gold support")
    if any(row["false_positive"] or row["false_negative"] for row in metrics.values()):
        raise JudgeLearningError("source-error promotion retains category errors")
    if baseline_definition is None:
        if raw["baseline_source_error_metrics"] is not None:
            raise JudgeLearningError("first source-error release cannot claim baseline metrics")
    else:
        validate_source_error_metrics(raw["baseline_source_error_metrics"], count)
    for field in ("new_source_error_false_positives", "new_source_error_false_negatives"):
        if type(raw[field]) is not int or raw[field] != 0:
            raise JudgeLearningError("candidate introduces source-error category regressions")
    if raw["new_false_matches"] != 0 or raw["new_false_exact"] != 0:
        raise JudgeLearningError("source-error promotion cannot use report-label error counts")


def promote_candidate(
    root: Path,
    version_id: str,
    evaluation: Mapping[str, Any],
    *,
    actor: str,
    authorization_ref: str,
    lesson_catalog_path: Path = DEFAULT_LESSON_CATALOG,
    feedback_log_path: Path = DEFAULT_FEEDBACK_LOG,
    registry_path: Path = DEFAULT_REGISTRY,
) -> str:
    registry_file = _resolve(root, registry_path)
    registry = read_json(registry_file)
    versions = validate_registry(registry)
    version = versions.get(version_id)
    if version is None or version["status"] != "candidate":
        raise JudgeLearningError("promotion target is not a current candidate")
    definition = version["definition"]
    feedback = validate_feedback_log(read_jsonl(_resolve(root, feedback_log_path)))
    catalog = read_json(_resolve(root, lesson_catalog_path))
    lessons = validate_lesson_catalog(
        catalog,
        feedback_events=feedback,
        require_current_sources=False,
        repository_root=root,
    )
    _require_current_lesson_refs(
        lessons,
        definition["lesson_refs"],
        feedback_events=feedback,
        repository_root=root,
        judgment_kind=version_judgment_kind(definition),
    )
    if (
        lesson_set_digest(lessons, definition["lesson_refs"])
        != definition["lesson_set_sha256"]
    ):
        raise JudgeLearningError("candidate lesson set changed before promotion")
    predecessor = definition["predecessor_version_id"]
    prior = versions.get(predecessor) if predecessor else None
    if predecessor and (prior is None or prior["status"] != "released"
            or _version_scope(prior["definition"]) != _version_scope(definition)):
        raise JudgeLearningError(
            "candidate predecessor is no longer the released baseline"
        )
    if version_judgment_kind(definition) == "result_relationship" and (
            "execution_prompt_ref" not in version or (prior is not None and "execution_prompt_ref" not in prior)):
        raise JudgeLearningError("native result promotion requires candidate and predecessor execution prompt bindings")
    artifact_pins: list[tuple[Path, str]] = []
    reviewed = _validate_promotion_evaluation(
        evaluation,
        definition=definition,
        baseline_definition=prior["definition"] if prior is not None else None,
        root=root,
        artifact_pins=artifact_pins,
        execution_prompt_ref=versions[version_id].get("execution_prompt_ref"),
        baseline_execution_prompt_ref=prior.get("execution_prompt_ref") if prior is not None else None,
    )
    transitions: list[dict[str, Any]] = []
    if predecessor:
        transitions.append(
            _transition(
                "retired",
                predecessor,
                actor=actor,
                authorization_ref=authorization_ref,
                reason=f"superseded by evaluated version {version_id}",
                successor_version_id=version_id,
            )
        )
    transitions.append(
        _transition(
            "released",
            version_id,
            actor=actor,
            authorization_ref=authorization_ref,
            evaluation={
                "evaluation_id": reviewed["evaluation_id"],
                "evaluation_sha256": digest(reviewed),
                "frozen_input_set_sha256": reviewed["frozen_input_set_sha256"],
                "run_manifest_set_sha256": reviewed["run_manifest_set_sha256"],
                "prediction_receipt_set_sha256": reviewed[
                    "prediction_receipt_set_sha256"
                ],
                "scored_case_count": reviewed["scored_case_count"],
                "limitations": reviewed["limitations"],
                **({"judgment_kind": version_judgment_kind(definition)}
                   if "judgment_kind" in definition else {}),
                **({key: reviewed[key] for key in ("gold_set_sha256", "native_gold_binding_set_sha256",
                    "candidate_evaluation_refs", "baseline_evaluation_refs")}
                   if version_judgment_kind(definition) in {"result_relationship", "presentation", "source_error_review", *SUPPLEMENT_PROMOTION_KINDS} else {}),
            },
        )
    )
    if any(hashlib.sha256(path.read_bytes()).hexdigest() != sha for path, sha in artifact_pins):
        raise JudgeLearningError("native evaluation artifacts changed before registry release")
    _append_registry_transitions(
        registry_file,
        transitions,
        expected_registry_sha256=digest(registry),
    )
    return version_id


def retire_version(
    root: Path,
    version_id: str,
    *,
    actor: str,
    authorization_ref: str,
    reason: str,
    successor_version_id: str | None = None,
    registry_path: Path = DEFAULT_REGISTRY,
) -> str:
    registry_file = _resolve(root, registry_path)
    registry = read_json(registry_file)
    versions = validate_registry(registry)
    version = versions.get(version_id)
    if version is None or version["status"] not in {"candidate", "released"}:
        raise JudgeLearningError("retirement target is not current")
    if successor_version_id is not None and successor_version_id not in versions:
        raise JudgeLearningError("retirement successor is not registered")
    if (successor_version_id is not None
            and _version_scope(versions[successor_version_id]["definition"]) != _version_scope(version["definition"])):
        raise JudgeLearningError("retirement successor belongs to another judgment kind")
    transition = _transition(
        "retired",
        version_id,
        actor=actor,
        authorization_ref=authorization_ref,
        reason=_text(reason, "retirement reason"),
        successor_version_id=successor_version_id,
    )
    _append_registry_transitions(
        registry_file,
        [transition],
        expected_registry_sha256=digest(registry),
    )
    return version_id


def _lesson_families(lesson: Mapping[str, Any]) -> set[str]:
    return {
        str(example["paper_family"])
        for example in lesson["positive_examples"] + lesson["negative_examples"]
    }


def select_lessons(
    lessons: Mapping[str, Mapping[str, Any]],
    *,
    lesson_refs: Sequence[str],
    lane: str,
    task_tags: Sequence[str],
    paper_family: str,
    max_lessons: int,
    judgment_kind: str | None = None,
) -> list[dict[str, Any]]:
    lane = _lane(lane)
    tags = set(_string_list(list(task_tags), "task applicability tags"))
    family = _text(paper_family, "task paper family")
    ranked: list[tuple[int, str, dict[str, Any]]] = []
    for reference in lesson_refs:
        lesson = lessons.get(reference)
        if lesson is None:
            raise JudgeLearningError(
                f"judge version cites missing lesson `{reference}`"
            )
        if lesson["lane"] != lane:
            raise JudgeLearningError("judge version selects a lesson from another lane")
        if lesson.get("judgment_kind", lesson["lane"]) != (judgment_kind or lane):
            raise JudgeLearningError("judge version selects a lesson from another judgment kind")
        if family.casefold() in {value.casefold() for value in _lesson_families(lesson)}:
            continue
        include = set(lesson["applicability_tags"])
        exclude = set(lesson["exclusion_tags"])
        if tags & exclude:
            continue
        overlap = tags & include
        if "general" not in include and not overlap:
            continue
        ranked.append((-len(overlap), reference, dict(lesson)))
    ranked.sort(key=lambda row: (row[0], row[1]))
    return [lesson for _, _, lesson in ranked[:max_lessons]]


def _project_example(example: Mapping[str, Any], *, root: Path = ROOT) -> dict[str, Any]:
    if "candidate_example_ref" in example:
        binding = _source_lesson_example(example, "projected source-only example", root)
        inputs = _retained_example_json(root, binding["input_set_ref"], "source-only example inputs")
        gold = _retained_example_json(root, binding["gold_set_ref"], "source-only example gold")
        case = next(case for case in inputs["cases"] if case["id"] == binding["case_id"])
        return {"id": example["id"], "paper_family": binding["paper_family"], "split": binding["split"],
                "input": case["input"], "reviewed_decision": gold["cases"][binding["case_id"]]["expected_output"],
                "reason": example["reason"]}
    return {
        key: example[key]
        for key in (
            "id",
            "paper_family",
            "split",
            "input",
            "reviewed_decision",
            "reason",
        )
    }


def _project_lesson(lesson: Mapping[str, Any], *, root: Path = ROOT) -> dict[str, Any]:
    projected = {
        "id": lesson["id"],
        "version": lesson["version"],
        "lane": lesson["lane"],
        "title": lesson["title"],
        "rule": lesson["rule"],
        "applicability_tags": lesson["applicability_tags"],
        "exclusion_tags": lesson["exclusion_tags"],
        "exclusion_rule": lesson["exclusion_rule"],
        "positive_examples": [
            _project_example(example, root=root) for example in lesson["positive_examples"]
        ],
        "negative_examples": [
            _project_example(example, root=root) for example in lesson["negative_examples"]
        ],
    }
    if "judgment_kind" in lesson:
        projected["judgment_kind"] = lesson["judgment_kind"]
    return projected


def prepare_run(
    root: Path,
    *,
    lane: str,
    judgment_kind: str | None = None,
    task_id: str,
    task_split: str,
    paper_family: str,
    task_tags: Sequence[str],
    judge_visible_input: object,
    model_runtime_identity: str,
    version_id: str | None = None,
    mode: str = "production",
    lesson_catalog_path: Path = DEFAULT_LESSON_CATALOG,
    feedback_log_path: Path = DEFAULT_FEEDBACK_LOG,
    registry_path: Path = DEFAULT_REGISTRY,
    include_execution_prompt: bool = False,
) -> tuple[dict[str, Any], dict[str, Any]]:
    lane = _lane(lane)
    kind = judgment_kind or lane
    if JUDGMENT_KIND_LANES.get(kind) != lane:
        raise JudgeLearningError("requested judgment kind does not belong to its lane")
    task_id = _text(task_id, "judge task id")
    family = _text(paper_family, "judge task paper family")
    tags = sorted(_string_list(list(task_tags), "judge task tags"))
    if task_split not in {"production", "development", "regression", "evaluation"}:
        raise JudgeLearningError("judge task split is unsupported")
    if mode not in {"production", "development"}:
        raise JudgeLearningError("judge run mode must be production or development")
    _text(model_runtime_identity, "model/runtime identity")
    if not isinstance(judge_visible_input, Mapping) or not judge_visible_input:
        raise JudgeLearningError("judge-visible input must be a nonempty object")
    assert_input_only(judge_visible_input, lane=lane)
    registry = read_json(_resolve(root, registry_path))
    versions = validate_registry(registry)
    if version_id is None:
        candidates = [
            key
            for key, value in versions.items()
            if value["status"] == "released" and _version_scope(value["definition"]) == (lane, kind)
        ]
        if len(candidates) != 1:
            raise JudgeLearningError(
                "judge lane does not have exactly one released version"
            )
        version_id = candidates[0]
    version = versions.get(version_id)
    if version is None or version["definition"]["lane"] != lane:
        raise JudgeLearningError(
            "requested judge version is missing or belongs to another lane"
        )
    definition = version["definition"]
    if "judgment_kind" in definition and version_judgment_kind(definition) != kind:
        raise JudgeLearningError("requested judge version belongs to another judgment kind")
    if mode == "production" and version_judgment_kind(definition) != kind:
        raise JudgeLearningError("production dispatch needs a version released for its exact judgment kind")
    if mode == "production" and version["status"] != "released":
        raise JudgeLearningError(
            "production dispatch requires a released judge version"
        )
    if mode == "development" and version["status"] not in {"candidate", "released"}:
        raise JudgeLearningError(
            "development dispatch requires a current candidate or release"
        )

    feedback = validate_feedback_log(read_jsonl(_resolve(root, feedback_log_path)))
    catalog = read_json(_resolve(root, lesson_catalog_path))
    lesson_index = validate_lesson_catalog(
        catalog,
        feedback_events=feedback,
        require_current_sources=False,
        repository_root=root,
    )
    definition = version["definition"]
    _require_current_lesson_refs(
        lesson_index,
        definition["lesson_refs"],
        feedback_events=feedback,
        repository_root=root,
        judgment_kind=kind,
    )
    catalog_sha = lesson_catalog_digest(catalog)
    if (
        lesson_set_digest(lesson_index, definition["lesson_refs"])
        != definition["lesson_set_sha256"]
    ):
        raise JudgeLearningError(
            "judge version is bound to another lesson-set snapshot"
        )
    selected = select_lessons(
        lesson_index,
        lesson_refs=definition["lesson_refs"],
        lane=lane,
        task_tags=tags,
        paper_family=family,
        max_lessons=definition["max_lessons"],
        judgment_kind=kind,
    )
    projected = [_project_lesson(lesson, root=root) for lesson in selected]
    packet_core = {
        "schema": 1,
        "acceptance_credential": False,
        "lane": lane,
        "judge_version_id": version_id,
        "judge_version_status": version["status"],
        "prompt_version": definition["prompt_version"],
        "decision_policy_version": definition["decision_policy_version"],
        "lesson_catalog_sha256": catalog_sha,
        "lesson_set_sha256": definition["lesson_set_sha256"],
        "selection_rule_version": definition["selection_rule_version"],
        "task_id": task_id,
        "task_split": task_split,
        "paper_family": family,
        "task_tags": tags,
        "lessons": projected,
    }
    if "judgment_kind" in definition:
        packet_core["version_judgment_kind"] = version_judgment_kind(definition)
    execution_ref = version.get("execution_prompt_ref") if include_execution_prompt else None
    if execution_ref is not None:
        packet_core["execution_prompt_ref"] = validate_execution_prompt_ref(execution_ref, repository_root=root)
    packet = {**packet_core, "packet_sha256": digest(packet_core)}
    input_sha = digest(judge_visible_input)
    selected_example_rows = [
        example
        for lesson in projected
        for key in ("positive_examples", "negative_examples")
        for example in lesson[key]
    ]
    manifest_core = {
        "schema": 1,
        "acceptance_credential": False,
        "pre_prediction": True,
        "mode": mode,
        "task_id": task_id,
        "task_split": task_split,
        "paper_family": family,
        "task_tags": tags,
        "lane": lane,
        "judge_version_id": version_id,
        "judge_version_status": version["status"],
        "model_runtime_identity": model_runtime_identity.strip(),
        "prompt_version": definition["prompt_version"],
        "decision_policy_version": definition["decision_policy_version"],
        "lesson_catalog_sha256": catalog_sha,
        "lesson_set_sha256": definition["lesson_set_sha256"],
        "lesson_packet_sha256": packet["packet_sha256"],
        "selection_rule_version": definition["selection_rule_version"],
        "input_sha256": input_sha,
        "selected_lesson_ids": [lesson_ref(lesson) for lesson in selected],
        "selected_lesson_sha256s": [digest(lesson) for lesson in projected],
        "selected_example_ids": [example["id"] for example in selected_example_rows],
        "selected_example_sha256s": [
            digest(example) for example in selected_example_rows
        ],
    }
    if "judgment_kind" in definition:
        manifest_core["version_judgment_kind"] = version_judgment_kind(definition)
    if execution_ref is not None:
        manifest_core["execution_prompt_ref"] = packet_core["execution_prompt_ref"]
    manifest = {
        **manifest_core,
        "run_id": "judge-run-" + digest(manifest_core),
        "created_at": _now(),
    }
    return packet, manifest


def _validate_projected_example(
    value: object,
    *,
    lane: str,
    current_paper_family: str,
    label: str,
    judgment_kind: str | None = None,
) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "id",
            "paper_family",
            "split",
            "input",
            "reviewed_decision",
            "reason",
        },
        label=label,
    )
    _text(raw["id"], f"{label} id")
    family = _text(raw["paper_family"], f"{label} paper family")
    if family.casefold() == current_paper_family.casefold():
        raise JudgeLearningError(
            f"{label} leaks an example from the current paper family"
        )
    if raw["split"] not in LESSON_SPLITS:
        raise JudgeLearningError(f"{label} has an unsupported learning split")
    if not isinstance(raw["input"], Mapping) or not raw["input"]:
        raise JudgeLearningError(f"{label} input must be a nonempty object")
    assert_input_only(raw["input"], lane=lane, label=f"{label} input")
    _decision(raw["reviewed_decision"], f"{label} reviewed decision")
    if judgment_kind == "source_error_review":
        from scripts import judge_evaluation as evaluation
        from scripts import judge_issuance as issuance
        try:
            issuance.assert_managed_input_only(raw["input"], lane=lane)
            evaluation.assert_input_only(raw["input"], label=f"{label} input")
            material = raw["input"].get("source_material")
            if not isinstance(material, Mapping) or not isinstance(material.get("source_input"), Mapping):
                raise JudgeLearningError(f"{label} lacks native source input")
            pin = _fields(material["source_input"].get("source_map_ref"),
                          required={"path", "sha256"}, label=f"{label} source map reference")
            _sha256(pin["sha256"], f"{label} source map version")
            if Path(family).parts != (family,) or pin["path"] != f"papers/{family}/audit/paper_statement_map.json":
                raise JudgeLearningError(f"{label} paper family differs from its native source owner")
            categories = evaluation._source_error_categories({"id": raw["id"], "input": raw["input"]})
            _, outcome = issuance._validate_judge_output(raw["reviewed_decision"], judgment_kind=judgment_kind)
            if set(outcome["category_outcomes"]) != categories:
                raise JudgeLearningError(f"{label} answer differs from its assessed category scope")
        except ValueError as exc:
            raise JudgeLearningError(f"invalid {label}: {exc}") from exc
    _text(raw["reason"], f"{label} reason")
    return dict(raw)


def _validate_projected_lesson(
    value: object,
    *,
    lane: str,
    current_paper_family: str,
    label: str,
    judgment_kind: str | None = None,
) -> dict[str, Any]:
    raw = _fields(
        value,
        required={
            "id",
            "version",
            "lane",
            "title",
            "rule",
            "applicability_tags",
            "exclusion_tags",
            "exclusion_rule",
            "positive_examples",
            "negative_examples",
        },
        optional={"judgment_kind"},
        label=label,
    )
    identifier = _text(raw["id"], f"{label} id")
    if not LESSON_ID_RE.fullmatch(identifier):
        raise JudgeLearningError(f"{label} id is not stable lowercase text")
    if type(raw["version"]) is not int or raw["version"] < 1:
        raise JudgeLearningError(f"{label} version must be a positive integer")
    if raw["lane"] != lane:
        raise JudgeLearningError(f"{label} belongs to another judge lane")
    kind = judgment_kind or lane
    if raw.get("judgment_kind", raw["lane"]) != kind or (
        "judgment_kind" in raw and kind != "source_error_review"
    ):
        raise JudgeLearningError(f"{label} belongs to another judgment kind")
    _text(raw["title"], f"{label} title")
    _text(raw["rule"], f"{label} rule")
    include_tags = _string_list(
        raw["applicability_tags"], f"{label} applicability tags", nonempty=True
    )
    exclude_tags = _string_list(raw["exclusion_tags"], f"{label} exclusion tags")
    if set(include_tags) & set(exclude_tags):
        raise JudgeLearningError(f"{label} has conflicting applicability tags")
    _text(raw["exclusion_rule"], f"{label} exclusion rule")
    for polarity in ("positive", "negative"):
        examples = raw[f"{polarity}_examples"]
        if not isinstance(examples, list) or not examples:
            raise JudgeLearningError(f"{label} needs a {polarity} example")
        for index, example in enumerate(examples):
            _validate_projected_example(
                example,
                lane=lane,
                current_paper_family=current_paper_family,
                label=f"{label} {polarity} example {index}",
                judgment_kind=kind,
            )
    return dict(raw)






def validate_all(
    root: Path,
    *,
    feedback_log_path: Path = DEFAULT_FEEDBACK_LOG,
    lesson_catalog_path: Path = DEFAULT_LESSON_CATALOG,
    registry_path: Path = DEFAULT_REGISTRY,
) -> dict[str, int]:
    feedback = validate_feedback_log(read_jsonl(_resolve(root, feedback_log_path)))
    catalog = read_json(_resolve(root, lesson_catalog_path))
    lessons = validate_lesson_catalog(
        catalog,
        feedback_events=feedback,
        require_current_sources=False,
        repository_root=root,
    )
    registry = read_json(_resolve(root, registry_path))
    versions = validate_registry(registry)
    for version in versions.values():
        definition = version["definition"]
        if not set(definition["lesson_refs"]) <= set(lessons):
            raise JudgeLearningError("registered version cites missing lesson content")
        if version["status"] in {"candidate", "released"}:
            _require_current_lesson_refs(
                lessons,
                definition["lesson_refs"],
                feedback_events=feedback,
                repository_root=root,
                judgment_kind=version_judgment_kind(definition),
            )
        if (
            lesson_set_digest(lessons, definition["lesson_refs"])
            != definition["lesson_set_sha256"]
        ):
            raise JudgeLearningError("registered version cites changed lesson content")
    return {
        "feedback_events": len(feedback),
        "lessons": len(lessons),
        "versions": len(versions),
    }


def initialize_workspace(root: Path) -> None:
    """Create an empty private workspace without replacing existing data."""
    try:
        root.mkdir(mode=0o700)
    except FileExistsError as exc:
        raise JudgeLearningError(f"workspace already exists: {root}") from exc
    feedback = root / DEFAULT_FEEDBACK_LOG
    feedback.parent.mkdir(parents=True, mode=0o700)
    feedback.touch(mode=0o600, exist_ok=False)
    _write_new_json(root / DEFAULT_LESSON_CATALOG, {
        "schema": 1, "catalog_id": "local-judge-lessons", "privacy": "private", "lessons": [],
    })
    _write_new_json(root / DEFAULT_REGISTRY, empty_registry())
    validate_all(root)


def _entry(path: Path) -> dict[str, Any]:
    return read_json(path)


def _path_argument(value: str) -> Path:
    return Path(value)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    subparsers = parser.add_subparsers(dest="command", required=True)
    subparsers.add_parser("init", help="create a new empty feedback workspace at --root")

    for command, kind in (
        ("append-feedback", "feedback"),
        ("append-adjudication", "adjudication"),
        ("append-supersession", "supersession"),
    ):
        child = subparsers.add_parser(command)
        child.set_defaults(event_kind=kind)
        child.add_argument("--entry", type=Path, required=True)
        child.add_argument("--log", type=_path_argument, default=DEFAULT_FEEDBACK_LOG)

    portable = subparsers.add_parser("append-portable-feedback")
    portable.add_argument("--comparison", type=Path, required=True,
                          help="portable comparison JSON, relative to root")
    portable.add_argument("--comparison-id", required=True)
    portable.add_argument("--reviewed-sha256", required=True,
                          help="digest of the comparison bytes shown to the reviewer")
    portable.add_argument("--reviewer", required=True)
    portable.add_argument("--paper-family", required=True,
                          help="shared family identifier for evaluation splits")
    portable.add_argument("--reason", required=True)
    portable.add_argument("--evidence", action="append", default=[],
                          help="additional human-supplied evidence reference; may be repeated")
    portable.add_argument("--new-label")
    portable.add_argument("--new-grade", choices=("very_minor", "minor", "substantive", "unassessed"))
    portable.add_argument("--grade-confidence", choices=("tentative", "firm"),
                          help="assessor's confidence in the proposed impact grade")
    portable.add_argument("--confirm", action="store_true",
                          help="confirm the existing classification without changing it")
    portable.add_argument("--log", type=_path_argument, default=DEFAULT_FEEDBACK_LOG)

    snapshot = subparsers.add_parser("snapshot-portable-feedback")
    snapshot.add_argument("--partner", type=Path, required=True,
                          help="collaborator checkout; snapshots stay outside it")
    snapshot.add_argument("--comparison", type=Path, required=True)
    snapshot.add_argument("--source", type=Path, required=True)
    snapshot.add_argument("--target", type=Path, required=True)
    snapshot.add_argument("--bindings", type=Path,
                          help="portable target bindings for checking the shown source map and target bytes")
    snapshot.add_argument("--preamble", type=Path,
                          help="shown target preamble, required when its selected binding pins one")
    snapshot.add_argument("--intake", type=Path,
                          help="intake required when comparisons reference source-error findings")

    prepared = subparsers.add_parser("append-snapshot-feedback")
    prepared.add_argument("--partner", type=Path, required=True)
    prepared.add_argument("--snapshot", type=Path, required=True, help="snapshot receipt relative to root")
    prepared.add_argument("--snapshot-sha256", required=True)
    subject = prepared.add_mutually_exclusive_group(required=True)
    subject.add_argument("--comparison-id")
    subject.add_argument("--finding-id", help="assess impact on an intake source or formalization finding")
    prepared.add_argument("--reviewer", required=True)
    prepared.add_argument("--paper-family", required=True)
    prepared.add_argument("--reason", required=True)
    prepared.add_argument("--new-label")
    prepared.add_argument("--new-grade", choices=("very_minor", "minor", "substantive", "unassessed"))
    prepared.add_argument("--grade-confidence", choices=("tentative", "firm"),
                          help="assessor's confidence in the proposed impact grade")
    prepared.add_argument("--confirm", action="store_true")
    prepared.add_argument("--log", type=_path_argument, default=DEFAULT_FEEDBACK_LOG)

    validate = subparsers.add_parser("validate")
    validate.add_argument(
        "--feedback-log", type=_path_argument, default=DEFAULT_FEEDBACK_LOG
    )
    validate.add_argument(
        "--lesson-catalog", type=_path_argument, default=DEFAULT_LESSON_CATALOG
    )
    validate.add_argument("--registry", type=_path_argument, default=DEFAULT_REGISTRY)

    example = subparsers.add_parser("validate-example")
    example.add_argument("--example", type=Path, required=True)

    register = subparsers.add_parser("register-candidate")
    register.add_argument("--definition", type=Path, required=True)
    register.add_argument("--actor", required=True)
    register.add_argument("--authorization-ref", required=True)
    register.add_argument(
        "--feedback-log", type=_path_argument, default=DEFAULT_FEEDBACK_LOG
    )
    register.add_argument(
        "--lesson-catalog", type=_path_argument, default=DEFAULT_LESSON_CATALOG
    )
    register.add_argument("--registry", type=_path_argument, default=DEFAULT_REGISTRY)

    promote = subparsers.add_parser("promote")
    promote.add_argument("--version", required=True)
    promote.add_argument("--evaluation", type=Path, required=True)
    promote.add_argument("--actor", required=True)
    promote.add_argument("--authorization-ref", required=True)
    promote.add_argument(
        "--feedback-log", type=_path_argument, default=DEFAULT_FEEDBACK_LOG
    )
    promote.add_argument(
        "--lesson-catalog", type=_path_argument, default=DEFAULT_LESSON_CATALOG
    )
    promote.add_argument("--registry", type=_path_argument, default=DEFAULT_REGISTRY)

    retire = subparsers.add_parser("retire")
    retire.add_argument("--version", required=True)
    retire.add_argument("--actor", required=True)
    retire.add_argument("--authorization-ref", required=True)
    retire.add_argument("--reason", required=True)
    retire.add_argument("--successor")
    retire.add_argument("--registry", type=_path_argument, default=DEFAULT_REGISTRY)

    return parser.parse_args()


def main() -> int:
    args = parse_args()
    root = args.root.resolve()
    if args.command == "init":
        initialize_workspace(root)
        print(f"Initialized {root}")
        return 0
    if args.command == "snapshot-portable-feedback":
        print(json.dumps(snapshot_portable_feedback(root, args.partner, args.comparison,
                                                    args.source, args.target, bindings=args.bindings,
                                                    preamble=args.preamble, intake=args.intake), sort_keys=True))
        return 0
    if args.command == "append-snapshot-feedback":
        partner = args.partner.resolve()
        if (not partner.is_dir() or not _feedback_root_disjoint(root, partner)
                or root.stat().st_mode & 0o077):
            raise JudgeLearningError("feedback root must be outside both checkouts")
        log_path = (root / args.log).resolve()
        if (args.log.is_absolute() or not log_path.is_relative_to(root) or log_path == root
                or log_path.relative_to(root).parts[0] in {"subjects", "context", "snapshots"}):
            raise JudgeLearningError("feedback log must stay in the private root")
        entry = portable_feedback_from_snapshot(
            root, args.snapshot, args.snapshot_sha256, args.comparison_id, reviewer=args.reviewer,
            paper_family=args.paper_family, reason=args.reason, new_label=args.new_label,
            new_grade=args.new_grade, grade_confidence=args.grade_confidence,
            confirm=args.confirm, finding_id=args.finding_id)
        guards = [ref for ref in entry["evidence_refs"] if "#sha256=" in ref]
        print(append_feedback_event(root, entry, event_kind="feedback", log_path=args.log,
                                    evidence_guard=guards))
        return 0
    if args.command == "append-portable-feedback":
        entry = portable_comparison_feedback(
            root, args.comparison, args.comparison_id, expected_sha256=args.reviewed_sha256,
            reviewer=args.reviewer, reason=args.reason, paper_family=args.paper_family,
            new_label=args.new_label, new_grade=args.new_grade, grade_confidence=args.grade_confidence,
            evidence_refs=args.evidence,
            confirm=args.confirm)
        guard = {"subject_record_ref": {"path": args.comparison.as_posix(), "sha256": args.reviewed_sha256},
                 "unit_origin_pointer": entry["evidence_refs"][0].rsplit("#", 1)[1]}
        print(append_feedback_event(root, entry, event_kind="feedback", log_path=args.log, subject_guard=guard))
        return 0
    if args.command == "validate-example":
        print(json.dumps(validate_candidate_source_error_example(
            _entry(args.example), repository_root=root,
        ), sort_keys=True))
        return 0
    if args.command.startswith("append-"):
        identifier = append_feedback_event(
            root,
            _entry(args.entry),
            event_kind=args.event_kind,
            log_path=args.log,
        )
        print(identifier)
        return 0
    if args.command == "validate":
        print(
            json.dumps(
                validate_all(
                    root,
                    feedback_log_path=args.feedback_log,
                    lesson_catalog_path=args.lesson_catalog,
                    registry_path=args.registry,
                ),
                sort_keys=True,
            )
        )
        return 0
    if args.command == "register-candidate":
        print(
            register_candidate(
                root,
                _entry(args.definition),
                actor=args.actor,
                authorization_ref=args.authorization_ref,
                feedback_log_path=args.feedback_log,
                lesson_catalog_path=args.lesson_catalog,
                registry_path=args.registry,
            )
        )
        return 0
    if args.command == "promote":
        print(
            promote_candidate(
                root,
                args.version,
                _entry(args.evaluation),
                actor=args.actor,
                authorization_ref=args.authorization_ref,
                feedback_log_path=args.feedback_log,
                lesson_catalog_path=args.lesson_catalog,
                registry_path=args.registry,
            )
        )
        return 0
    if args.command == "retire":
        print(
            retire_version(
                root,
                args.version,
                actor=args.actor,
                authorization_ref=args.authorization_ref,
                reason=args.reason,
                successor_version_id=args.successor,
                registry_path=args.registry,
            )
        )
        return 0
    raise JudgeLearningError(f"unsupported command `{args.command}`")


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except JudgeLearningError as exc:
        raise SystemExit(f"judge feedback learning: {exc}") from exc

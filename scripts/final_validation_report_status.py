#!/usr/bin/env python3
"""Lightweight controlled-status checks for human-facing final reports.

The closeout planner uses these lightweight checks before expensive evidence
or Lean work. Public reports and the website share the same display policy;
the underlying mathematical status and evidence are unchanged.
"""

from __future__ import annotations

import json
import re
from collections.abc import Mapping
from pathlib import Path


CONTROLLED_PAPER_STATUSES = frozenset(
    {
        "formalized",
        "formalized with caveat",
        "conditional",
        "partially formalized",
        "not formalized",
        "paper draft",
        "not started",
    }
)
FINAL_REPORT_STATUS_LINE_RE = re.compile(
    r"^\s*(?:[-*+]\s*)?(?:Completion status|Lean formalization status)\s*:\s*"
    r"(?P<status>.+?)\s*$"
)
FINAL_REPORT_CLOSEOUT_STATUS_RE = re.compile(
    r"(?mi)^##+\s+(?:\d+\.\s*)?Closeout\s+Status\b"
)
_STATUS_LABELS = (
    "partially formalized",
    "formalized with caveat",
    "not formalized",
    "paper draft",
    "not started",
    "formalized",
    "conditional",
    "complete",
    "completed",
)


def normalized_paper_status(value: object) -> str:
    """Return one status spelling suitable for exact controlled comparisons."""

    return value.strip().lower() if isinstance(value, str) else ""


def public_display_status(status: str) -> str:
    """Display the paper-owned status without inferring coverage."""

    if status == "formalized with caveat":
        return "formalized"
    if status == "conditional":
        return "partially formalized"
    return status


def public_reader_status(payload: Mapping) -> tuple[str, str | None]:
    """Return the reader label and any human-approved open-gap disclosure.

    A recorded decision governs presentation only; this check neither
    authenticates its attribution nor grants proof or closeout credit.
    """
    technical = normalized_paper_status(payload.get("status"))
    decision = payload.get("reader_status_decision")
    if decision is None:
        return public_display_status(technical), None
    if payload.get("repository_visibility") != "public" or technical != "partially formalized":
        raise ValueError("reader_status_decision requires a public, partially formalized technical status")
    fields = {"label", "human_decision_ref", "finding_ids", "gap_disclosure"}
    if not isinstance(decision, Mapping) or set(decision) != fields:
        raise ValueError("reader_status_decision must contain exactly " + ", ".join(sorted(fields)))
    items = decision["finding_ids"]
    if (decision["label"] != "formalized"
            or not isinstance(decision["human_decision_ref"], str)
            or not decision["human_decision_ref"].strip()
            or not isinstance(decision["gap_disclosure"], str)
            or not decision["gap_disclosure"].strip()
            or not isinstance(items, list) or not items
            or any(not isinstance(item, str) or not item.strip() or item != item.strip() for item in items)
            or len(set(items)) != len(items)):
        raise ValueError("reader_status_decision needs a Formalized label, human decision reference, unique gap findings, and gap disclosure")
    return "formalized", decision["gap_disclosure"].strip()


def reader_status_finding_errors(folder: Path, payload: Mapping) -> tuple[str, ...]:
    """Check decision links against existing scoped gap findings, without adopting them."""
    if payload.get("reader_status_decision") is None:
        return ()
    try:
        public_reader_status(payload)
        intake = json.loads((folder / "audit/result_classification_intake.json").read_text())
        if not isinstance(intake, Mapping):
            raise ValueError("intake must be an object")
        findings = intake["findings"]
        if not isinstance(findings, list) or intake.get("paper") != folder.name:
            raise ValueError("intake has no matching paper and findings")
        source_map = json.loads((folder / "audit/paper_statement_map.json").read_text())
        if (not isinstance(source_map, Mapping) or source_map.get("paper") != folder.name
                or not isinstance(source_map.get("items"), Mapping)):
            raise ValueError("source map has no matching paper and items")
        source_items = source_map["items"]
        for finding_id in payload["reader_status_decision"]["finding_ids"]:
            matches = [row for row in findings if isinstance(row, Mapping) and row.get("id") == finding_id]
            if len(matches) != 1:
                raise ValueError(f"finding {finding_id!r} must occur exactly once in the paper intake")
            finding = matches[0]
            scopes = finding.get("affected_scopes")
            if (finding.get("kind") not in {"unproved_obligation", "formalization_mismatch"}
                    or finding.get("consequence") not in {"possible_formalization_mismatch", "possible_proof_gap"}
                    or not isinstance(scopes, list)
                    or not any(isinstance(scope, Mapping) and scope.get("paper") == folder.name
                               and isinstance(scope.get("source_item_ids"), list)
                               and scope["source_item_ids"]
                               and all(isinstance(item, str) and item in source_items
                                       for item in scope["source_item_ids"])
                               for scope in scopes)):
                raise ValueError(f"finding {finding_id!r} must identify a scoped formalization gap")
    except (OSError, ValueError, TypeError, KeyError) as exc:
        return (f"reader-status gap linkage: {exc}",)
    return ()


def _report_expected_status(status: object) -> str:
    if not isinstance(status, Mapping):
        return normalized_paper_status(status)
    technical_status = normalized_paper_status(status.get("status"))
    if status.get("repository_visibility") != "public":
        return technical_status
    return public_reader_status(status)[0]


def final_report_declared_statuses(report_text: str) -> set[str]:
    """Extract controlled whole-paper statuses from the Closeout Status section.

    Historical discussion and fenced examples do not count. The parser accepts
    ordinary Markdown emphasis around a controlled status and a trailing
    explanatory clause, but never derives status from theorem text.
    """

    statuses: set[str] = set()
    heading_level: int | None = None
    in_fence = False
    for raw_line in report_text.splitlines():
        stripped = raw_line.lstrip()
        if stripped.startswith(("```", "~~~")):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        if heading_level is None:
            heading = FINAL_REPORT_CLOSEOUT_STATUS_RE.match(raw_line)
            if heading is None:
                continue
            marker = re.match(r"^(#+)", raw_line)
            if marker is None:
                continue
            heading_level = len(marker.group(1))
            continue
        next_heading = re.match(r"^(#+)\s+", raw_line)
        if next_heading is not None and len(next_heading.group(1)) <= heading_level:
            break
        line = re.sub(r"[`*_]", "", raw_line)
        match = FINAL_REPORT_STATUS_LINE_RE.match(line)
        if match is None:
            continue
        value = match.group("status").strip().lower()
        for label in _STATUS_LABELS:
            if re.match(rf"{re.escape(label)}(?=$|[\s.;,:/])", value):
                statuses.add("formalized" if label in {"complete", "completed"} else label)
                break
    return statuses


def report_status_alignment_errors(status: object, report_text: str) -> tuple[str, ...]:
    """Check the reader label from a status payload, or a legacy status string.

    Public payloads use the shared reader labels. Private payloads and
    string-only callers retain exact technical-status comparison.
    """

    try:
        normalized_status = _report_expected_status(status)
        gap = (public_reader_status(status)[1]
               if isinstance(status, Mapping) and status.get("repository_visibility") == "public"
               else None)
    except (OSError, ValueError) as exc:
        return (f"final validation report display policy is unreadable: {exc}",)
    declared = final_report_declared_statuses(report_text)
    errors: list[str] = []
    if len(declared) > 1:
        errors.append(
            "final validation report has mutually exclusive whole-paper status "
            "declarations in its Closeout Status section: "
            + ", ".join(sorted(declared))
        )
    if gap:
        def normalize(value: str) -> str:
            return re.sub(r"\s+", " ", re.sub(r"[`*_]", "", value)).strip().casefold()
        visible = re.sub(r"<!--.*?-->", "", report_text, flags=re.DOTALL)
        visible = re.sub(r"(?ms)^\s*(```|~~~).*?^\s*\1\s*$", "", visible)
        if normalize(gap) not in normalize(visible):
            errors.append("final validation report must disclose the recorded reader-status gap")
    if normalized_status not in CONTROLLED_PAPER_STATUSES:
        return tuple(errors)
    if not declared:
        errors.append(
            "final validation report has no parseable controlled whole-paper status "
            "in its Closeout Status section; its expected reader label is "
            f"(`{normalized_status}`)"
        )
    elif declared != {normalized_status}:
        errors.append(
            "final validation report declares `"
            + ", ".join(sorted(declared))
            + "` in its Closeout Status section, but the reader label derived "
            + f"from paper-local status.json is `{normalized_status}`"
        )
    return tuple(errors)

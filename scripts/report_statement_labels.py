"""Validate the final reader's statement headings, without classifying prose.

Call after the ordinary release checks have authenticated the public link
record, source files and row identities. This is a presentation check only.
"""
from __future__ import annotations

from collections.abc import Mapping
from functools import lru_cache
from itertools import combinations
import re
from typing import NamedTuple

from scripts import public_release_result_index as result_index
from scripts.classification_rules import SHA, policy
from scripts.final_validation_report_sections import (
    _HEADING, _TABLE_SEPARATOR, _table_cells, _visible_lines, section_four_result_table,
)
from scripts.result_classification_v2 import LABEL_ORDER, label_text


class StatementCell(NamedTuple):
    labels: tuple[str, ...]
    grades: dict[str, str]
    explanation: str


# The typed impact grade is distinct from qualification certainty.
_GRADES = {"very_minor": "very minor", "minor": "minor", "substantive": "substantive"}
_UNGRADED = {"exact", "source_clarification"}
_CELL = re.compile(r"\*\*([^*\r\n]+)\.\*\*(?: (\S(?:[^\r\n]*\S)?))?")
_PART = re.compile(r"([^();]+?)(?: \(([^()]+)\))?")


@lru_cache(maxsize=2)
def _forms(policy_version):
    """Use the owner's wording and order, including its abbreviated suffixes."""
    selected = policy(policy_version)
    keys = [k for k in LABEL_ORDER if k in selected["labels"]]
    composable = [k for k in keys if k not in {"incorrect", "exact"}]
    groups = [(k,) for k in keys]
    for size in range(2, len(composable) + 1):
        groups.extend(combinations(composable, size))
    forms = {group: tuple(label_text(group, comparison_policy=selected).split("; "))
             for group in groups}
    return forms, {words: group for group, words in forms.items()}


def format_heading(labels, grades=None, *, policy_version=None) -> str:
    """Render ordered label IDs and optional per-label impact IDs as bold Markdown."""
    if not isinstance(labels, (list, tuple)) or not all(isinstance(k, str) for k in labels):
        raise ValueError("Expected an ordered sequence of statement labels")
    terms = _forms(policy_version)[0].get(tuple(labels))
    if not terms:
        raise ValueError("Unknown, incompatible or unordered statement labels")
    if grades is None:
        grades = {}
    if (not isinstance(grades, Mapping) or not set(grades) <= set(labels) - _UNGRADED
            or any(not isinstance(g, str) or g not in _GRADES for g in grades.values())):
        raise ValueError("Invalid or misplaced statement impact grade")
    parts = [word + (f" ({_GRADES[grades[k]]})" if k in grades else "")
             for k, word in zip(labels, terms, strict=True)]
    return "**" + "; ".join(parts) + ".**"


def parse_cell(value, *, policy_version=None) -> StatementCell:
    """Read only a leading canonical heading. Never assign a label from a note."""
    match = _CELL.fullmatch(value) if isinstance(value, str) else None
    if not match:
        raise ValueError("Expected a leading bold statement label with the period inside")
    terms, impacts = [], {}
    for i, part in enumerate(match[1].split("; ")):
        item = _PART.fullmatch(part)
        if not item:
            raise ValueError("Malformed statement label or impact grade")
        terms.append(item[1])
        if item[2]:
            impacts[i] = item[2].replace(" ", "_")
    labels = _forms(policy_version)[1].get(tuple(terms))
    if not labels:
        raise ValueError("Unknown, incompatible or unordered statement labels")
    grades = {labels[i]: grade for i, grade in impacts.items()}
    if format_heading(labels, grades, policy_version=policy_version) != f"**{match[1]}.**":
        raise ValueError("Use the canonical spelling of the statement heading and grades")
    explanation = match[2] or ""
    if re.match(r"(?i)\((?:very[ _-]?minor|minor|substantive|suspected|unassessed)\)", explanation):
        raise ValueError("Misplaced grade or certainty outside the heading")
    if labels != ("exact",):
        # A structural minimum only. Human review still checks the substance.
        words = re.sub(r"\[[^]]*\]\([^)]*\)|<!--.*?-->|</?[A-Za-z][^<>]*>", "", explanation)
        if (not explanation.rstrip("”’\"'").endswith((".", "!", "?")) or len(re.findall(r"\w+", words)) < 2
                or re.fullmatch(r"(?i)(?:see(?: also)?(?: the)?(?: linked)?(?: memo| details| note| appendix| proof)?"
                                r"|see section [\d.]+|more (?:information|details)|proof correction"
                                r"|alternative proof)[ .!?]*", words)):
            raise ValueError("Explain the qualification in a sentence in the comparison cell")
    return StatementCell(labels, grades, explanation)


def _reader_rows(markdown):
    """Remove only the optional memo column before using the Section 4 parser."""
    lines = _visible_lines(markdown)
    inside = False
    first = None
    for i, line in enumerate(lines):
        if heading := _HEADING.match(line):
            inside = int(heading[1]) == 4
        cells = _table_cells(line) if inside else None
        if not cells:
            first = None
            continue
        if first is None:
            first = i
            width = len(cells)
            if width not in (2, 3) or (width == 3 and cells[2] != "More information"):
                raise ValueError("Unexpected Section 4 columns")
        if len(cells) != width:
            raise ValueError("Inconsistent Section 4 row width")
        if width == 3:
            if i == first + 1 and not _TABLE_SEPARATOR.fullmatch(cells[2].replace(" ", "")):
                raise ValueError("Malformed More information separator")
            lines[i] = f"| {cells[0]} | {cells[1]} |"
    rows, errors = section_four_result_table("\n".join(lines))
    if errors:
        raise ValueError("; ".join(errors))
    return rows


def validate_report(paper, markdown, record, *, policy_version=None) -> tuple[StatementCell, ...]:
    """Check each final comparison cell, including any projected context."""
    if (not isinstance(record, dict) or record.get("paper") != paper
            or not isinstance(record.get("source_files"), dict)
            or not isinstance(record.get("rows"), list)):
        raise ValueError(f"{paper}: expected a validated public report link record")
    sources = record["source_files"]
    if result_index.INDEX in sources and record.get("schema") != 3:
        pin = sources[result_index.INDEX]
        if (set(sources) != {result_index.INDEX} or not isinstance(pin, str)
                or not SHA.fullmatch(pin)
                or [r.sha256 for r in result_index.table(markdown)] !=
                   [r["row_sha256"] for r in record["rows"]]):
            raise ValueError(f"{paper}: invalid result index identity")
        return ()
    try:
        rows = _reader_rows(markdown)
    except ValueError as error:
        raise ValueError(f"{paper}: {error}") from error
    if len(rows) != len(record["rows"]):
        raise ValueError(f"{paper}: reader row count differs from the approved report")
    cells = []
    ordered = record["rows"]
    if "display_order" in record:
        by_key = {item["row_sha256"]: item for item in ordered}
        ordered = [by_key[key] for key in record["display_order"]]
    for n, (row, data) in enumerate(zip(rows, ordered, strict=True), 1):
        try:
            cell = parse_cell(row.comparison, policy_version=policy_version)
            if record.get("schema") in (2, 3) and data.get("categories") != {
                    k: cell.grades.get(k) for k in cell.labels}:
                raise ValueError("Rendered statement labels or grades disagree with row data")
            cells.append(cell)
        except ValueError as error:
            raise ValueError(f"{paper}: Section 4 row {n} ({row.result}): {error}") from error
    return tuple(cells)

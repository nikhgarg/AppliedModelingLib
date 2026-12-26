"""Structural public classification bindings for report coverage.

This checks public reporting data only. It does not authenticate a source,
establish a current semantic basis, or issue a review or release credential.
"""

from pathlib import Path
from typing import Mapping

from scripts.final_validation_report_sections import _result_row_sha256, section_four_result_table
from scripts.result_classification import digest, read_object
from scripts.result_classification_v2 import public_record_errors


def public_coverage_binding_errors(
    folder: Path, recorded: Mapping, *, report_text: str | None = None,
) -> tuple[str, ...]:
    """Compare a schema-3 binding to the actual public reporting projection.

    The visible table must contain exactly the public classification rows.
    Documentary rows outside that classification need a separate owner and
    deliberately fail this narrower structural check.
    """
    try:
        payload = read_object(folder / "audit/result_classification.json")
        problems = public_record_errors(payload)
        if problems:
            return tuple("public classification: " + problem for problem in problems)
        if payload["paper"] != folder.name:
            return ("public classification belongs to a different paper",)
        if report_text is None:
            report_text = (folder / "FINAL_VALIDATION_REPORT.md").read_text(encoding="utf-8")
        rows, row_errors = section_four_result_table(report_text)
        if row_errors:
            return tuple("public result table: " + error for error in row_errors)
        expected_rows = [
            _result_row_sha256(row["result"], row["comparison"])
            for row in payload["display_rows"]
        ]
        if [row.sha256 for row in rows] != expected_rows:
            return ("visible result table differs from the public classification",)
        expected = {
            "schema": 1,
            "component_rows": {
                cid: {"row_sha256": _result_row_sha256(row["result"], row["comparison"]),
                      "report_home": 4}
                for row in payload["display_rows"] for cid in row["component_ids"]
            },
            "supplement_homes": {
                sid: {"report_home": item["report_home"], "memo": item["memo"]}
                for sid, item in payload["supplements"].items()
            },
            "annotation_homes": {
                sid: {"report_home": item["report_home"], "memo": item["memo"]}
                for sid, item in payload["annotations"].items()
            },
            "mathematical_facts_sha256": digest({
                cid: component["comparison_sha256"]
                for cid, component in payload["components"].items()
            }),
        }
        if recorded != expected:
            return ("public classification component/extension report coverage is stale or incomplete",)
        return ()
    except (OSError, ValueError, TypeError, KeyError) as exc:
        return (f"public classification coverage: {exc}",)

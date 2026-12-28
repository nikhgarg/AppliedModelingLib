"""Bind an existing public comparison to its separately reviewed release.

Keep the reviewed digests with trusted release tooling. Each entry comes from
the independently checked public projection of a source-present review. Never
bootstrap a new approval from the checkout being validated. No source material
or reviewer information belongs here.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import re

from scripts.classification_rules import SHA, digest, read_object

BINDINGS = "scripts/public_release_review.json"


def reviewed_reports() -> dict:
    file = Path(__file__).with_name(Path(BINDINGS).name)
    if file.is_symlink() or not file.is_file():
        raise ValueError("Expected a regular reviewed report registry")
    data = read_object(file)
    reports = data.get("reports")
    if (set(data) != {"schema", "reports"} or type(data["schema"]) is not int
            or data["schema"] != 1 or not isinstance(reports, dict)):
        raise ValueError("Invalid reviewed report registry")
    for paper, pins in reports.items():
        if (not re.fullmatch(r"[A-Za-z0-9]+", paper) or not isinstance(pins, dict)
                or set(pins) != {"scope", "files", "content"}
                or any(not isinstance(v, str) or not SHA.fullmatch(v) for v in pins.values())):
            raise ValueError(f"{paper}: invalid reviewed report digests")
    return reports


def check_content(record, *, required: bool) -> None:
    """Also permit structural validation of new comparisons before selection."""
    paper = record["paper"]
    approved = reviewed_reports().get(paper)
    if approved is None:
        if required:
            raise ValueError(f"{paper}: no independent report review")
        return
    actual = digest({k: v for k, v in record.items() if k != "public_content_sha256"})
    if actual != record.get("public_content_sha256") or approved["content"] != actual:
        raise ValueError(f"{paper}: comparison differs from the independently reviewed content")


def check_files(paper: str, files: dict) -> None:
    if digest(files) != reviewed_reports().get(paper, {}).get("files"):
        raise ValueError(f"{paper}: files differ from the independently reviewed report")


def check_scope(paper: str, raw: bytes) -> None:
    if sha256(raw).hexdigest() != reviewed_reports().get(paper, {}).get("scope"):
        raise ValueError(f"{paper}: scope differs from the independently reviewed report")


def check_selection(scopes: dict) -> None:
    from scripts.public_release_documentation import REPORT_MODES
    selected = {name for name, scope in scopes.items() if scope["public_documentation"] in REPORT_MODES}
    if selected != set(reviewed_reports()):
        raise ValueError("Report selection differs from the independently reviewed inventory")

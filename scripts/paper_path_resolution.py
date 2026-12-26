#!/usr/bin/env python3
"""Platform-neutral paper-folder path validation for workflow entrypoints."""

from __future__ import annotations

from pathlib import Path


def resolve_paper_folder(root: Path, paper: str) -> Path | None:
    """Resolve one existing paper basename without accepting path expressions."""

    if not paper or paper in {".", ".."} or Path(paper).name != paper:
        return None
    papers_root = (root / "papers").resolve()
    folder = (papers_root / paper).resolve()
    try:
        folder.relative_to(papers_root)
    except ValueError:
        return None
    return folder if folder.is_dir() else None


def paper_lean_sources(folder: Path) -> list[Path]:
    """List active paper Lean files, excluding retained audit artifacts."""
    audit = folder / "audit"
    return sorted(path for path in folder.rglob("*.lean")
                  if path.is_file() and not path.is_relative_to(audit))


def is_paper_audit_artifact(path: Path, papers_root: Path) -> bool:
    """Identify a file below a paper's audit directory, not a live module."""
    try:
        parts = path.relative_to(papers_root).parts
    except ValueError:
        return False
    return len(parts) >= 3 and parts[1] == "audit"

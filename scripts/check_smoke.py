#!/usr/bin/env python3
"""Check a small worked example or the full set of reusable library examples.

Use --first for the single Gaussian example. The default pass builds the
examples' library dependencies. Paper roots require --include-papers.
"""

from __future__ import annotations

import argparse
import json
import subprocess
from pathlib import Path


try:
    from scripts.lean_import_closure import imported_modules
except ModuleNotFoundError:
    from lean_import_closure import imported_modules


ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "papers"
EXAMPLES = ROOT / "examples"
AUDIT_CONFIG = PAPERS / "audit_config.json"


def active_paper_names() -> set[str]:
    if not AUDIT_CONFIG.exists():
        return set()
    payload = json.loads(AUDIT_CONFIG.read_text(encoding="utf-8"))
    if not isinstance(payload, dict):
        raise ValueError(f"{AUDIT_CONFIG.relative_to(ROOT)} should contain a JSON object")
    if payload.get("schema") != 1:
        raise ValueError(f"{AUDIT_CONFIG.relative_to(ROOT)} should use schema 1")
    raw = payload.get("active_papers", [])
    if not isinstance(raw, list):
        raise ValueError("active_papers should be a list")
    return {str(item).strip() for item in raw if str(item).strip()}


ACTIVE_PAPERS = active_paper_names()


def run(cmd: list[str], *, cwd: Path = ROOT) -> None:
    print(f"running: {' '.join(cmd)}", flush=True)
    try:
        result = subprocess.run(cmd, cwd=str(cwd))
    except FileNotFoundError as exc:
        raise SystemExit(
            "Lake is missing. Install elan and put its bin directory on your PATH. "
            "Run python3 scripts/paper_contribution.py doctor to check your setup."
        ) from exc
    if result.returncode:
        raise SystemExit(result.returncode)


def library_targets(paths: list[Path]) -> list[str]:
    """Select the examples' library build targets. Lean verifies the files."""
    targets = set()
    for path in paths:
        modules = imported_modules(path.read_text(encoding="utf-8"))
        if not modules or any(
            name != "AppliedModelingLib" and not name.startswith("AppliedModelingLib.")
            for name in modules
        ):
            raise ValueError(f"Expected library imports only in {path.name}")
        targets.update("+" + name for name in modules)
    return sorted(targets)


def paper_roots(include_active: bool) -> list[str]:
    roots: list[str] = []
    for path in sorted(PAPERS.iterdir()):
        if not path.is_dir():
            continue
        if path.name == "TEMPLATE":
            continue
        if path.name in ACTIVE_PAPERS and not include_active:
            continue
        root = PAPERS / f"{path.name}.lean"
        if root.exists():
            roots.append(path.name)
    return roots


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", action="store_true", help="check just examples/FirstUse.lean")
    parser.add_argument("--include-papers", action="store_true", help="also compile non-active paper root modules")
    parser.add_argument("--include-active", action="store_true", help="include active papers in the paper-root pass")
    args = parser.parse_args()
    if args.first and args.include_papers:
        parser.error("--first cannot be combined with --include-papers")
    if args.include_active and not args.include_papers:
        parser.error("--include-active requires --include-papers")
    return args


def main() -> int:
    args = parse_args()
    include_active = args.include_active

    examples = [EXAMPLES / "FirstUse.lean"]
    if not args.first:
        examples.append(EXAMPLES / "SmokeChecks.lean")
    run(["lake", "build", *library_targets(examples)])
    for example in examples:
        run(["lake", "env", "lean", str(example)])
        print(f"Passed {example.relative_to(ROOT)}", flush=True)

    if args.include_papers:
        for paper in paper_roots(include_active):
            run(["lake", "build", f"+{paper}"])

    return 0


if __name__ == "__main__":
    raise SystemExit(main())

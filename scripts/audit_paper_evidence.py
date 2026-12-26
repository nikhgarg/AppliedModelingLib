#!/usr/bin/env python3
"""Run the four ordinary paper audits together on one checkout.

A selected graph already makes one joint decision on proof provenance,
evidence integrity, statement translations and coverage. Revalidate it on
every invocation. No result is written to disk or reused across checkouts.
Keep the individual commands for legacy papers and for standalone diagnosis.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import audit_conclusion_provenance as conclusion
from scripts import audit_evidence_integrity as evidence
from scripts import audit_statement_coverage as translations
from scripts.ci_change_scope import git, require_clean_head


def inventory(paper: str | None):
    conclusions = conclusion.paper_ids(paper)
    full = evidence.paper_dirs(paper)
    surfaces = translations.selected_paper_folders(paper)
    # The dashboard may omit active work. Never make it the source of the
    # provenance or evidence inventory, or silently drop an explicit target.
    names = [p.name for p in full]
    if (not names or not surfaces or len(names) != len(set(names))
            or sorted(conclusions) != sorted(names)
            or len(surfaces) != len(set(surfaces)) or not set(surfaces) <= set(full)
            or (paper is not None and names != [paper])):
        raise ValueError("Empty or inconsistent paper audit selection")
    return full, set(surfaces)


def run(paper: str | None, *, require_source_bytes: bool = True) -> int:
    head = git(ROOT, "rev-parse", "HEAD").decode().strip()
    require_clean_head(ROOT, head)
    folders, surfaces = inventory(paper)
    failures = 0
    graphs = 0
    for folder in folders:
        name = folder.name
        started = time.monotonic()
        print(f"Checking {name}", flush=True)
        findings, selected = evidence.run_paper_ci(
            name, require_source_bytes=require_source_bytes,
        )
        for finding in findings:
            print(finding.format(), flush=True)
        failed = any(f.severity == "ERROR" for f in findings)
        if selected:
            # This invocation ran the same strict validator used by the
            # other three commands. A bad graph cannot fall back to legacy.
            graphs += 1
        else:
            issues = conclusion.audit_paper(name, require_source_bytes=require_source_bytes)
            for issue in issues:
                print(issue.format(), flush=True)
            failed |= bool(issues)
            if folder in surfaces:
                for kind in ("statement", "coverage"):
                    failed |= translations.audit_paper(
                        folder, kind, require_source_bytes=require_source_bytes,
                    )
        failures += int(failed)
        lane = "graph" if selected else "legacy"
        elapsed = time.monotonic() - started
        print(f"{name} ({lane}) {'failed' if failed else 'passed'} in {elapsed:.1f}s", flush=True)
    require_clean_head(ROOT, head)
    if inventory(paper) != (folders, surfaces):
        raise ValueError("Paper audit selection changed during validation")
    print(f"Checked provenance and evidence for {len(folders)} papers, statements and coverage "
          f"for {len(surfaces)}. Graphs checked: {graphs}. Failed papers: {failures}.")
    return int(bool(failures))


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", help="Select a single registered paper.")
    parser.add_argument("--allow-missing-source-bytes", action="store_true",
                        help="Use public source checks when licensed bytes are absent.")
    args = parser.parse_args(argv)
    return run(args.paper, require_source_bytes=not args.allow_missing_source_bytes)


if __name__ == "__main__":
    raise SystemExit(main())

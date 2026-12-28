#!/usr/bin/env python3
"""Summarize CI diagnostics. Warning history has no authority over any check."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import html
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

# Only diagnostics emitted by the commands in this run participate. A restored
# build tree may contain traces for thousands of modules that were never built.
LEAN = re.compile(r"^warning: (.+?\.lean):\d+:\d+: (.*)")
AUDIT = re.compile(r"^\[WARN\] (?:(\w+) )?([^:]+): (.*)")
LOCATION = re.compile(r"\b((?:source |code/doc |at )?line) \d+\b")
REVIEW_PROGRESS = re.compile(r"^(source-to-Lean human review is incomplete) \(\d+/\d+\)")
AUDIT_COMMAND = re.compile(r"(?m)^(?:Checking: |\+ )\S+ \S*audit_(?:repository|paper_evidence)\.py .*$")
ANSI = re.compile(r"\x1b\[[0-9;]*m")
SHA = re.compile(r"[a-f0-9]{40}")
STAMP = re.compile(r"[a-f0-9]{64}")
PAPER = re.compile(r"papers/([A-Za-z][A-Za-z0-9_]*)(?:/|\.lean$|$)")


def subject(path):
    if path.startswith("AppliedModelingLib/") or path == "AppliedModelingLib.lean":
        return "library"
    match = PAPER.match(path)
    return match[1] if match else "other"


def diagnostics(text):
    """Keep the first diagnostic and its indented detail, without its coordinates."""
    lines = ANSI.sub("", text).splitlines()
    for i, line in enumerate(lines):
        if match := LEAN.match(line):
            path, msg = match.groups()
            group = "lean/" + subject(path)
            j = i + 1
            while j < len(lines) and lines[j].startswith((" ", "\t")):
                msg += "\n" + lines[j]
                j += 1
        elif match := AUDIT.match(line):
            paper, path, msg = match.groups()
            group = "evidence/" + paper if paper else "audit/" + subject(path)
            msg = REVIEW_PROGRESS.sub(r"\1", LOCATION.sub(r"\1 #", msg))
        elif line.startswith(("[WARN] ", "warning: ")):
            group, path, msg = "other", "", line
        else:
            continue
        signature = hashlib.sha256((path + "\0" + msg).encode()).hexdigest()
        yield group, signature, line


def collect(logs):
    # A build and a later audit can replay the same diagnostics. Count repeated
    # occurrences within one check, then take the maximum across checks.
    examples = {}
    for path in sorted(logs.glob("*.log")):
        for chunk in AUDIT_COMMAND.split(path.read_text(errors="replace")):
            current = defaultdict(list)
            for group, digest, line in diagnostics(chunk):
                current[group, digest].append(line)
            for key, lines in current.items():
                if len(lines) > len(examples.get(key, [])):
                    examples[key] = lines
    counts = defaultdict(Counter)
    for (group, digest), lines in examples.items():
        counts[group][digest] = len(lines)
    return dict(counts), examples


def baseline(path, base):
    """Use a main snapshot at the base, or one separated only by documentation."""
    if not path.is_file() or not SHA.fullmatch(base):
        return "", {}
    try:
        data = json.loads(path.read_bytes())
        sha, groups = data["commit"], data["groups"]
        if data["schema"] != 1 or not SHA.fullmatch(sha) or not isinstance(groups, dict):
            return "", {}
        if sha != base:
            if subprocess.run(["git", "merge-base", "--is-ancestor", sha, base],
                              stderr=subprocess.DEVNULL).returncode:
                return "", {}
            from scripts.ci_change_scope import plan
            if plan(Path.cwd(), sha, base, preflight=True)["mode"] != "docs":
                return "", {}
        for counts in groups.values():
            if not isinstance(counts, dict) or any(
                    not STAMP.fullmatch(sig) or type(count) is not int or count < 1
                    for sig, count in counts.items()):
                return "", {}
        return sha, groups
    except (OSError, KeyError, TypeError, ValueError, subprocess.SubprocessError):
        return "", {}


def compare(current, examples, previous):
    totals = Counter()
    new = []
    for group, items in sorted(current.items()):
        if group not in previous or group == "other":
            totals["unknown"] += sum(items.values())
            continue
        for sig, count in items.items():
            known = min(count, previous[group].get(sig, 0))
            totals["existing"] += known
            totals["new"] += count - known
            if known < count:
                new.extend(examples[group, sig][known:count])
    return totals, new


def snapshot(previous, current, *, mode, targets, evidence):
    """Do not turn a skipped check into evidence of zero previous warnings."""
    updated = {} if mode == "integration" else previous.copy()
    if mode == "integration":
        updated["lean/library"] = {}
        updated["audit/library"] = {}
    for paper in targets:
        updated["lean/" + paper] = {}
    for paper in evidence:
        updated["evidence/" + paper] = {}
    if mode == "papers":
        # The paper lane runs a repository audit for each selected paper.
        # A clean audit clears old findings even if it emits no diagnostics.
        for paper in targets | evidence:
            updated["audit/" + paper] = {}
    for group, counts in current.items():
        # A partial build can replay a subset of a dependency's warnings.
        # Carry forward the more complete baseline for unselected modules.
        kind, _, name = group.partition("/")
        if kind == "other":
            continue
        if mode == "papers" and kind == "lean" and name not in targets:
            continue
        if mode == "papers" and kind == "audit" and name not in targets | evidence:
            # Some global checks also report findings outside the selection.
            # Observing a subset cannot establish absence on those files.
            if group not in previous:
                continue
            counts = Counter(previous[group]) | counts
        updated[group] = dict(counts)
    return updated


def summary(mode, papers, base, totals, new):
    title = "Full integration" if mode == "integration" else "Selected papers"
    result = [f"## {title}", ""]
    if mode == "papers":
        result.extend([", ".join(f"`{paper}`" for paper in papers), ""])
    if base:
        result.append(f"Compared with successful main `{base[:12]}`.")
    else:
        result.append("No matching successful main baseline. Warnings are unclassified.")
    result.extend(["", "| New | Existing | Not compared |", "|---:|---:|---:|",
                   f'| {totals["new"]} | {totals["existing"]} | {totals["unknown"]} |', ""])
    if new:
        result.extend(["### New warnings", "", "<pre>"])
        for label in new[:15]:
            result.append(html.escape("".join(c for c in label if c.isprintable())[:300]))
        result.extend(["</pre>", ""])
        if len(new) > 15:
            result.append(f"Showing 15 of {len(new)} new warnings.")
    if base and totals["unknown"]:
        result.append("Not compared means the earlier run lacked a matching check or location.")
    return "\n".join(result) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("integration", "papers"), required=True)
    parser.add_argument("--logs", type=Path, required=True)
    parser.add_argument("--snapshot", type=Path, required=True)
    parser.add_argument("--base", default="")
    parser.add_argument("--plan-file", type=Path, required=True)
    parser.add_argument("--plan-digest")
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    papers = []
    if args.mode == "papers":
        from scripts.ci_change_scope import checked_plan
        selection = checked_plan(args.plan_file, args.plan_digest, Path.cwd(), args.base, "HEAD")
        papers = selection["papers"]
    sha, previous = baseline(args.snapshot, args.base)
    counts, examples = collect(args.logs)
    totals, new = compare(counts, examples, previous)
    print(summary(args.mode, papers, sha, totals, new))
    if args.save:
        if args.mode == "integration":
            from scripts.tomllib_compat import tomllib
            libs = tomllib.loads(Path("lakefile.toml").read_text())["lean_lib"]
            targets = {lib["name"] for lib in libs if lib.get("srcDir") == "papers"}
            evidence = {p for p in targets if (Path("papers") / p / "status.json").is_file()}
        else:
            targets = set(selection["targets"])
            evidence = set(papers) - set(selection["compact"])
        groups = snapshot(previous, counts, mode=args.mode, targets=targets, evidence=evidence)
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        args.snapshot.write_text(json.dumps({"schema": 1, "commit": head, "groups": groups},
                                            sort_keys=True) + "\n")


if __name__ == "__main__":
    main()

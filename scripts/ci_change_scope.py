#!/usr/bin/env python3
"""Select exact-commit CI work without changing paper evidence or proof scope."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from scripts.lean_import_closure import _candidate_blob_ids, _batch_blob_texts
from scripts.tomllib_compat import tomllib


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def successful_main_base(repo: Path, head: str, runs: dict, repository: str) -> str:
    """Select an already successful ancestor, never an unverified push parent."""
    head = git(repo, "rev-parse", "--verify", head + "^{commit}").decode().strip()
    best = ""
    for run in runs.get("workflow_runs", []):
        sha = run.get("head_sha", "")
        if (run.get("status") != "completed" or run.get("conclusion") != "success"
                or run.get("event") != "push" or run.get("head_branch") != "main"
                or run.get("path", "").split("@")[0] != ".github/workflows/lean_action_ci.yml"
                or (run.get("head_repository") or {}).get("full_name") != repository
                or not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{40}", sha)):
            continue
        def ancestor(a, b):
            return subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", a, b],
                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        if ancestor(sha, head) and (not best or ancestor(best, sha)):
            best = sha
    return best


def tracked_files(repo: Path, ref: str) -> dict[str, str]:
    """Exact regular files only. A symlink or submodule needs integration."""
    files = {}
    for record in git(repo, "ls-tree", "-rz", ref).split(b"\0"):
        if record:
            meta, path = record.split(b"\t", 1)
            mode, kind, blob = meta.split()
            if mode not in (b"100644", b"100755") or kind != b"blob":
                raise ValueError("Cannot narrow a tree with non-regular inputs")
            files[path.decode()] = blob.decode("ascii")
    return files


def module_routes(repo: Path, lakefile: bytes, views: list[dict[str, str]], targets: set[str]):
    """Ask the pinned toolchain about the union of two exact Git inventories.

    A removed import still identifies a former consumer. Read each unchanged
    source only once. No paper code or Lake configuration is executed here.
    """
    sources = sorted({(path, blob) for files in views for path, blob in files.items()
                      if path.endswith(".lean")})
    with tempfile.TemporaryDirectory(prefix="aml-ci-") as tmp:
        root = Path(tmp)
        (root / "lakefile.toml").write_bytes(lakefile)
        (root / "sources.json").write_text(json.dumps(sources), encoding="utf-8")
        for blob, text in _batch_blob_texts(repo, {blob for _, blob in sources}).items():
            if "\ufffd" in text:
                raise ValueError("Ambiguous source encoding")
            (root / blob).write_bytes(text.encode("utf-8"))
        proc = subprocess.run(
            ["lean", "--run", str(ROOT / "scripts/ci_module_routes.lean"), tmp],
            cwd=repo, capture_output=True, check=True, timeout=90,
        )
        if proc.stderr:
            raise ValueError("Unexpected Lake diagnostics")
        rows = json.loads(proc.stdout)
    if not isinstance(rows, list) or len(rows) != len(sources):
        raise ValueError("Incomplete response from Lake")
    owners = {}
    dependents = {}
    for (path, blob), row in zip(sources, rows):
        if (not isinstance(row, dict) or set(row) != {"path", "blob", "target", "imports"}
                or (row["path"], row["blob"]) != (path, blob)
                or not isinstance(row["target"], str) or row["target"] not in targets | {""}
                or not isinstance(row["imports"], list)
                or any(not isinstance(dep, str) or dep not in targets for dep in row["imports"])):
            raise ValueError("Invalid response from Lake")
        target = row["target"]
        if owners.setdefault(path, target) != target:
            raise ValueError("Inconsistent target for one path")
        for dependency in row["imports"]:
            if target != dependency:
                # The empty target represents an unregistered consumer (for
                # example a smoke test). It forces the full integration run.
                dependents.setdefault(dependency, set()).add(target)
    return owners, dependents


def plan(repo: Path, base: str, head: str = "HEAD", *, public=False, preflight=False,
         pull_request=False) -> dict:
    base = git(repo, "rev-parse", "--verify", base + "^{commit}").decode().strip()
    head = git(repo, "rev-parse", "--verify", head + "^{commit}").decode().strip()
    paths = sorted(filter(None, git(repo, "diff", "--no-renames", "--name-only", "-z", base, head).decode().split("\0")))
    result = {"mode": "integration", "base": base, "head": head, "papers": [], "targets": [],
              "compact": [], "changed_paths": paths}
    if subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", base, head]).returncode:
        return result
    if pull_request:
        # The net diff alone can hide a merge or a reverted change to shared
        # tooling. Do not narrow a branch with either kind of extra history.
        revisions = f"{base}..{head}"
        if git(repo, "rev-list", "--min-parents=2", "--max-count=1", revisions):
            return result
        history = git(repo, "log", "--format=", "--name-only", "-z", "--no-renames", revisions)
        if set(filter(None, history.decode().split("\0"))) - set(paths):
            return result

    def doc(path):
        return (path in {"README.md", "CONTRIBUTING.md", "CITATION.cff", ".github/workflows/pages.yml"}
                or path.startswith(("docs/", "site/", ".github/ISSUE_TEMPLATE/"))
                or path == ".github/pull_request_template.md")

    aggregates = {"papers/status.json", "papers/human_status.json", "docs/PAPER_STATUS.md", "site/index.html"}
    if all((doc(path) or path in aggregates) and not path.endswith(".lean") for path in paths):
        return {**result, "mode": "docs"}
    # Narrow only paper sources and prose. A metadata edit can change the
    # audit inventory or review policy independently of any Lean import.
    changed = set(paths)
    if not all(path.startswith("papers/") and path.endswith((".lean", ".md"))
               and not path.endswith("/FINAL_CLOSURE_RECEIPT.md")
               and "/audit/" not in path for path in changed):
        return result
    if preflight:
        # Before installing Lean we can skip docs, but cannot authorize a
        # paper-only run. Final selection happens with the pinned toolchain.
        return {**result, "mode": "pending"}

    lakefile = git(repo, "show", head + ":lakefile.toml")
    config = tomllib.loads(lakefile.decode())
    libraries = config.get("lean_lib", [])
    if config.get("srcDir", ".") != "." or config.get("lean_exe"):
        return result
    for lib in libraries:
        if (set(lib) - {"name", "srcDir", "roots", "globs"}
                or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", lib.get("name", ""))
                or lib.get("srcDir", ".") not in (".", "scripts", "papers")):
            return result
    all_targets = {lib["name"] for lib in libraries}
    paper_targets = {lib["name"] for lib in libraries if lib.get("srcDir") == "papers"}
    if len(all_targets) != len(libraries):
        return result
    lean = {path for path in changed if path.endswith(".lean")}
    papers = {path.split("/")[1] for path in changed - lean}
    if papers - paper_targets or any(path.count("/") < 2 for path in changed - lean):
        return result
    targets = set()
    try:
        views = [tracked_files(repo, ref) for ref in (base, head)]
        if lean:
            owners, dependents = module_routes(repo, lakefile, views, all_targets)
            targets = {owners.get(path, "") for path in lean}
            pending = list(targets)
            while pending:
                for dependent in dependents.get(pending.pop(), set()) - targets:
                    targets.add(dependent)
                    pending.append(dependent)
            if targets - paper_targets:
                return result
            papers |= targets
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"Using full CI. Cannot establish module ownership ({type(exc).__name__}).", file=sys.stderr)
        return result

    # A public scope has a checked projection but no private evidence graph.
    # Never drop a graph check on the strength of a newly added scope file.
    compact = set()
    for paper in papers:
        status = f"papers/{paper}/status.json"
        scope = f"papers/{paper}/scope.json"
        if all(status in files and scope not in files for files in views):
            continue
        if (not public or not all(scope in files and status not in files
                                  and "config/public_documentation.json" in files for files in views)):
            return result
        compact.add(paper)
    if compact:
        from scripts.public_release_documentation import POLICY, SCOPE_MODES
        policy = json.loads(git(repo, "show", base + ":" + POLICY))
        if any(policy.get(paper) not in SCOPE_MODES for paper in compact):
            return result
    if not papers:
        return result
    # A successful isolated +Root build covers a default library but may not
    # build additional globs in a custom library. Require the library there.
    custom = any(lib["name"] in targets and ("globs" in lib or "roots" in lib)
                 for lib in libraries)
    return {**result, "mode": "papers", "papers": sorted(papers), "targets": sorted(targets),
            "custom_targets": custom, "compact": sorted(compact)}


def paper_check_commands(paper, *, public):
    """Run the same evidence and repository audits locally and in scoped CI."""
    source_flag = ["--allow-missing-source-bytes"] if public else []
    return [
        [sys.executable, "scripts/audit_paper_evidence.py", "--paper", paper, *source_flag],
        [sys.executable, "scripts/audit_repository.py", "--paper", paper,
         "--include-active", "--library-premise-audit", "--info-limit", "0", *source_flag],
    ]


def run_checks(repo, selection, *, public=False, already_checked=""):
    if selection["mode"] != "papers":
        raise ValueError("Scoped paper checks require a papers plan")
    if not selection["papers"]:
        raise ValueError("Refusing to validate an empty paper selection")
    compact = set(selection.get("compact", ()))
    if already_checked and (already_checked not in selection["papers"]
                            or already_checked in compact or len(selection["papers"]) < 2):
        raise ValueError("Isolated check does not match a batch member")
    if compact:
        if not public or not compact <= set(selection["papers"]):
            raise ValueError("Invalid public scope selection")
        require_clean_head(repo, selection["head"])
        subprocess.run([sys.executable, "-I", str(ROOT / "scripts/public_release_documentation.py"),
                        "--repo", str(repo.resolve())], cwd=repo, check=True)
        require_clean_head(repo, selection["head"])
    for paper in selection["papers"]:
        if paper == already_checked:
            print(f"{paper}: reusing the successful isolated paper check.", flush=True)
            continue
        commands = paper_check_commands(paper, public=public)
        if paper in compact:
            print(f"{paper}: checked public scope. No paper evidence graph.", flush=True)
            # Keep repository checks (including prohibition of unfinished
            # proofs). Only status-bearing records have an evidence graph.
            commands = commands[1:]
        for command in commands:
            require_clean_head(repo, selection["head"])
            print("Checking:", " ".join(command), flush=True)
            subprocess.run(command, cwd=repo, check=True)
            require_clean_head(repo, selection["head"])


def require_clean_head(repo, head):
    if git(repo, "rev-parse", "HEAD").decode().strip() != head:
        raise ValueError("CI head changed during validation")
    subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--"], check=True)
    untracked = git(repo, "ls-files", "--others", "--exclude-standard", "-z").decode().split("\0")
    if any(path.endswith(".lean") for path in untracked):
        raise ValueError("Untracked Lean sources cannot participate in CI validation")


def prune_build_cache(repo: Path, head: str):
    """Remove orphaned module interfaces after restoring an older build cache."""
    root = repo / ".lake/build/lib/lean"
    if not root.exists():
        return
    if not root.resolve().is_relative_to(repo.resolve()):
        raise ValueError("Project build cache must stay inside the checkout")
    paths = _candidate_blob_ids(repo, candidate="tree", treeish=head)
    libraries = tomllib.loads(git(repo, "show", head + ":lakefile.toml").decode()).get("lean_lib", [])
    modules = set()
    for source_dir in {library.get("srcDir", ".") for library in libraries}:
        for path in paths:
            try:
                relative = PurePosixPath(path).relative_to(source_dir)
            except ValueError:
                continue
            modules.add(str(relative.with_suffix("")).replace("/", "."))
    for path in root.rglob("*"):
        relative = str(path.relative_to(root))
        for suffix in (".olean", ".ilean", ".trace"):
            if suffix in relative:
                module = relative.split(suffix, 1)[0].replace("/", ".")
                if module not in modules and (path.is_file() or path.is_symlink()):
                    path.unlink()
                break


def single_paper(selection):
    """CI can reuse the isolated check only when no other paper depends on it."""
    papers = selection["papers"]
    if (selection["mode"] == "papers" and len(papers) == 1
            and re.fullmatch(r"[A-Za-z0-9]+", papers[0])):
        return papers[0]
    return ""


def plan_digest(selection):
    return hashlib.sha256(json.dumps(selection, sort_keys=True).encode()).hexdigest()


def checked_plan(path, digest, repo, base, head):
    """Reuse only the exact plan whose digest the trusted step emitted."""
    selection = json.loads(path.read_bytes())
    if (not digest or plan_digest(selection) != digest or selection["mode"] != "papers"
            or selection["head"] != git(repo, "rev-parse", head + "^{commit}").decode().strip()
            or selection["base"] != git(repo, "rev-parse", base + "^{commit}").decode().strip()):
        raise ValueError("CI plan or revision changed after selection")
    return selection


def checked_lake_build(repo, command):
    """Show focused Lake output and apply the same crash checks as build-all."""
    from scripts.lean_process_diagnostics import lean_diagnostic_failure_reason

    proc = subprocess.run(command, cwd=repo, capture_output=True, text=True)
    print(proc.stdout, end="", flush=True)
    print(proc.stderr, file=sys.stderr, end="", flush=True)
    proc.check_returncode()
    if reason := lean_diagnostic_failure_reason(proc.stdout, proc.stderr):
        print(f"Lean build failed: {reason}", file=sys.stderr)
        raise subprocess.CalledProcessError(1, command)
    return proc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "build", "check", "prune-cache", "successful-main-base"))
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--base")
    parser.add_argument("--head", default="HEAD")
    parser.add_argument("--github-output", type=Path)
    parser.add_argument("--public", action="store_true")
    parser.add_argument("--pull-request", action="store_true", help="require a linear, scoped branch")
    parser.add_argument("--preflight", action="store_true", help="classify paths before installing Lean")
    parser.add_argument("--plan-file", type=Path, help="write or reuse the exact GitHub Actions plan")
    parser.add_argument("--plan-digest", help="required to reuse a plan")
    parser.add_argument("--already-checked", default="", help="successful isolated check in this CI job")
    parser.add_argument("--runs-json", type=Path)
    parser.add_argument("--repository")
    args = parser.parse_args()
    if args.action == "successful-main-base":
        if not args.runs_json or not args.repository:
            parser.error("successful-main-base requires --runs-json and --repository")
        print(successful_main_base(args.repo, args.head,
                                   json.loads(args.runs_json.read_text()), args.repository))
        return
    if not args.base:
        parser.error("this action requires --base")
    if args.preflight and args.action != "plan":
        parser.error("--preflight applies only to plan")
    if args.already_checked and not (args.action == "check" and args.plan_file and args.plan_digest):
        parser.error("--already-checked requires an exact CI check plan")
    if args.plan_file and args.action in ("build", "check"):
        selection = checked_plan(args.plan_file, args.plan_digest, args.repo, args.base, args.head)
    else:
        selection = plan(args.repo, args.base, args.head, public=args.public,
                         preflight=args.preflight, pull_request=args.pull_request)
        if args.plan_file:
            args.plan_file.write_text(json.dumps(selection), encoding="utf-8")
    if args.github_output:
        with args.github_output.open("a") as out:
            out.write("mode=" + selection["mode"] + "\n")
            out.write("plan_digest=" + plan_digest(selection) + "\n")
            out.write("custom_targets=" + str(selection.get("custom_targets", False)).lower() + "\n")
            out.write("single_paper=" + single_paper(selection) + "\n")
            out.write("build_lean=" + str(selection["mode"] == "integration" or bool(selection["targets"])).lower() + "\n")
    if args.action == "build":
        if selection["mode"] != "papers":
            raise ValueError("Scoped build requires a papers plan")
        if selection["targets"]:
            require_clean_head(args.repo, selection["head"])
            checked_lake_build(args.repo, ["lake", "build", *selection["targets"]])
            require_clean_head(args.repo, selection["head"])
    elif args.action == "check":
        run_checks(args.repo, selection, public=args.public, already_checked=args.already_checked)
    elif args.action == "prune-cache":
        prune_build_cache(args.repo, selection["head"])
    print(json.dumps(selection, indent=2))


if __name__ == "__main__":
    main()

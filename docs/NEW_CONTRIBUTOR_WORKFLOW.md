# One-paper workflow

[Look up a result or propose a paper](../CONTRIBUTING.md) without installing
Lean. To work on a paper locally, follow the steps below. Use a private
working directory. A push to a public fork exposes the entire branch history.

## Set up once

The commands below use a POSIX shell, Git, Python 3.10 or newer with `venv`,
and [elan](https://github.com/leanprover/elan) on your path. Python 3.12
is a good default. Skip the first two commands if you are already in the
repository.

```sh
git clone https://github.com/nikhgarg/AppliedModelingLib.git
cd AppliedModelingLib
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 scripts/paper_contribution.py doctor
```

`doctor` checks the executables and Python packages offline. It reads
`lean-toolchain` without starting Lean. The first build can download dependencies
and use substantial disk space. Start with `python3 scripts/check_smoke.py --first`
for a small example. A plain `lake build` selects many targets.

## Work on an existing paper

```sh
python3 scripts/report_lookup.py --search "digital goods"
PAPER=GHW01DigitalGoods
python3 scripts/report_lookup.py "$PAPER"
python3 scripts/paper_contribution.py check "$PAPER" --lean-only
```

Use the lookup to find another paper’s ID. To see which claims a row
covers, append its label in quotes or use `--row N`. Read the cited edition
and `papers/$PAPER/PaperInterface.lean`. A proof may be in `ProofInterface.lean`
or another module. A named supplement can require a separate build.

Look up the row before editing. The default lookup checks the whole public
release. If a local edit makes those checks fail, add `--head` to inspect the
last commit without touching your files. The line numbers and claims then
refer to that commit. A local build still checks the files you are editing.

| What you have | What you can check |
|---|---|
| `external.json` | [Work in the separate repository](#work-in-a-separate-repository) that owns the proofs. |
| `scope.json` | Build with `--lean-only`, then [share the change](#share-the-change) directly with the maintainers. Skip the staging and source review steps below. |
| `status.json` and `audit/public_source_display_projection.json` | Use `--lean-only` to develop. In a clean Git checkout, `--recorded` checks the released evidence, including its links to the Lean code. |
| Original workspace with the pinned source and audit inputs | Run the [source review](#source-review-and-integration) after completing the paper. |

For a statement edit, `lake build "+$PAPER.PaperInterface"` checks just
that module and its dependencies. `check "$PAPER" --fast` also checks
imports through the root, so it may compile proofs. `--lean-only` builds
the root explicitly. Neither mode rules out `sorry` or certifies that Lean
matches the paper. Check the warnings. A public evidence check can take
longer and issues no new approval.

For example, to check a published record before editing, run

```sh
python3 scripts/paper_contribution.py check GJ18InformativeRatingSystems --recorded
```

Keep the existing ID, root module and Lake registration. Do not run `new`,
replace a compact record with `status.json` or change the publication setting.
If a claim, report or assumption needs to change, [coordinate review](#share-the-change)
with the maintainers.

## Work in a separate repository

Authors can maintain the proofs and report in their own repository. For
example, look up the school recommendations project from the AML checkout.

```sh
python3 scripts/report_lookup.py --search "school recommendations"
python3 scripts/report_lookup.py ChiangEtAl26SchoolRecommendationsExternal
```

Open the [project record](../papers/ChiangEtAl26SchoolRecommendationsExternal/README.md)
to find the revision used for the code count. The report link follows the
authors' branch. To reproduce a particular version, open that revision
and follow its own build instructions. Include the commit in any comparison.

If you maintain a separate project, give the [maintainers](#share-the-change)
the repository URL, release commit, source edition, result numbers and links
to the report and Lean statements.
Check the build from a fresh checkout using the project's pinned toolchain
and dependencies. If you use AML, pin the public revision you tested. Keep
private audit material out of the release. Verify that you have permission
to redistribute any third-party files.

Maintainers can [register the links](PAGES_PUBLISHING.md#formalizations-maintained-in-another-repository)
without copying the proof files. The listing contributes to the website's
paper and code totals. A link alone supplies no local review records for the
[report tables](CLASSIFICATION_RECORDS.md#join-report-rows-proofs-and-memo-links).
For a worked example of a versioned comparison, see
[the synthetic proof repair](examples/portable-classification/README.md#keep-a-proof-repair-separate-from-the-statement).

## Start a new paper

Agree on the edition and first results using the [proposal form](https://github.com/nikhgarg/AppliedModelingLib/issues/new?template=new-paper-formalization.md).
Keep the working branch local. Set these example values for your own paper.
Use an exact versioned URL when available.

```sh
git switch -c work/one-paper
PAPER=ABC24ShortTitle
PAPER_URL='https://example.org/paper-v1'
SOURCE_VERSION='Working paper, v1'
WORK_DIR="$HOME/aml-review/$PAPER"
mkdir -p "$WORK_DIR"
SOURCE_ARTIFACT="$WORK_DIR/paper.pdf"
STATEMENT_SPEC="$WORK_DIR/statement-spec.json"
```

Place the authorized source file at `$SOURCE_ARTIFACT`. Then pin its bytes.

```sh
python3 scripts/paper_contribution.py init-spec "$SOURCE_ARTIFACT" \
  --version "$SOURCE_VERSION" --output "$STATEMENT_SPEC"
```

Open the specification. Replace every `REPLACE` field and `replace_with_lean_name`.
For each selected result give its exact label, page or section, full claim,
Lean name and proposition. Check the quantifiers, parameter ranges and
assumptions before writing a proof. Keep the specification outside Git.

Build the library once so the generator can check the statements. Replace the
title and authors before running `new`. The flag `--no-download` uses the local
artifact for the specification and avoids a second source download.

```sh
lake build +AppliedModelingLib
python3 scripts/paper_contribution.py new "$PAPER_URL" \
  --folder "$PAPER" --title "Paper title" --authors "Paper authors" \
  --version "$SOURCE_VERSION" --statement-spec "$STATEMENT_SPEC" --no-download
python3 scripts/paper_contribution.py check "$PAPER" --fast
```

To start with an empty interface, omit `--statement-spec "$STATEMENT_SPEC"`.
Choose one route. The generator refuses to overwrite an existing paper.
It creates a local draft, a root import and an individual Lake target.
The draft may include unfinished proofs and source text in Lean comments
and audit JSON.

## Work inside the paper boundary

- Put the definitions and named theoretical results in `PaperInterface.lean`
  in source order. Keep implementation details in `MainTheorems.lean`,
  `ProofInterface.lean` or smaller modules. The generated root imports
  `ProofInterface`, which must reach `PaperInterface`.
- Expose non-derived, source-backed assumptions in `Assumptions.lean`.
  Identify additional conditions and missing obligations explicitly. A
  certificate that assumes the conclusion cannot stand in for a proof.
- Track the scope in the paper README and local plan. Normal scope covers
  named theoretical items. Include empirical work or standalone numerical
  examples only when explicitly requested.
- Record the statement comparison separately from any repair to the proof.
  See [classification and reporting](../skills/econcs-formalizer/references/classification-and-reporting.md)
  and the [agent guides](AGENT_FORMALIZATION_WORKFLOW.md#starting-a-paper).

## Review files before a local commit

Use this check only for a draft or repair with a full `status.json`. For
a compact `scope.json` such as the digital goods example, go straight to
[Share the change](#share-the-change). For `external.json`, follow the owning
repository’s instructions.

Start with an empty index. Inspect paths without modifying it.

```sh
python3 scripts/contribution_preflight.py "$PAPER"
```

The screen lists exact candidate paths for a local commit when a full
`status.json` is present. Read each file you intend to stage, including Lean
comments and generated JSON. Review any skipped paths or warnings. Inspect
PDFs separately. Stage only individually reviewed files. Then check what
Git would commit. Keep the output private.

```sh
python3 scripts/contribution_preflight.py "$PAPER" --staged &&
  git diff --cached --check &&
  git diff --cached
```

The screen cannot determine redistribution rights, inspect PDF contents
or clear earlier commits. Deleting a file from the tip leaves it in history.
If private material entered a commit, keep that branch private and prepare
a clean change from public main. Never force-add a source or local cache.

## Share the change

Send a public URL, edition, result numbers and Lean declaration names in
the [comparison form](https://github.com/nikhgarg/AppliedModelingLib/issues/new?template=statement-mismatch.md)
or the original proposal. Say what you ran and what remains open. Make
clear whether the question concerns the formal statement or only its proof.
Contact ngarg@cornell.edu privately for sensitive concerns or to arrange a
handoff. Share only material you have permission to redistribute.

A maintainer coordinates new registrations, fresh source comparisons,
approved reports and the release. A local setup check, a successful build
or changing `repository_visibility` cannot register a paper. Keep source
caches, plans, raw review logs and draft histories private.

## Source review and integration

This section is for maintainers working with the pinned sources and full
review inputs. In a public checkout, use the checks above and coordinate
the handoff. The `prepare-pr` command requires a source-backed registration.

```sh
python3 scripts/sync_paper_status.py --paper "$PAPER"
python3 scripts/paper_contribution.py check "$PAPER"
```

For an approved repair with an existing source-backed registration, use
`python3 scripts/paper_contribution.py prepare-pr "$PAPER" --base origin/main`
on a clean committed branch based on the current upstream revision. In a
fork, replace `origin/main` with the correct upstream ref. Public copies use
the recorded review route above. If a check requests fresh review, stop
and coordinate it before sharing.

A one-paper branch owns only `papers/<ID>/` and `papers/<ID>.lean`.
A new paper also needs the exact additive `[[lean_lib]]` registration in
`lakefile.toml`. Put shared changes in a separate integration PR. Keep
`papers/status.json`, `papers/human_status.json`, `docs/PAPER_STATUS.md` and
`site/index.html` out of the paper branch. Maintainers regenerate these
together with `python3 scripts/sync_paper_status.py --aggregate-only`
when required.

To see which papers CI will check, run this on your committed branch with the
pinned Lean toolchain and an up-to-date upstream ref.

```bash
python3 scripts/ci_change_scope.py plan --public --pull-request --base origin/main
```

`papers` lists the papers to check. `targets` lists the libraries to build.
CI follows imports in both revisions, so removing an import still checks
the former consumer. Shared tooling, library changes, merge commits, reverted
files and uncertain dependencies trigger full integration. CI also checks
the independent report registry.
Checking published evidence cannot replace a fresh review of the source.

Open the **Lean Action CI** summary for new warnings and their locations.
It compares matching checks against successful main runs, ignoring line shifts.
**Not compared** means the earlier run lacked a matching check or baseline.
The full logs and the checks that decide whether CI passes remain separate
from this summary.

## Contribution license

Unless explicitly marked otherwise, contributed Lean code, scripts,
documentation and site source are accepted under the Apache License,
Version 2.0. Source papers are third-party works and retain their own licenses.

# Contributing to AppliedModelingLib

You can help by checking one claim, proposing a paper, or improving the library.
Start with whichever task you want to do.

## Find a result without installing Lean

Use Python 3.10 or newer and Git. If you already have a checkout, start
in its root. Otherwise clone the public repository once.

```sh
git clone https://github.com/nikhgarg/AppliedModelingLib.git
cd AppliedModelingLib
```

For example, to trace a result on test-optional admissions, run

```sh
python3 scripts/report_lookup.py --search "test-optional"
python3 scripts/report_lookup.py LG21TestOptionalPolicies
python3 scripts/report_lookup.py LG21TestOptionalPolicies "Theorem 3.1"
```

Search by title, author or ID. The second command lists the report rows.
The last shows the comparison, Lean declaration names and memo locations for one row.
Use `--row 1` if a label is ambiguous. Run the command without arguments
to see all paper IDs. Some entries list results only or link to a separate
repository. The [data guide](docs/CLASSIFICATION_RECORDS.md) shows how to
join the public records in Python.

When you have local edits, append `--head` to read the committed records.
To check a citation, use the edition listed in the report. A record of a
checked proof does not by itself establish that the statement matches the paper.

## Try the library

With Git, Python and [elan](https://github.com/leanprover/elan) installed, run

```sh
python3 scripts/check_smoke.py --first
```

[FirstUse.lean](examples/FirstUse.lean) uses a Gaussian model to show that
a higher signal gives a weakly higher posterior mean. The first build can
download the pinned Lean toolchain and Mathlib. Success ends with
`Passed examples/FirstUse.lean`. Run `python3 scripts/check_smoke.py`
for the wider set of library checks. Choose a narrow import from the
[domain index](docs/APPLIEDMODELINGLIB_DOMAIN_INDEX.md).

## Check or propose a paper

- **Question about an existing claim** — Give the public paper URL, edition,
  result number and Lean name in the [comparison form](https://github.com/nikhgarg/AppliedModelingLib/issues/new?template=statement-mismatch.md).
  Describe the difference in your own words. If the issue is sensitive,
  contact the maintainer privately before posting.
- **New paper** — Use the [proposal form](https://github.com/nikhgarg/AppliedModelingLib/issues/new?template=new-paper-formalization.md)
  to agree on an edition and scope before doing substantial work. You can
  start with one result. Coordination is also available at ngarg@cornell.edu.
- **Local work** — Follow the [one-paper workflow](docs/NEW_CONTRIBUTOR_WORKFLOW.md)
  for setup, the right check for each kind of record, and a safe handoff.

Issues, forks and pull requests are public. Keep source files, statement
transcripts, private notes and review logs out of them. A local build can
succeed with unfinished proofs. Maintainers coordinate source review and
release approval for new papers or changed claims.

## Contribute code or documentation

Use a focused pull request against `nikhgarg/AppliedModelingLib:main`.
Give one reproducible example and the commands you ran. Keep unrelated
paper and generated site changes out. Shared code, tooling, protocol and
workflow changes can affect several papers, so CI runs broader checks.

Keep reusable mathematics in `AppliedModelingLib/`. For audit tooling, follow
the [architecture guide](docs/ARCHITECTURE.md#audit-tooling-ownership-lean-is-the-lean-authority).
Lean owns facts about programs. Query the elaborated environment for new
semantic facts and report missing evidence explicitly. Names, source line
numbers and regular expressions alone cannot establish what was proved.

The [engine check](docs/contributing/README.md#check-an-audit-tool-change)
shows whether a change to the production scripts needs registration.

Unless explicitly marked otherwise, submitted Lean code, scripts,
documentation and site source are contributed under the Apache License,
Version 2.0. Third-party paper sources retain their own licenses.

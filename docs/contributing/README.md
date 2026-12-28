# Contributor guide

| I want to… | Start here |
|---|---|
| Find a theorem, proof or explanation | [Look up a report row](../../CONTRIBUTING.md#find-a-result-without-installing-lean) |
| Use one library theorem | [Compile the first example](../../CONTRIBUTING.md#try-the-library) |
| Ask about a claim or propose a paper | [Choose a contribution](../../CONTRIBUTING.md#check-or-propose-a-paper) |
| Build, repair or start a paper | [Follow the one-paper workflow](../NEW_CONTRIBUTOR_WORKFLOW.md) |
| Keep proofs in a separate repository | [Check an external paper](../NEW_CONTRIBUTOR_WORKFLOW.md#work-in-a-separate-repository) |
| Review a claim independently | [Verify an assigned packet](../INDEPENDENT_AUDIT_GUIDE.md#review-an-assigned-packet) |
| Analyze classifications | [Join reports, proofs and memos](../CLASSIFICATION_RECORDS.md#join-report-rows-proofs-and-memo-links) |
| Work with an agent | [Find the relevant skills](../AGENT_FORMALIZATION_WORKFLOW.md#starting-a-paper) |
| Change code or tooling | [Prepare a focused pull request](../../CONTRIBUTING.md#contribute-code-or-documentation) |

## Check an audit tool change

Stage only the files you reviewed. Run the relevant tests and check the
exact staged changes against the branch you started from. For example

```sh
python3 -m unittest scripts.tests.test_report_lookup
python3 scripts/check_formalization_engine_revision.py --index --base-tree HEAD
```

Add your own tests for the changed behavior. The second command checks
whether production scripts, audit modules and protocol files match the
registered engine. If registration is needed, include the check output,
the reason for the change and the tests you ran in the pull request.
Coordinate the new entry with a maintainer. Keep existing entries intact.
A registered tool change confers no new review of a paper.

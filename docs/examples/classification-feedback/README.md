# Synthetic feedback and lesson example

This fixture illustrates the path from a recorded correction and its
adjudication to a scoped lesson. Its feedback, subjects and examples are
synthetic; it does not contain a human decision or an accepted classification.
The candidate judge is for development only.

From the repository root, validate the existing fixture:

```sh
python3 -m scripts.judge_feedback_learning \
  --root docs/examples/classification-feedback validate \
  --feedback-log feedback.jsonl --lesson-catalog lessons.json --registry registry.json
```

It reports two feedback events, one lesson and one candidate version. The
following prepares a synthetic lesson packet twice. The unrelated family gets
the lesson; the family used in its positive example does not.

```python
from pathlib import Path
from scripts.judge_feedback_learning import prepare_run

root = Path("docs/examples/classification-feedback")
for family in ("SyntheticFamilyB", "SyntheticFamilyA"):
    packet, _ = prepare_run(
        root, lane="result_relationship", task_id="synthetic-check",
        task_split="development", paper_family=family,
        task_tags=["source-gap-impact"],
        judge_visible_input={"source_statement": "Example source claim",
                             "lean_statement": "Example Lean claim"},
        model_runtime_identity="synthetic-runtime",
        version_id="synthetic-result-impact-v1", mode="development",
        feedback_log_path=Path("feedback.jsonl"),
        lesson_catalog_path=Path("lessons.json"), registry_path=Path("registry.json"),
    )
    print(family, len(packet["lessons"]))
```

The output is `SyntheticFamilyB 1` and `SyntheticFamilyA 0`. This tests the
recorded family exclusion; it cannot identify unrecorded relationships or
measure judge accuracy. To capture a real correction, create a separate workspace
with appropriate access controls and follow [Learning from scoped feedback](../../../skills/econcs-formalizer/references/judge-feedback-learning.md).
Do not edit this fixture to store private feedback.

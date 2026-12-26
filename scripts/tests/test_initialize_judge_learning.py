"""Exercise a new feedback workspace without a Git repository or old records."""

import hashlib
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from scripts import judge_feedback_learning as learning, judge_issuance as issuance


class InitializeJudgeLearningTests(unittest.TestCase):
    def test_conflicting_current_adjudication_blocks_lesson_until_superseded(self):
        fixture = Path(__file__).resolve().parents[2] / "docs/examples/classification-feedback"
        for disposition in ("pending", "rejected"):
            with self.subTest(disposition=disposition), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                shutil.copytree(fixture, root, dirs_exist_ok=True)
                paths = {"feedback_log_path": Path("feedback.jsonl"),
                         "lesson_catalog_path": Path("lessons.json"),
                         "registry_path": Path("registry.json")}
                self.assertEqual(learning.validate_all(root, **paths)["lessons"], 1)
                accepted = learning.read_jsonl(root / "feedback.jsonl")[1]
                entry = {key: value for key, value in accepted.items()
                         if key not in {"schema", "id", "recorded_at", "acceptance_credential", "event_kind"}}
                entry.update(disposition=disposition, adjudicated_decision=None,
                             reason="Synthetic unresolved conflicting adjudication.")
                conflict = learning.append_feedback_event(root, entry, event_kind="adjudication",
                                                          log_path=Path("feedback.jsonl"))
                with self.assertRaisesRegex(learning.JudgeLearningError, "exactly one current adjudication"):
                    learning.validate_all(root, **paths)
                learning.append_feedback_event(root, {
                    "lane": accepted["lane"], "subject_event_id": conflict,
                    "replacement_event_id": accepted["id"],
                    "reason": "Synthetic conflict was resolved.", "reviewer": "fixture-reviewer",
                }, event_kind="supersession", log_path=Path("feedback.jsonl"))
                self.assertEqual(learning.validate_all(root, **paths)["lessons"], 1)

    def test_retired_native_prompts_cannot_be_registered_or_promoted(self):
        fixture = Path(__file__).resolve().parents[2] / "docs/examples/classification-feedback/registry.json"
        definition = json.loads(fixture.read_text())["transitions"][0]["definition"]
        for version in ("structured-result-input-v6", "structured-result-input-v7"):
            candidate = {**definition, "prompt_version": version}
            with self.subTest(version=version):
                with self.assertRaisesRegex(learning.JudgeLearningError, "retired native comparison prompt"):
                    learning._version_definition(candidate)
                with self.assertRaisesRegex(learning.JudgeLearningError, "retired native comparison prompt"):
                    learning._validate_promotion_evaluation({}, definition=candidate, baseline_definition=None)

    def test_prompt_binding_uses_current_file_without_git_or_old_dispatch(self):
        fixture = Path(__file__).resolve().parents[2] / "docs/examples/classification-feedback"
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            shutil.copytree(fixture, root, dirs_exist_ok=True)
            registry = root / "registry.json"
            prompt = root / "prompt.md"
            prompt.write_text("Compare the source and target.\n")
            ref = {"path": "prompt.md", "sha256": hashlib.sha256(prompt.read_bytes()).hexdigest()}
            with patch.dict(os.environ, {"PATH": "/nonexistent"}):
                self.assertEqual(learning.validate_execution_prompt_ref(ref, repository_root=root), ref)
                with self.assertRaises(learning.JudgeLearningError):
                    learning.validate_execution_prompt_ref({**ref, "commit_oid": "a" * 40}, repository_root=root)
                learning.bind_version_execution_prompt(
                    root, version_id="synthetic-result-impact-v1", execution_prompt_ref=ref,
                    actor="reviewer", authorization_ref="fixture", registry_path=registry,
                )
                packet, manifest = learning.prepare_run(
                    root, lane="result_relationship", task_id="synthetic-check", task_split="development",
                    paper_family="SyntheticFamilyB", task_tags=["source-gap-impact"],
                    judge_visible_input={"source_statement": "Example source claim",
                                         "lean_statement": "Example Lean claim"},
                    model_runtime_identity="synthetic-runtime", version_id="synthetic-result-impact-v1",
                    mode="development", feedback_log_path=Path("feedback.jsonl"),
                    lesson_catalog_path=Path("lessons.json"), registry_path=Path("registry.json"),
                    include_execution_prompt=True,
                )
            self.assertEqual(packet["execution_prompt_ref"], ref)
            self.assertEqual(manifest["execution_prompt_ref"], ref)
            self.assertEqual(len(packet["lessons"]), 1)
            version = learning.validate_registry(json.loads(registry.read_text()))["synthetic-result-impact-v1"]
            self.assertEqual(version["execution_prompt_ref"], ref)
            self.assertNotIn("legacy_dispatch_commit_oid", version)
            prompt.write_text("Changed prompt.\n")
            with self.assertRaisesRegex(learning.JudgeLearningError, "execution prompt binding"):
                learning.validate_execution_prompt_ref(ref, repository_root=root)
            with patch.object(learning, "validate_registered_run_metadata", return_value=version):
                with self.assertRaisesRegex(issuance.JudgeIssuanceError, "schema-3"):
                    issuance._validate_issuance_runtime_metadata(root, {"schema": 2, "run_manifest": {}}, {}, {})
            with patch.object(learning, "validate_run_execution_prompt") as check:
                issuance._validate_issuance_runtime_metadata(root, {"schema": 3, "run_manifest": {}}, {}, {})
                check.assert_called_once()

    def test_released_prompt_uses_retained_bytes_without_predecessor_git(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "registry.json").write_text("{}")
            prompt = root / "prompt.md"
            prompt.write_text("Compare the source and target.\n")
            ref = {"path": "prompt.md", "sha256": hashlib.sha256(prompt.read_bytes()).hexdigest()}
            retained = root / "inputs.json"
            retained.write_text(json.dumps({"input_set_sha256": "input-set"}))
            pin = {"path": "inputs.json", "sha256": hashlib.sha256(retained.read_bytes()).hexdigest()}
            version = {"status": "released", "definition": {"prompt_version": "current"},
                       "evaluation": {"candidate_evaluation_refs": {}, "frozen_input_set_sha256": "input-set"}}
            cases = {"case": {"input": {"prompt_ref": ref, "predecessor_ref": {"commit_oid": "a" * 40}}}}
            with patch.dict(os.environ, {"PATH": "/nonexistent"}), \
                    patch.object(learning, "validate_registry", return_value={"v": version}), \
                    patch.object(learning, "evaluation_material_refs", return_value={"inputs": pin}), \
                    patch("scripts.judge_evaluation.validate_inputs", return_value=cases), \
                    patch("scripts.audit_learning_observations.retained_path", return_value=retained), \
                    patch.object(learning, "_append_registry_transitions"):
                transition = learning.bind_version_execution_prompt(
                    root, version_id="v", execution_prompt_ref=ref, actor="reviewer",
                    authorization_ref="fixture", registry_path=Path("registry.json"))
            self.assertEqual(transition["execution_prompt_ref"], ref)

    def test_initialize_capture_validate_and_preserve_existing_workspace(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "feedback"
            entry = Path(temporary) / "decision.json"
            entry.write_text(json.dumps({
                "lane": "semantic_match",
                "feedback_kind": "judge_adjudication",
                "scope": {
                    "scope_kind": "source_component",
                    "paper_family": "synthetic-family",
                    "paper": "synthetic-paper",
                    "source_item_ids": ["item"],
                    "source_claim_atom_ids": ["clause"],
                    "component_ids": [],
                    "evidence_snapshot_sha256": "1" * 64,
                    "scope_note": "Synthetic fixture only.",
                },
                "prior_decision": {"verdict": "uncertain"},
                "proposed_decision": {"verdict": "matches"},
                "reason": "Synthetic fixture only.",
                "evidence_refs": ["fixture:source", "fixture:target"],
                "reviewer": "fixture-reviewer",
                "candidate_lesson_ids": [],
            }))
            env = {**os.environ, "PATH": "/nonexistent"}

            def run(*arguments):
                return subprocess.run(
                    [sys.executable, "-m", *map(str, arguments)],
                    env=env, text=True, capture_output=True,
                )

            initialized = run("scripts.judge_feedback_learning", "--root", root, "init")
            self.assertEqual(initialized.returncode, 0, initialized.stderr)
            feedback = run("scripts.judge_feedback_learning", "--root", root,
                           "append-feedback", "--entry", entry)
            self.assertEqual(feedback.returncode, 0, feedback.stderr)
            validated = run("scripts.judge_feedback_learning", "--root", root, "validate")
            self.assertEqual(validated.returncode, 0, validated.stderr)
            self.assertEqual(json.loads(validated.stdout),
                             {"feedback_events": 1, "lessons": 0, "versions": 0})
            log = root / "wiki/feedback/judge_learning.jsonl"
            original = log.read_bytes()
            again = run("scripts.judge_feedback_learning", "--root", root, "init")
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("workspace already exists", again.stderr)
            self.assertEqual(log.read_bytes(), original)


if __name__ == "__main__":
    unittest.main()

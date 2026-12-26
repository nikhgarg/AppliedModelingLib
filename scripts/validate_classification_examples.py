#!/usr/bin/env python3
"""Check scoped human-example JSONL shape and retained text hashes, not judgments."""
from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path

import jsonschema

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts.validate_portable_classification import parse_json

SCHEMA = Path(__file__).resolve().parents[1] / "config/classification_example.schema.json"


def validate(path: Path) -> list[str]:
    schema = parse_json(SCHEMA.read_bytes())
    validator = jsonschema.Draft202012Validator(schema)
    problems, rows = [], []
    lines = path.read_bytes().split(b"\n")
    if lines[-1] == b"":
        lines.pop()
    for number, line in enumerate(lines, 1):
        try:
            row = parse_json(line)
        except (ValueError, UnicodeDecodeError) as exc:
            problems.append(f"line {number}: {exc}")
            continue
        shape = list(validator.iter_errors(row))
        if shape:
            problems.extend(f"line {number}: {e.message}" for e in shape)
            continue
        rows.append(row)
        for label, entries in (("answer", row["human_answers"]),
                               ("human inquiry", row.get("human_inquiries", []))):
            for entry in entries:
                if ("text_sha256" in entry and
                        hashlib.sha256(entry["text"].encode()).hexdigest() != entry["text_sha256"]):
                    problems.append(f"line {number}: {label} text hash differs")
        for question in row["shown_questions"]:
            if ("text_sha256" in question and
                    hashlib.sha256(question["text"].encode()).hexdigest() != question["text_sha256"]):
                problems.append(f"line {number}: question text hash differs")
        for pair in row.get("retained_context_examples", []):
            for block, fields in ((pair["source"], (("excerpt", "excerpt_sha256"),)),
                                  (pair["lean"], (("statement", "statement_sha256"),
                                                  ("preamble", "preamble_sha256")))):
                for text_key, digest_key in fields:
                    if digest_key in block and (not isinstance(block.get(text_key), str) or
                            hashlib.sha256(block[text_key].encode()).hexdigest() != block[digest_key]):
                        problems.append(f"line {number}: {text_key} hash differs")
    ids = [row["example_id"] for row in rows]
    if len(ids) != len(set(ids)):
        problems.append("duplicate example ID")
    known = set(ids)
    for row in rows:
        if not set(row["related_example_ids"]) <= known:
            problems.append(f"{row['example_id']}: related example does not resolve")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    args = parser.parse_args()
    try:
        problems = validate(args.examples)
    except (OSError, ValueError) as exc:
        problems = [str(exc)]
    for problem in problems:
        print(problem)
    if problems:
        return 1
    print("Valid example shapes and available text hashes; judgments and human exposure were not verified.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

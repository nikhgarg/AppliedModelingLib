#!/usr/bin/env python3
"""Select scoped human cases for calibration, without issuing judgments or gold."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))


def _terms(text: str) -> set[str]:
    return set(re.findall(r"[a-z0-9]{3,}", text.casefold()))


_SEARCH_METADATA = {
    "example_id", "paper_family", "paper_families", "related_example_ids",
    "scoped_claims", "source_claim", "decision_domain", "context_completeness",
    "origin_token", "other_origin_tokens", "retention", "wording_basis",
    "attribution", "reference",
}


def _case_text(value):
    """Yield descriptive values, excluding record identifiers and hashes."""
    if isinstance(value, dict):
        for key, item in value.items():
            if key not in _SEARCH_METADATA and not key.endswith("sha256"):
                yield from _case_text(item)
    elif isinstance(value, list):
        for item in value:
            yield from _case_text(item)
    elif isinstance(value, str):
        yield value


def select_examples(path: Path, *, domain: str, excluded_families: set[str],
                    query: str, limit: int) -> dict:
    # The coordinator's shared owner checks the schema, retained text hashes,
    # duplicate IDs and references. Do not implement another corpus validator.
    from scripts.validate_classification_examples import validate
    from scripts.validate_portable_classification import parse_json

    if not excluded_families or any(not family.strip() or family != family.strip()
                                    for family in excluded_families):
        raise ValueError("supply the target family and any aliases to exclude")
    query_terms = _terms(query)
    if not query_terms or limit < 1:
        raise ValueError("a nonempty query and positive limit are required")
    raw = path.read_bytes()
    errors = validate(path)
    if errors:
        raise ValueError("invalid example corpus: " + "; ".join(errors[:5]))
    if path.read_bytes() != raw:
        raise ValueError("example corpus changed during validation")
    rows = [parse_json(line) for line in raw.split(b"\n") if line]
    if domain not in {row["decision_domain"] for row in rows}:
        raise ValueError("decision domain is not present in the example corpus")
    by_id = {row["example_id"]: row for row in rows}

    # Treat explicit case relations as undirected. Exclude their entire
    # connected component, as well as every member of a target paper family.
    adjacent = {key: set() for key in by_id}
    for row in rows:
        for other in row["related_example_ids"]:
            adjacent[row["example_id"]].add(other)
            adjacent[other].add(row["example_id"])
    family_cases = {}
    for row in rows:
        for family in row["paper_families"]:
            family_cases.setdefault(family.strip().casefold(), set()).add(row["example_id"])
    for members in family_cases.values():
        for case_id in members:
            adjacent[case_id].update(members - {case_id})
    excluded_keys = {family.casefold() for family in excluded_families}
    excluded = {case_id for family in excluded_keys for case_id in family_cases.get(family, ())}
    pending = list(excluded)
    while pending:
        for other in adjacent[pending.pop()] - excluded:
            excluded.add(other)
            pending.append(other)

    scored = []
    for row in rows:
        if row["decision_domain"] != domain or row["example_id"] in excluded or not row["human_answers"]:
            continue
        visible = " ".join(_case_text(row))
        score = len(query_terms & _terms(visible))
        if score:
            scored.append((score, row["example_id"], row))
    scored.sort(key=lambda item: (-item[0], item[1]))
    return {
        "purpose": "scoped_calibration_not_gold_or_judgment",
        "corpus_sha256": hashlib.sha256(raw).hexdigest(),
        "decision_domain": domain,
        "excluded_paper_families": sorted(excluded_families),
        "unmatched_excluded_paper_families": sorted(
            family for family in excluded_families if family.casefold() not in family_cases
        ),
        "query": query,
        "selection": "casefolded_token_overlap_then_example_id",
        "examples": [{"matched_term_count": score, "case": row}
                     for score, _, row in scored[:limit]],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path, help="validated human case JSONL")
    parser.add_argument("--domain", required=True, help="exact decision_domain")
    parser.add_argument("--exclude-family", action="append", required=True,
                        help="target family or alias; repeat for each")
    parser.add_argument("--query", required=True, help="terms describing the current issue")
    parser.add_argument("--limit", type=int, default=5)
    args = parser.parse_args()
    try:
        packet = select_examples(args.corpus, domain=args.domain,
                                 excluded_families=set(args.exclude_family),
                                 query=args.query, limit=args.limit)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(packet, indent=2, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()

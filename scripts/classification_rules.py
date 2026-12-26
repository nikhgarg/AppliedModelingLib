"""Shared result-comparison rules independent of native review acceptance."""
from __future__ import annotations

import copy
import hashlib
import json
import re
from collections.abc import Mapping
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLASSIFICATION_PATH = Path("audit/result_classification.json")
POLICY_PATH = ROOT / "config/result_classification_policy.json"
CURRENT_POLICY_VERSION = "result-comparison-2026-10-12"
SHA = re.compile(r"[0-9a-f]{64}\Z")


class ClassificationError(ValueError):
    pass

def digest(value: object) -> str:
    def thaw(v):
        if isinstance(v, Mapping):
            return {k: thaw(x) for k, x in v.items()}
        if isinstance(v, (tuple, list)):
            return [thaw(x) for x in v]
        return v
    return hashlib.sha256(json.dumps(thaw(value), sort_keys=True, ensure_ascii=True,
                                    separators=(",", ":")).encode()).hexdigest()

def _object_from_bytes(raw: bytes, path: Path) -> dict:
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ClassificationError(f"duplicate field {key}: {path}")
            result[key] = value
        return result
    value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    if not isinstance(value, dict):
        raise ClassificationError(f"expected an object: {path}")
    return value

def read_object(path: Path) -> dict:
    return _object_from_bytes(path.read_bytes(), path)

def policy_path(version: str | None = None) -> Path:
    """Locate a supported policy; historical records never follow a new default."""
    if version == "result-comparison-2026-09-28":
        return POLICY_PATH
    if version is None or version == CURRENT_POLICY_VERSION:
        return ROOT / "config/result_classification_policy_uncorrected.json"
    raise ClassificationError(f"unsupported comparison policy version: {version!r}")

def policy(version: str | None = None) -> dict:
    return read_object(policy_path(version))

def _text(value: object, field: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ClassificationError(f"{field} must be nonempty text")
    return value

def _choice(value: object, allowed, field: str):
    if not isinstance(value, str) or value not in allowed:
        raise ClassificationError(f"invalid {field}: {value!r}")
    return value

def _refs(value: object, field: str) -> None:
    if not isinstance(value, list) or not value:
        raise ClassificationError(f"{field} requires evidence references")
    for entry in value:
        _text(entry, field)

def proof_change(value: object) -> dict:
    """Validate proposed mathematical attribution, not its truth or adoption."""
    fields = {"subject", "kind", "origin_record_ref", "origin_pointer"}
    if not isinstance(value, Mapping) or set(value) != fields:
        raise ClassificationError("proof change has missing or unknown fields")
    _choice(value["subject"], {"source_proof", "lean_proof", "unknown"}, "proof-change subject")
    _choice(value["kind"], {"defect_repair", "omitted_argument_completion", "alternative_proof", "unknown"},
            "proof-change kind")
    reference, origin = value["origin_record_ref"], value["origin_pointer"]
    if (reference is None) != (origin is None):
        raise ClassificationError("proof-change origin needs both coordinates or explicit unknowns")
    if reference is not None:
        if not isinstance(reference, Mapping) or set(reference) != {"path", "sha256"}:
            raise ClassificationError("invalid proof-change origin record reference")
        path = _text(reference["path"], "proof-change origin path")
        relative = Path(path)
        if (relative.is_absolute() or path != relative.as_posix() or ".." in relative.parts
                or "\\" in path or any(part in {".git", ".lake", ".cache", ".review_traces", "__pycache__"}
                                       for part in relative.parts) or path.endswith((".pyc", ".pyo"))):
            raise ClassificationError("proof-change origin must be a bounded retained artifact")
        if not isinstance(reference["sha256"], str) or not SHA.fullmatch(reference["sha256"]):
            raise ClassificationError("proof-change origin needs a raw SHA256")
        _text(origin, "proof-change origin pointer")
        if not origin.startswith("/") or re.search(r"~(?![01])", origin):
            raise ClassificationError("proof-change origin needs an escaped JSON pointer")
    return copy.deepcopy(dict(value))

def qualification_evidence(entry: Mapping, *, scope: str) -> Mapping | None:
    """Validate a finding's evidence grade without inferring mathematical truth."""
    value = entry.get("qualification_evidence")
    if value is None and "qualification_evidence" not in entry:
        return None
    import jsonschema
    schema = read_object(ROOT / "config/result_classification_v2.schema.json")[
        "definitions"]["qualification_evidence"]
    problems = list(jsonschema.Draft7Validator(schema).iter_errors(value))
    if problems:
        raise ClassificationError("invalid qualification evidence: " + problems[0].message)
    if value["certainty"] == "suspected" and (
            entry.get("source_refuted") or entry.get("necessity") == "necessary"):
        raise ClassificationError("suspected qualification cannot assert refutation or necessary premises")
    if (scope == "statement" and value["certainty"] == "confirmed"
            and value["evidence_level"] == "source_proof_defect"):
        raise ClassificationError("a source-proof defect alone cannot confirm a statement qualification")
    return value

def finding_locator(entry: Mapping) -> Mapping | None:
    """Validate coordinates; the managed input owner checks their membership."""
    if "finding_locator" not in entry:
        return None
    import jsonschema
    value = entry["finding_locator"]
    schema = read_object(ROOT / "config/result_classification_v2.schema.json")[
        "definitions"]["finding_locator"]
    errors = list(jsonschema.Draft7Validator(schema).iter_errors(value))
    if errors:
        raise ClassificationError("invalid finding locator: " + errors[0].message)
    if any(atoms != sorted(atoms) for atoms in value.values()):
        raise ClassificationError("finding locator arrays must be canonically sorted")
    return value

def resolve_facts(facts: Mapping, *, comparison_policy: Mapping | None = None) -> str:
    """Choose a controlled label, rejecting contradictory reviewed facts.

    This validates the logic of a proposed judgment; it cannot judge whether
    the supplied mathematical facts are true. Review and basis checks do that.
    """
    if not isinstance(facts, Mapping):
        raise ClassificationError("comparison facts must be an object")
    required = {"relationship", "proof_coverage", "premise_findings",
                "material_differences", "unresolved_obligations"}
    if not required <= set(facts) or set(facts) - required - {"rate_comparison", "logical_specialization"}:
        raise ClassificationError("comparison facts have missing or unknown fields")
    p = policy() if comparison_policy is None else comparison_policy
    relation = _choice(facts["relationship"], p["relationships"], "relationship")
    proof = _choice(facts["proof_coverage"], p["proof_coverage"], "proof coverage")
    for field in ("premise_findings", "material_differences", "unresolved_obligations"):
        if not isinstance(facts[field], list):
            raise ClassificationError(f"{field} must be a list")
    for obligation in facts["unresolved_obligations"]:
        _text(obligation, "unresolved obligation")
    additional = unresolved = clarification = False
    for premise in facts["premise_findings"]:
        if not isinstance(premise, Mapping):
            raise ClassificationError("premise finding must be an object")
        required_premise = {"condition", "provenance", "necessity", "evidence_refs", "reason"}
        if not required_premise <= set(premise) or set(premise) - required_premise - {"source_error_evidence", "condition_types", "condition_type_coverage", "qualification_evidence", "finding_locator"}:
            raise ClassificationError("premise finding has missing or unknown fields")
        qualification_evidence(premise, scope="statement")
        finding_locator(premise)
        if ("condition_types" in premise) != ("condition_type_coverage" in premise):
            raise ClassificationError("condition types and their coverage must be supplied together")
        if "condition_types" in premise:
            _choice(premise["condition_type_coverage"], {"partial", "complete"}, "condition type coverage")
            types = premise["condition_types"]
            allowed = read_object(ROOT / "config/result_classification_v2.schema.json")[
                "definitions"]["condition_types"]["items"]["enum"]
            if (not isinstance(types, list) or not types
                or any(not isinstance(t, str) or t not in allowed for t in types)
                or len(set(types)) != len(types)):
                raise ClassificationError("condition types require unique controlled positive annotations")
        provenance = _choice(premise["provenance"], p["premise_provenance"], "premise provenance")
        _text(premise["condition"], "condition")
        _text(premise["reason"], "premise reason")
        _refs(premise["evidence_refs"], "premise")
        necessity = _choice(premise["necessity"], {"necessary", "sufficient", "unknown", "not_applicable"}, "necessity")
        if necessity == "necessary" and "source_error_evidence" not in premise and not any(
            ref.startswith(("counterexample:", "argument:")) for ref in premise["evidence_refs"]
        ):
            raise ClassificationError("necessity requires a source-domain counterexample or argument reference")
        additional |= provenance == "additional"
        unresolved |= provenance in {"unresolved_source_implication", "conclusion_equivalent"}
        clarification |= provenance == "supported_interpretation"
    statement_changes = []
    interpretation_changes = []
    for change in facts["material_differences"]:
        required_change = {"kind", "scope", "source", "formalized", "evidence_refs", "source_refuted"}
        if (not isinstance(change, Mapping) or not required_change <= set(change)
                or set(change) - required_change - {"source_error_evidence", "proof_change", "qualification_evidence", "finding_locator"}):
            raise ClassificationError("material difference has missing or unknown fields")
        _choice(change["kind"], {"hypothesis", "quantifier", "formula", "domain", "constant", "rate", "conclusion", "proof"}, "difference kind")
        _choice(change["scope"], {"statement", "proof"}, "difference scope")
        grade = qualification_evidence(change, scope=change["scope"])
        finding_locator(change)
        if "proof_change" in change:
            if change["scope"] != "proof":
                raise ClassificationError("proof-change attribution requires proof scope")
            proof_change(change["proof_change"])
        _text(change["source"], "source difference")
        _text(change["formalized"], "formalized difference")
        _refs(change["evidence_refs"], "difference")
        if type(change["source_refuted"]) is not bool:
            raise ClassificationError("source_refuted must be a boolean")
        if change["scope"] == "proof" and change["source_refuted"]:
            raise ClassificationError("a proof-scoped defect cannot assert statement refutation")
        if change["source_refuted"] and "source_error_evidence" not in change and not any(
            r.startswith("source_domain_counterexample:") for r in change["evidence_refs"]
        ):
            raise ClassificationError("refutation requires a checked full-source-domain counterexample reference")
        if change["scope"] == "statement":
            statement_changes.append(change)
            if grade and grade["evidence_level"] == "source_context_interpretation":
                interpretation_changes.append(change)
        if change["kind"] == "proof" and change["scope"] != "proof":
            raise ClassificationError("a proof difference must have proof scope")
        if change["source_refuted"] and relation in {"equivalent", "strengthening", "clarified_interpretation"}:
            raise ClassificationError("a refuted source clause cannot be equivalent, stronger, or merely clarified")
    if relation == "strengthening":
        if additional or unresolved:
            raise ClassificationError("strengthening cannot assume an additional or unresolved premise")
        logical = facts.get("logical_specialization")
        if logical is not None:
            if any(d["kind"] == "rate" for d in statement_changes):
                raise ClassificationError("rate strengthenings require explicit parameter-dependent rate comparison")
            if "rate_comparison" in facts or not isinstance(logical, Mapping) or set(logical) != {"argument", "evidence_refs", "verified"} or logical["verified"] is not True:
                raise ClassificationError("logical strengthening needs a verified implication, distinct from a rate comparison")
            _text(logical["argument"], "logical specialization argument")
            _refs(logical["evidence_refs"], "logical specialization")
        else:
            rate = facts.get("rate_comparison")
            if not isinstance(rate, Mapping) or set(rate) != {
                "source_bound", "proved_bound", "varying_parameters", "fixed_parameters",
                "specialization_evidence_refs", "verified"
            } or rate.get("verified") is not True:
                raise ClassificationError("strengthening requires a verified specialization, including parameter dependence")
            for field in ("source_bound", "proved_bound"):
                _text(rate[field], field)
            for field in ("varying_parameters", "fixed_parameters"):
                if not isinstance(rate[field], list) or not all(isinstance(x, str) and x for x in rate[field]):
                    raise ClassificationError(f"invalid {field}")
            if set(rate["varying_parameters"]) & set(rate["fixed_parameters"]):
                raise ClassificationError("a varying parameter cannot be treated as a fixed constant")
            _refs(rate["specialization_evidence_refs"], "specialization")
    elif "rate_comparison" in facts or "logical_specialization" in facts:
        raise ClassificationError("rate specialization belongs to a strengthening comparison")
    if "incorrect" in p["labels"] and proof != "proved":
        refutations = []
        for change in statement_changes:
            evidence = change.get("source_error_evidence", {})
            grade = change.get("qualification_evidence", {})
            if (change["source_refuted"] and evidence.get("state") == "demonstrated"
                    and evidence.get("full_source_domain_checked") is True
                    and grade.get("certainty") == "confirmed"
                    and (evidence.get("kind"), grade.get("evidence_level")) in {
                        ("lean_refutation", "lean_refutation"),
                        ("mathematical_argument", "mathematical_argument"),
                        ("source_corrigendum", "author_correction")}):
                import jsonschema
                schema = read_object(ROOT / "config/result_classification_v2.schema.json")
                validator = jsonschema.Draft7Validator({"$ref": "#/definitions/source_error_evidence",
                                                        "definitions": schema["definitions"]})
                errors = list(validator.iter_errors(evidence))
                if errors:
                    raise ClassificationError("Incorrect needs structured source-error evidence: " + errors[0].message)
                refutations.append(change)
        if refutations:
            if len(refutations) != len(statement_changes) or additional or clarification or unresolved:
                raise ClassificationError("Incorrect cannot hide independent qualifications; split materially different clauses")
            return "incorrect"
    if proof != "proved" or unresolved or facts["unresolved_obligations"] or relation == "unresolved":
        return "formalization_gap"
    if relation in {"clarified_interpretation", "additional_assumptions"} and any(
        c["kind"] in {"rate", "constant", "conclusion", "quantifier"}
        and not (relation == "clarified_interpretation" and c in interpretation_changes)
        for c in statement_changes
    ):
        raise ClassificationError("a changed rate/conclusion/quantifier needs a corrected-result clause")
    if relation == "additional_assumptions" and not additional:
        raise ClassificationError("additional-assumptions label requires a genuinely additional premise")
    if additional and relation not in {"additional_assumptions", "changed_conclusion"}:
        raise ClassificationError("additional premise cannot be hidden under an exact or clarification relationship")
    if relation == "changed_conclusion":
        if not statement_changes:
            raise ClassificationError("corrected result requires an explicit statement-level difference")
        return "corrected_result"
    if relation == "additional_assumptions":
        return "additional_assumptions"
    if relation == "local_typo":
        if not statement_changes or any(c["kind"] not in {"formula", "constant"} for c in statement_changes):
            raise ClassificationError("typo requires a local formula/constant correction; split domain or conclusion changes")
        return "typos"
    if relation == "clarified_interpretation":
        if not (clarification or interpretation_changes):
            raise ClassificationError("clarification needs evidence for the material supported reading")
        return "source_clarification"
    if statement_changes and relation != "strengthening":
        raise ClassificationError("Exact cannot conceal a changed statement; split the affected clause")
    if clarification:
        raise ClassificationError("material supported interpretation must be classified explicitly")
    return "exact"


def retained_material_path(root, raw_path):
    """Resolve durable material without a cache or path escape."""
    path = Path(raw_path)
    forbidden = {".git", ".lake", ".cache", ".review_traces", "__pycache__"}
    if (not isinstance(raw_path, str) or not raw_path or path.is_absolute()
            or path.as_posix() != raw_path or ".." in path.parts
            or "\\" in raw_path or forbidden.intersection(path.parts)
            or path.suffix in {".pyc", ".pyo"}):
        raise ClassificationError("source-error material must be a bounded retained artifact")
    resolved = (root / path).resolve()
    if (not resolved.is_relative_to(root.resolve())
            or forbidden.intersection(resolved.relative_to(root.resolve()).parts)):
        raise ClassificationError("source-error material escapes the repository")
    return resolved


def retained_material_bytes(path, file_bytes_override):
    if file_bytes_override is None:
        return path.read_bytes()
    frozen = {candidate.resolve(): value for candidate, value in file_bytes_override.items()}
    if path.resolve() not in frozen or frozen[path.resolve()] is None:
        raise ClassificationError("source-error material is absent from the frozen input")
    return frozen[path.resolve()]


def shape_errors(payload: object) -> tuple[str, ...]:
    """Use the same complete JSON-Schema implementation as other audit records."""
    import jsonschema

    version = payload.get("schema") if isinstance(payload, Mapping) else None
    path = ("config/result_classification_v3.schema.json" if version == 3 else
            "config/result_classification_v2.schema.json" if version == 2 else
            "config/result_classification.schema.json")
    schema = read_object(ROOT / path)
    jsonschema.Draft7Validator.check_schema(schema)
    resolver = jsonschema.RefResolver(base_uri=(ROOT / path).as_uri(), referrer=schema)
    errors = sorted(jsonschema.Draft7Validator(schema, resolver=resolver).iter_errors(payload),
        key=lambda error: tuple(str(part) for part in error.absolute_path))
    return tuple("classification/" + "/".join(map(str, error.absolute_path))
                 + ": " + error.message for error in errors)

"""Bind direct source-to-Spec judgments to current semantic claims.

This is the acceptance-neutral identity boundary shared by the review writer,
fresh graph materializer, and terminal verifier.  It compares the exact source
bundle and Lean's fully expanded semantic target, never declaration names,
source item keys, derived claim-role views, paths, or line coordinates.  Claim
manifests and atoms remain mandatory Lean-owned coverage diagnostics, but a
change to that derived presentation alone is not a new source-to-Lean semantic
claim for a reviewer to judge.  This module performs no Lean discovery,
rendering, judgment, or evidence issuance.
"""

from __future__ import annotations

import copy
import re
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from scripts.corrected_target_identity import (
    CORRECTED_TARGET_REVIEW_PROTOCOL,
    LEGACY_CORRECTED_TARGET_REVIEW_PROTOCOL,
    corrected_target_review_digest,
)
from scripts.lean_signature_manifest import validated_review_claim_atom_material
from scripts.obligation_routes import EvidenceRouteSet
from scripts.semantic_review_binding import unique_reusable_judgment_bindings
from scripts.source_review_input import (
    source_anchor_file_error,
    source_semantic_input_bundle,
    statement_digest,
)
from scripts.v11_screening_contract import validate_v11_screening_container


SOURCE_INPUT_PROTOCOL = "verbatim_source_anchor_bundle_v1"
LEAN_TARGET_PROTOCOL = "lean_transparent_paper_expansion_with_claim_atoms_v2"
APPROVED_CORRECTED_TARGET_MATCH = "matches_approved_corrected_target"
_SHA256_RE = re.compile(r"[0-9a-f]{64}")
_INVENTORY_JUDGE_REDACTED_STATUS_FIELDS = frozenset({
    "result_classification_facts",
    "result_classification_proposed_label",
    "result_classification_pending_reason",
})


def inventory_judge_status_ledger(ledger: Mapping[str, Any]) -> dict[str, Any]:
    """Keep all direct statuses while redacting optional prior result answers.

    A schema-3 direct-source record may retain a proposed result
    classification beside the distinct source-status fact. Inventory review
    needs the latter—including mismatches and uncertainty—but exposing the
    former would leak an answer to a different managed judgment. The raw
    ledger remains with its direct-review owner; this is only its
    judge-visible status projection.
    """

    if not isinstance(ledger, Mapping):
        raise ValueError("inventory source-status ledger must be an object")
    result = copy.deepcopy(dict(ledger))
    items = result.get("items")
    if not isinstance(items, Mapping):
        raise ValueError("inventory source-status ledger has no item map")
    for target, status in items.items():
        if not isinstance(target, str) or not isinstance(status, Mapping):
            raise ValueError("inventory source-status ledger has an invalid item")
        for field in _INVENTORY_JUDGE_REDACTED_STATUS_FIELDS:
            status.pop(field, None)
    return result


def direct_source_spec_semantic_identity_matches(
    prior: object,
    current: Mapping[str, Any],
) -> bool:
    """Compare source and expanded Lean identity, not derived diagnostics."""

    if not isinstance(prior, Mapping):
        return False
    expected = {
        "source_input_protocol": SOURCE_INPUT_PROTOCOL,
        "source_input_bundle_sha256": str(
            current.get("source_input_bundle_sha256") or ""
        ).strip().lower(),
        "paper_statement_sha256": str(
            current.get("paper_statement_sha256") or ""
        ).strip().lower(),
        "lean_target_protocol": str(
            current.get("lean_target_protocol") or ""
        ).strip(),
        "lean_expanded_statement_sha256": str(
            current.get("lean_expanded_statement_sha256") or ""
        ).strip().lower(),
    }
    return all(
        value and str(prior.get(field) or "").strip() == value
        for field, value in expected.items()
    )


def reusable_direct_source_spec_judgment(
    prior: object,
    current: Mapping[str, Any],
) -> dict[str, str] | None:
    """Return bound metadata only for an affirmative source judgment."""

    bound = reusable_direct_source_spec_status(prior, current)
    return bound if bound and bound["judgment"] in {
        "matches", APPROVED_CORRECTED_TARGET_MATCH
    } else None


def reusable_direct_source_spec_status(
    prior: object,
    current: Mapping[str, Any],
) -> dict[str, str] | None:
    """Bind an exact current source-status row without treating it as a match.

    The ordinary direct-review projection deliberately admits only affirmative
    source judgments: it feeds the result/closeout basis.  Inventory review
    needs a different, narrower fact: the complete current status ledger,
    including a mismatch or uncertainty.  This helper authenticates that
    status against the same source and expanded-Lean identity, but grants no
    affirmative semantic credit.
    """

    if not isinstance(prior, Mapping):
        return None
    judgment = str(prior.get("judgment") or "").strip().lower()
    reason = str(prior.get("reason") or "").strip()
    if (judgment not in {
            "matches", APPROVED_CORRECTED_TARGET_MATCH, "mismatch", "uncertain",
    } or not reason or not direct_source_spec_semantic_identity_matches(prior, current)):
        return None

    corrected_review = str(
        current.get("corrected_target_review_sha256") or ""
    ).strip().lower()
    corrected_record = str(
        current.get("corrected_target_sha256") or ""
    ).strip().lower()
    requires_corrected_target = (
        str(current.get("coverage_status") or "").strip()
        == "corrected_source_statement"
    )
    has_corrected_target = bool(corrected_review or corrected_record)
    protocol = str(prior.get("corrected_target_protocol") or "").strip()
    prior_review = str(prior.get("corrected_target_review_sha256") or "").strip().lower()
    prior_record = str(prior.get("corrected_target_sha256") or "").strip().lower()
    corrected_current = (
        protocol == CORRECTED_TARGET_REVIEW_PROTOCOL
        and _SHA256_RE.fullmatch(corrected_review)
        and prior_review == corrected_review
        and not prior_record
    ) or (
        protocol == LEGACY_CORRECTED_TARGET_REVIEW_PROTOCOL
        and _SHA256_RE.fullmatch(corrected_record)
        and prior_record == corrected_record
        and not prior_review
    )
    if requires_corrected_target:
        if not corrected_current:
            return None
    elif has_corrected_target or protocol or prior_review or prior_record:
        return None
    # A positive status names which source statement was compared.  Exact
    # correction pins alone do not permit an ordinary ``matches`` verdict to
    # be relabelled as a corrected-target match (or vice versa).  Negative and
    # uncertain statuses remain available under the exact same identity/pin
    # checks above because they make no affirmative source claim.
    expected_positive = (
        APPROVED_CORRECTED_TARGET_MATCH if requires_corrected_target else "matches"
    )
    if (judgment in {"matches", APPROVED_CORRECTED_TARGET_MATCH}
            and judgment != expected_positive):
        return None
    return {"judgment": judgment, "reason": reason}


def direct_current_identity_from_queue_context(
    *,
    declaration_context: Mapping[str, Any],
    source_context: Mapping[str, Any],
) -> dict[str, str]:
    """Flatten one writer queue card into the shared semantic identity."""

    identity = declaration_context.get("declaration_identity")
    if not isinstance(identity, Mapping):
        return {}
    approved = source_context.get("approved_corrected_target")
    return {
        "source_input_bundle_sha256": str(
            source_context.get("source_input_bundle_sha256") or ""
        ).strip().lower(),
        "paper_statement_sha256": statement_digest(
            str(source_context.get("verbatim_source_input") or "")
        ),
        "lean_target_protocol": str(
            identity.get("lean_target_protocol") or ""
        ).strip(),
        "lean_expanded_statement_sha256": str(
            identity.get("lean_expanded_statement_sha256") or ""
        ).strip().lower(),
        "coverage_status": str(identity.get("coverage_status") or "").strip(),
        "corrected_target_sha256": str(
            identity.get("corrected_target_sha256") or ""
        ).strip().lower(),
        "corrected_target_review_sha256": (
            str(approved.get("corrected_target_review_sha256") or "")
            .strip()
            .lower()
            if isinstance(approved, Mapping)
            else ""
        ),
    }


def _current_direct_identities(
    *,
    paper_dir: Path,
    source_map: Mapping[str, Any],
    route_set: EvidenceRouteSet,
    semantic_targets: Mapping[str, Mapping[str, Any]],
    repository_root: Path,
    file_bytes_override: Mapping[Path, bytes | None] | None,
) -> tuple[dict[str, dict[str, str]], dict[str, str]]:
    source_items = source_map.get("items")
    if not isinstance(source_items, Mapping):
        raise ValueError("paper statement map has no item map")
    routes = route_set.result_routes()
    expected_names = {route.spec_declaration for route in routes}
    if set(semantic_targets) != expected_names:
        raise ValueError(
            "current Lean semantic targets differ from the typed direct surface"
        )
    entries: dict[str, dict[str, str]] = {}
    source_items_by_name: dict[str, str] = {}
    for route in routes:
        name = route.spec_declaration
        source_item = route.source_item_id
        source_record = source_items.get(source_item)
        target = semantic_targets.get(name)
        if not isinstance(source_record, Mapping) or not isinstance(target, Mapping):
            raise ValueError(f"direct semantic material is incomplete: {name}")
        if (
            str(target.get("semantic_review_declaration") or name).strip()
            != route.semantic_review_declaration
        ):
            raise ValueError(
                f"{name}: Lean semantic target disagrees with its typed review route"
            )
        source_error = source_anchor_file_error(
            paper_dir,
            source_record,
            repository_root=repository_root,
            file_bytes_override=file_bytes_override,
        )
        if source_error:
            raise ValueError(f"{name}: exact source bundle is unavailable: {source_error}")
        source_text, source_digest, source_error = source_semantic_input_bundle(
            source_record,
            require_context_roles=True,
        )
        if source_error or not source_text or not _SHA256_RE.fullmatch(source_digest):
            raise ValueError(f"{name}: exact source bundle is incomplete")
        try:
            _atoms, atom_digest = validated_review_claim_atom_material(target)
        except ValueError as exc:
            raise ValueError(f"{name}: Lean claim atoms are invalid: {exc}") from exc
        manifest_digest = str(
            target.get("review_claim_manifest_sha256") or ""
        ).strip().lower()
        expanded_digest = str(target.get("display_sha256") or "").strip().lower()
        target_protocol = str(
            target.get("lean_target_protocol") or LEAN_TARGET_PROTOCOL
        ).strip()
        if (
            not _SHA256_RE.fullmatch(manifest_digest)
            or not _SHA256_RE.fullmatch(atom_digest)
            or not _SHA256_RE.fullmatch(expanded_digest)
            or not target_protocol
        ):
            raise ValueError(f"{name}: Lean claim identity is incomplete")
        corrected = source_record.get("corrected_target")
        entries[name] = {
            "source_input_bundle_sha256": source_digest,
            "paper_statement_sha256": statement_digest(source_text),
            "lean_target_protocol": target_protocol,
            "review_claim_manifest_sha256": manifest_digest,
            "review_claim_atoms_sha256": atom_digest,
            "lean_expanded_statement_sha256": expanded_digest,
            "coverage_status": str(
                source_record.get("coverage_status") or ""
            ).strip(),
            "corrected_target_sha256": (
                str(corrected.get("corrected_target_sha256") or "")
                .strip()
                .lower()
                if isinstance(corrected, Mapping)
                else ""
            ),
            "corrected_target_review_sha256": (
                corrected_target_review_digest(corrected)
                if isinstance(corrected, Mapping)
                else ""
            ),
        }
        source_items_by_name[name] = source_item
    return entries, source_items_by_name


def _normalized_direct_screening_ledger(
    *,
    paper_dir: Path,
    source_map: Mapping[str, Any],
    screening: Mapping[str, Any],
    route_set: EvidenceRouteSet,
    semantic_targets: Mapping[str, Mapping[str, Any]],
    repository_root: Path,
    reusable_judgment,
    binding_label: str,
    file_bytes_override: Mapping[Path, bytes | None] | None = None,
) -> dict[str, Any]:
    """Return a current-name view through one caller-supplied binding policy."""

    items = screening.get("items")
    if not isinstance(items, Mapping):
        raise ValueError("v11 screening has no item map")
    if screening.get("schema") != 3:
        current_names = {
            route.semantic_review_declaration for route in route_set.result_routes()
        }
        if set(items) != current_names:
            raise ValueError(
                "legacy v11 screening cannot be rebound across declaration names"
            )
        return dict(screening)
    validation = validate_v11_screening_container(
        screening,
        paper=paper_dir.name,
    )
    if not validation.current:
        raise ValueError("; ".join(validation.errors))
    current, source_items_by_name = _current_direct_identities(
        paper_dir=paper_dir,
        source_map=source_map,
        route_set=route_set,
        semantic_targets=semantic_targets,
        repository_root=repository_root,
        file_bytes_override=file_bytes_override,
    )
    prior = {
        str(name).strip(): row
        for name, row in items.items()
        if str(name).strip() and isinstance(row, Mapping)
    }
    if len(prior) != len(items):
        raise ValueError("v11 screening contains a malformed row")
    bindings = unique_reusable_judgment_bindings(
        current,
        prior,
        reusable_judgment=reusable_judgment,
    )
    used_prior = {prior_name for prior_name, _metadata in bindings.values()}
    if set(bindings) != set(current) or used_prior != set(prior):
        raise ValueError(
            f"v11 screening does not form a complete one-to-one {binding_label} binding "
            "to the current direct Lean surface"
        )
    normalized_items: dict[str, dict[str, Any]] = {}
    routes_by_specification = route_set.result_route_by_specification()
    for current_name, (prior_name, _metadata) in sorted(bindings.items()):
        row = dict(prior[prior_name])
        row["source_item"] = source_items_by_name[current_name]
        row["semantic_target_declaration"] = current_name
        route = routes_by_specification[current_name]
        if route.semantic_review_declaration == current_name:
            row.pop("semantic_review_declaration", None)
        else:
            row["semantic_review_declaration"] = (
                route.semantic_review_declaration
            )
        normalized_items[current_name] = row
    return {**dict(screening), "items": normalized_items}


def normalized_direct_screening_ledger(
    *,
    paper_dir: Path,
    source_map: Mapping[str, Any],
    screening: Mapping[str, Any],
    route_set: EvidenceRouteSet,
    semantic_targets: Mapping[str, Mapping[str, Any]],
    repository_root: Path,
    file_bytes_override: Mapping[Path, bytes | None] | None = None,
) -> dict[str, Any]:
    """Return the positive-only current-name direct-review ledger.

    This is the existing result/closeout projection.  It remains intentionally
    stricter than :func:`inventory_direct_status_ledger`: a mismatch or
    uncertainty is not a reusable affirmative source judgment.
    """

    return _normalized_direct_screening_ledger(
        paper_dir=paper_dir,
        source_map=source_map,
        screening=screening,
        route_set=route_set,
        semantic_targets=semantic_targets,
        repository_root=repository_root,
        reusable_judgment=reusable_direct_source_spec_judgment,
        binding_label="semantic",
        file_bytes_override=file_bytes_override,
    )


def inventory_direct_status_ledger(
    *,
    paper_dir: Path,
    source_map: Mapping[str, Any],
    screening: Mapping[str, Any],
    route_set: EvidenceRouteSet,
    semantic_targets: Mapping[str, Mapping[str, Any]],
    repository_root: Path,
    file_bytes_override: Mapping[Path, bytes | None] | None = None,
) -> dict[str, Any]:
    """Return the complete current direct-status ledger for inventory review.

    It accepts exact current ``matches``, approved-corrected matches,
    ``mismatch``, and ``uncertain`` rows.  Callers must display this entire
    ledger as status evidence; it must never be substituted for the positive
    result/closeout projection above.
    """

    if screening.get("schema") != 3:
        raise ValueError(
            "inventory source-status ledger requires the current schema-3 direct review"
        )

    return _normalized_direct_screening_ledger(
        paper_dir=paper_dir,
        source_map=source_map,
        screening=screening,
        route_set=route_set,
        semantic_targets=semantic_targets,
        repository_root=repository_root,
        reusable_judgment=reusable_direct_source_spec_status,
        binding_label="source-status",
        file_bytes_override=file_bytes_override,
    )

#!/usr/bin/env python3
"""The one accepting object for a completely verified paper obligation DAG.

The semantic graph remains an immutable reusable subgraph.  Acceptance adds one
terminal ``paper_closure`` root that binds the complete preflight-owned paper
index and the registered verifier that rechecked all current controls.  No
bundle, receipt, report, pointer, or issuance object independently grants
acceptance.
"""

from __future__ import annotations

import sys
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from types import MappingProxyType
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.obligation_evidence_contracts import (
    ARGUMENT_ATTACHED_PAPER_CLOSURE_CONTRACT,
    PAPER_CLOSURE_CONTRACT,
    STRICT_SEMANTIC_PAPER_CLOSURE_CONTRACT,
    TERMINAL_ARGUMENT_ATTACHMENT_TRANSITION_CONTRACT,
)
from scripts.portable_evidence_identity import portable_evidence_sha256
from scripts.closeout_content_store import is_closeout_object_reference, SHA256_RE, _object_relative_path
from scripts.obligation_evidence_graph import (
    ACCEPTED_OBLIGATION_EVIDENCE_GRAPH_SCHEMA,
    ObligationEvidenceError,
    ObligationEvidenceGraph,
    ObligationEvidenceLeaf,
    ObligationKind,
    SourceLeanVerdict,
    build_obligation_graph,
    paper_closure_leaf,
    validate_obligation_graph,
)
from scripts.obligation_paper_bundle import (
    paper_obligation_terminal_verification_sha256,
)
from scripts.obligation_paper_index import (
    PaperObligationIndex,
    PaperObligationIndexError,
    validate_paper_obligation_index,
)
from scripts.obligation_preflight import ObligationStructuralPreflight
from scripts.strict_closeout_authority import (
    StrictCloseoutAuthority,
    StrictCloseoutAuthorityError,
    recorded_strict_closeout_authority,
    validate_strict_closeout_authority,
)


class AcceptedObligationGraphError(ValueError):
    """The purported accepted graph is incomplete or not terminally verified."""


@dataclass(frozen=True)
class AcceptedObligationGraphCredential:
    """Authenticated accepting DAG and its stable semantic subgraph."""

    accepted_graph: ObligationEvidenceGraph
    semantic_graph: ObligationEvidenceGraph
    paper_index: PaperObligationIndex
    closure_leaf: ObligationEvidenceLeaf
    argument_authorities_by_attachment: Mapping = field(default_factory=lambda: MappingProxyType({}))
    semantic_acceptance_base: AcceptedObligationGraphCredential | None = field(default=None, repr=False)

    @property
    def graph_sha256(self) -> str:
        """Return the sole machine acceptance-credential identity."""

        return self.accepted_graph.graph_sha256

    @property
    def graph(self) -> ObligationEvidenceGraph:
        """Compatibility-neutral name for validators of semantic controls."""

        return self.semantic_graph


def _semantic_subgraph(
    accepted_graph: ObligationEvidenceGraph,
) -> tuple[ObligationEvidenceGraph, ObligationEvidenceLeaf]:
    try:
        graph = validate_obligation_graph(
            accepted_graph.projection(),
            leaves={
                digest: leaf.projection()
                for digest, leaf in accepted_graph.leaves.items()
            },
        )
    except ObligationEvidenceError as exc:
        raise AcceptedObligationGraphError(str(exc)) from exc
    if (
        graph.schema != ACCEPTED_OBLIGATION_EVIDENCE_GRAPH_SCHEMA
        or len(graph.root_leaf_sha256s) != 1
    ):
        raise AcceptedObligationGraphError(
            "canonical acceptance requires one schema-2 accepted obligation graph"
        )
    closure = graph.leaves[graph.root_leaf_sha256s[0]]
    if (
        closure.kind is not ObligationKind.PAPER_CLOSURE
        or closure.contract_sha256
        not in {
            PAPER_CLOSURE_CONTRACT.contract_sha256,
            STRICT_SEMANTIC_PAPER_CLOSURE_CONTRACT.contract_sha256,
            ARGUMENT_ATTACHED_PAPER_CLOSURE_CONTRACT.contract_sha256,
        }
    ):
        raise AcceptedObligationGraphError(
            "accepted graph root does not use the registered paper-closure contract"
        )
    if ((closure.contract_sha256 == ARGUMENT_ATTACHED_PAPER_CLOSURE_CONTRACT.contract_sha256)
            != ("argument_attachments" in closure.semantic_payload)):
        raise AcceptedObligationGraphError("paper closure payload does not match its attachment contract")
    try:
        semantic = build_obligation_graph(
            (
                leaf
                for digest, leaf in graph.leaves.items()
                if digest != closure.leaf_sha256
            ),
            root_leaf_sha256s=closure.depends_on,
        )
    except ObligationEvidenceError as exc:
        raise AcceptedObligationGraphError(str(exc)) from exc
    if semantic.graph_sha256 != closure.semantic_payload["semantic_graph_sha256"]:
        raise AcceptedObligationGraphError(
            "accepted graph root binds a different semantic graph"
        )
    return semantic, closure


def build_accepted_obligation_graph(
    semantic_graph: ObligationEvidenceGraph,
    paper_index: PaperObligationIndex,
    *,
    preflight: ObligationStructuralPreflight,
    strict_closeout_authority: StrictCloseoutAuthority,
    final_holistic_audit_surface_sha256: str,
    source_assurance_sha256: str,
) -> AcceptedObligationGraphCredential:
    """Add the sole accepting root after current complete-surface verification."""

    try:
        semantic = validate_obligation_graph(
            semantic_graph.projection(),
            leaves={
                digest: leaf.projection()
                for digest, leaf in semantic_graph.leaves.items()
            },
        )
        if semantic.schema == ACCEPTED_OBLIGATION_EVIDENCE_GRAPH_SCHEMA:
            raise AcceptedObligationGraphError(
                "an accepted graph cannot be nested inside another accepted graph"
            )
        index = validate_paper_obligation_index(
            paper_index.projection(),
            graph=semantic,
            require_complete=True,
            preflight=preflight,
        )
    except (ObligationEvidenceError, PaperObligationIndexError) as exc:
        raise AcceptedObligationGraphError(str(exc)) from exc
    try:
        authority = validate_strict_closeout_authority(strict_closeout_authority)
    except StrictCloseoutAuthorityError as exc:
        raise AcceptedObligationGraphError(str(exc)) from exc
    if authority.paper != preflight.paper:
        raise AcceptedObligationGraphError(
            "strict closeout authority belongs to another paper"
        )
    terminal = paper_obligation_terminal_verification_sha256(
        index,
        semantic,
        final_holistic_audit_surface_sha256=final_holistic_audit_surface_sha256,
        source_assurance_sha256=source_assurance_sha256,
    )
    closure = paper_closure_leaf(
        contract_sha256=STRICT_SEMANTIC_PAPER_CLOSURE_CONTRACT.contract_sha256,
        semantic_graph_sha256=semantic.graph_sha256,
        paper_index_sha256=index.index_sha256,
        terminal_verification_sha256=terminal,
        terminal_authority_sha256=authority.authority_sha256,
        semantic_root_leaf_sha256s=semantic.root_leaf_sha256s,
        strict_closeout_authority=authority.projection(),
        final_holistic_audit_surface_sha256=final_holistic_audit_surface_sha256,
        source_assurance_sha256=source_assurance_sha256,
    )
    try:
        accepted = build_obligation_graph(
            [*semantic.leaves.values(), closure],
            root_leaf_sha256s=[closure.leaf_sha256],
        )
    except ObligationEvidenceError as exc:
        raise AcceptedObligationGraphError(str(exc)) from exc
    return validate_accepted_obligation_graph(
        accepted,
        index,
        preflight=preflight,
        authenticated_authority_sha256s=[authority.engine_tree_sha256],
    )


def validate_closure_paper_index(closure: ObligationEvidenceLeaf, index: PaperObligationIndex) -> None:
    """Require the closure to bind the exact validated paper index."""
    if closure.semantic_payload["paper_index_sha256"] != index.index_sha256:
        raise AcceptedObligationGraphError(
            "accepted graph root binds a different complete paper index"
        )


def validate_accepted_obligation_graph(
    accepted_graph: ObligationEvidenceGraph,
    paper_index: PaperObligationIndex,
    *,
    preflight: ObligationStructuralPreflight,
    authenticated_authority_sha256s: Iterable[str],
    require_current_aggregate_identity: bool = True,
    predecessor: AcceptedObligationGraphCredential | None = None,
) -> AcceptedObligationGraphCredential:
    """Authenticate the accepted graph without running any evidence producer."""

    semantic, closure = _semantic_subgraph(accepted_graph)
    try:
        index = validate_paper_obligation_index(
            paper_index.projection(),
            graph=semantic,
            require_complete=True,
            preflight=preflight,
            require_current_aggregate_identity=(
                require_current_aggregate_identity
            ),
        )
    except PaperObligationIndexError as exc:
        raise AcceptedObligationGraphError(str(exc)) from exc
    # Adverse evidence remains legal in a planning graph, but cannot discharge
    # a required source comparison in the sole accepting object.
    required_judgments = {
        digest
        for roles in (
            *index.route_leaf_sha256s_by_source_item.values(),
            *index.prerequisite_leaf_sha256s_by_declaration.values(),
        )
        for digest in roles.get("source_lean_judgment", ())
    }
    positive_verdicts = {
        SourceLeanVerdict.MATCHES.value,
        SourceLeanVerdict.MATCHES_APPROVED_CORRECTED_TARGET.value,
    }
    if any(semantic.leaves[digest].semantic_payload["verdict"] not in positive_verdicts
           for digest in required_judgments):
        raise AcceptedObligationGraphError(
            "accepted graph has a nonpositive required source judgment"
        )
    payload = closure.semantic_payload
    validate_closure_paper_index(closure, index)
    argument_contract = closure.contract_sha256 == ARGUMENT_ATTACHED_PAPER_CLOSURE_CONTRACT.contract_sha256
    current_contract = argument_contract or closure.contract_sha256 == STRICT_SEMANTIC_PAPER_CLOSURE_CONTRACT.contract_sha256
    authorities = {str(value).strip().lower() for value in authenticated_authority_sha256s}
    if current_contract:
        try:
            strict_authority = recorded_strict_closeout_authority(
                payload.get("strict_closeout_authority")
            )
        except StrictCloseoutAuthorityError as exc:
            raise AcceptedObligationGraphError(str(exc)) from exc
        if strict_authority.paper != preflight.paper:
            raise AcceptedObligationGraphError(
                "recorded strict closeout authority belongs to another paper"
            )
        if not argument_contract and payload["terminal_authority_sha256"] != strict_authority.authority_sha256:
            raise AcceptedObligationGraphError(
                "accepted graph root does not bind its recorded strict authority"
            )
        attachment_options = {}
        if argument_contract:
            _validate_argument_successor(payload, semantic, index, predecessor,
                                         preflight.paper, authorities)
            attachment_options = {
                "predecessor_accepted_graph_sha256": payload["predecessor_accepted_graph_sha256"],
                "argument_attachment_sha256s": payload["argument_attachments"],
                "argument_transition_authority_sha256": payload["argument_transition_authority"]["authority_sha256"],
            }
        expected_terminal = paper_obligation_terminal_verification_sha256(
            index,
            semantic,
            final_holistic_audit_surface_sha256=payload[
                "final_holistic_audit_surface_sha256"
            ],
            source_assurance_sha256=payload["source_assurance_sha256"],
            **attachment_options,
        )
    else:
        strict_authority = None
        expected_terminal = paper_obligation_terminal_verification_sha256(
            index, semantic
        )
    if payload["terminal_verification_sha256"] != expected_terminal:
        raise AcceptedObligationGraphError(
            "accepted graph root has a stale terminal-verification identity"
        )
    if current_contract:
        assert strict_authority is not None
        if strict_authority.engine_tree_sha256 not in authorities:
            raise AcceptedObligationGraphError(
                "accepted graph strict authority uses an unregistered engine"
            )
    elif payload["terminal_authority_sha256"] not in authorities:
        raise AcceptedObligationGraphError(
            "accepted graph root was not issued by an authenticated terminal verifier"
        )
    return AcceptedObligationGraphCredential(
        accepted_graph=accepted_graph,
        semantic_graph=semantic,
        paper_index=index,
        closure_leaf=closure,
        argument_authorities_by_attachment=MappingProxyType({
            **(dict(predecessor.argument_authorities_by_attachment) if argument_contract else {}),
            **({digest: payload["argument_transition_authority"]
                for digest in payload["argument_transition_authority"]["new_attachment_sha256s"]}
               if argument_contract else {}),
        }),
        semantic_acceptance_base=(predecessor.semantic_acceptance_base or predecessor) if argument_contract else None,
    )


def argument_attachment_route_key(attachment: Mapping) -> tuple:
    """Semantic route identity; navigation names do not select argument authority."""

    return (tuple(attachment["source_atom_leaf_sha256s"]),
            attachment["spec_leaf_sha256"], attachment["proof_endpoint_leaf_sha256"],
            attachment["proof_realization_leaf_sha256"])


def _validate_argument_successor(payload, semantic, index, predecessor, paper, authorities):
    if (not isinstance(predecessor, AcceptedObligationGraphCredential)
            or predecessor.graph_sha256 != payload["predecessor_accepted_graph_sha256"]):
        raise AcceptedObligationGraphError("argument successor requires its authenticated exact predecessor")
    prior = predecessor.closure_leaf.semantic_payload
    if (predecessor.graph.projection() != semantic.projection()
            or predecessor.paper_index.projection() != index.projection()
            or any(prior.get(field) != payload.get(field) for field in (
                "strict_closeout_authority", "final_holistic_audit_surface_sha256", "source_assurance_sha256"))):
        raise AcceptedObligationGraphError("argument successor changed inherited semantic inputs")
    attachments = payload["argument_attachments"]
    previous = prior.get("argument_attachments", {})
    if any(attachments.get(digest) != value for digest, value in previous.items()):
        raise AcceptedObligationGraphError("argument successor dropped or replaced a selected attachment")
    added = sorted(set(attachments) - set(previous))
    if not added:
        raise AcceptedObligationGraphError("argument successor adds no fresh attachment")
    routes = {
        (tuple(sorted(roles["source_atom"])), roles["spec"][0],
         roles["proof_endpoint"][0], roles["proof_realization"][0])
        for roles in index.route_leaf_sha256s_by_source_item.values()
        if "proof_realization" in roles
    }
    fields = {"schema", "acceptance_credential", "paper", "predecessor_accepted_graph_sha256",
              "source_item_id", "source_atom_leaf_sha256s", "spec_leaf_sha256",
              "proof_endpoint_leaf_sha256", "proof_realization_leaf_sha256", "relation",
              "native_root", "native_material_closure_sha256", "native_material_ref", "argument_inputs_ref"}
    material_by_route = {}
    for digest, row in attachments.items():
        if (set(row) != fields or type(row["schema"]) is not int or row["schema"] != 1
                or row["acceptance_credential"] is not False or row["paper"] != paper
                or portable_evidence_sha256(row) != digest
                or not isinstance(row["source_atom_leaf_sha256s"], list)
                or row["source_atom_leaf_sha256s"] != sorted(set(row["source_atom_leaf_sha256s"]))
                or not row["source_atom_leaf_sha256s"]
                or not all(isinstance(row[field], str) and row[field] for field in ("native_root", "source_item_id"))):
            raise AcceptedObligationGraphError("argument attachment fields or content identity are malformed")
        key = argument_attachment_route_key(row)
        if key not in routes:
            raise AcceptedObligationGraphError("argument attachment does not bind one complete accepted route")
        realization = semantic.leaves[row["proof_realization_leaf_sha256"]].semantic_payload
        if row["relation"] != realization["relation"]:
            raise AcceptedObligationGraphError("argument attachment changed its accepted realization relation")
        for field, kind in (("native_material_ref", "lean_proof_material_closure"),
                            ("argument_inputs_ref", "native_argument_inputs")):
            ref = row[field]
            if (not is_closeout_object_reference(ref) or ref.get("kind") != kind
                    or not isinstance(ref.get("sha256"), str) or not SHA256_RE.fullmatch(ref["sha256"])
                    or ref.get("path") != _object_relative_path(ref["sha256"], retained=True).as_posix()):
                raise AcceptedObligationGraphError("argument attachment has a malformed retained reference")
        if (not isinstance(row["native_material_closure_sha256"], str)
                or not SHA256_RE.fullmatch(row["native_material_closure_sha256"])):
            raise AcceptedObligationGraphError("argument attachment has a malformed native closure identity")
        material = (row["native_material_closure_sha256"], row["native_material_ref"], row["argument_inputs_ref"])
        if key in material_by_route and material_by_route[key] != material:
            raise AcceptedObligationGraphError("argument attachments conflict on one accepted route")
        material_by_route[key] = material
        if digest in added and row["predecessor_accepted_graph_sha256"] != predecessor.graph_sha256:
            raise AcceptedObligationGraphError("new argument attachment binds a different predecessor")
    authority = payload["argument_transition_authority"]
    authority_fields = {"schema", "acceptance_credential", "authority_kind", "paper",
                        "engine_tree_sha256", "transition_contract_sha256", "predecessor_accepted_graph_sha256",
                        "graph_request_sha256", "new_attachment_sha256s", "authority_sha256"}
    if (set(authority) != authority_fields or type(authority["schema"]) is not int or authority["schema"] != 1
            or authority["acceptance_credential"] is not False
            or authority["authority_kind"] != "fresh_native_argument_terminal_transition"
            or authority["paper"] != paper
            or authority["transition_contract_sha256"] != TERMINAL_ARGUMENT_ATTACHMENT_TRANSITION_CONTRACT.contract_sha256
            or authority["predecessor_accepted_graph_sha256"] != predecessor.graph_sha256
            or authority["new_attachment_sha256s"] != added
            or authority["engine_tree_sha256"] not in authorities
            or not isinstance(authority["graph_request_sha256"], str)
            or not SHA256_RE.fullmatch(authority["graph_request_sha256"])
            or portable_evidence_sha256({k: v for k, v in authority.items() if k != "authority_sha256"}) != authority["authority_sha256"]
            or payload["terminal_authority_sha256"] != authority["authority_sha256"]):
        raise AcceptedObligationGraphError("argument successor lacks its distinct registered transition authority")


def _build_argument_attachment_successor(predecessor, attachments, authority, *, preflight, authenticated_authority_sha256s):
    """Construct and validate transport; only the live terminal owner may publish it."""

    prior = predecessor.closure_leaf.semantic_payload
    terminal = paper_obligation_terminal_verification_sha256(
        predecessor.paper_index, predecessor.graph,
        final_holistic_audit_surface_sha256=prior["final_holistic_audit_surface_sha256"],
        source_assurance_sha256=prior["source_assurance_sha256"],
        predecessor_accepted_graph_sha256=predecessor.graph_sha256,
        argument_attachment_sha256s=attachments,
        argument_transition_authority_sha256=authority["authority_sha256"],
    )
    closure = paper_closure_leaf(
        contract_sha256=ARGUMENT_ATTACHED_PAPER_CLOSURE_CONTRACT.contract_sha256,
        semantic_graph_sha256=predecessor.graph.graph_sha256,
        paper_index_sha256=predecessor.paper_index.index_sha256,
        terminal_verification_sha256=terminal,
        terminal_authority_sha256=authority["authority_sha256"],
        semantic_root_leaf_sha256s=predecessor.graph.root_leaf_sha256s,
        strict_closeout_authority=prior["strict_closeout_authority"],
        final_holistic_audit_surface_sha256=prior["final_holistic_audit_surface_sha256"],
        source_assurance_sha256=prior["source_assurance_sha256"],
        predecessor_accepted_graph_sha256=predecessor.graph_sha256,
        argument_attachments=attachments, argument_transition_authority=authority,
    )
    accepted = build_obligation_graph([*predecessor.graph.leaves.values(), closure], root_leaf_sha256s=[closure.leaf_sha256])
    return validate_accepted_obligation_graph(
        accepted, predecessor.paper_index, preflight=preflight,
        authenticated_authority_sha256s=authenticated_authority_sha256s,
        predecessor=predecessor, require_current_aggregate_identity=False,
    )

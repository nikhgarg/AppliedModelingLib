#!/usr/bin/env python3
"""Portable request and carrier contract for the current v11 Lean graph.

This module owns only the identity and schema boundary around the
non-authoritative Lean graph checkpoint. It does not acquire a Lean graph,
select paper claims, issue semantic judgments, or grant closeout acceptance.
The caller must still validate every returned inventory row, proof contract,
dependency, prerequisite, axiom, source range, and semantic display.

Keeping this contract independent of ``audit_evidence_integrity`` lets current
consumers share one carrier definition without importing historical
source-record authorities.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType
from typing import Any, Callable, Iterable, Mapping, Protocol

from scripts.current_closeout.realization import (
    V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE,
    V11_LEAN_REVIEW_GRAPH_CARRIER_SCHEMA,
)
from scripts.lean_declaration_graph_producer import (
    lean_declaration_graph_producer_identity,
)
from scripts.obligation_routes import (
    LEAN_NAME_RE,
    EvidenceRoute,
    EvidenceRouteSet,
    ObligationRouteError,
    SemanticReviewTargetKind,
)


V11_LEAN_REVIEW_GRAPH_REQUEST_SCHEMA = 5
V11_ARGUMENT_MATERIAL_GRAPH_REQUEST_SCHEMA = 6
V11_LEAN_REVIEW_GRAPH_CHECKPOINT_SCHEMA = 1
V11_LEAN_REVIEW_GRAPH_CHECKPOINT_RELATIVE = (
    Path(".lake") / "closeout-objects" / "v11-graph-checkpoints"
)
V11_TERMINAL_GRAPH_CHECKPOINT_SCHEMA = 1
V11_TERMINAL_GRAPH_CHECKPOINT_RELATIVE = (
    Path(".lake") / "closeout-objects" / "v11-terminal-graph-checkpoints"
)
V11_TERMINAL_GRAPH_EVIDENCE_LANE = "v11-terminal-semantic-recovery"
_FRESH_NATIVE_ARGUMENT_ISSUER = object()
# A complete v11 graph emits all expanded Specs, prerequisite roots, proof
# routes, canonical claim atoms, and closure manifests in one worker.  HJRR18's
# 25 selected claims and 31 routed prerequisites exceeded the former 15-minute
# cap while its one-Spec diagnostic completed normally.  Keep the transaction
# single-worker and bounded, but allow a full 30-minute graph rather than
# weakening or partitioning its semantic surface.
V11_LEAN_DECLARATION_GRAPH_TIMEOUT_SECONDS = 1800


class EvidenceSnapshotView(Protocol):
    """Exact input fields needed by the graph-carrier identity."""

    path: Path
    sha256: str | None
    raw_bytes: bytes | None


class V11GraphContextView(Protocol):
    """Minimal immutable transaction surface consumed by this contract."""

    folder: Path
    source_semantic_lane: str
    statement_map: Mapping[str, Any] | None
    v11_lean_review_graph_payload: Mapping[str, Any] | None

    def canonical_sidecar_path(self, basename: str) -> Path: ...

    def json_snapshot(self, path: Path) -> EvidenceSnapshotView | None: ...


class V11GraphAcquisitionContextView(V11GraphContextView, Protocol):
    """Builder-issued frozen inputs required for current graph acquisition."""

    issued_by_builder: bool

    def json_payload(self, path: Path) -> Mapping[str, Any] | None: ...

    def file_bytes_override(self) -> Mapping[Path, bytes | None]: ...


class RetainedV11ReviewSurfaceView(Protocol):
    """Runtime-only result retained by one exact evidence transaction."""

    graph_request: Mapping[str, Any]
    declaration_inventory: Mapping[str, Any]
    build_input_provider: object
    semantic_targets: Mapping[str, Mapping[str, Any]]
    paper_semantic_targets: Mapping[str, Mapping[str, Any]]
    library_semantic_targets: Mapping[str, Mapping[str, Any]]
    library_declaration_sources: Mapping[str, Mapping[str, Any]]


class RetainedV11GraphContextView(V11GraphContextView, Protocol):
    """Exact builder-issued context capable of returning its one graph."""

    issued_by_builder: bool

    def retained_v11_review_surface(
        self,
    ) -> RetainedV11ReviewSurfaceView | None: ...


class V11LeanReviewGraphCarrierMismatch(ValueError):
    """A non-authoritative saved graph cannot serve the current typed request."""


@dataclass(frozen=True)
class RetainedHistoricalReportingInventory:
    """A reporting-only projection of a retained historical Lean inventory.

    This is deliberately narrower than a current graph checkpoint.  A caller
    may use it to reconstruct the complete denominator for document review
    after rechecking its typed request and every source byte, but it cannot
    issue semantic judgments or serve as current proof/acceptance evidence.
    """

    carrier_reference: Mapping[str, Any]
    carrier_context_input_sha256: str
    inventory: Mapping[str, Any]
    projection: V11LeanReviewGraphProjection


def _configured_assumption_root_names(
    context: V11GraphAcquisitionContextView,
    *,
    entry_module: str,
) -> frozenset[str]:
    """Return exact Lean assumption declarations configured by status roots.

    Assumptions are architecture-level support declarations and may not occur
    in a selected proof term.  They therefore need explicit Lean roots for
    the primary gate to verify their exact declarations and source file.  The
    status snapshot is already a frozen input to this context; its names are
    included in the graph request below so a carrier cannot hide a change.

    Status navigation historically permits short paper-local names, while the
    Lean graph inventory accepts only fully qualified constants.  Resolve a
    short name against the namespace of the already frozen entry module.  A
    name that is already qualified remains exact rather than being rewritten.
    """

    status_payload = getattr(context, "status_payload", None)
    if not isinstance(status_payload, Mapping):
        return frozenset()
    review_surface = status_payload.get("review_surface")
    if not isinstance(review_surface, Mapping):
        return frozenset()
    raw_names = review_surface.get("assumption_names")
    if not isinstance(raw_names, list):
        return frozenset()
    namespace, separator, _ = entry_module.rpartition(".")
    if not separator:
        # Paper graph entrypoints may be the root aggregator module itself
        # (for example, `PaperId` rather than `PaperId.ProofInterface`).  That
        # root is also the namespace of its paper-local assumptions.
        namespace = entry_module

    def qualified(name: str) -> str:
        if "." in name or not namespace:
            return name
        return f"{namespace}.{name}"

    return frozenset(
        qualified(str(name).strip())
        for name in raw_names
        if isinstance(name, str) and str(name).strip()
    )


@dataclass(frozen=True)
class V11LeanReviewGraphRequestPlan:
    """One typed plan shared by Lean acquisition and carrier validation.

    The plan contains only names and contracts selected by the typed source
    routes plus the already validated import-closure identity.  It does not
    discover a Lean declaration or decide whether any semantic claim matches.
    """

    entry_module: str
    paper_modules: tuple[str, ...]
    workspace_modules: tuple[str, ...]
    specifications: tuple[str, ...]
    selected_routes: tuple[EvidenceRoute, ...]
    semantic_declarations: frozenset[str]
    quarantined_support_declarations: frozenset[str]
    semantic_contracts: frozenset[tuple[str, str, str]]
    semantic_review_claim_declarations: frozenset[str]
    lean_import_closure_sha256: str
    proof_material_declarations: tuple[str, ...] = ()

    def request_projection(self) -> Mapping[str, object]:
        """Return the exact serialized request consumed by a graph carrier."""

        request = {
                "schema": V11_LEAN_REVIEW_GRAPH_REQUEST_SCHEMA,
                "entry_module": self.entry_module,
                "inventory_modules": [],
                "paper_modules": list(self.paper_modules),
                "workspace_modules": list(self.workspace_modules),
                "specification_names": list(self.specifications),
                "semantic_declaration_names": sorted(
                    self.semantic_declarations
                ),
                "quarantined_support_declaration_names": sorted(
                    self.quarantined_support_declarations
                ),
                "semantic_contracts": [
                    {
                        "specification": specification,
                        "evidence": evidence,
                        "mode": mode,
                    }
                    for specification, evidence, mode in sorted(
                        self.semantic_contracts
                    )
                ],
                "semantic_review_claim_declaration_names": sorted(
                    self.semantic_review_claim_declarations
                ),
                "semantic_manifest_modules": list(self.workspace_modules),
                "axiom_root_names": sorted(
                    self.semantic_declarations
                    | self.quarantined_support_declarations
                ),
                "include_semantic_displays": True,
                "include_axiom_closure": True,
                "require_build": True,
                "lean_import_closure_sha256": (
                    self.lean_import_closure_sha256
                ),
            }
        if self.proof_material_declarations:
            request["schema"] = V11_ARGUMENT_MATERIAL_GRAPH_REQUEST_SCHEMA
            request["proof_material_declaration_names"] = list(
                self.proof_material_declarations
            )
        return MappingProxyType(request)


def build_graph_request_plan(
    route_set: EvidenceRouteSet,
    expected_specifications: Iterable[str],
    *,
    entry_module: str,
    paper_modules: Iterable[str],
    workspace_modules: Iterable[str],
    lean_import_closure: Mapping[str, Any],
    proof_material_declaration_names: Iterable[str] = (),
) -> V11LeanReviewGraphRequestPlan:
    """Build one exact request plan from typed routes and validated topology.

    The returned fields drive both the native Lean inventory call and the
    serialized carrier request, so those two representations cannot drift.
    """

    expected = tuple(
        sorted(
            {
                str(specification).strip()
                for specification in expected_specifications
                if str(specification).strip()
            }
        )
    )
    if not expected:
        raise ValueError("v11 Lean review graph has no selected specifications")
    selected_entry_module = str(entry_module).strip()
    if not selected_entry_module:
        raise ValueError("v11 Lean import closure has no entry module")
    selected_paper_modules = tuple(
        sorted(
            {
                str(module).strip()
                for module in paper_modules
                if str(module).strip()
            }
        )
    )
    if not selected_paper_modules:
        raise ValueError("v11 Lean import closure contains no paper-owned modules")
    selected_workspace_modules = tuple(
        sorted(
            {
                str(module).strip()
                for module in workspace_modules
                if str(module).strip()
            }
        )
    )
    missing_paper_modules = sorted(
        set(selected_paper_modules) - set(selected_workspace_modules)
    )
    if missing_paper_modules:
        raise ValueError(
            "v11 Lean paper modules are absent from the workspace closure: "
            + ", ".join(missing_paper_modules[:4])
        )

    routes_by_specification = route_set.result_route_by_specification()
    missing_specifications = sorted(set(expected) - set(routes_by_specification))
    if missing_specifications:
        raise ValueError(
            "v11 Lean review graph lacks typed routes for: "
            + ", ".join(missing_specifications[:4])
        )
    selected_routes = tuple(routes_by_specification[name] for name in expected)
    semantic_declarations = set(route_set.source_semantic_declarations())
    quarantined_support_declarations = {
        declaration
        for route in route_set.routes
        if route.inventory_role == "quarantined_source_defect"
        for declaration in route.support_declarations
    }
    for route in selected_routes:
        if (
            route.semantic_review_target_kind
            is SemanticReviewTargetKind.DEFINITION_DECLARATION
        ):
            semantic_declarations.add(route.semantic_review_declaration)
    semantic_contracts = frozenset(
        (
            route.spec_declaration,
            route.evidence_declaration,
            route.evidence_mode,
        )
        for route in selected_routes
    )
    semantic_review_claim_declarations = frozenset(
        route.semantic_review_declaration for route in selected_routes
    )
    requested_material = tuple(proof_material_declaration_names)
    if any(not isinstance(name, str) or not LEAN_NAME_RE.fullmatch(name)
           for name in requested_material):
        raise ValueError("argument material root is malformed")
    material_roots = tuple(sorted(set(requested_material)))
    available_proofs = {
        route.evidence_declaration for route in selected_routes
        if route.evidence_mode in ("proves", "refutes")
    }
    if (
        not set(material_roots).issubset(available_proofs)
    ):
        raise ValueError("argument material root lacks a selected proves/refutes route")
    return V11LeanReviewGraphRequestPlan(
        entry_module=selected_entry_module,
        paper_modules=selected_paper_modules,
        workspace_modules=selected_workspace_modules,
        specifications=expected,
        selected_routes=selected_routes,
        semantic_declarations=frozenset(semantic_declarations),
        quarantined_support_declarations=frozenset(
            quarantined_support_declarations
        ),
        semantic_contracts=semantic_contracts,
        semantic_review_claim_declarations=semantic_review_claim_declarations,
        lean_import_closure_sha256=stable_json_sha256(lean_import_closure),
        proof_material_declarations=material_roots,
    )


def validated_v11_graph_request(raw: object) -> Mapping[str, object]:
    """Reject impossible request-owner output before treating it as stale."""

    from scripts.closeout_content_store import SHA256_RE

    name_fields = {
        "inventory_modules", "paper_modules", "workspace_modules", "specification_names",
        "semantic_declaration_names", "quarantined_support_declaration_names",
        "semantic_review_claim_declaration_names", "semantic_manifest_modules",
        "axiom_root_names", "root_semantic_manifest_declaration_names",
    }
    flags = {"include_semantic_displays", "include_axiom_closure", "require_build"}
    required = name_fields | flags | {"schema", "entry_module", "semantic_contracts", "lean_import_closure_sha256"}
    material_request = (
        isinstance(raw, Mapping)
        and raw.get("schema") == V11_ARGUMENT_MATERIAL_GRAPH_REQUEST_SCHEMA
    )
    if material_request:
        name_fields.add("proof_material_declaration_names")
        required.add("proof_material_declaration_names")
    if (
        not isinstance(raw, Mapping) or set(raw) != required
        or type(raw.get("schema")) is not int
        or raw["schema"] != (V11_ARGUMENT_MATERIAL_GRAPH_REQUEST_SCHEMA
                             if material_request else V11_LEAN_REVIEW_GRAPH_REQUEST_SCHEMA)
        or any(raw[field] is not True for field in flags)
        or not isinstance(raw["entry_module"], str) or not LEAN_NAME_RE.fullmatch(raw["entry_module"])
        or not isinstance(raw["lean_import_closure_sha256"], str)
        or not SHA256_RE.fullmatch(raw["lean_import_closure_sha256"])
    ):
        raise V11LeanReviewGraphCarrierMismatch("v11 graph request fields are malformed")
    for field in name_fields:
        value = raw[field]
        if (
            not isinstance(value, list)
            or any(not isinstance(name, str) or not LEAN_NAME_RE.fullmatch(name) for name in value)
            or value != sorted(set(value))
        ):
            raise V11LeanReviewGraphCarrierMismatch(f"v11 graph request {field} is malformed")
    contracts = raw["semantic_contracts"]
    if not isinstance(contracts, list):
        raise V11LeanReviewGraphCarrierMismatch("v11 graph request contracts are malformed")
    contract_keys = []
    for row in contracts:
        if (
            not isinstance(row, Mapping) or set(row) != {"specification", "evidence", "mode"}
            or any(not isinstance(row[field], str) or not LEAN_NAME_RE.fullmatch(row[field])
                   for field in ("specification", "evidence"))
            or row["mode"] not in ("proves", "refutes", "definitionally_realizes")
        ):
            raise V11LeanReviewGraphCarrierMismatch("v11 graph request contract is malformed")
        contract_keys.append((row["specification"], row["evidence"], row["mode"]))
    specs = set(raw["specification_names"])
    declarations = set(raw["semantic_declaration_names"])
    quarantined = set(raw["quarantined_support_declaration_names"])
    assumptions = set(raw["root_semantic_manifest_declaration_names"])
    review_claims = set(raw["semantic_review_claim_declaration_names"])
    if (
        raw["inventory_modules"] != []
        or not raw["paper_modules"] or raw["entry_module"] not in raw["paper_modules"]
        or not set(raw["paper_modules"]).issubset(raw["workspace_modules"])
        or raw["semantic_manifest_modules"] != raw["workspace_modules"]
        or not specs or len(contract_keys) != len(specs)
        or contract_keys != sorted(set(contract_keys))
        or {key[0] for key in contract_keys} != specs
        or not review_claims or len(review_claims) > len(specs)
        or not review_claims.issubset(specs | declarations)
        or (specs - review_claims and not review_claims.intersection(declarations))
        or set(raw["axiom_root_names"]) != declarations | quarantined | assumptions
    ):
        raise V11LeanReviewGraphCarrierMismatch("v11 graph request fields are inconsistent")
    if material_request and (
        not raw["proof_material_declaration_names"]
        or not set(raw["proof_material_declaration_names"]).issubset(
            evidence for _specification, evidence, mode in contract_keys
            if mode in ("proves", "refutes")
        )
    ):
        raise V11LeanReviewGraphCarrierMismatch("argument material roots lack selected proof routes")
    return raw


def stable_json_sha256(value: object) -> str:
    """Hash one canonical JSON value for a portable graph identity."""

    return hashlib.sha256(
        json.dumps(
            value,
            ensure_ascii=True,
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
    ).hexdigest()


def graph_engine_projection(repository_root: Path) -> dict[str, object]:
    """Return the portable identity of the native Lean graph producer."""

    try:
        from scripts.lean_signature_manifest import (
            _semantic_contract_closure_hash_tool_identity,
            portable_semantic_hash_tool_identity,
        )

        raw_hash_tool = _semantic_contract_closure_hash_tool_identity()
        hash_tool = portable_semantic_hash_tool_identity(raw_hash_tool)
    except (OSError, RuntimeError, TypeError, ValueError) as exc:
        raise ValueError("v11 Lean graph hash-tool identity is unavailable") from exc
    if not hash_tool:
        raise ValueError("v11 Lean graph hash-tool identity is unavailable")
    try:
        return lean_declaration_graph_producer_identity(
            repository_root,
            semantic_hash_tool_identity=hash_tool,
        )
    except ValueError as exc:
        raise ValueError("v11 Lean graph engine source is unavailable") from exc


def typed_route_projection(statement_map: object) -> dict[str, object]:
    """Project exactly the route fields that can change Lean's graph request."""

    try:
        route_set = EvidenceRouteSet.from_source_map(statement_map)
        result_routes = route_set.result_routes()
    except ObligationRouteError as exc:
        raise ValueError("v11 Lean graph has invalid typed routes: " + str(exc)) from exc
    return {
        "schema": 1,
        "result_routes": [
            {
                "specification": route.spec_declaration,
                "evidence": route.evidence_declaration,
                "mode": route.evidence_mode,
                "semantic_review_target_kind": (
                    route.semantic_review_target_kind.value
                ),
                "semantic_review_declaration": (
                    route.semantic_review_declaration
                ),
            }
            for route in sorted(
                result_routes, key=lambda item: item.spec_declaration
            )
        ],
        "source_semantic_declarations": list(
            route_set.source_semantic_declarations()
        ),
        "quarantined_defect_support_declarations": sorted(
            {
                declaration
                for route in route_set.routes
                if route.inventory_role == "quarantined_source_defect"
                for declaration in route.support_declarations
            }
        ),
    }


def graph_context_input_projection(
    context: V11GraphContextView,
    *,
    repository_root: Path,
) -> dict[str, object]:
    """Bind only immutable inputs that can change the Lean-owned graph."""

    closure_snapshot = context.json_snapshot(
        context.canonical_sidecar_path("LEAN_IMPORT_CLOSURE_RECEIPT.json")
    )
    if closure_snapshot is None:
        raise ValueError(
            "v11 Lean graph transaction did not snapshot "
            "LEAN_IMPORT_CLOSURE_RECEIPT.json"
        )
    try:
        relative = (
            closure_snapshot.path.resolve()
            .relative_to(repository_root.resolve())
            .as_posix()
        )
    except (OSError, RuntimeError, ValueError) as exc:
        raise ValueError("v11 Lean graph input escapes the repository") from exc
    graph_inputs = [
        {
            "path": relative,
            "state": (
                "present" if closure_snapshot.raw_bytes is not None else "absent"
            ),
            "sha256": closure_snapshot.sha256,
            "byte_length": (
                len(closure_snapshot.raw_bytes)
                if isinstance(closure_snapshot.raw_bytes, bytes)
                else None
            ),
        }
    ]
    return {
        "schema": 4,
        "graph_inputs": graph_inputs,
        "graph_engine": graph_engine_projection(repository_root),
        "typed_route_graph": typed_route_projection(context.statement_map),
    }


def _graph_context_input(
    context: V11GraphContextView,
    *,
    repository_root: Path,
) -> dict[str, object]:
    return {
        "schema": 4,
        "paper": context.folder.name,
        "source_semantic_lane": context.source_semantic_lane,
        "input_projection": graph_context_input_projection(context, repository_root=repository_root),
    }


def graph_context_input_sha256(
    context: V11GraphContextView,
    *,
    repository_root: Path,
) -> str:
    """Hash the complete portable graph-input contract for one paper."""

    return stable_json_sha256(_graph_context_input(context, repository_root=repository_root))


def _compatible_carrier_context_sha256(
    folder: Path,
    context: V11GraphContextView,
    carrier: object,
    *,
    repository_root: Path,
    snapshot_bytes: Callable[[Path], bytes | None],
    current_sha: str | None = None,
) -> str | None:
    """Reuse a pinned graph when only its SHA-256 utility has changed.

    The old canonical context must be retained by its recorded digest. The
    caller still checks the graph request, inventory, proofs and review scope.
    """
    if not isinstance(carrier, Mapping):
        return None
    old_sha = carrier.get("context_input_sha256")
    if current_sha is None:
        current_sha = graph_context_input_sha256(context, repository_root=repository_root)
    if old_sha == current_sha:
        return current_sha
    if (not isinstance(old_sha, str) or len(old_sha) != 64
            or any(c not in "0123456789abcdef" for c in old_sha)):
        return None
    path = folder / "audit" / "retained-review-inputs" / old_sha
    try:
        from scripts.retained_artifact_bytes import read_literal_artifact
        from scripts.portable_evidence_identity import portable_semantic_hash_tool_identity

        if folder.resolve() != context.folder.resolve():
            return None
        relative = path.relative_to(repository_root).as_posix()
        raw = read_literal_artifact(repository_root, {"path": relative, "sha256": old_sha})
        if snapshot_bytes(path) != raw:
            return None
        old = json.loads(raw)
        if stable_json_sha256(old) != old_sha:
            return None
        current = _graph_context_input(context, repository_root=repository_root)
        old_projection, new_projection = dict(old["input_projection"]), dict(current["input_projection"])
        old_engine, new_engine = dict(old_projection["graph_engine"]), dict(new_projection["graph_engine"])
        old_tool = old_engine.pop("semantic_hash_tool_identity")
        new_tool = new_engine.pop("semantic_hash_tool_identity")
        known = hashlib.sha256(b"abc").hexdigest()
        if (portable_semantic_hash_tool_identity(old_tool) != old_tool
                or portable_semantic_hash_tool_identity(new_tool) != new_tool
                or old_tool["known_vector_sha256"] != known
                or new_tool["known_vector_sha256"] != known):
            return None
        old_projection["graph_engine"], new_projection["graph_engine"] = old_engine, new_engine
        return old_sha if ({**old, "input_projection": old_projection}
                           == {**current, "input_projection": new_projection}) else None
    except (OSError, RuntimeError, TypeError, ValueError, KeyError):
        return None


def _operational_graph_carrier(
    *,
    paper: str,
    source_semantic_lane: str,
    context_input_sha256: str,
    graph_request: Mapping[str, Any],
    inventory: Mapping[str, Any],
) -> dict[str, Any]:
    """Serialize one exact Lean inventory without granting acceptance."""

    material: dict[str, Any] = {
        "schema": V11_LEAN_REVIEW_GRAPH_CARRIER_SCHEMA,
        "acceptance_credential": False,
        "operational_scheduling_only": True,
        "paper": paper,
        "source_semantic_lane": source_semantic_lane,
        "context_input_sha256": context_input_sha256,
        "graph_request": dict(graph_request),
        "inventory": dict(inventory),
        "inventory_sha256": stable_json_sha256(inventory),
    }
    material["receipt_integrity_sha256"] = stable_json_sha256(material)
    return material


def _well_formed_operational_graph_carrier_inventory(
    raw: object,
    *,
    paper: str,
    source_semantic_lane: str,
) -> Mapping[str, Any] | None:
    """Validate the self-authenticating portion of a graph carrier.

    This check intentionally does *not* say that a carrier is current.  The
    regular checkpoint reader below additionally binds its context and typed
    request; the historical reporting reader does so through a separately
    reconstructed current source snapshot.
    """

    if raw is None:
        return None
    required = {
        "schema",
        "acceptance_credential",
        "operational_scheduling_only",
        "paper",
        "source_semantic_lane",
        "context_input_sha256",
        "graph_request",
        "inventory",
        "inventory_sha256",
        "receipt_integrity_sha256",
    }
    if not isinstance(raw, Mapping) or set(raw) != required:
        raise V11LeanReviewGraphCarrierMismatch(
            "v11 Lean review graph carrier fields are malformed"
        )
    material = {
        key: value for key, value in raw.items() if key != "receipt_integrity_sha256"
    }
    inventory = raw.get("inventory")
    if (
        raw.get("schema") != V11_LEAN_REVIEW_GRAPH_CARRIER_SCHEMA
        or raw.get("acceptance_credential") is not False
        or raw.get("operational_scheduling_only") is not True
        or raw.get("paper") != paper
        or raw.get("source_semantic_lane") != source_semantic_lane
        or not isinstance(raw.get("context_input_sha256"), str)
        or len(raw["context_input_sha256"]) != 64
        or any(character not in "0123456789abcdef" for character in raw["context_input_sha256"])
        or not isinstance(raw.get("graph_request"), Mapping)
        or not isinstance(inventory, Mapping)
        or raw.get("inventory_sha256") != stable_json_sha256(inventory)
        or raw.get("receipt_integrity_sha256") != stable_json_sha256(material)
    ):
        raise V11LeanReviewGraphCarrierMismatch("v11 Lean review graph carrier is malformed")
    return inventory


def _validated_operational_graph_carrier_inventory(
    raw: object,
    *,
    paper: str,
    source_semantic_lane: str,
    context_input_sha256: str,
    graph_request: Mapping[str, Any],
) -> Mapping[str, Any] | None:
    """Validate one operational carrier against exact reconstructed inputs."""

    inventory = _well_formed_operational_graph_carrier_inventory(
        raw, paper=paper, source_semantic_lane=source_semantic_lane,
    )
    if inventory is None:
        return None
    if (
        raw["context_input_sha256"] != context_input_sha256
        or raw["graph_request"] != dict(graph_request)
    ):
        raise V11LeanReviewGraphCarrierMismatch(
            "v11 Lean review graph carrier does not match the current frozen inputs"
        )
    return inventory


def validated_graph_carrier_inventory(
    folder: Path,
    context: V11GraphContextView,
    *,
    graph_request: Mapping[str, Any],
    repository_root: Path,
) -> Mapping[str, Any] | None:
    """Return a saved Lean inventory only under the exact current contract.

    The carrier cannot select declarations or waive a check. Its request must
    equal the request reconstructed from the current typed routes and current
    Lean import closure. The caller must then revalidate the complete
    inventory and every accepting semantic obligation.
    """

    if folder.resolve() != context.folder.resolve():
        raise V11LeanReviewGraphCarrierMismatch("graph context belongs to a different paper folder")
    carrier = context.v11_lean_review_graph_payload
    def snapshot_bytes(path: Path) -> bytes | None:
        snapshot = context.json_snapshot(path)
        return snapshot.raw_bytes if snapshot is not None else None
    compatible_sha = _compatible_carrier_context_sha256(
        folder, context, carrier, repository_root=repository_root, snapshot_bytes=snapshot_bytes)
    return _validated_operational_graph_carrier_inventory(
        carrier,
        paper=folder.name,
        source_semantic_lane=V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE,
        context_input_sha256=compatible_sha or graph_context_input_sha256(
            context, repository_root=repository_root),
        graph_request=graph_request,
    )


def realization_context_sha256(context, surface, *, repository_root: Path) -> str:
    """Bind a proof to the graph that produced it, including its hash utility.

    Select a saved context only through the existing exact carrier check.
    Acquisition and mutation detection still use the live producer identity.
    """
    current = graph_context_input_sha256(context, repository_root=repository_root)
    if getattr(surface, "carrier_reused", False) is not True:
        return current
    carrier = context.v11_lean_review_graph_payload
    if not isinstance(carrier, Mapping):
        raise V11LeanReviewGraphCarrierMismatch("reused graph lacks its original carrier")
    if carrier.get("context_input_sha256") == current:
        return current
    inventory = validated_graph_carrier_inventory(
        context.folder, context, graph_request=surface.graph_request,
        repository_root=repository_root,
    )
    if inventory is None or inventory != surface.declaration_inventory:
        raise V11LeanReviewGraphCarrierMismatch("reused graph differs from the checked inventory")
    return carrier["context_input_sha256"]


@dataclass(frozen=True)
class V11LeanReviewGraphProjection:
    """Strict Lean-owned semantic projection before reviewer-ledger joins."""

    semantic_targets: Mapping[str, Mapping[str, Any]]
    source_declarations: Mapping[str, Mapping[str, Any]]
    library_source_declarations: Mapping[str, Mapping[str, Any]]
    semantic_contracts: Mapping[tuple[str, str, str], Mapping[str, Any]]
    review_claim_manifests: Mapping[str, Mapping[str, Any]]
    paper_semantic_targets: Mapping[str, Mapping[str, Any]]
    library_semantic_targets: Mapping[str, Mapping[str, Any]]
    paper_declaration_sources: Mapping[str, Mapping[str, Any]]
    library_declaration_sources: Mapping[str, Mapping[str, Any]]
    proof_materials: Mapping[str, Mapping[str, Any]] = field(
        default_factory=lambda: MappingProxyType({})
    )


@dataclass(frozen=True)
class V11LeanReviewGraphAcquisition:
    """One strictly projected current graph and its acquisition disposition."""

    inventory: Mapping[str, Any]
    projection: V11LeanReviewGraphProjection
    acquired_fresh: bool
    _native_argument_issuer: object | None = field(default=None, init=False, repr=False, compare=False)


@dataclass(frozen=True)
class V11LeanReviewGraphMaterial:
    """One frozen current-v11 graph transaction before reviewer-ledger joins."""

    request_plan: V11LeanReviewGraphRequestPlan
    graph_request: Mapping[str, Any]
    acquisition: V11LeanReviewGraphAcquisition
    module_sources: Mapping[str, tuple[Path, bytes]]
    build_input_provider: object | None
    carrier_reused: bool
    argument_material_inputs: Mapping[str, Mapping[str, Any]] = field(
        default_factory=lambda: MappingProxyType({})
    )
    argument_material_capability: FreshNativeArgumentMaterial | None = field(
        default=None, repr=False, compare=False,
    )


def _argument_projection_identity(projection: object) -> str:
    return stable_json_sha256({
        "semantic_targets": dict(projection.semantic_targets),
        "proof_materials": dict(projection.proof_materials),
        "semantic_contracts": [dict(row) for _key, row in sorted(projection.semantic_contracts.items())],
    })


class _NativeArgumentAcquisition:
    """Seal the native result and input owner before exposing mutable carriers."""

    __slots__ = ("root", "plan", "request", "provider", "sources", "projection", "identity", "producer")

    def __init__(self, issuer: object, root: Path, plan: V11LeanReviewGraphRequestPlan,
                 request: Mapping[str, Any], provider: object,
                 sources: Mapping[str, tuple[Path, bytes]], projection: V11LeanReviewGraphProjection,
                 producer: Mapping[str, Any]) -> None:
        if issuer is not _FRESH_NATIVE_ARGUMENT_ISSUER:
            raise TypeError("native acquisition seal requires the graph owner")
        from scripts.immutable_json import freeze_json
        object.__setattr__(self, "root", root.resolve())
        object.__setattr__(self, "plan", plan)
        object.__setattr__(self, "request", freeze_json(dict(request)))
        object.__setattr__(self, "provider", provider)
        object.__setattr__(self, "sources", MappingProxyType(dict(sources)))
        # The private projection is never exposed; its contents are recursively frozen.
        empty = MappingProxyType({})
        snapshot = V11LeanReviewGraphProjection(
            semantic_targets=freeze_json(dict(projection.semantic_targets)),
            proof_materials=freeze_json(dict(projection.proof_materials)),
            semantic_contracts=MappingProxyType({key: freeze_json(dict(row))
                for key, row in projection.semantic_contracts.items()}),
            source_declarations=empty, library_source_declarations=empty,
            review_claim_manifests=empty, paper_semantic_targets=empty,
            library_semantic_targets=empty, paper_declaration_sources=empty,
            library_declaration_sources=empty,
        )
        object.__setattr__(self, "projection", snapshot)
        object.__setattr__(self, "identity", _argument_projection_identity(snapshot))
        object.__setattr__(self, "producer", freeze_json(dict(producer)))

    def __setattr__(self, name: str, value: object) -> None:
        raise TypeError("native acquisition seal is immutable")

    def __reduce__(self) -> object:
        raise TypeError("native acquisition seal cannot be serialized")


class FreshNativeArgumentMaterial:
    """Runtime-only native evidence, distinct from portable acquisition facts.

    Only the graph owner can issue this object after its native invocation and
    frozen-input checks. Serialization, copied dataclasses and carrier hashes
    cannot reproduce its binding to the exact live evidence transaction.
    """

    __slots__ = ("_context", "_provider", "_root", "_paper", "_facts", "_producer", "_acquisition")

    def __init__(self, issuer: object, *, root: Path, paper: str,
                 context: object, provider: object, facts: Mapping[str, Any],
                 producer: Mapping[str, Any], acquisition: _NativeArgumentAcquisition) -> None:
        if issuer is not _FRESH_NATIVE_ARGUMENT_ISSUER:
            raise TypeError("native argument capability requires the graph owner")
        from scripts.immutable_json import freeze_json
        object.__setattr__(self, "_root", root.resolve())
        object.__setattr__(self, "_paper", paper)
        object.__setattr__(self, "_context", context)
        object.__setattr__(self, "_provider", provider)
        object.__setattr__(self, "_facts", freeze_json(dict(facts)))
        object.__setattr__(self, "_producer", freeze_json(dict(producer)))
        object.__setattr__(self, "_acquisition", acquisition)

    def __setattr__(self, name: str, value: object) -> None:
        raise TypeError("native argument capability is immutable")

    def __copy__(self) -> FreshNativeArgumentMaterial:
        raise TypeError("native argument capability cannot be copied")

    def __deepcopy__(self, memo: object) -> FreshNativeArgumentMaterial:
        raise TypeError("native argument capability cannot be copied")

    def __reduce__(self) -> object:
        raise TypeError("native argument capability cannot be serialized")

    @property
    def facts(self) -> Mapping[str, Any]:
        """Read-only facts; this projection alone supplies no authority."""
        return self._facts


def validate_fresh_native_argument_material(
    repository_root: Path, paper: str, value: object,
) -> FreshNativeArgumentMaterial:
    """Revalidate the owner's exact capability and all its frozen inputs."""

    from scripts.evidence_run_context import EvidenceRunContextIssuerBinding, V11EvidenceRunContext
    from scripts.lean_signature_manifest import RepositoryBuildInputSnapshotProvider

    if (type(value) is not FreshNativeArgumentMaterial
            or any(not hasattr(value, name) for name in FreshNativeArgumentMaterial.__slots__)):
        raise ValueError("argument material has no graph-issued native capability")
    root = repository_root.resolve()
    context = value._context
    provider = value._provider
    acquisition = value._acquisition
    binding = getattr(context, "_issuer_token", None)
    key = ("fresh_native_argument_material", value._facts["graph_request_sha256"])
    if (value._root != root or value._paper != paper
            or not isinstance(context, V11EvidenceRunContext)
            or context.folder != root / "papers" / paper
            or not isinstance(binding, EvidenceRunContextIssuerBinding)
            or binding.context is not context
            or binding.validation_cache.get(key) is not value
            or type(acquisition) is not _NativeArgumentAcquisition
            or acquisition.provider is not provider
            or not isinstance(provider, RepositoryBuildInputSnapshotProvider)
            or provider.root != root):
        raise ValueError("argument capability differs from its exact issued transaction")
    if (context.changed_input_paths() or not provider.finalize_unchanged()
            or graph_engine_projection(root) != value._producer):
        raise ValueError("native argument inputs changed after acquisition")
    # Revalidate the ordinary artifact/receipt/source/build snapshot, including
    # refusal if this same provider switched to semantic-authority adoption.
    current_inputs = _argument_material_input_projection(
        root, acquisition.plan, acquisition.request, acquisition.projection,
        acquisition.sources, provider,
    )
    if current_inputs != value.facts["argument_material_inputs"]:
        raise ValueError("native argument compiler bindings changed after acquisition")
    return value


def _issue_fresh_native_argument_material(
    root: Path, folder: Path, context: object,
    material: V11LeanReviewGraphMaterial,
) -> FreshNativeArgumentMaterial:
    from scripts.evidence_run_context import EvidenceRunContextIssuerBinding, V11EvidenceRunContext

    binding = getattr(context, "_issuer_token", None)
    acquisition = material.acquisition._native_argument_issuer
    if (not isinstance(context, V11EvidenceRunContext)
            or not isinstance(binding, EvidenceRunContextIssuerBinding)
            or binding.context is not context
            or type(acquisition) is not _NativeArgumentAcquisition
            or material.carrier_reused or not material.argument_material_inputs):
        raise ValueError("native argument issuance requires its exact fresh graph transaction")
    if (acquisition.root != root.resolve() or acquisition.plan is not material.request_plan
            or acquisition.request != material.graph_request
            or acquisition.provider is not material.build_input_provider
            or dict(acquisition.sources) != dict(material.module_sources)
            or acquisition.identity != _argument_projection_identity(material.acquisition.projection)):
        raise ValueError("native argument material differs from its sealed acquisition")
    authentic_inputs = _argument_material_input_projection(
        root, acquisition.plan, acquisition.request, acquisition.projection,
        acquisition.sources, acquisition.provider,
    )
    if authentic_inputs != material.argument_material_inputs:
        raise ValueError("native argument inputs differ from their acquisition owner")
    producer = acquisition.producer
    facts = {
        "schema": 1,
        "acceptance_credential": False,
        "paper": folder.name,
        "graph_request": dict(material.graph_request),
        "graph_request_sha256": stable_json_sha256(dict(material.graph_request)),
        "source_map_sha256": context.statement_map_snapshot.sha256,
        "producer": dict(producer),
        "semantic_targets": dict(acquisition.projection.semantic_targets),
        "argument_material_inputs": dict(authentic_inputs),
        "proof_materials": dict(acquisition.projection.proof_materials),
    }
    key = ("fresh_native_argument_material", facts["graph_request_sha256"])
    existing = binding.validation_cache.get(key)
    if existing is not None:
        # Never let a later native invocation replace the transaction's object.
        if (type(existing) is not FreshNativeArgumentMaterial or existing.facts != facts):
            raise ValueError("native argument capability conflicts with this transaction")
        return validate_fresh_native_argument_material(root, folder.name, existing)
    value = FreshNativeArgumentMaterial(
        _FRESH_NATIVE_ARGUMENT_ISSUER, root=root, paper=folder.name,
        context=context, provider=material.build_input_provider, facts=facts,
        producer=producer,
        acquisition=acquisition,
    )
    binding.validation_cache[key] = value
    try:
        return validate_fresh_native_argument_material(root, folder.name, value)
    except Exception:
        del binding.validation_cache[key]
        raise


def _argument_material_input_projection(
    repository_root: Path,
    request_plan: V11LeanReviewGraphRequestPlan,
    graph_request: Mapping[str, Any],
    projection: V11LeanReviewGraphProjection,
    module_sources: Mapping[str, tuple[Path, bytes]],
    build_input_provider: object,
) -> Mapping[str, Mapping[str, Any]]:
    """Join native arguments to this transaction's exact compiler inputs.

    These are non-accepting acquisition facts. A self-sealed carrier or this
    projection alone cannot issue an endpoint binding or a proof judgment.
    """

    from scripts.foundation_registry import load_foundation_registry
    from scripts.immutable_json import freeze_json
    from scripts.lean_review_surface import lean_source_range_selector
    from scripts.lean_signature_manifest import RepositoryBuildInputSnapshotProvider

    if not isinstance(build_input_provider, RepositoryBuildInputSnapshotProvider):
        raise ValueError("argument material lacks its repository build provider")
    provider = build_input_provider
    frozen_sources = {
        module: (path.resolve(), content)
        for module, path, content, _digest
        in provider.repository_source_snapshot(request_plan.entry_module)
    }
    if dict(module_sources) != frozen_sources:
        raise ValueError("argument material sources differ from the frozen provider")
    registry = load_foundation_registry(repository_root)
    receipt = provider.lean_import_closure_receipt(request_plan.entry_module)
    if receipt is None or stable_json_sha256(receipt) != request_plan.lean_import_closure_sha256:
        raise ValueError("argument material import closure differs from its graph request")
    artifacts = {
        row["module"]: dict(row)
        for row in provider.external_module_artifact_records(request_plan.entry_module)
    }
    build_input_sha256 = provider.snapshot(request_plan.entry_module)
    if not build_input_sha256:
        raise ValueError("argument material lacks its frozen build input identity")
    result = {}
    for root in request_plan.proof_material_declarations:
        material = projection.proof_materials[root]
        if material["foundation_registry_sha256"] != registry.sha256:
            raise ValueError("argument material foundation registry changed")
        terminal_modules = sorted({row["module"] for row in material["foundation_terminals"]})
        if not set(terminal_modules).issubset(artifacts):
            raise ValueError("argument foundation terminal lacks a frozen module artifact")
        readable = []
        for node in material["nodes"]:
            source = node["source"]
            module, raw_range = source["module"], source["source_range"]
            basis = "declaration_source_range"
            if raw_range is None and source["generated_from_owner"]:
                module, raw_range = source["owner_module"], source["owner_source_range"]
                basis = "generated_declaration_owner_range"
            if module not in module_sources:
                raise ValueError("argument declaration lacks its frozen repository source")
            path, content = module_sources[module]
            selector = lean_source_range_selector(content, raw_range)
            if raw_range is not None and selector is None:
                raise ValueError("argument declaration range does not select frozen source bytes")
            if selector is None:
                basis = "module_source_only"
            readable.append({
                "declaration": node["declaration"],
                "module": module,
                "source_artifact_ref": {
                    "path": path.relative_to(repository_root).as_posix(),
                    "sha256": hashlib.sha256(content).hexdigest(),
                },
                "selector": selector,
                "basis": basis,
            })
        routes = [route for route in request_plan.selected_routes
                  if route.evidence_declaration == root]
        result[root] = {
            "schema": 1,
            "acceptance_credential": False,
            "operational_scheduling_only": True,
            "native_root": root,
            "graph_request_sha256": stable_json_sha256(dict(graph_request)),
            "native_material_closure_sha256": material["closure_sha256"],
            "lean_import_closure_sha256": request_plan.lean_import_closure_sha256,
            "build_input_sha256": build_input_sha256,
            "foundation_registry": registry.transport(),
            "foundation_module_artifacts": [artifacts[name] for name in terminal_modules],
            "declaration_sources": readable,
            "selected_contracts": [{
                "source_item_id": route.source_item_id,
                "specification": route.spec_declaration,
                "evidence": route.evidence_declaration,
                "mode": route.evidence_mode,
                "native_contract": dict(projection.semantic_contracts[
                    (route.spec_declaration, route.evidence_declaration, route.evidence_mode)
                ]),
            } for route in routes],
        }
    if (not provider.finalize_unchanged()
            or load_foundation_registry(repository_root).sha256 != registry.sha256):
        raise ValueError("argument material compiler inputs changed during acquisition")
    return freeze_json(result)


def foundation_frontier_unregistered_diagnostic(
    preview: Mapping[str, object],
    *,
    expected_count: int,
    example_limit: int = 8,
) -> str:
    """Render one bounded, content-bound diagnostic for unknown graph roots."""

    rows_by_declaration: dict[str, dict[str, str]] = {}
    raw_specifications = preview.get("specifications")
    if isinstance(raw_specifications, list):
        for specification_row in raw_specifications:
            if not isinstance(specification_row, Mapping):
                continue
            raw_occurrences = specification_row.get(
                "unregistered_external_occurrences"
            )
            if not isinstance(raw_occurrences, list):
                continue
            for occurrence in raw_occurrences:
                if not isinstance(occurrence, Mapping):
                    continue
                declaration = str(occurrence.get("declaration") or "").strip()
                if not declaration:
                    continue
                rows_by_declaration.setdefault(
                    declaration,
                    {
                        "declaration": declaration,
                        "module": str(occurrence.get("module") or "").strip(),
                        "declaration_kind": str(
                            occurrence.get("declaration_kind") or ""
                        ).strip(),
                    },
                )
    rows = [rows_by_declaration[name] for name in sorted(rows_by_declaration)]
    if len(rows) != expected_count:
        return (
            "Lean foundation-frontier preview has inconsistent unregistered "
            f"root detail (summary={expected_count}, rows={len(rows)})"
        )
    limit = max(1, example_limit)
    examples = []
    for row in rows[:limit]:
        module = row["module"] or "<unresolved>"
        kind = row["declaration_kind"] or "<unresolved>"
        examples.append(f"{row['declaration']} [module={module}, kind={kind}]")
    omitted = len(rows) - len(examples)
    suffix = f"; ... {omitted} more" if omitted else ""
    return (
        "Lean foundation-frontier preview found "
        f"{len(rows)} material declaration(s) outside the paper, AppliedModelingLib, "
        "and registered foundation packages: "
        + "; ".join(examples)
        + suffix
        + "; diagnostic_sha256="
        + stable_json_sha256(rows)
    )


def project_validated_graph_inventory(
    repository_root: Path,
    folder: Path,
    request_plan: V11LeanReviewGraphRequestPlan,
    *,
    inventory: Mapping[str, Any],
    module_sources: Mapping[str, tuple[Path, bytes]],
) -> V11LeanReviewGraphProjection:
    """Validate and project one complete Lean inventory for semantic review.

    Lean already owns declaration discovery, elaborated displays, dependency
    closure, proof contracts, axiom closure, and source ranges.  This function
    checks the complete native inventory against the one typed request plan and
    projects only those authenticated facts.  It does not read Lean source,
    parse declarations, select paper claims, join reviewer verdicts, or grant
    closeout acceptance.
    """

    if not inventory:
        raise ValueError("Lean did not produce the complete v11 declaration graph")
    try:
        from scripts.lean_review_surface import (
            lean_owned_semantic_review_display_surface_from_inventory,
            project_lean_proof_material_section,
        )
        from scripts.lean_signature_manifest import (
            foundation_frontier_preview_from_inventory,
            load_foundation_registry,
            lean_inventory_library_source_declaration_records,
            lean_inventory_source_declaration_records,
            passing_semantic_contract_rows_from_inventory,
            semantic_review_claim_surfaces_from_inventory,
            semantic_signature_sha256s_from_inventory,
        )
        from scripts.semantic_prerequisite_projection import (
            V11_DEFINITION_TARGET_PROTOCOL,
            V11_LEAN_TARGET_PROTOCOL,
        )

        expected = request_plan.specifications
        expected_set = set(expected)
        semantic_declarations = set(request_plan.semantic_declarations)
        semantic_review_declarations = set(
            request_plan.semantic_review_claim_declarations
        )
        proof_materials: dict[str, dict[str, Any]] = {}
        if request_plan.proof_material_declarations:
            registry = load_foundation_registry(repository_root)
            section = inventory.get("proof_materials")
            projected = project_lean_proof_material_section(
                section, request_plan.proof_material_declarations,
                workspace_modules=request_plan.workspace_modules,
                foundation_registry_sha256=registry.sha256,
                foundation_modules=registry.module_roots,
            )
            if (
                inventory.get("schema") != "5" or projected is None
                or set(projected) != set(request_plan.proof_material_declarations)
                or section["errors"]
            ):
                raise ValueError("Lean did not produce every requested argument material closure")
            proof_materials = projected
        elif "proof_materials" in inventory:
            raise ValueError("Lean graph contains unrequested argument material")
        foundation_preview = foundation_frontier_preview_from_inventory(
            repository_root,
            inventory,
            expected_specifications=expected,
        )
        foundation_summary = foundation_preview.get("summary")
        if not isinstance(foundation_summary, Mapping):
            raise ValueError("Lean foundation-frontier preview has no summary")
        unregistered_count = foundation_summary.get(
            "unregistered_external_root_count"
        )
        if not isinstance(unregistered_count, int) or unregistered_count < 0:
            raise ValueError("Lean foundation-frontier preview count is malformed")
        if unregistered_count:
            raise ValueError(
                foundation_frontier_unregistered_diagnostic(
                    foundation_preview,
                    expected_count=unregistered_count,
                )
            )

        claim_surfaces = semantic_review_claim_surfaces_from_inventory(
            inventory,
            expected_declarations=semantic_review_declarations,
        )
        review_claim_manifests: dict[str, dict[str, Any]] = {}
        for route in request_plan.selected_routes:
            declaration = route.semantic_review_declaration
            review_claim_manifests[route.spec_declaration] = {
                "semantic_review_declaration": declaration,
                **claim_surfaces[declaration],
            }
        semantic_contract_rows = passing_semantic_contract_rows_from_inventory(
            inventory,
            expected_contracts=request_plan.semantic_contracts,
        )
        review_surface = lean_owned_semantic_review_display_surface_from_inventory(
            inventory,
            expected_specifications=expected,
        )
        spec_targets = review_surface.specifications
        paper_targets = review_surface.paper_declarations
        library_targets = review_surface.library_declarations
        paper_target_names = tuple(sorted(paper_targets))
        library_target_names = tuple(sorted(library_targets))
        classified_semantic_roots = set(paper_targets) | set(library_targets)
        if not semantic_declarations.issubset(classified_semantic_roots):
            missing = sorted(semantic_declarations - classified_semantic_roots)
            raise ValueError(
                "Lean declaration graph did not classify every explicit "
                "source-semantic root: "
                + ", ".join(missing[:4])
            )
        signature_declarations = (
            semantic_review_declarations
            | set(paper_target_names)
            | set(library_target_names)
        )
        semantic_signatures = semantic_signature_sha256s_from_inventory(
            inventory,
            expected_declarations=signature_declarations,
        )
        paper_targets = {
            name: {
                **dict(target),
                "elaborated_signature_sha256": semantic_signatures[name],
            }
            for name, target in paper_targets.items()
        }
        library_targets = {
            name: {
                **dict(target),
                "elaborated_signature_sha256": semantic_signatures[name],
            }
            for name, target in library_targets.items()
        }

        paper_source_names = tuple(sorted(expected_set | set(paper_target_names)))
        source_declarations = lean_inventory_source_declaration_records(
            inventory,
            module_sources,
            declaration_names=paper_source_names,
        )
        library_source_declarations = (
            lean_inventory_library_source_declaration_records(
                inventory,
                module_sources,
            )
        )

        interface_path = (folder / "PaperInterface.lean").resolve()
        interface_content = next(
            (
                content
                for _module, (path, content) in module_sources.items()
                if path == interface_path
            ),
            None,
        )
        if interface_content is None:
            raise ValueError("Lean declaration graph omits PaperInterface.lean")
        interface_sha256 = hashlib.sha256(interface_content).hexdigest()
        semantic_targets: dict[str, dict[str, Any]] = {}
        for route in request_plan.selected_routes:
            claim_manifest = review_claim_manifests[route.spec_declaration]
            if (
                route.semantic_review_target_kind
                is SemanticReviewTargetKind.DEFINITION_DECLARATION
            ):
                target = paper_targets.get(route.semantic_review_declaration)
                if not isinstance(target, Mapping):
                    target = library_targets.get(route.semantic_review_declaration)
                if not isinstance(target, Mapping):
                    raise ValueError(
                        "Lean produced no definition review target for "
                        f"`{route.spec_declaration}`"
                    )
                semantic_targets[route.spec_declaration] = {
                    "display": str(target.get("display") or ""),
                    "display_sha256": str(target.get("display_sha256") or ""),
                    "expansion_count": (
                        1 if target.get("root_expanded") is True else 0
                    ),
                    "expanded_declarations": (
                        (route.semantic_review_declaration,)
                        if target.get("root_expanded") is True
                        else ()
                    ),
                    "prerequisite_declarations": tuple(
                        target.get("direct_paper_declarations", ())
                    ),
                    "library_declarations": tuple(
                        target.get("direct_library_declarations", ())
                    ),
                    "semantic_target_kind": "definition_declaration",
                    "semantic_review_declaration": (
                        route.semantic_review_declaration
                    ),
                    "lean_target_protocol": V11_DEFINITION_TARGET_PROTOCOL,
                    "paper_interface_sha256": interface_sha256,
                    "lean_expansion_protocol": V11_DEFINITION_TARGET_PROTOCOL,
                    "review_claim_manifest_sha256": claim_manifest[
                        "manifest_sha256"
                    ],
                    "review_claim_atoms_sha256": claim_manifest[
                        "claim_atoms_sha256"
                    ],
                    "review_claim_atoms": claim_manifest["claim_atoms"],
                    "elaborated_signature_sha256": semantic_signatures[
                        route.semantic_review_declaration
                    ],
                }
            else:
                target = spec_targets[route.spec_declaration]
                semantic_targets[route.spec_declaration] = {
                    **dict(target),
                    "elaborated_signature_sha256": semantic_signatures[
                        route.semantic_review_declaration
                    ],
                    "semantic_target_kind": "spec_proposition",
                    "semantic_review_declaration": route.spec_declaration,
                    "lean_target_protocol": V11_LEAN_TARGET_PROTOCOL,
                    "paper_interface_sha256": interface_sha256,
                    "lean_expansion_protocol": V11_LEAN_TARGET_PROTOCOL,
                    "review_claim_manifest_sha256": claim_manifest[
                        "manifest_sha256"
                    ],
                    "review_claim_atoms_sha256": claim_manifest[
                        "claim_atoms_sha256"
                    ],
                    "review_claim_atoms": claim_manifest["claim_atoms"],
                }

        paper_source_overrides: dict[str, dict[str, Any]] = {}
        for name, record in source_declarations.items():
            path = record.get("source_path")
            raw_range = record.get("source_range")
            if not isinstance(path, Path) or not isinstance(raw_range, Mapping):
                continue
            try:
                relative = path.relative_to(repository_root).as_posix()
            except ValueError:
                continue
            paper_source_overrides[name] = {
                "paper_declaration": name,
                "paper_declaration_kind": (
                    "def"
                    if str(record.get("declaration_kind") or "") == "definition"
                    else str(record.get("declaration_kind") or "")
                ),
                "paper_declaration_source": str(record.get("source") or ""),
                "paper_declaration_sha256": str(
                    record.get("source_sha256") or ""
                ),
                "paper_source_path": relative,
                "paper_line_start": raw_range.get("line_start"),
            }
        library_source_overrides: dict[str, dict[str, Any]] = {}
        for name, record in library_source_declarations.items():
            path = record.get("source_path")
            raw_range = record.get("source_range")
            if not isinstance(path, Path) or not isinstance(raw_range, Mapping):
                continue
            try:
                relative = path.relative_to(repository_root).as_posix()
            except ValueError:
                continue
            library_source_overrides[name] = {
                "library_definition": str(record.get("source") or ""),
                "library_definition_sha256": str(
                    record.get("source_sha256") or ""
                ),
                "library_definition_error": "",
                "library_source_path": relative,
                "library_line_start": raw_range.get("line_start"),
                "library_line_end": raw_range.get("line_end"),
            }
    except (OSError, RuntimeError, TypeError) as exc:
        raise ValueError(str(exc)) from exc

    return V11LeanReviewGraphProjection(
        semantic_targets=MappingProxyType(semantic_targets),
        source_declarations=MappingProxyType(dict(source_declarations)),
        library_source_declarations=MappingProxyType(
            dict(library_source_declarations)
        ),
        semantic_contracts=MappingProxyType(dict(semantic_contract_rows)),
        review_claim_manifests=MappingProxyType(review_claim_manifests),
        paper_semantic_targets=MappingProxyType(paper_targets),
        library_semantic_targets=MappingProxyType(library_targets),
        paper_declaration_sources=MappingProxyType(paper_source_overrides),
        library_declaration_sources=MappingProxyType(library_source_overrides),
        proof_materials=MappingProxyType(proof_materials),
    )


def acquire_validated_graph_projection(
    repository_root: Path,
    folder: Path,
    request_plan: V11LeanReviewGraphRequestPlan,
    *,
    module_sources: Mapping[str, tuple[Path, bytes]],
    inventory: Mapping[str, Any] | None = None,
    build_input_provider: object | None = None,
    additional_axiom_root_names: Iterable[str] = (),
    root_semantic_manifest_declaration_names: Iterable[str] = (),
    timeout_seconds: int = V11_LEAN_DECLARATION_GRAPH_TIMEOUT_SECONDS,
    build_timeout_seconds: int = 600,
) -> V11LeanReviewGraphAcquisition:
    """Acquire at most once and strictly project the one typed current graph."""

    additional_roots = request_plan.quarantined_support_declarations | frozenset(
        str(name).strip()
        for name in additional_axiom_root_names
        if str(name).strip()
    )
    manifest_roots = frozenset(
        str(name).strip()
        for name in root_semantic_manifest_declaration_names
        if str(name).strip()
    )
    if not manifest_roots.issubset(additional_roots):
        raise ValueError(
            "root semantic manifests are absent from the Lean axiom-root request"
        )
    acquired_fresh = inventory is None
    producer = (graph_engine_projection(repository_root)
                if acquired_fresh and request_plan.proof_material_declarations else None)
    if inventory is None:
        if build_input_provider is None:
            raise ValueError("current Lean graph acquisition has no build provider")
        from scripts.lean_signature_manifest import run_lean_declaration_inventory

        inventory = run_lean_declaration_inventory(
            repository_root,
            request_plan.entry_module,
            inventory_modules=(),
            paper_modules=request_plan.paper_modules,
            workspace_module_names=request_plan.workspace_modules,
            specification_names=request_plan.specifications,
            semantic_declaration_names=request_plan.semantic_declarations,
            semantic_contracts=request_plan.semantic_contracts,
            semantic_review_claim_declaration_names=(
                request_plan.semantic_review_claim_declarations
            ),
            semantic_manifest_modules=request_plan.workspace_modules,
            axiom_root_names=(
                request_plan.semantic_declarations | additional_roots
            ),
            root_semantic_manifest_declaration_names=manifest_roots,
            proof_material_declaration_names=request_plan.proof_material_declarations,
            include_semantic_displays=True,
            include_axiom_closure=True,
            timeout_seconds=timeout_seconds,
            build_timeout_seconds=build_timeout_seconds,
            build_input_provider=build_input_provider,
            require_build=True,
            **({"use_runtime_cache": False} if request_plan.proof_material_declarations else {}),
        )
    projection = project_validated_graph_inventory(
        repository_root,
        folder,
        request_plan,
        inventory=inventory,
        module_sources=module_sources,
    )
    acquisition = V11LeanReviewGraphAcquisition(
        inventory=inventory,
        projection=projection,
        acquired_fresh=acquired_fresh,
    )
    if acquired_fresh and request_plan.proof_material_declarations:
        if graph_engine_projection(repository_root) != producer:
            raise ValueError("native argument producer changed during acquisition")
        request = dict(request_plan.request_projection())
        request["axiom_root_names"] = sorted(request_plan.semantic_declarations | additional_roots)
        request["root_semantic_manifest_declaration_names"] = sorted(manifest_roots)
        seal = _NativeArgumentAcquisition(
            _FRESH_NATIVE_ARGUMENT_ISSUER, repository_root, request_plan,
            request, build_input_provider, module_sources, projection,
            producer,
        )
        object.__setattr__(acquisition, "_native_argument_issuer", seal)
    return acquisition


def paper_module_names_from_sources(
    repository_root: Path,
    folder: Path,
    module_sources: Mapping[str, tuple[Path, bytes]],
    *,
    required_entry_module: str = "",
) -> tuple[str, ...]:
    """Classify paper-owned modules from exact paths, never parsed imports."""

    root = repository_root.resolve()
    paper_folder = folder.resolve()
    expected_folder = (root / "papers" / folder.name).resolve()
    if paper_folder != expected_folder:
        raise ValueError("v11 Lean graph folder is outside the repository papers root")
    paper_aggregator = (root / "papers" / f"{folder.name}.lean").resolve()
    modules = tuple(
        sorted(
            module
            for module, (path, _content) in module_sources.items()
            if path.resolve() == paper_aggregator
            or paper_folder in path.resolve().parents
        )
    )
    if not modules:
        raise ValueError("v11 Lean import closure contains no paper-owned modules")
    required = str(required_entry_module).strip()
    if required and required not in modules:
        raise ValueError("Lean-loaded closure omits the paper graph entry module")
    return modules


def _configured_graph_request_projection(
    request_plan: V11LeanReviewGraphRequestPlan,
    context: V11GraphAcquisitionContextView,
) -> dict[str, object]:
    """Complete the shared request with its frozen configured assumption roots."""

    assumption_root_names = _configured_assumption_root_names(
        context, entry_module=request_plan.entry_module,
    )
    request = dict(request_plan.request_projection())
    request["axiom_root_names"] = sorted(
        request_plan.semantic_declarations
        | request_plan.quarantined_support_declarations
        | assumption_root_names
    )
    request["root_semantic_manifest_declaration_names"] = sorted(assumption_root_names)
    return dict(validated_v11_graph_request(request))


def _current_checkpoint_graph_request(
    repository_root: Path,
    folder: Path,
    context: V11GraphAcquisitionContextView,
) -> Mapping[str, object]:
    """Reconstruct the request from frozen routes/topology without reading Lean."""

    from scripts.lean_import_closure import validated_lean_import_closure_receipt_payload

    receipt = validated_lean_import_closure_receipt_payload(
        context.json_payload(context.canonical_sidecar_path("LEAN_IMPORT_CLOSURE_RECEIPT.json")),
        paper=folder.name,
    )
    closure = receipt["lean_import_closure"]
    route_set = EvidenceRouteSet.from_source_map(context.statement_map)
    # Only paths classify module ownership here. Source-byte validation and the
    # graph's full projection remain with build_v11_lean_review_graph_material.
    module_paths = {
        row["module"]: (repository_root / row["path"], b"")
        for row in closure["sources"]
    }
    request_plan = build_graph_request_plan(
        route_set,
        route_set.result_specifications(),
        entry_module=closure["entry_module"],
        paper_modules=paper_module_names_from_sources(
            repository_root, folder, module_paths,
            required_entry_module=closure["entry_module"],
        ),
        workspace_modules=module_paths,
        lean_import_closure=closure,
    )
    return _configured_graph_request_projection(request_plan, context)


def build_v11_lean_review_graph_material(
    repository_root: Path,
    folder: Path,
    expected_specifications: Iterable[str],
    *,
    context: V11GraphAcquisitionContextView,
    checkpoint_projection_only: bool = False,
    proof_material_declaration_names: Iterable[str] = (),
) -> V11LeanReviewGraphMaterial:
    """Own the complete frozen current-v11 graph-input transaction.

    This service validates the typed source routes and standalone import
    closure, acquires the exact repository-source snapshot, selects paper
    modules by path, reuses or acquires one Lean graph, strictly projects it,
    and checks agreement with the evidence transaction's frozen bytes. It does
    not read reviewer ledgers, issue verdicts, or grant closeout acceptance.
    """

    root = repository_root.resolve()
    paper_folder = folder.resolve()
    material_roots = tuple(proof_material_declaration_names)
    if checkpoint_projection_only and material_roots:
        raise ValueError("diagnostic graph reconstruction cannot issue argument material")
    expected = tuple(
        sorted(
            {
                str(specification).strip()
                for specification in expected_specifications
                if str(specification).strip()
            }
        )
    )
    if not expected:
        raise ValueError("v11 Lean review graph has no selected specifications")
    if (
        not getattr(context, "issued_by_builder", False)
        or getattr(context, "folder", None) != paper_folder
        or getattr(context, "source_semantic_lane", "")
        != V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE
    ):
        raise ValueError(
            "v11 Lean review graph requires its builder-issued current transaction"
        )
    source_map = context.statement_map
    if not isinstance(source_map, Mapping):
        raise ValueError("v11 Lean review graph lacks its exact source map")
    try:
        route_set = EvidenceRouteSet.from_source_map(source_map)
    except ObligationRouteError as exc:
        raise ValueError(
            "v11 Lean review graph has invalid typed routes: " + str(exc)
        ) from exc

    from scripts.lean_import_closure import (
        validated_lean_import_closure_receipt_payload,
    )
    from scripts.lean_signature_manifest import (
        RepositoryBuildInputSnapshotProvider,
    )

    try:
        validated_closure_receipt = validated_lean_import_closure_receipt_payload(
            context.json_payload(
                context.canonical_sidecar_path(
                    "LEAN_IMPORT_CLOSURE_RECEIPT.json"
                )
            ),
            paper=paper_folder.name,
        )
    except ValueError as exc:
        raise ValueError(
            "v11 Lean review graph lacks a current standalone Lean "
            "import-closure receipt: " + str(exc)
        ) from exc
    closure = validated_closure_receipt.get("lean_import_closure")
    if not isinstance(closure, Mapping):
        raise ValueError("v11 Lean import-closure receipt has no closure object")
    entry_module = str(closure.get("entry_module") or "").strip()
    if not entry_module:
        raise ValueError("v11 Lean import-closure receipt has no entry module")

    if checkpoint_projection_only:
        if context.v11_lean_review_graph_payload is None:
            raise V11LeanReviewGraphCarrierMismatch(
                "v11 review projection requires an exact graph checkpoint"
            )
        source_provider = RepositoryBuildInputSnapshotProvider(root)
        source_snapshot = source_provider.validated_repository_source_snapshot(
            closure
        )
        build_input_provider: object | None = None
    else:
        build_input_provider = RepositoryBuildInputSnapshotProvider(
            root,
            lean_import_closure_payload=closure,
        )
        source_snapshot = build_input_provider.repository_source_snapshot(
            entry_module
        )
    if not source_snapshot:
        raise ValueError("v11 Lean import closure has no exact repository sources")
    module_sources = {
        module: (path.resolve(), content)
        for module, path, content, _digest in source_snapshot
    }
    paper_modules = paper_module_names_from_sources(
        root,
        paper_folder,
        module_sources,
        required_entry_module=entry_module,
    )
    request_plan = build_graph_request_plan(
        route_set,
        expected,
        entry_module=entry_module,
        paper_modules=paper_modules,
        workspace_modules=module_sources,
        lean_import_closure=closure,
        proof_material_declaration_names=material_roots,
    )
    graph_request = _configured_graph_request_projection(request_plan, context)
    assumption_root_names = frozenset(graph_request["root_semantic_manifest_declaration_names"])
    inventory = validated_graph_carrier_inventory(
        paper_folder,
        context,
        graph_request=graph_request,
        repository_root=root,
    )
    carrier_reused = inventory is not None
    if inventory is None and checkpoint_projection_only:
        raise V11LeanReviewGraphCarrierMismatch(
            "v11 review projection has no exact saved Lean inventory"
        )
    acquisition = acquire_validated_graph_projection(
        root,
        paper_folder,
        request_plan,
        module_sources=module_sources,
        inventory=inventory,
        build_input_provider=build_input_provider,
        additional_axiom_root_names=assumption_root_names,
        root_semantic_manifest_declaration_names=assumption_root_names,
    )
    frozen_input_bytes = context.file_bytes_override()
    for path, content in module_sources.values():
        if path in frozen_input_bytes and frozen_input_bytes[path] != content:
            raise ValueError(f"Lean graph and evidence snapshots disagree for {path}")
    argument_inputs = (
        _argument_material_input_projection(
            root, request_plan, graph_request, acquisition.projection,
            module_sources, build_input_provider,
        ) if material_roots else MappingProxyType({})
    )
    material = V11LeanReviewGraphMaterial(
        request_plan=request_plan,
        graph_request=MappingProxyType(graph_request),
        acquisition=acquisition,
        module_sources=MappingProxyType(module_sources),
        build_input_provider=build_input_provider,
        carrier_reused=carrier_reused,
        argument_material_inputs=argument_inputs,
    )
    if material_roots and not carrier_reused:
        capability = _issue_fresh_native_argument_material(root, paper_folder, context, material)
        object.__setattr__(material, "argument_material_capability", capability)
    return material


def retained_historical_reporting_inventory(
    repository_root: Path,
    folder: Path,
    context: V11GraphAcquisitionContextView,
    carrier_reference: Mapping[str, Any],
) -> RetainedHistoricalReportingInventory:
    """Project a retained older inventory only for document-denominator use.

    A historical carrier never passes the current checkpoint protocol merely
    because a Lean producer/version changed.  This reader therefore does not
    inspect or relax ``context_input_sha256``.  Instead, it requires the
    carrier to be the active paper-owned retained root, reconstructs the
    current typed request from frozen inputs, validates the complete old
    inventory against current source bytes, and returns no current proof or
    acceptance capability.  Selected source claims must remain bound through
    the accepted graph/original-audit path.
    """

    root = repository_root.resolve()
    paper_folder = folder.resolve()
    if (
        not getattr(context, "issued_by_builder", False)
        or getattr(context, "folder", None) != paper_folder
        or getattr(context, "source_semantic_lane", "")
        != V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE
    ):
        raise ValueError("historical reporting inventory needs its builder-issued current transaction")
    if paper_folder != root / "papers" / paper_folder.name:
        raise ValueError("historical reporting inventory folder is outside the repository papers root")

    from scripts.closeout_content_store import (
        load_closeout_object,
        retained_closeout_reference,
    )
    from scripts.lean_import_closure import (
        validated_lean_import_closure_receipt_payload,
    )
    from scripts.lean_signature_manifest import (
        RepositoryBuildInputSnapshotProvider,
    )

    active = retained_closeout_reference(
        root, paper_folder.name, kind="v11_lean_review_graph",
    )
    if active is None or dict(active) != dict(carrier_reference):
        raise ValueError("historical reporting inventory is not the active retained paper root")
    raw = load_closeout_object(
        root, carrier_reference, expected_kind="v11_lean_review_graph",
    )
    inventory = _well_formed_operational_graph_carrier_inventory(
        raw,
        paper=paper_folder.name,
        source_semantic_lane=V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE,
    )
    assert inventory is not None

    try:
        closure_receipt = validated_lean_import_closure_receipt_payload(
            context.json_payload(
                context.canonical_sidecar_path("LEAN_IMPORT_CLOSURE_RECEIPT.json")
            ),
            paper=paper_folder.name,
        )
    except ValueError as exc:
        raise ValueError(
            "historical reporting inventory lacks a current standalone Lean "
            "import-closure receipt: " + str(exc)
        ) from exc
    closure = closure_receipt.get("lean_import_closure")
    if not isinstance(closure, Mapping):
        raise ValueError("historical reporting inventory has no current Lean import closure")
    entry_module = str(closure.get("entry_module") or "").strip()
    if not entry_module:
        raise ValueError("historical reporting inventory closure has no entry module")

    provider = RepositoryBuildInputSnapshotProvider(root)
    source_snapshot = provider.validated_repository_source_snapshot(closure)
    if not source_snapshot:
        raise ValueError("historical reporting inventory has no exact repository sources")
    module_sources = {
        module: (path.resolve(), content)
        for module, path, content, _digest in source_snapshot
    }
    try:
        route_set = EvidenceRouteSet.from_source_map(context.statement_map)
    except ObligationRouteError as exc:
        raise ValueError("historical reporting inventory has invalid typed routes: " + str(exc)) from exc
    expected = route_set.result_specifications()
    if not expected:
        raise ValueError("historical reporting inventory has no selected result specifications")
    request_plan = build_graph_request_plan(
        route_set,
        expected,
        entry_module=entry_module,
        paper_modules=paper_module_names_from_sources(
            root, paper_folder, module_sources, required_entry_module=entry_module,
        ),
        workspace_modules=module_sources,
        lean_import_closure=closure,
    )
    request = _configured_graph_request_projection(request_plan, context)
    if raw["graph_request"] != request:
        raise V11LeanReviewGraphCarrierMismatch(
            "retained historical reporting graph has another typed request"
        )
    projection = project_validated_graph_inventory(
        root,
        paper_folder,
        request_plan,
        inventory=inventory,
        module_sources=module_sources,
    )
    frozen_input_bytes = context.file_bytes_override()
    for path, content in module_sources.values():
        if path in frozen_input_bytes and frozen_input_bytes[path] != content:
            raise ValueError(f"historical reporting inventory and evidence snapshots disagree for {path}")
    changed = getattr(context, "changed_input_paths", None)
    if not callable(changed) or changed() or not provider.finalize_unchanged():
        raise ValueError("historical reporting inventory inputs changed during projection")
    return RetainedHistoricalReportingInventory(
        carrier_reference=MappingProxyType(dict(carrier_reference)),
        carrier_context_input_sha256=raw["context_input_sha256"],
        inventory=MappingProxyType(dict(inventory)),
        projection=projection,
    )


def builder_issued_v11_lean_review_surface(
    folder: Path,
    context: RetainedV11GraphContextView,
) -> RetainedV11ReviewSurfaceView | None:
    """Return the one graph retained by an exact builder-issued context.

    The context owns the unforgeable run-scoped capability.  This current
    service owns the graph's operational consumers, so the planner no longer
    reaches through the historical evidence module to find or serialize it.
    """

    if (
        not getattr(context, "issued_by_builder", False)
        or getattr(context, "folder", None) != folder.resolve()
        or getattr(context, "source_semantic_lane", "")
        != V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE
    ):
        return None
    accessor = getattr(context, "retained_v11_review_surface", None)
    if not callable(accessor):
        return None
    surface = accessor()
    if surface is None:
        return None
    for field in (
        "graph_request",
        "declaration_inventory",
        "semantic_targets",
        "paper_semantic_targets",
        "library_semantic_targets",
        "library_declaration_sources",
    ):
        if not isinstance(getattr(surface, field, None), Mapping):
            raise ValueError(f"retained v11 Lean review surface has malformed {field}")
    if getattr(surface, "build_input_provider", None) is None:
        raise ValueError("retained v11 Lean review surface has no build provider")
    return surface


def builder_issued_v11_lean_operational_provider(
    folder: Path,
    context: RetainedV11GraphContextView,
) -> object | None:
    """Return the exact graph-owned build snapshot for downstream planning."""

    surface = builder_issued_v11_lean_review_surface(folder, context)
    return surface.build_input_provider if surface is not None else None


def builder_issued_v11_lean_review_graph_carrier(
    folder: Path,
    context: RetainedV11GraphContextView,
    *,
    repository_root: Path,
) -> dict[str, Any] | None:
    """Serialize the retained graph as a non-authoritative scheduling carrier."""

    surface = builder_issued_v11_lean_review_surface(folder, context)
    if surface is None:
        return None
    return _operational_graph_carrier(
        paper=folder.name,
        source_semantic_lane=V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE,
        context_input_sha256=realization_context_sha256(
            context, surface, repository_root=repository_root,
        ),
        graph_request=surface.graph_request,
        inventory=surface.declaration_inventory,
    )


def _v11_graph_checkpoint_index_path(
    repository_root: Path,
    folder: Path,
) -> Path:
    return (
        repository_root
        / V11_LEAN_REVIEW_GRAPH_CHECKPOINT_RELATIVE
        / f"{folder.name}.json"
    )


def _terminal_graph_checkpoint_index_path(
    repository_root: Path,
    folder: Path,
) -> Path:
    return (
        repository_root
        / V11_TERMINAL_GRAPH_CHECKPOINT_RELATIVE
        / f"{folder.name}.json"
    )


def terminal_graph_input_sha256(
    repository_root: Path,
    folder: Path,
    *,
    graph_request: Mapping[str, Any],
    module_sources: Mapping[str, tuple[Path, bytes]],
) -> str:
    """Bind a recovery graph to portable exact current workspace bytes."""

    expected_modules = graph_request.get("workspace_modules")
    if (
        not isinstance(expected_modules, list)
        or any(not isinstance(module, str) or not module for module in expected_modules)
        or expected_modules != sorted(set(expected_modules))
        or set(expected_modules) != set(module_sources)
    ):
        raise ValueError(
            "terminal Lean graph request and workspace source closure differ"
        )
    root = repository_root.resolve()
    source_rows: list[dict[str, object]] = []
    for module in expected_modules:
        raw = module_sources.get(module)
        if (
            not isinstance(raw, tuple)
            or len(raw) != 2
            or not isinstance(raw[0], Path)
            or not isinstance(raw[1], bytes)
        ):
            raise ValueError("terminal Lean graph has a malformed workspace source")
        path, content = raw
        try:
            relative = path.resolve().relative_to(root).as_posix()
        except (OSError, RuntimeError, ValueError) as exc:
            raise ValueError(
                "terminal Lean graph workspace source escapes the repository"
            ) from exc
        source_rows.append(
            {
                "module": module,
                "path": relative,
                "sha256": hashlib.sha256(content).hexdigest(),
                "byte_length": len(content),
            }
        )
    return stable_json_sha256(
        {
            "schema": V11_TERMINAL_GRAPH_CHECKPOINT_SCHEMA,
            "paper": folder.name,
            "source_semantic_lane": V11_TERMINAL_GRAPH_EVIDENCE_LANE,
            "graph_engine": graph_engine_projection(repository_root),
            "graph_request": dict(graph_request),
            "workspace_sources": source_rows,
        }
    )


def current_terminal_lean_graph_inventory(
    repository_root: Path,
    folder: Path,
    *,
    graph_request: Mapping[str, Any],
    module_sources: Mapping[str, tuple[Path, bytes]],
) -> Mapping[str, Any] | None:
    """Load an exact-current recovery graph, treating any cache fault as a miss."""

    try:
        input_sha256 = terminal_graph_input_sha256(
            repository_root,
            folder,
            graph_request=graph_request,
            module_sources=module_sources,
        )
        raw = json.loads(
            _terminal_graph_checkpoint_index_path(
                repository_root, folder
            ).read_text(encoding="utf-8")
        )
        required = {
            "schema",
            "acceptance_credential",
            "operational_scheduling_only",
            "paper",
            "context_input_sha256",
            "graph_reference",
        }
        reference = raw.get("graph_reference") if isinstance(raw, Mapping) else None
        if (
            not isinstance(raw, Mapping)
            or set(raw) != required
            or raw.get("schema") != V11_TERMINAL_GRAPH_CHECKPOINT_SCHEMA
            or raw.get("acceptance_credential") is not False
            or raw.get("operational_scheduling_only") is not True
            or raw.get("paper") != folder.name
            or raw.get("context_input_sha256") != input_sha256
            or not isinstance(reference, Mapping)
        ):
            return None
        from scripts.closeout_content_store import load_closeout_object

        carrier = load_closeout_object(
            repository_root,
            reference,
            expected_kind="v11_terminal_lean_review_graph",
        )
        return _validated_operational_graph_carrier_inventory(
            carrier,
            paper=folder.name,
            source_semantic_lane=V11_TERMINAL_GRAPH_EVIDENCE_LANE,
            context_input_sha256=input_sha256,
            graph_request=graph_request,
        )
    except (
        OSError,
        RuntimeError,
        TypeError,
        ValueError,
        UnicodeDecodeError,
        json.JSONDecodeError,
    ):
        return None


def checkpoint_terminal_lean_graph(
    repository_root: Path,
    folder: Path,
    *,
    graph_request: Mapping[str, Any],
    module_sources: Mapping[str, tuple[Path, bytes]],
    inventory: Mapping[str, Any],
) -> Mapping[str, object]:
    """Persist a validated recovery graph as non-authoritative operational data."""

    from scripts.closeout_content_store import store_closeout_object
    from scripts.closeout_execution_state import atomic_write_json

    input_sha256 = terminal_graph_input_sha256(
        repository_root,
        folder,
        graph_request=graph_request,
        module_sources=module_sources,
    )
    carrier = _operational_graph_carrier(
        paper=folder.name,
        source_semantic_lane=V11_TERMINAL_GRAPH_EVIDENCE_LANE,
        context_input_sha256=input_sha256,
        graph_request=graph_request,
        inventory=inventory,
    )
    reference = store_closeout_object(
        repository_root,
        carrier,
        kind="v11_terminal_lean_review_graph",
    )
    atomic_write_json(
        _terminal_graph_checkpoint_index_path(repository_root, folder),
        {
            "schema": V11_TERMINAL_GRAPH_CHECKPOINT_SCHEMA,
            "acceptance_credential": False,
            "operational_scheduling_only": True,
            "paper": folder.name,
            "context_input_sha256": input_sha256,
            "graph_reference": reference,
        },
    )
    return reference


def checkpoint_builder_issued_v11_lean_review_graph(
    folder: Path,
    context: RetainedV11GraphContextView,
    *,
    repository_root: Path,
) -> Mapping[str, object] | None:
    """Persist one non-authoritative graph for a later planner invocation."""

    carrier = builder_issued_v11_lean_review_graph_carrier(
        folder,
        context,
        repository_root=repository_root,
    )
    if carrier is None:
        return None
    try:
        from scripts.closeout_content_store import store_closeout_object
        from scripts.closeout_execution_state import atomic_write_json
        from scripts.retained_artifact_bytes import retain_paper_bytes

        material = _graph_context_input(context, repository_root=repository_root)
        raw = json.dumps(material, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode("utf-8")
        if hashlib.sha256(raw).hexdigest() == carrier["context_input_sha256"]:
            retain_paper_bytes(repository_root, folder.name, raw)
        else:
            # Never relabel the old inventory with a new tool. Require the
            # retained original bytes, even when the producer is compatible.
            surface = builder_issued_v11_lean_review_surface(folder, context)
            if (not getattr(surface, "carrier_reused", False)
                    or realization_context_sha256(context, surface, repository_root=repository_root)
                    != carrier["context_input_sha256"]):
                raise ValueError("graph context changed during checkpoint")

        reference = store_closeout_object(
            repository_root,
            carrier,
            kind="v11_lean_review_graph",
        )
        index = {
            "schema": V11_LEAN_REVIEW_GRAPH_CHECKPOINT_SCHEMA,
            "acceptance_credential": False,
            "operational_scheduling_only": True,
            "paper": folder.name,
            "context_input_sha256": carrier["context_input_sha256"],
            "graph_reference": reference,
        }
        atomic_write_json(
            _v11_graph_checkpoint_index_path(repository_root, folder),
            index,
        )
    except (OSError, RuntimeError, TypeError, ValueError) as exc:
        raise ValueError("could not checkpoint the v11 Lean review graph") from exc
    return reference


def current_v11_lean_review_graph_checkpoint_reference(
    folder: Path,
    context: RetainedV11GraphContextView,
    *,
    repository_root: Path,
    selector_snapshot: Callable[[Path], EvidenceSnapshotView] | None = None,
) -> Mapping[str, object] | None:
    """Select an exact-current retained root, then an operational checkpoint.

    A retained manifest selects its current root; predecessor history is
    never searched. Invalid retained evidence refuses cache fallback. A valid
    same-paper carrier with stale graph inputs may use a separately current
    operational checkpoint while a successor closeout is being prepared.
    Neither transport grants graph validity or closeout acceptance.
    """

    from scripts.closeout_content_store import (
        RETAINED_OBJECT_STORE_RELATIVE,
        SHA256_RE,
        _retained_closeout_reference,
        closeout_object_path,
        load_closeout_object,
        retained_manifest_path,
    )
    from scripts.evidence_run_context import load_json_snapshot

    if folder.resolve() != context.folder.resolve():
        return None

    def frozen_selector_bytes(path: Path) -> bytes | None:
        if selector_snapshot is not None:
            return selector_snapshot(path).raw_bytes
        snapshot = context.json_snapshot(path)
        return (snapshot if snapshot is not None else load_json_snapshot(path)).raw_bytes

    context_input_sha256 = graph_context_input_sha256(
        context,
        repository_root=repository_root,
    )
    try:
        manifest_bytes = frozen_selector_bytes(retained_manifest_path(repository_root, folder.name))
        retained_reference = None
        if manifest_bytes is not None:
            manifest = json.loads(manifest_bytes)
            if manifest is None:
                raise ValueError("retained manifest cannot be null")

            def read_frozen_object(root, reference, *, expected_kind):
                value = load_closeout_object(root, reference, expected_kind=expected_kind)
                raw = frozen_selector_bytes(closeout_object_path(root, reference))
                if (raw is None or len(raw) != reference["byte_length"]
                        or hashlib.sha256(raw).hexdigest() != reference["sha256"]):
                    raise ValueError("retained graph object changed during selection")
                return value

            retained_reference = _retained_closeout_reference(
                repository_root, folder.name, kind="v11_lean_review_graph",
                _read=read_frozen_object, _manifest=manifest)
        if retained_reference is not None:
            retained_carrier = load_closeout_object(
                repository_root,
                retained_reference,
                expected_kind="v11_lean_review_graph",
            )
            if (
                not isinstance(retained_carrier, Mapping)
                or type(retained_carrier.get("schema")) is not int
                or retained_carrier.get("schema") != V11_LEAN_REVIEW_GRAPH_CARRIER_SCHEMA
                or retained_carrier.get("paper") != folder.name
                or not isinstance(retained_carrier.get("context_input_sha256"), str)
                or not SHA256_RE.fullmatch(retained_carrier["context_input_sha256"])
                or not isinstance(retained_carrier.get("graph_request"), Mapping)
            ):
                return None
            _validated_operational_graph_carrier_inventory(
                retained_carrier,
                paper=folder.name,
                source_semantic_lane=V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE,
                context_input_sha256=retained_carrier["context_input_sha256"],
                graph_request=retained_carrier["graph_request"],
            )
            validated_v11_graph_request(retained_carrier["graph_request"])
            current_request = _current_checkpoint_graph_request(repository_root, folder, context)
            if (
                retained_carrier["graph_request"].get("schema") != V11_LEAN_REVIEW_GRAPH_REQUEST_SCHEMA
                or set(retained_carrier["graph_request"]) != set(current_request)
            ):
                return None
            if (retained_carrier["graph_request"] == current_request
                    and _compatible_carrier_context_sha256(
                        folder, context, retained_carrier, repository_root=repository_root,
                        snapshot_bytes=frozen_selector_bytes, current_sha=context_input_sha256) is not None):
                return dict(retained_reference)
    except (OSError, RuntimeError, TypeError, ValueError):
        return None

    # An unfinished paper may retain a prepared graph in the repository, so
    # ordinary planning can resume without the disposable .lake checkpoint.
    # This index uses the same non-accepting checkpoint format and never
    # overrides a current retained-manifest root.
    try:
        # The retained manifest helper rejects aliases in every parent directory.
        prepared_path = retained_manifest_path(repository_root, folder.name).parent / "prepared_v11_review_graph.json"
        if prepared_path.is_symlink():
            return None
        prepared_bytes = frozen_selector_bytes(prepared_path)
        if prepared_bytes is not None:
            prepared = json.loads(prepared_bytes)
            required = {
                "schema", "acceptance_credential", "operational_scheduling_only",
                "paper", "context_input_sha256", "graph_reference",
            }
            if (not isinstance(prepared, Mapping) or set(prepared) != required
                    or type(prepared.get("schema")) is not int
                    or prepared["schema"] != V11_LEAN_REVIEW_GRAPH_CHECKPOINT_SCHEMA
                    or prepared.get("acceptance_credential") is not False
                    or prepared.get("operational_scheduling_only") is not True
                    or prepared.get("paper") != folder.name
                    or not isinstance(prepared.get("context_input_sha256"), str)
                    or not SHA256_RE.fullmatch(prepared["context_input_sha256"])
                    or not isinstance(prepared.get("graph_reference"), Mapping)):
                return None
            reference = prepared["graph_reference"]
            digest = reference.get("sha256")
            if (not isinstance(digest, str) or not SHA256_RE.fullmatch(digest)
                    or reference.get("path") != (
                        RETAINED_OBJECT_STORE_RELATIVE / digest[:2] / f"{digest}.json"
                    ).as_posix()):
                return None
            carrier = load_closeout_object(
                repository_root, reference, expected_kind="v11_lean_review_graph",
            )
            # Freeze even a stale carrier: its validity determines whether the
            # local checkpoint may be used. Authenticate the frozen read too.
            object_bytes = frozen_selector_bytes(repository_root / reference["path"])
            if (object_bytes is None or len(object_bytes) != reference["byte_length"]
                    or hashlib.sha256(object_bytes).hexdigest() != digest
                    or not isinstance(carrier, Mapping)
                    or type(carrier.get("schema")) is not int):
                return None
            inventory = _well_formed_operational_graph_carrier_inventory(
                carrier, paper=folder.name,
                source_semantic_lane=V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE,
            )
            if (inventory is None
                    or carrier["context_input_sha256"] != prepared["context_input_sha256"]):
                return None
            validated_v11_graph_request(carrier["graph_request"])
            current_request = _current_checkpoint_graph_request(repository_root, folder, context)
            if (carrier["graph_request"] == current_request
                    and _compatible_carrier_context_sha256(
                        folder, context, carrier, repository_root=repository_root,
                        snapshot_bytes=frozen_selector_bytes, current_sha=context_input_sha256) is not None):
                return dict(reference)
            # A valid but stale prepared graph cannot hide a newer local one.
    except (OSError, RuntimeError, TypeError, ValueError, UnicodeDecodeError):
        return None

    path = _v11_graph_checkpoint_index_path(repository_root, folder)
    try:
        index_bytes = frozen_selector_bytes(path)
        raw = json.loads(index_bytes) if index_bytes is not None else None
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return None
    required = {
        "schema",
        "acceptance_credential",
        "operational_scheduling_only",
        "paper",
        "context_input_sha256",
        "graph_reference",
    }
    reference = raw.get("graph_reference") if isinstance(raw, Mapping) else None
    if (
        not isinstance(raw, Mapping)
        or set(raw) != required
        or raw.get("schema") != V11_LEAN_REVIEW_GRAPH_CHECKPOINT_SCHEMA
        or raw.get("acceptance_credential") is not False
        or raw.get("operational_scheduling_only") is not True
        or raw.get("paper") != folder.name
        or raw.get("context_input_sha256") != context_input_sha256
        or not isinstance(reference, Mapping)
    ):
        return None
    try:
        carrier = load_closeout_object(
            repository_root,
            reference,
            expected_kind="v11_lean_review_graph",
        )
        current_request = _current_checkpoint_graph_request(repository_root, folder, context)
        if not isinstance(carrier, Mapping) or type(carrier.get("schema")) is not int:
            return None
        inventory = _validated_operational_graph_carrier_inventory(
            carrier,
            paper=folder.name,
            source_semantic_lane=V11_LEAN_CLAIM_GRAPH_EVIDENCE_LANE,
            context_input_sha256=context_input_sha256,
            graph_request=current_request,
        )
    except (OSError, RuntimeError, TypeError, ValueError):
        return None
    if inventory is None:
        return None
    return dict(reference)

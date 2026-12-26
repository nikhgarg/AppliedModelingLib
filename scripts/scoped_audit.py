#!/usr/bin/env python3
"""Portable, non-accepting partial reviews over existing source/Lean owners.

No Lean acquisition, judgment issuance, canonical ledger write, or acceptance
occurs here. Submissions remain observations until the normal owners validate
and issue them. Hashes establish input identity, not reviewer honesty.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import mimetypes
import os
import sys
from collections.abc import Mapping
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from scripts import semantic_review_decision_queue as queue_owner
from scripts.portable_evidence_identity import canonical_json_bytes
from scripts.source_review_input import (
    source_anchor_file_error,
    source_semantic_input_bundle,
)

LANES = ("result", "paper_prerequisite", "library_prerequisite")
PROTOCOL = "scoped-audit-observation-v1"


class AuditError(ValueError):
    pass


def plain(value):
    if isinstance(value, Mapping):
        return {k: plain(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [plain(v) for v in value]
    return value


def canonical(value):
    return canonical_json_bytes(plain(value))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(value):
    return sha(canonical(value))


def load(path):
    return json.loads(Path(path).read_text())


def validate(record):
    import jsonschema

    schema = load(ROOT / "config/scoped_audit.schema.json")
    kind = record.get("kind")
    if kind not in ("task", "result", "selection", "end_to_end"):
        raise AuditError("unknown scoped record kind")
    typed_schema = {**schema["$defs"][kind], "$defs": schema["$defs"]}
    resolver = jsonschema.RefResolver(
        base_uri=(ROOT / "config/scoped_audit.schema.json").as_uri(), referrer=typed_schema
    )
    errors = list(jsonschema.Draft7Validator(typed_schema, resolver=resolver).iter_errors(record))
    if errors:
        raise AuditError(
            "invalid scoped record at "
            + ".".join(map(str, errors[0].path))
            + ": "
            + errors[0].message
        )


def seal(record):
    record = {
        **record,
        "schema": record.get("schema", 1),
        "protocol": PROTOCOL,
        "acceptance_credential": False,
    }
    record["record_sha256"] = digest(record)
    validate(record)
    return record


def checked(record, kind):
    validate(record)
    if (
        record["kind"] != kind
        or digest({k: v for k, v in record.items() if k != "record_sha256"})
        != record["record_sha256"]
    ):
        raise AuditError("wrong record kind or changed record contents")
    return record


def relative_file(base, path):
    raw = Path(path)
    if raw.is_absolute() or ".." in raw.parts:
        raise AuditError("artifact path must be relative and stay inside its bundle")
    resolved = (base / raw).resolve()
    if not resolved.is_relative_to(base.resolve()):
        raise AuditError("artifact path escapes its bundle")
    return resolved


def write_new(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        with path.open("xb") as stream:
            stream.write(data)
    except FileExistsError:
        if path.read_bytes() != data:
            raise AuditError(f"refusing to replace existing artifact: {path}")


def write_json(path, obj):
    write_new(
        path, json.dumps(plain(obj), indent=2, ensure_ascii=False).encode() + b"\n"
    )


def artifact(out, relative, data, role):
    write_new(relative_file(out, relative), data)
    return {
        "path": relative,
        "sha256": sha(data),
        "role": role,
        "byte_length": len(data),
        "media_type": mimetypes.guess_type(relative)[0] or "application/octet-stream",
    }


def verify_artifact(folder, ref):
    path = relative_file(folder, ref["path"])
    if (
        not path.is_file()
        or sha(path.read_bytes()) != ref["sha256"]
        or path.stat().st_size != ref["byte_length"]
    ):
        raise AuditError(
            f"missing or changed {ref.get('role', 'artifact')}: {ref['path']}"
        )
    return path


def verdicts(lane):
    if lane == "result":
        from scripts.reissue_v11_raw_source_spec_screening import VALID_VERDICTS
    elif lane == "paper_prerequisite":
        from scripts.reissue_paper_semantic_prerequisites import VALID_VERDICTS
    else:
        from scripts.reissue_library_semantic_review import VALID_VERDICTS
    return VALID_VERDICTS


def retained_proof_context(inventory, material, queue, targets):
    """Expose Lean-owned proof propositions used by selected semantic displays.

    Proof values remain outside source claim cards. Their exact propositions
    can nevertheless determine a data-valued witness, so hiding those types
    leaves an otherwise byte-valid review packet semantically incomplete.
    """
    names = set(targets)
    for target in targets:
        names.update(queue["items"][target].get("supporting_declarations", []))
    displays = {}
    for field in (
        "semantic_targets",
        "paper_prerequisite_targets",
        "library_semantic_targets",
    ):
        displays.update(material[field])
    used_by = {
        name: list(displays[name].get("erased_proof_declarations", []))
        for name in sorted(names)
        if name in displays and displays[name].get("erased_proof_declarations")
    }
    wanted = {name for values in used_by.values() for name in values}
    nodes = {node["declaration"]: node for node in inventory["declarations"]}
    available = {
        name: plain(nodes[name])
        for name in sorted(wanted)
        if name in nodes and nodes[name].get("type_display")
    }
    return {
        "owner": "retained Lean declaration inventory",
        "role": "proof propositions providing data semantics, not new source claims",
        "referenced_by": used_by,
        "declarations": available,
        "unavailable_declarations": sorted(wanted - available.keys()),
    }


def classical_foundation_source(toolchain, *, elan_home=None):
    """Read an optional installed registered-version source; never launch Lean.

    This snapshot helps readers inspect ordinary foundations. It is not proof
    or axiom-closure evidence, and an unavailable installation is not a paper
    defect. Only the normal official Elan toolchain layout is supported here.
    """
    name = toolchain.decode().strip()
    prefix = "leanprover/lean4:"
    version = name.removeprefix(prefix)
    if (
        not name.startswith(prefix)
        or not version
        or any(
            c not in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789.-"
            for c in version
        )
        or ".." in version
    ):
        return None
    home = Path(elan_home or os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    path = home / "toolchains" / name.replace("/", "--").replace(":", "---")
    source = path / "src/lean/Init/Classical.lean"
    return source.read_bytes() if source.is_file() else None


def native_queue(root, paper, lane, targets):
    from scripts.current_closeout.review_surface import (
        load_current_v11_review_graph_projection,
    )

    folder = root / "papers" / paper
    graph = load_current_v11_review_graph_projection(root, folder)
    if graph is None:
        raise AuditError(
            "retained Lean checkpoint unavailable; use the normal preparation owner"
        )
    source_map = graph.context.statement_map
    if lane == "result":
        from scripts.reissue_v11_raw_source_spec_screening import (
            current_decision_template_and_path,
        )

        payload, _ = current_decision_template_and_path(folder, review_graph=graph)
    else:
        from scripts import reissue_paper_semantic_prerequisites as owner

        if lane == "library_prerequisite":
            from scripts import reissue_library_semantic_review as owner

            payload = owner.decision_template(
                source_map,
                graph.semantic_targets,
                graph.paper_prerequisite_targets,
                graph.library_semantic_targets,
                paper=paper,
            )
            entries = graph.project_library_prerequisites(folder, ledger={"items": {}})
            source_field, source_sha = "library_definition", "library_definition_sha256"
            target_field, target_sha = (
                "library_semantic_target",
                "library_semantic_target_sha256",
            )
        else:
            payload = owner.decision_template(
                source_map,
                graph.semantic_targets,
                graph.paper_prerequisite_targets,
                paper=paper,
            )
            entries = graph.project_paper_prerequisites(folder, ledger={"items": {}})
            source_field, source_sha = (
                "paper_declaration_source",
                "paper_declaration_sha256",
            )
            target_field, target_sha = (
                "paper_semantic_target",
                "paper_semantic_target_sha256",
            )
        support, by_name = queue_owner.review_support_from_targets(
            graph.target_material(), root_declarations=targets
        )
        payload["items"] = {k: v for k, v in payload["items"].items() if k in targets}
        payload = queue_owner.enrich_queue(
            payload,
            paper_dir=folder,
            source_map=source_map,
            material_by_name={e["lean_name"]: e for e in entries},
            semantic_target_field=target_field,
            semantic_target_sha256_field=target_sha,
            declaration_source_field=source_field,
            declaration_source_sha256_field=source_sha,
            supporting_declarations=support or None,
            supporting_declaration_names_by_item=by_name if support else None,
        )
    inventory = graph.context.v11_lean_review_graph_payload["inventory"]
    contracts = [
        plain(c)
        for c in inventory["semantic_contracts"]
        if c["specification"] in targets
    ]
    evidence_names = {c["evidence"] for c in contracts}
    facts = [
        plain(d)
        for d in inventory["declarations"]
        if d["declaration"] in evidence_names | targets
    ]
    proof = {
        "owner": "Lean declaration inventory",
        "semantic_contracts": contracts,
        "declarations": facts,
        "erased_proof_context": retained_proof_context(
            inventory, graph.target_material(), payload, targets
        ),
    }
    frozen = graph.context.file_bytes_override()
    return (
        payload,
        source_map,
        frozen,
        digest(graph.context.v11_lean_review_graph_payload),
        proof,
    )


def source_files(source_map):
    """Use the existing source owner's paths and pins, not a second manifest."""
    refs = {}
    path = source_map.get("source_artifact_path")
    pin = source_map.get("source_artifact_sha256")
    if path and pin:
        refs[path] = pin
    companion = source_map.get("source_text_companion", {})
    for key in ("canonical_text", "visual_primary_scan", "transcript_input_scan"):
        item = companion.get(key, {})
        if item.get("path") and item.get("sha256"):
            refs[item["path"]] = item["sha256"]
    if not refs:
        raise AuditError("no complete source artifact is pinned by the source owner")
    return refs


def semantic_displays(material):
    """Resolve display aliases only when their exact semantic identities agree."""
    assigned = material["declarations"]
    supporting = material.get("supporting_declarations", {})
    for name in assigned.keys() & supporting.keys():
        if assigned[name]["semantic_target_sha256"] != supporting[name]["semantic_target_sha256"]:
            raise AuditError("conflicting assigned/support semantic displays for " + name)
    return {**supporting, **assigned}


def export(root, paper, lane, targets, out, *, inputs=None):
    folder = root / "papers" / paper
    if not folder.is_dir() or folder.resolve().parent != (root / "papers").resolve():
        raise AuditError("paper must be a direct paper folder")
    payload, source_map, frozen, graph_sha, proof = inputs or native_queue(
        root, paper, lane, set(targets)
    )
    payload = plain(payload)
    unknown = set(targets) - set(payload["items"])
    if unknown or not targets:
        raise AuditError("requested target is absent from the owner queue")
    # Deliberately copy only blank work and owning material, never prior answers.
    selected = {
        k: {
            "source_item": payload["items"][k]["source_item"],
            "candidate_source_items": payload["items"][k]["candidate_source_items"],
            "supporting_declarations": payload["items"][k].get(
                "supporting_declarations", []
            ),
            "judgment": "",
            "reason": "",
        }
        for k in sorted(set(targets))
    }
    materials = payload["review_material"]
    source_ids = {
        sid for item in selected.values() for sid in item["candidate_source_items"]
    }
    support_ids = {
        sid for item in selected.values() for sid in item["supporting_declarations"]
    }
    review_material = {
        "declarations": {k: materials["declarations"][k] for k in selected},
        "source_items": {k: materials["source_items"][k] for k in sorted(source_ids)},
    }
    if support_ids:
        review_material["supporting_declarations"] = {
            k: materials["supporting_declarations"][k] for k in sorted(support_ids)
        }
    selected_queue = {
        "schema": queue_owner.QUEUE_SCHEMA,
        "paper": paper,
        "review_context_protocol": queue_owner.QUEUE_PROTOCOL,
        "items": selected,
        "review_material": review_material,
        "review_material_sha256": queue_owner._canonical_digest(review_material),
    }
    rows = queue_owner.validated_queue_items(selected_queue, paper=paper)
    semantic_displays(review_material)
    frozen = {Path(k).resolve(): v for k, v in frozen.items()}

    def read(path):
        path = path.resolve()
        # Source and map come only from the owner's frozen transaction.
        if path not in frozen or frozen[path] is None:
            raise AuditError(f"file absent from frozen owner transaction: {path.name}")
        return frozen[path]

    for sid in source_ids:
        source_record = source_map["items"][sid]
        error = source_anchor_file_error(
            folder, source_record, repository_root=root, file_bytes_override=frozen
        )
        text, bundle_sha, bundle_error = source_semantic_input_bundle(
            source_record, require_context_roles=True
        )
        if (
            error
            or bundle_error
            or bundle_sha
            != materials["source_items"][sid]["source_input_bundle_sha256"]
            or text != materials["source_items"][sid]["verbatim_source_input"]
        ):
            raise AuditError(
                "owner source context is missing or differs from the queue"
            )
    context_files = []
    pins = source_files(source_map)
    for path, pin in pins.items():
        data = read(relative_file(folder, path))
        if sha(data) != pin:
            raise AuditError("complete pinned source bytes have changed")
        context_files.append(artifact(out, "source/" + path, data, "full_source"))
    protocol_bytes = (root / "config/formalization_audit_protocol.json").read_bytes()
    # The graph owner binds the build environment. These copies make it inspectable.
    environment = []
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        path = root / name
        if not path.is_file():
            raise AuditError("build environment file unavailable: " + name)
        data = read(path) if path.resolve() in frozen else path.read_bytes()
        environment.append(
            artifact(out, "environment/" + name, data, "lean_environment")
        )
    foundation = classical_foundation_source(
        relative_file(out, "environment/lean-toolchain").read_bytes()
    )
    proof = plain(proof)
    proof["classical_foundation_context"] = {
        "status": "source_snapshot_supplied"
        if foundation is not None
        else "unavailable",
        "role": "ordinary foundation source for inspection, not axiom-closure evidence",
    }
    if foundation is not None:
        ref = artifact(
            out, "foundation/Init/Classical.lean", foundation, "lean_environment"
        )
        environment.append(ref)
        proof["classical_foundation_context"]["source_artifact"] = ref
    context_files.extend(environment)
    context_files.append(
        artifact(out, "protocol.json", protocol_bytes, "audit_protocol")
    )
    prompt = (
        root / "skills/econcs-formalizer/templates/SCOPED_AUDIT_PROMPT.md"
    ).read_bytes()
    context_files.append(artifact(out, "PROMPT.md", prompt, "review_instructions"))
    context_files.append(
        artifact(out, "proof_evidence.json", canonical(proof), "lean_proof_evidence")
    )
    map_bytes = read(folder / "audit/paper_statement_map.json")
    context_files.append(artifact(out, "source_map.json", map_bytes, "source_map"))
    map_sha = sha(map_bytes)
    base = {
        "paper": paper,
        "source_map_sha256": map_sha,
        "graph_sha256": graph_sha,
        "protocol_sha256": sha(protocol_bytes),
        "source_files": pins,
        "environment": {r["path"]: r["sha256"] for r in environment},
    }
    scope = [
        {"lane": lane, "target": name, "source_item": row["source_item"]}
        for name, row in rows.items()
    ]
    task = seal(
        {
            "kind": "task",
            "paper": paper,
            "lane": lane,
            "base": base,
            "base_sha256": digest(base),
            "scope": scope,
            "review_queue": selected_queue,
            "required_material": context_files,
            "context_completeness": "requires_reviewer_assessment",
            "response_schema": 2,
            "source_clause_ids": {
                sid: sorted(atom["id"] for atom in source_map["items"][sid].get("source_claim_atoms", []))
                for sid in sorted(source_ids)
            },
            "payload_owner": {
                "result": "reissue_v11_raw_source_spec_screening",
                "paper_prerequisite": "reissue_paper_semantic_prerequisites",
                "library_prerequisite": "reissue_library_semantic_review",
            }[lane],
        }
    )
    readable = [
        "# Scoped source-to-Lean review",
        "",
        f"Paper: {paper}; lane: {lane}.",
        "This packet is review material, not an acceptance credential.",
        "Read PROMPT.md and the complete pinned source under source/. Check that the",
        "excerpts include all governing assumptions; completeness has not been certified.",
        "",
        "Machine authority and instructions: [task.json](task.json), [PROMPT.md](PROMPT.md).",
        "Lean endpoint/axiom facts and erased-proof propositions: [proof_evidence.json](proof_evidence.json).",
        "",
    ]
    for name, row in selected.items():
        source = review_material["source_items"][row["source_item"]]
        lean = review_material["declarations"][name]
        readable.extend(
            [
                f"## {name}",
                "",
                source["source_locator"],
                "",
                source["verbatim_source_input"],
                "",
                "Approved contexts (if any):",
                json.dumps(source.get("approved_review_contexts", []), indent=2),
                "",
                "```lean",
                lean["semantic_target"],
                "```",
                "",
                "Declaration:",
                "```lean",
                lean["declaration_source"],
                "```",
                "",
            ]
        )
    for name, material in review_material.get("supporting_declarations", {}).items():
        readable.extend(
            [
                f"## Governing Lean context: {name}",
                "",
                "```lean",
                material["semantic_target"],
                "```",
                "",
                "```lean",
                material.get("declaration_source", ""),
                "```",
                "",
            ]
        )
    task["required_material"].append(
        artifact(
            out, "REVIEW.md", ("\n".join(readable) + "\n").encode(), "readable_review"
        )
    )
    task.pop("record_sha256")
    task = seal(task)
    write_json(out / "task.json", task)
    return task


def verify_task(task_path):
    task_path = Path(task_path)
    task = checked(load(task_path), "task")
    if digest(task["base"]) != task["base_sha256"]:
        raise AuditError("changed base identity")
    rows = queue_owner.validated_queue_items(task["review_queue"], paper=task["paper"])
    semantic_displays(task["review_queue"]["review_material"])
    expected = [
        {"lane": task["lane"], "target": name, "source_item": row["source_item"]}
        for name, row in rows.items()
    ]
    if task["scope"] != expected:
        raise AuditError("task scope differs from owning review queue")
    for ref in task["required_material"]:
        verify_artifact(task_path.parent, ref)
    if task.get("response_schema") == 2:
        maps = [r for r in task["required_material"] if r["role"] == "source_map"]
        if len(maps) != 1 or maps[0]["sha256"] != task["base"]["source_map_sha256"]:
            raise AuditError("typed task needs its exact owning source map")
        source_map = load(relative_file(task_path.parent, maps[0]["path"]))
        source_ids = {sid for row in rows.values() for sid in row["candidate_source_items"]}
        expected_clauses = {sid: sorted(a["id"] for a in source_map["items"][sid].get("source_claim_atoms", []))
                            for sid in sorted(source_ids)}
        if task.get("source_clause_ids") != expected_clauses:
            raise AuditError("task clause projection differs from pinned source-map owner")
    return task


def validate_result(task, record):
    """Revalidate observations at every producer/consumer boundary.

    File authentication belongs to verify_task; this checks sealed record
    identity, assignment, typed evidence and completed response semantics.
    """
    checked(task, "task")
    checked(record, "result")
    if (record["task_sha256"] != task["record_sha256"]
        or record["base_sha256"] != task["base_sha256"]
        or any(record[field] != task[field] for field in ("paper", "lane", "scope"))):
        raise AuditError("result changes its task identity or assigned scope")
    displays = semantic_displays(task["review_queue"]["review_material"])
    if task.get("response_schema") == 2 and record["schema"] != 2:
        raise AuditError("typed task requires typed result")
    if record["schema"] == 2:
        if task.get("response_schema") != 2:
            raise AuditError("typed result requires its typed source-map task owner")
        from scripts.audit_learning_observations import (
            ObservationError, validate_finding, validate_request, validate_scope_clauses,
        )
        scopes = [{"paper": task["paper"],
                   "source_item_ids": sorted({s["source_item"] for s in task["scope"]}),
                   "clause_ids": sorted({atom for ids in task.get("source_clause_ids", {}).values()
                                         for atom in ids})}]
        findings = {f["id"]: f for f in record["findings"]}
        requests = {r["id"]: r for r in record["context_requests"]}
        if len(findings) != len(record["findings"]) or len(requests) != len(record["context_requests"]):
            raise AuditError("finding and request identities must be unique")
        material = {(r["path"], r["sha256"]) for r in task["required_material"]}
        try:
            for finding in findings.values():
                if "native_finding_refs" in finding:
                    raise AuditError("independent scoped findings cannot assert historical native finding aliases")
                validate_finding(finding, scopes)
                for affected in finding["affected_scopes"]:
                    validate_scope_clauses(affected, task.get("source_clause_ids", {}))
                for evidence in finding["evidence"]:
                    ref = evidence["artifact_ref"]
                    if (ref["path"], ref["sha256"]) not in material:
                        raise AuditError("finding evidence is outside the pinned task materials")
                if not set(t["declaration"] for t in finding["lean_targets"]) <= {
                    s["target"] for s in task["scope"]
                } | {name for row in task["review_queue"]["items"].values()
                     for name in row.get("supporting_declarations", [])}:
                    raise AuditError("finding Lean target is outside the assigned material surface")
                for target in finding["lean_targets"]:
                    if target["target_sha256"] is not None and target["target_sha256"] != displays.get(
                        target["declaration"], {}
                    ).get("semantic_target_sha256"):
                        raise AuditError("finding Lean target identity does not match supplied semantics")
            for request in requests.values():
                if request["finding_id"] not in findings:
                    raise AuditError("context request has an unknown finding")
                validate_request(request, findings[request["finding_id"]])
                selector = request["selector"]
                validate_scope_clauses(selector, task["source_clause_ids"])
        except ObservationError as exc:
            raise AuditError(str(exc)) from exc
        if record["context_assessment"]["missing_material"] and not requests:
            raise AuditError("missing material needs typed context requests")
        if record["status"] == "missing_context" and not requests:
            raise AuditError("missing-context response needs typed requests")
    # Missing materials can be logged, never adopted as successful review.
    if record["status"] == "completed":
        if set(record["reviewed_material_sha256"]) != {
            r["sha256"] for r in task["required_material"]
        }:
            raise AuditError(
                "completed response does not acknowledge every required material"
            )
        decisions = owner_decisions(task, record)
        if set(decisions) != {s["target"] for s in task["scope"]}:
            raise AuditError("result decisions do not exactly cover assigned scope")
        for name, row in decisions.items():
            if row["source_item"] != task["review_queue"]["items"][name]["source_item"]:
                raise AuditError("result changes the assigned source route")
        if (
            record["context_assessment"]["status"] != "sufficient"
            or record["context_assessment"]["missing_material"]
            or record.get("context_requests")
        ):
            raise AuditError("completed result needs a sufficient-context assessment")
    elif record["decisions"]:
        raise AuditError("incomplete review must not supply accepting decisions")
    return record


def record_result(task_path, response_path, store):
    """Append immutable observations; negative findings and conflicts are valid."""
    task = checked(load(task_path), "task")
    response = load(response_path)
    if task.get("response_schema") == 2:
        response["schema"] = 2
    response["kind"] = "result"
    response.update(
        {
            "task_sha256": task["record_sha256"],
            "base_sha256": task["base_sha256"],
            "paper": task["paper"],
            "lane": task["lane"],
            "scope": task["scope"],
        }
    )
    response.setdefault("created_at", datetime.now(timezone.utc).isoformat())
    record = seal(response)
    validate_result(task, record)
    if record["status"] == "completed":
        verify_task(task_path)
    path = store / (record["record_sha256"] + ".json")
    write_json(path, record)
    return path


def owner_decisions(task, result):
    payload = copy.deepcopy(task["review_queue"])
    if set(result["decisions"]) != set(payload["items"]):
        raise AuditError("result decisions do not exactly cover assigned scope")
    for name, decision in result["decisions"].items():
        payload["items"][name].update(decision)
    return queue_owner.normalized_decisions(
        payload, paper=task["paper"], valid_verdicts=verdicts(task["lane"])
    )


def scope_key(scope):
    return (scope["lane"], scope["target"], scope["source_item"])


def select(tasks, results, required, out, *, adoptions=None):
    task_objects = {}
    for path in tasks:
        task = verify_task(path)
        task_objects[task["record_sha256"]] = (Path(path), task)
    if not task_objects:
        raise AuditError("selection has no input tasks")
    bases = {t["base_sha256"] for _, t in task_objects.values()}
    if len(bases) != 1:
        raise AuditError("selected task inputs are from different frozen snapshots")
    required_keys = {scope_key(s) for s in required["scope"]}
    if not required_keys or len(required_keys) != len(required["scope"]):
        raise AuditError("required scope must be nonempty and unique")
    seen = {}
    refs = []
    observations = {}
    for path in results:
        result = checked(load(path), "result")
        match = task_objects.get(result["task_sha256"])
        if match is None or result["base_sha256"] not in bases:
            raise AuditError("selected result has different task inputs")
        task_path, task = match
        validate_result(task, result)
        if (
            result["scope"] != task["scope"]
            or result["paper"] != task["paper"]
            or result["lane"] != task["lane"]
        ):
            raise AuditError("result changes assigned scope")
        if (
            result["status"] != "completed"
            or result["context_assessment"]["status"] != "sufficient"
            or result["context_assessment"]["missing_material"]
        ):
            raise AuditError(
                "incomplete observations cannot be selected for submission"
            )
        decisions = owner_decisions(task, result)
        if set(result["reviewed_material_sha256"]) != {
            r["sha256"] for r in task["required_material"]
        }:
            raise AuditError("selected result did not inspect the required material")
        if result["record_sha256"] in observations:
            raise AuditError("duplicate selected observation")
        observations[result["record_sha256"]] = result
        for item in result["scope"]:
            key = scope_key(item)
            decision = decisions[item["target"]]
            if decision["source_item"] != item["source_item"]:
                raise AuditError("selected decision changes source route")
            if key not in required_keys:
                raise AuditError("selected result exceeds declared composition scope")
            seen.setdefault(key, []).append(result["record_sha256"])
        # Copy byte-verified packets and observations into a relocatable bundle.
        task_relative = "records/tasks/" + task["record_sha256"] + "/task.json"
        result_relative = "records/results/" + result["record_sha256"] + ".json"
        task_out = relative_file(out.parent, task_relative)
        write_json(task_out, task)
        for ref in task["required_material"]:
            original = verify_artifact(task_path.parent, ref)
            write_new(
                relative_file(task_out.parent, ref["path"]), original.read_bytes()
            )
        write_json(relative_file(out.parent, result_relative), result)
        refs.append(
            {
                "task_path": task_relative,
                "task_sha256": task["record_sha256"],
                "result_path": result_relative,
                "result_sha256": result["record_sha256"],
            }
        )
    if set(seen) != required_keys:
        raise AuditError("selected judgments leave required scope uncovered")
    paper = next(iter(task_objects.values()))[1]["paper"]
    if required["paper"] != paper or required["extent"] != "partial":
        raise AuditError("partial selection cannot claim whole-paper closeout coverage")
    # Multiple opinions can be logged together. Choose one explicitly per unit
    # for actual owner submission; do not overwrite or take a majority vote.
    adopted = adoptions
    if adopted is None:
        adopted = [
            {
                "scope": dict(zip(("lane", "target", "source_item"), key)),
                "result_sha256": values[0],
            }
            for key, values in sorted(seen.items())
            if len(values) == 1
        ]
    adoption_keys = [scope_key(row["scope"]) for row in adopted]
    if len(set(adoption_keys)) != len(adoption_keys):
        raise AuditError("duplicate adoption scope")
    for row in adopted:
        key = scope_key(row["scope"])
        if key not in seen or row["result_sha256"] not in seen[key]:
            raise AuditError(
                "adoption does not reference a selected observation for its scope"
            )
    eligible = set(adoption_keys) == required_keys and all(
        observations[row["result_sha256"]]["decisions"][row["scope"]["target"]][
            "judgment"
        ]
        in ("matches", "matches_approved_corrected_target")
        for row in adopted
    )
    selection = seal(
        {
            "kind": "selection",
            "paper": paper,
            "base_sha256": next(iter(bases)),
            "required_scope": sorted(required["scope"], key=scope_key),
            "extent": "partial",
            "selected": sorted(
                refs, key=lambda r: (r["task_sha256"], r["result_sha256"])
            ),
            "adopted": sorted(adopted, key=lambda r: scope_key(r["scope"])),
            "eligible_for_owner_submission": eligible,
        }
    )
    write_json(out, selection)
    return selection


def selection_inputs(path):
    selection = checked(load(path), "selection")
    tasks = {}
    results = {}
    for ref in selection["selected"]:
        task_path = relative_file(path.parent, ref["task_path"])
        result_path = relative_file(path.parent, ref["result_path"])
        task = verify_task(task_path)
        result = checked(load(result_path), "result")
        validate_result(task, result)
        if (
            task["record_sha256"] != ref["task_sha256"]
            or result["record_sha256"] != ref["result_sha256"]
        ):
            raise AuditError("selected task or observation has changed")
        tasks[task["record_sha256"]] = (task_path, task)
        results[result["record_sha256"]] = (result_path, result)
    return selection, tasks, results


def check_selection(path):
    path = Path(path)
    selection, tasks, results = selection_inputs(path)
    required = {
        "paper": selection["paper"],
        "scope": selection["required_scope"],
        "extent": selection["extent"],
    }
    import tempfile

    with tempfile.TemporaryDirectory() as temp:
        rebuilt = select(
            [p for p, _ in tasks.values()],
            [p for p, _ in results.values()],
            required,
            Path(temp) / "selection.json",
            adoptions=selection["adopted"],
        )
    if rebuilt != selection:
        raise AuditError("selection references or identities changed")
    return selection


def validate_end_to_end(selection, review):
    """Check one assessment against its exact checked partial composition."""
    checked(selection, "selection")
    checked(review, "end_to_end")
    if (
        review["paper"] != selection["paper"]
        or review["selection_sha256"] != selection["record_sha256"]
        or review["base_sha256"] != selection["base_sha256"]
    ):
        raise AuditError("end-to-end review describes another composition")
    if set(review["pieces"]) != {r["result_sha256"] for r in selection["selected"]}:
        raise AuditError("end-to-end review must assess every selected piece")
    if set(review["reviewed_task_sha256"]) != {
        r["task_sha256"] for r in selection["selected"]
    }:
        raise AuditError("end-to-end review must inspect every selected packet")
    return review


def check_end_to_end(selection_path, end_to_end_path):
    selection = check_selection(selection_path)
    return validate_end_to_end(selection, load(end_to_end_path))


def record_end_to_end(selection_path, response_path, out):
    selection = check_selection(selection_path)
    response = load(response_path)
    response.update(
        {
            "kind": "end_to_end",
            "paper": selection["paper"],
            "selection_sha256": selection["record_sha256"],
            "base_sha256": selection["base_sha256"],
        }
    )
    response.setdefault("created_at", datetime.now(timezone.utc).isoformat())
    record = validate_end_to_end(selection, seal(response))
    write_json(out, record)
    return record


def submit_decisions(selection_path, end_to_end_path, task_sha, out):
    selection = check_selection(selection_path)
    review = validate_end_to_end(selection, load(end_to_end_path))
    if (
        not selection["eligible_for_owner_submission"]
        or review["combined"]["judgment"] != "supported"
        or any(p["judgment"] != "supported" for p in review["pieces"].values())
    ):
        raise AuditError("selected composition needs further review or repair")
    _, tasks, results = selection_inputs(Path(selection_path))
    match = tasks.get(task_sha)
    if match is None:
        raise AuditError("task not selected")
    _, task = match
    payload = copy.deepcopy(task["review_queue"])
    adopted_by_key = {
        scope_key(row["scope"]): row["result_sha256"] for row in selection["adopted"]
    }
    for scope in task["scope"]:
        result_sha = adopted_by_key.get(scope_key(scope))
        if result_sha is None:
            raise AuditError("task unit lacks explicit adoption")
        _, result = results[result_sha]
        payload["items"][scope["target"]].update(result["decisions"][scope["target"]])
    queue_owner.normalized_decisions(
        payload, paper=selection["paper"], valid_verdicts=verdicts(task["lane"])
    )
    write_json(out, payload)
    return payload


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("export")
    p.add_argument("--root", type=Path, default=ROOT)
    p.add_argument("--paper", required=True)
    p.add_argument("--lane", choices=LANES, required=True)
    p.add_argument("--target", action="append", required=True)
    p.add_argument("--out", type=Path, required=True)
    p = sub.add_parser("verify")
    p.add_argument("--task", type=Path, required=True)
    p = sub.add_parser("record")
    p.add_argument("--task", type=Path, required=True)
    p.add_argument("--response", type=Path, required=True)
    p.add_argument("--store", type=Path, required=True)
    p = sub.add_parser("select")
    p.add_argument("--task", type=Path, action="append", required=True)
    p.add_argument("--result", type=Path, action="append", required=True)
    p.add_argument("--required-scope", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--adoptions", type=Path)
    p = sub.add_parser("check-selection")
    p.add_argument("--selection", type=Path, required=True)
    p = sub.add_parser("record-end-to-end")
    p.add_argument("--selection", type=Path, required=True)
    p.add_argument("--response", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p = sub.add_parser("submit-decisions")
    p.add_argument("--selection", type=Path, required=True)
    p.add_argument("--end-to-end", type=Path, required=True)
    p.add_argument("--task-sha256", required=True)
    p.add_argument("--out", type=Path, required=True)
    a = parser.parse_args()
    try:
        if a.command == "export":
            result = export(a.root.resolve(), a.paper, a.lane, a.target, a.out)
        elif a.command == "verify":
            result = verify_task(a.task)
        elif a.command == "record":
            result = record_result(a.task, a.response, a.store)
        elif a.command == "select":
            result = select(
                a.task,
                a.result,
                load(a.required_scope),
                a.out,
                adoptions=load(a.adoptions) if a.adoptions else None,
            )
        elif a.command == "check-selection":
            result = check_selection(a.selection)
        elif a.command == "record-end-to-end":
            result = record_end_to_end(a.selection, a.response, a.out)
        else:
            result = submit_decisions(a.selection, a.end_to_end, a.task_sha256, a.out)
        print(
            json.dumps(
                {
                    "command": a.command,
                    "ok": True,
                    "acceptance_credential": False,
                    "record": str(result)
                    if isinstance(result, Path)
                    else result.get("record_sha256", "owner decision queue"),
                }
            )
        )
    except (
        AuditError,
        ValueError,
        OSError,
        KeyError,
        queue_owner.SemanticReviewDecisionQueueError,
    ) as exc:
        parser.exit(1, f"scoped audit: {exc}\n")


if __name__ == "__main__":
    main()

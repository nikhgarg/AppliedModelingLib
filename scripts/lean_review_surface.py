"""Strict transport validation for Lean-owned semantic review rows.

The declaration-graph producer lives in ``lean_signature_manifest``.  This
module owns only the schema and post-acquisition validation of Lean-emitted JSON
rows.  It never reads or parses Lean source, invokes Lean, discovers a
declaration, or decides semantic materiality.  Producers and every accepting
consumer therefore share one fail-closed transport validator without making
the producer module part of the consumer dependency graph.
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any


TRANSPARENT_PAPER_SPEC_DISPLAY_SENTINEL = "LEAN_TRANSPARENT_PAPER_SPEC_DISPLAY:"
TRANSPARENT_PAPER_SPEC_DISPLAY_SCHEMA = 2
TRANSPARENT_PAPER_DECLARATION_DISPLAY_SENTINEL = (
    "LEAN_TRANSPARENT_PAPER_DECLARATION_DISPLAY:"
)
TRANSPARENT_PAPER_DECLARATION_DISPLAY_SCHEMA = 2
TRANSPARENT_LIBRARY_DECLARATION_DISPLAY_SENTINEL = (
    "LEAN_TRANSPARENT_LIBRARY_DECLARATION_DISPLAY:"
)
TRANSPARENT_LIBRARY_DECLARATION_DISPLAY_SCHEMA = 3


def _requested_names(values: Iterable[str]) -> list[str]:
    return sorted({str(value).strip() for value in values if str(value).strip()})


def _normalized_declaration_names(value: object) -> tuple[str, ...] | None:
    if not isinstance(value, list) or any(
        not isinstance(item, str) or not item.strip() for item in value
    ):
        return None
    normalized = tuple(item.strip() for item in value)
    return normalized if list(normalized) == sorted(set(normalized)) else None


def lean_source_range_selector(content: bytes, raw_range: object) -> dict[str, Any] | None:
    """Translate compiler character coordinates to an exact raw byte selector.

    Lean reports source columns as Unicode character offsets rather than UTF-8
    byte offsets.  This transport helper validates and applies that coordinate;
    it performs no declaration parsing or range discovery.
    """

    if not isinstance(raw_range, Mapping) or set(raw_range) != {
        "line_start",
        "column_start",
        "line_end",
        "column_end",
    }:
        return None
    values = tuple(
        raw_range[field]
        for field in ("line_start", "column_start", "line_end", "column_end")
    )
    if any(not isinstance(value, int) or isinstance(value, bool) for value in values):
        return None
    line_start, column_start, line_end, column_end = values
    try:
        lines = content.decode("utf-8").split("\n")
    except UnicodeDecodeError:
        return None
    if not (
        1 <= line_start <= line_end <= len(lines)
        and column_start >= 0
        and column_end >= 0
    ):
        return None
    if column_start > len(lines[line_start - 1]) or column_end > len(lines[line_end - 1]):
        return None
    start = sum(len(line.encode("utf-8")) + 1 for line in lines[:line_start - 1])
    start += len(lines[line_start - 1][:column_start].encode("utf-8"))
    end = sum(len(line.encode("utf-8")) + 1 for line in lines[:line_end - 1])
    end += len(lines[line_end - 1][:column_end].encode("utf-8"))
    if not 0 <= start < end <= len(content):
        return None
    return {"kind": "byte_span", "start_byte": start, "end_byte_exclusive": end,
            "span_sha256": hashlib.sha256(content[start:end]).hexdigest()}


def lean_source_range_text(content: bytes, raw_range: object) -> str | None:
    """Preserve the existing normalized display using the shared raw selector."""
    selector = lean_source_range_selector(content, raw_range)
    if selector is None:
        return None
    text = content[selector["start_byte"]:selector["end_byte_exclusive"]].decode("utf-8").strip()
    return text or None


def _proof_material_json_sha256(value: object) -> str:
    return hashlib.sha256(json.dumps(value, ensure_ascii=False, sort_keys=True,
                                    separators=(",", ":")).encode("utf-8")).hexdigest()


def _proof_material_expression_constants(value: object, params: int) -> set[str] | None:
    """Check native expression transport; never interpret Lean display text."""
    if not isinstance(value, Mapping) or set(value) != {"root", "nodes"}:
        return None
    nodes, root = value["nodes"], value["root"]
    if not isinstance(nodes, list) or not nodes or type(root) is not int or root != len(nodes) - 1:
        return None

    def level_valid(level: object) -> bool:
        if not isinstance(level, Mapping):
            return False
        tag = level.get("tag")
        if not isinstance(tag, str):
            return False
        if tag == "zero":
            return set(level) == {"tag"}
        if tag == "param":
            index = level.get("index")
            return (set(level) == {"tag", "index"} and isinstance(index, str)
                    and index.isascii() and index.isdigit() and 0 <= int(index) < params)
        if tag == "succ":
            return set(level) == {"tag", "of"} and level_valid(level["of"])
        if tag in {"max", "imax"}:
            return (set(level) == {"tag", "left", "right"}
                    and level_valid(level["left"]) and level_valid(level["right"]))
        return False

    fields = {"bvar": {"index"}, "sort": {"level"}, "const": {"declaration", "levels"},
              "app": {"function", "argument"}, "lambda": {"domain", "body", "binder_info"},
              "forall": {"domain", "body", "binder_info"},
              "let": {"type", "value", "body", "nondependent"},
              "nat_literal": {"value"}, "string_literal": {"value"},
              "projection": {"structure", "index", "value"}}
    child_fields = {"app": ("function", "argument"), "lambda": ("domain", "body"),
                    "forall": ("domain", "body"), "let": ("type", "value", "body"),
                    "projection": ("value",)}
    constants: set[str] = set()
    children: list[tuple[int, ...]] = []
    required_depth: list[int] = []
    for index, node in enumerate(nodes):
        if not isinstance(node, Mapping) or not isinstance(node.get("tag"), str) or node["tag"] not in fields:
            return None
        tag = node["tag"]
        if set(node) != fields[tag] | {"tag"}:
            return None
        refs = tuple(node[key] for key in child_fields.get(tag, ()))
        if any(type(ref) is not int or not 0 <= ref < index for ref in refs):
            return None
        children.append(refs)
        if tag in {"bvar", "projection"} and (type(node["index"]) is not int or node["index"] < 0):
            return None
        if tag == "sort" and not level_valid(node["level"]):
            return None
        if tag == "const":
            if (not isinstance(node["declaration"], str) or not node["declaration"]
                    or not isinstance(node["levels"], list) or not all(map(level_valid, node["levels"]))):
                return None
            constants.add(node["declaration"])
        if tag == "projection":
            if not isinstance(node["structure"], str) or not node["structure"]:
                return None
            constants.add(node["structure"])
        if tag in {"lambda", "forall"} and (not isinstance(node["binder_info"], str) or node["binder_info"] not in {
                "explicit", "implicit", "strictImplicit", "instImplicit"}):
            return None
        if tag == "let" and type(node["nondependent"]) is not bool:
            return None
        if tag in {"nat_literal", "string_literal"} and not isinstance(node["value"], str):
            return None
        if tag == "nat_literal" and not (node["value"].isascii() and node["value"].isdigit()):
            return None
        if tag == "bvar":
            depth = node["index"] + 1
        elif tag in {"lambda", "forall"}:
            depth = max(required_depth[node["domain"]], required_depth[node["body"]] - 1)
        elif tag == "let":
            depth = max(required_depth[node["type"]], required_depth[node["value"]],
                        required_depth[node["body"]] - 1)
        else:
            depth = max((required_depth[ref] for ref in refs), default=0)
        required_depth.append(max(0, depth))
    reached, pending = set(), [root]
    while pending:
        index = pending.pop()
        if index not in reached:
            reached.add(index)
            pending.extend(children[index])
    return constants if len(reached) == len(nodes) and required_depth[root] == 0 else None


def _proof_material_kernel_dependencies(
    value: object, params: int, kind: str, declaration: str,
) -> set[tuple[str, str]] | None:
    """Validate ConstantInfo transport and derive its exact dependency roles."""
    fields = {
        "definition": {"reducibility_hints", "safety"}, "theorem": set(),
        "opaque": {"is_unsafe"},
        "inductive": {"num_params", "num_indices", "mutual_inductives", "constructors",
                      "num_nested", "is_recursive", "is_unsafe", "is_reflexive"},
        "constructor": {"inductive", "index", "num_params", "num_fields", "is_unsafe"},
        "recursor": {"mutual_inductives", "num_params", "num_indices", "num_motives",
                     "num_minors", "rules", "supports_k", "is_unsafe"},
        "quotient": {"quotient_kind"},
    }
    if not isinstance(value, Mapping) or set(value) != fields[kind] | {"kind"} or value["kind"] != kind:
        return None
    for key, item in value.items():
        if key.startswith("num_") or key == "index":
            if type(item) is not int or item < 0:
                return None
        elif key.startswith("is_") or key == "supports_k":
            if type(item) is not bool or (key == "is_unsafe" and item):
                return None
        elif key in {"mutual_inductives", "constructors"}:
            if (not isinstance(item, list) or any(not isinstance(n, str) or not n for n in item)
                    or len(item) != len(set(item)) or (key == "mutual_inductives" and not item)):
                return None
    dependencies: set[tuple[str, str]] = set()
    if kind == "definition":
        hints = value["reducibility_hints"]
        if not isinstance(hints, Mapping) or not isinstance(hints.get("tag"), str):
            return None
        if hints["tag"] == "regular":
            if set(hints) != {"tag", "height"} or type(hints["height"]) is not int or not 0 <= hints["height"] < 2**32:
                return None
        elif hints["tag"] not in {"opaque", "abbrev"} or set(hints) != {"tag"}:
            return None
        if value["safety"] != "safe":
            return None
    elif kind == "inductive":
        if declaration not in value["mutual_inductives"]:
            return None
        dependencies |= {("inductive_mutual_member", n) for n in value["mutual_inductives"]}
        dependencies |= {("inductive_owns_constructor", n) for n in value["constructors"]}
    elif kind == "constructor":
        if not isinstance(value["inductive"], str) or not value["inductive"]:
            return None
        dependencies.add(("constructor_of_inductive", value["inductive"]))
    elif kind == "recursor":
        if not isinstance(value["rules"], list):
            return None
        dependencies |= {("recursor_mutual_member", n) for n in value["mutual_inductives"]}
        constructors = set()
        for rule in value["rules"]:
            if (not isinstance(rule, Mapping) or set(rule) != {"constructor", "num_fields", "rhs_expression"}
                    or not isinstance(rule["constructor"], str) or not rule["constructor"]
                    or rule["constructor"] in constructors or type(rule["num_fields"]) is not int
                    or rule["num_fields"] < 0):
                return None
            constants = _proof_material_expression_constants(rule["rhs_expression"], params)
            if constants is None:
                return None
            constructors.add(rule["constructor"])
            dependencies.add(("recursor_rule_constructor", rule["constructor"]))
            dependencies |= {("recursor_rule_uses_constant", n) for n in constants}
    elif kind == "quotient":
        if value["quotient_kind"] not in ("type", "constructor", "lift", "induction"):
            return None
    return dependencies


def project_lean_proof_material_section(
    value: object, requested_roots: Iterable[str], *, workspace_modules: Iterable[str],
    foundation_registry_sha256: str, foundation_modules: Iterable[str],
) -> dict[str, dict[str, Any]] | None:
    """Validate exact native argument preimages and their reached graph.

    This authenticates transport consistency, not issuance or source/Lean proof
    similarity. Imported terminal artifacts and readable source selectors still
    need the frozen-input owner; retained receipt bytes are not current review.
    """
    if (not isinstance(value, Mapping) or set(value) != {"schema", "items", "errors"}
            or value["schema"] != "1" or not isinstance(value["items"], list)
            or not isinstance(value["errors"], list)):
        return None
    parsed, failed = {}, set()
    workspace = sorted(set(workspace_modules))
    for error in value["errors"]:
        if (not isinstance(error, Mapping) or set(error) != {"declaration", "message"}
                or not isinstance(error["declaration"], str) or not error["declaration"]
                or not isinstance(error["message"], str) or not error["message"]
                or error["declaration"] in failed):
            return None
        failed.add(error["declaration"])
    for row in value["items"]:
        if not isinstance(row, Mapping) or set(row) != {"declaration", "material"}:
            return None
        root, material = row["declaration"], row["material"]
        if (not isinstance(root, str) or not root or root in parsed or root in failed
                or not isinstance(material, Mapping) or set(material) != {
                    "schema", "root", "native_dependency_walk_complete", "workspace_modules",
                    "foundation_registry_sha256", "nodes", "edges", "foundation_terminals", "closure_sha256"}
                or material["schema"] != "1" or material["root"] != root
                or material["native_dependency_walk_complete"] is not True
                or material["workspace_modules"] != workspace
                or material["foundation_registry_sha256"] != foundation_registry_sha256
                or material["closure_sha256"] != _proof_material_json_sha256(
                    {k: v for k, v in material.items() if k != "closure_sha256"})
                or not all(isinstance(material[k], list) for k in ("nodes", "edges", "foundation_terminals"))):
            return None
        declarations, terminals = {}, set()
        expected_edges = {}
        for item in material["nodes"]:
            if not isinstance(item, Mapping) or set(item) != {"declaration", "source", "expression"}:
                return None
            name, source, expression = item["declaration"], item["source"], item["expression"]
            if (not isinstance(name, str) or not name or name in declarations
                    or not isinstance(source, Mapping) or set(source) != {
                        "module", "source_range", "review_owner_declaration", "owner_module",
                        "owner_source_range", "generated_from_owner", "declaration_kind"}
                    or source["module"] not in workspace
                    or not isinstance(source["review_owner_declaration"], str) or not source["review_owner_declaration"]
                    or source["owner_module"] not in workspace
                    or type(source["generated_from_owner"]) is not bool
                    or source["generated_from_owner"] != (name != source["review_owner_declaration"])
                    or not isinstance(source["declaration_kind"], str)
                    or source["declaration_kind"] not in {"definition", "theorem", "opaque", "inductive", "constructor", "recursor", "quotient"}
                    or not isinstance(expression, Mapping) or set(expression) != {
                        "schema", "expression_encoding", "declaration", "universe_parameter_count",
                        "type_expression", "value_expression", "type_sha256", "value_sha256",
                        "kernel_metadata", "kernel_metadata_sha256"}
                    or expression["schema"] != "1" or expression["expression_encoding"] != "lean_expr_dag_v1"
                    or expression["declaration"] != name or type(expression["universe_parameter_count"]) is not int
                    or expression["universe_parameter_count"] < 0):
                return None
            for raw_range in (source["source_range"], source["owner_source_range"]):
                if raw_range is not None and (not isinstance(raw_range, Mapping)
                        or set(raw_range) != {"line_start", "column_start", "line_end", "column_end"}
                        or any(type(v) is not int for v in raw_range.values())
                        or not 1 <= raw_range["line_start"] <= raw_range["line_end"]
                        or min(raw_range["column_start"], raw_range["column_end"]) < 0
                        or (raw_range["line_start"] == raw_range["line_end"]
                            and raw_range["column_end"] < raw_range["column_start"])):
                    return None
            params = expression["universe_parameter_count"]
            constants = _proof_material_expression_constants(expression["type_expression"], params)
            if constants is None or expression["type_sha256"] != _proof_material_json_sha256(expression["type_expression"]):
                return None
            expected = _proof_material_kernel_dependencies(
                expression["kernel_metadata"], params, source["declaration_kind"], name)
            if expected is None or expression["kernel_metadata_sha256"] != _proof_material_json_sha256(expression["kernel_metadata"]):
                return None
            expected |= {("type_uses_constant", n) for n in constants}
            argument = expression["value_expression"]
            if argument is None:
                if expression["value_sha256"] is not None or source["declaration_kind"] in {"definition", "theorem", "opaque"}:
                    return None
            else:
                if source["declaration_kind"] not in {"definition", "theorem", "opaque"}:
                    return None
                argument_constants = _proof_material_expression_constants(argument, params)
                if (argument_constants is None or expression["value_sha256"] != _proof_material_json_sha256(argument)):
                    return None
                role = {"definition": "value_uses_constant", "theorem": "proof_uses_constant",
                        "opaque": "opaque_value_uses_constant"}[source["declaration_kind"]]
                expected |= {(role, n) for n in argument_constants}
            declarations[name] = item
            expected_edges[name] = expected
        if root not in declarations or declarations[root]["expression"]["value_expression"] is None:
            return None
        if list(declarations) != sorted(declarations):
            return None
        for name, item in declarations.items():
            metadata = item["expression"]["kernel_metadata"]
            if metadata["kind"] == "constructor" and metadata["inductive"] in declarations:
                parent = declarations[metadata["inductive"]]["expression"]["kernel_metadata"]
                if (parent["kind"] != "inductive" or metadata["index"] >= len(parent["constructors"])
                        or parent["constructors"][metadata["index"]] != name
                        or metadata["num_params"] != parent["num_params"]):
                    return None
            elif metadata["kind"] == "inductive":
                for index, constructor in enumerate(metadata["constructors"]):
                    if constructor in declarations:
                        child = declarations[constructor]["expression"]["kernel_metadata"]
                        if (child["kind"] != "constructor" or child["inductive"] != name
                                or child["index"] != index or child["num_params"] != metadata["num_params"]):
                            return None
            elif metadata["kind"] == "recursor":
                for rule in metadata["rules"]:
                    if rule["constructor"] in declarations:
                        constructor = declarations[rule["constructor"]]["expression"]["kernel_metadata"]
                        if (constructor["kind"] != "constructor" or rule["num_fields"] != constructor["num_fields"]
                                or constructor["inductive"] not in metadata["mutual_inductives"]):
                            return None
        for terminal in material["foundation_terminals"]:
            if (not isinstance(terminal, Mapping) or set(terminal) != {"declaration", "module", "foundation_root"}
                    or not all(isinstance(v, str) and v for v in terminal.values())
                    or terminal["declaration"] in terminals or terminal["declaration"] in declarations
                    or terminal["foundation_root"] not in foundation_modules
                    or not (terminal["module"] == terminal["foundation_root"]
                            or terminal["module"].startswith(terminal["foundation_root"] + "."))):
                return None
            terminals.add(terminal["declaration"])
        if [t["declaration"] for t in material["foundation_terminals"]] != sorted(terminals):
            return None
        actual_constants = {name: set() for name in declarations}
        actual_edges = {name: set() for name in declarations}
        edge_keys = set()
        for edge in material["edges"]:
            if (not isinstance(edge, Mapping) or set(edge) != {"from", "role", "to"}
                    or not all(isinstance(v, str) and v for v in edge.values())
                    or edge["from"] not in declarations or edge["to"] not in declarations.keys() | terminals
                    or (edge["from"], edge["role"], edge["to"]) in edge_keys):
                return None
            edge_keys.add((edge["from"], edge["role"], edge["to"]))
            actual_edges[edge["from"]].add((edge["role"], edge["to"]))
            actual_constants[edge["from"]].add(edge["to"])
        if expected_edges != actual_edges:
            return None
        reached, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name not in reached:
                reached.add(name)
                pending.extend(actual_constants.get(name, ()))
        if reached != declarations.keys() | terminals:
            return None
        parsed[root] = dict(material)
    return parsed if sorted(parsed.keys() | failed) == _requested_names(requested_roots) else None


def project_transparent_paper_spec_display_section(
    payload: object,
    requested_specifications: Iterable[str],
) -> dict[str, dict[str, Any]]:
    """Validate one decoded Lean transparent-Spec display section."""

    requested = _requested_names(requested_specifications)
    if not isinstance(payload, Mapping) or set(payload) != {"schema", "items"}:
        return {}
    if payload.get("schema") != str(TRANSPARENT_PAPER_SPEC_DISPLAY_SCHEMA):
        return {}
    raw_items = payload.get("items")
    if not isinstance(raw_items, list) or len(raw_items) != len(requested):
        return {}
    parsed: dict[str, dict[str, Any]] = {}
    for raw in raw_items:
        if not isinstance(raw, Mapping) or set(raw) != {
            "specification",
            "complete",
            "expansion_count",
            "expanded_declarations",
            "prerequisite_declarations",
            "library_declarations",
            "erased_proof_declarations",
            "blocked_declarations",
            "display",
        }:
            return {}
        specification = str(raw.get("specification") or "").strip()
        complete = raw.get("complete")
        expansion_count = raw.get("expansion_count")
        expanded = raw.get("expanded_declarations")
        prerequisites = raw.get("prerequisite_declarations")
        libraries = raw.get("library_declarations")
        erased_proofs = _normalized_declaration_names(
            raw.get("erased_proof_declarations")
        )
        blocked = raw.get("blocked_declarations")
        display = raw.get("display")
        if (
            not specification
            or specification in parsed
            or complete is not True
            or not isinstance(expansion_count, str)
            or not expansion_count.isdigit()
            or not isinstance(expanded, list)
            or not isinstance(prerequisites, list)
            or not isinstance(libraries, list)
            or erased_proofs is None
            or not isinstance(blocked, list)
            or blocked
            or not isinstance(display, str)
            or not display.strip()
            or any(
                not isinstance(value, str) or not value.strip()
                for value in expanded
            )
            or any(
                not isinstance(value, str) or not value.strip()
                for value in prerequisites
            )
            or any(
                not isinstance(value, str) or not value.strip()
                for value in libraries
            )
        ):
            return {}
        normalized_expanded = [str(value).strip() for value in expanded]
        normalized_prerequisites = [str(value).strip() for value in prerequisites]
        normalized_libraries = [str(value).strip() for value in libraries]
        if (
            normalized_expanded != sorted(set(normalized_expanded))
            or normalized_prerequisites != sorted(set(normalized_prerequisites))
            or normalized_libraries != sorted(set(normalized_libraries))
        ):
            return {}
        parsed[specification] = {
            "display": display,
            "display_sha256": hashlib.sha256(display.encode("utf-8")).hexdigest(),
            "expansion_count": int(expansion_count),
            "expanded_declarations": tuple(normalized_expanded),
            "prerequisite_declarations": tuple(normalized_prerequisites),
            "library_declarations": tuple(normalized_libraries),
            "erased_proof_declarations": erased_proofs,
        }
    return parsed if sorted(parsed) == requested else {}


def project_transparent_paper_declaration_display_section(
    payload: object,
    requested_declarations: Iterable[str],
) -> dict[str, dict[str, Any]]:
    """Validate one decoded Lean paper-prerequisite display section."""

    requested = _requested_names(requested_declarations)
    if not isinstance(payload, Mapping) or set(payload) != {"schema", "items"}:
        return {}
    if payload.get("schema") != str(TRANSPARENT_PAPER_DECLARATION_DISPLAY_SCHEMA):
        return {}
    raw_items = payload.get("items")
    if not isinstance(raw_items, list) or len(raw_items) < len(requested):
        return {}
    parsed: dict[str, dict[str, Any]] = {}
    allowed_kinds = {"definition", "opaque_definition", "non_definition"}
    for raw in raw_items:
        if not isinstance(raw, Mapping) or set(raw) != {
            "declaration",
            "declaration_kind",
            "root_expanded",
            "direct_paper_declarations",
            "direct_library_declarations",
            "erased_proof_declarations",
            "display",
        }:
            return {}
        declaration = str(raw.get("declaration") or "").strip()
        kind = str(raw.get("declaration_kind") or "").strip()
        root_expanded = raw.get("root_expanded")
        paper_dependencies = raw.get("direct_paper_declarations")
        library_dependencies = raw.get("direct_library_declarations")
        erased_proofs = _normalized_declaration_names(
            raw.get("erased_proof_declarations")
        )
        display = raw.get("display")
        if (
            not declaration
            or declaration in parsed
            or kind not in allowed_kinds
            or not isinstance(root_expanded, bool)
            or (kind == "definition") != root_expanded
            or not isinstance(paper_dependencies, list)
            or not isinstance(library_dependencies, list)
            or erased_proofs is None
            or not isinstance(display, str)
            or not display.strip()
        ):
            return {}
        normalized_paper = [str(value).strip() for value in paper_dependencies]
        normalized_library = [str(value).strip() for value in library_dependencies]
        if (
            any(
                not isinstance(value, str) or not value.strip()
                for value in paper_dependencies
            )
            or normalized_paper != sorted(set(normalized_paper))
            or declaration in normalized_paper
            or any(
                not isinstance(value, str) or not value.strip()
                for value in library_dependencies
            )
            or normalized_library != sorted(set(normalized_library))
        ):
            return {}
        parsed[declaration] = {
            "display": display,
            "display_sha256": hashlib.sha256(display.encode("utf-8")).hexdigest(),
            "declaration_kind": kind,
            "root_expanded": root_expanded,
            "direct_paper_declarations": tuple(normalized_paper),
            "direct_library_declarations": tuple(normalized_library),
            "erased_proof_declarations": erased_proofs,
        }
    return parsed if set(requested).issubset(parsed) else {}


def project_transparent_library_declaration_display_section(
    payload: object,
    requested_declarations: Iterable[str],
) -> dict[str, dict[str, Any]]:
    """Validate one decoded Lean reusable-prerequisite display section."""

    requested = _requested_names(requested_declarations)
    if not isinstance(payload, Mapping) or set(payload) != {"schema", "items"}:
        return {}
    if payload.get("schema") != str(TRANSPARENT_LIBRARY_DECLARATION_DISPLAY_SCHEMA):
        return {}
    raw_items = payload.get("items")
    if not isinstance(raw_items, list) or len(raw_items) < len(requested):
        return {}
    parsed: dict[str, dict[str, Any]] = {}
    allowed_kinds = {"definition", "opaque_definition", "non_definition"}
    for raw in raw_items:
        if not isinstance(raw, Mapping) or set(raw) != {
            "declaration",
            "review_owner_declaration",
            "source_module",
            "source_line_start",
            "source_column_start",
            "source_line_end",
            "source_column_end",
            "declaration_kind",
            "root_expanded",
            "direct_library_declarations",
            "erased_proof_declarations",
            "display",
        }:
            return {}
        declaration = str(raw.get("declaration") or "").strip()
        review_owner = str(raw.get("review_owner_declaration") or "").strip()
        source_module = str(raw.get("source_module") or "").strip()
        source_line_start = raw.get("source_line_start")
        source_column_start = raw.get("source_column_start")
        source_line_end = raw.get("source_line_end")
        source_column_end = raw.get("source_column_end")
        kind = str(raw.get("declaration_kind") or "").strip()
        root_expanded = raw.get("root_expanded")
        dependencies = raw.get("direct_library_declarations")
        erased_proofs = _normalized_declaration_names(
            raw.get("erased_proof_declarations")
        )
        display = raw.get("display")
        if (
            not declaration
            or review_owner != declaration
            or not source_module
            or not isinstance(source_line_start, int)
            or not isinstance(source_column_start, int)
            or not isinstance(source_line_end, int)
            or not isinstance(source_column_end, int)
            or source_line_start <= 0
            or source_column_start < 0
            or source_line_end < source_line_start
            or source_column_end < 0
            or declaration in parsed
            or kind not in allowed_kinds
            or not isinstance(root_expanded, bool)
            or (kind == "definition") != root_expanded
            or not isinstance(dependencies, list)
            or erased_proofs is None
            or not isinstance(display, str)
            or not display.strip()
        ):
            return {}
        normalized_dependencies = [str(value).strip() for value in dependencies]
        if (
            any(
                not isinstance(value, str)
                or not value.strip()
                or value.strip() == declaration
                for value in dependencies
            )
            or normalized_dependencies != sorted(set(normalized_dependencies))
        ):
            return {}
        parsed[declaration] = {
            "display": display,
            "display_sha256": hashlib.sha256(display.encode("utf-8")).hexdigest(),
            "declaration_kind": kind,
            "root_expanded": root_expanded,
            "review_owner_declaration": review_owner,
            "source_module": source_module,
            "source_line_start": source_line_start,
            "source_column_start": source_column_start,
            "source_line_end": source_line_end,
            "source_column_end": source_column_end,
            "direct_library_declarations": tuple(normalized_dependencies),
            "erased_proof_declarations": erased_proofs,
        }
    return parsed if set(requested).issubset(parsed) else {}


@dataclass(frozen=True)
class LeanSemanticReviewDisplaySurface:
    """One exact projection of the three Lean-owned review-display sections."""

    specifications: Mapping[str, Mapping[str, Any]]
    paper_declarations: Mapping[str, Mapping[str, Any]]
    library_declarations: Mapping[str, Mapping[str, Any]]


def semantic_review_display_surface_from_inventory(
    payload: object,
    *,
    expected_specifications: Iterable[str],
    expected_paper_declarations: Iterable[str],
    expected_library_declarations: Iterable[str],
) -> LeanSemanticReviewDisplaySurface:
    """Validate and project one exact Lean-owned semantic review surface."""

    if not isinstance(payload, Mapping):
        raise ValueError("Lean declaration inventory is malformed")
    expectations = {
        "transparent_spec_displays": tuple(
            _requested_names(expected_specifications)
        ),
        "paper_prerequisite_displays": tuple(
            _requested_names(expected_paper_declarations)
        ),
        "library_prerequisite_displays": tuple(
            _requested_names(expected_library_declarations)
        ),
    }
    projectors = {
        "transparent_spec_displays": project_transparent_paper_spec_display_section,
        "paper_prerequisite_displays": (
            project_transparent_paper_declaration_display_section
        ),
        "library_prerequisite_displays": (
            project_transparent_library_declaration_display_section
        ),
    }
    schemas = {
        "transparent_spec_displays": str(TRANSPARENT_PAPER_SPEC_DISPLAY_SCHEMA),
        "paper_prerequisite_displays": str(
            TRANSPARENT_PAPER_DECLARATION_DISPLAY_SCHEMA
        ),
        "library_prerequisite_displays": str(
            TRANSPARENT_LIBRARY_DECLARATION_DISPLAY_SCHEMA
        ),
    }
    projected: dict[str, Mapping[str, Mapping[str, Any]]] = {}
    for section_name, expected in expectations.items():
        section = payload.get(section_name)
        rows = section.get("items") if isinstance(section, Mapping) else None
        if (
            not isinstance(section, Mapping)
            or set(section) != {"schema", "items"}
            or section.get("schema") != schemas[section_name]
            or not isinstance(rows, list)
            or len(rows) != len(expected)
        ):
            raise ValueError(
                f"Lean declaration inventory has malformed {section_name}"
            )
        parsed = projectors[section_name](section, expected)
        if set(parsed) != set(expected):
            raise ValueError(
                f"Lean declaration inventory {section_name} differs from "
                "the selected review surface"
            )
        projected[section_name] = MappingProxyType(parsed)
    return LeanSemanticReviewDisplaySurface(
        specifications=projected["transparent_spec_displays"],
        paper_declarations=projected["paper_prerequisite_displays"],
        library_declarations=projected["library_prerequisite_displays"],
    )


def lean_owned_semantic_review_display_surface_from_inventory(
    payload: object,
    *,
    expected_specifications: Iterable[str],
) -> LeanSemanticReviewDisplaySurface:
    """Project the complete prerequisite denominator named by Lean itself.

    Result specifications remain fixed by the typed paper source routes.
    Paper-local and reusable prerequisite declarations are outputs of Lean's
    elaborated dependency graph.  Derive those two exact name sets only from
    the corresponding typed inventory sections, then pass them through the
    ordinary strict transport validator.  Missing, extra, blank, duplicate,
    or malformed rows therefore still fail closed; Python does not rediscover
    declarations from source text, ledger keys, or namespaces.
    """

    if not isinstance(payload, Mapping):
        raise ValueError("Lean declaration inventory is malformed")

    def declarations(section_name: str) -> tuple[str, ...]:
        section = payload.get(section_name)
        rows = section.get("items") if isinstance(section, Mapping) else None
        if not isinstance(rows, list):
            raise ValueError(
                f"Lean declaration inventory has malformed {section_name}"
            )
        return tuple(
            sorted(
                str(row.get("declaration") or "").strip()
                for row in rows
                if isinstance(row, Mapping)
                and str(row.get("declaration") or "").strip()
            )
        )

    return semantic_review_display_surface_from_inventory(
        payload,
        expected_specifications=expected_specifications,
        expected_paper_declarations=declarations("paper_prerequisite_displays"),
        expected_library_declarations=declarations(
            "library_prerequisite_displays"
        ),
    )

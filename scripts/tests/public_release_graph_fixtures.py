"""Build a synthetic schema-2 graph for release transport guard tests."""

from dataclasses import replace

from scripts.accepted_obligation_graph import build_accepted_obligation_graph
from scripts.obligation_evidence_graph import build_evidence_leaf, build_obligation_graph
from scripts.obligation_paper_index import build_paper_obligation_index_from_preflight
from scripts.tests import test_accepted_obligation_graph, test_obligation_paper_index


def accepted_graph_pack(paper: str, closure_digest: str):
    """Use the real acceptance owner, with synthetic inputs and no proof claim."""
    fixture = test_obligation_paper_index.PaperObligationIndexTests()
    original = fixture.complete_graph()
    old_build = next(leaf for leaf in original.leaves.values() if leaf.kind.value == "build")
    payload = old_build.semantic_payload
    build = build_evidence_leaf(
        contract_sha256=old_build.contract_sha256,
        target_declaration_sha256s=payload["target_declaration_sha256s"],
        build_command_sha256=payload["build_command_sha256"],
        toolchain_sha256=payload["toolchain_sha256"],
        lean_import_closure_sha256=closure_digest,
    )
    semantic = build_obligation_graph(
        [leaf for leaf in original.leaves.values() if leaf != old_build] + [build],
        root_leaf_sha256s=[build.leaf_sha256 if digest == old_build.leaf_sha256 else digest
                           for digest in original.root_leaf_sha256s],
    )
    preflight = replace(fixture.preflight(), paper=paper)
    index = build_paper_obligation_index_from_preflight(
        semantic, preflight, complete_paper_surface=True,
        route_leaf_sha256s_by_source_item=fixture.route_bindings(semantic),
    )
    credential = build_accepted_obligation_graph(
        semantic, index, preflight=preflight,
        strict_closeout_authority=test_accepted_obligation_graph.current_strict_authority(paper),
        final_holistic_audit_surface_sha256="6" * 64,
        source_assurance_sha256="7" * 64,
    )
    graph = credential.accepted_graph
    return graph, {
        "schema": 1, "paper": paper, "accepted_graph": graph.projection(),
        "leaves": {digest: graph.leaves[digest].projection()
                   for digest in graph.topological_leaf_sha256s},
        "paper_index": credential.paper_index.projection(),
    }

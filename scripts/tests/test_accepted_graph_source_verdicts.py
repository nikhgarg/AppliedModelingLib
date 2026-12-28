from __future__ import annotations

import unittest

from scripts.accepted_obligation_graph import (
    AcceptedObligationGraphError, build_accepted_obligation_graph, validate_accepted_obligation_graph,
)
from scripts.obligation_evidence_graph import (
    build_obligation_graph, paper_closure_leaf, source_lean_judgment_leaf,
)
from scripts.obligation_paper_bundle import paper_obligation_terminal_verification_sha256
from scripts.obligation_paper_index import build_paper_obligation_index_from_preflight
from scripts.tests.test_accepted_obligation_graph import current_strict_authority
from scripts.tests import test_obligation_paper_index as fixtures

sha = fixtures.sha


class AcceptedGraphSourceVerdictsTests(unittest.TestCase):
    def material(self, verdict, *, prerequisite):
        fixture = fixtures.PaperObligationIndexTests()
        graph = fixture.complete_graph_with_prerequisite() if prerequisite else fixture.complete_graph()
        kind = "semantic_prerequisite" if prerequisite else "spec_proposition"
        old = next(leaf for leaf in graph.leaves.values()
                   if leaf.kind.value == "source_lean_judgment"
                   and graph.leaves[leaf.semantic_payload["lean_declaration_sha256"]]
                       .semantic_payload["semantic_target_kind"] == kind)
        new = source_lean_judgment_leaf(contract_sha256=old.contract_sha256,
                                      **{**dict(old.semantic_payload), "verdict": verdict})
        graph = build_obligation_graph(
            [new if leaf.leaf_sha256 == old.leaf_sha256 else leaf for leaf in graph.leaves.values()],
            root_leaf_sha256s=[new.leaf_sha256 if digest == old.leaf_sha256 else digest
                              for digest in graph.root_leaf_sha256s],
        )
        preflight = fixture.preflight(include_prerequisite=prerequisite)
        index = build_paper_obligation_index_from_preflight(
            graph, preflight, complete_paper_surface=True,
            route_leaf_sha256s_by_source_item=fixture.route_bindings(graph),
            prerequisite_leaf_sha256s_by_declaration=fixture.prerequisite_bindings(graph) if prerequisite else {},
        )
        return graph, index, preflight

    def accept(self, graph, index, preflight):
        return build_accepted_obligation_graph(
            graph, index, preflight=preflight, strict_closeout_authority=current_strict_authority(),
            final_holistic_audit_surface_sha256=sha("6"), source_assurance_sha256=sha("7"),
        )

    def test_direct_and_prerequisite_positive_verdicts_remain_accepted(self):
        for prerequisite in (False, True):
            for verdict in ("matches", "matches_approved_corrected_target"):
                with self.subTest(prerequisite=prerequisite, verdict=verdict):
                    accepted = self.accept(*self.material(verdict, prerequisite=prerequisite))
                    self.assertTrue(accepted.accepted_graph.projection()["acceptance_credential"])

    def test_adverse_required_verdicts_cannot_acquire_or_replay_acceptance(self):
        for prerequisite in (False, True):
            base = self.accept(*self.material("matches", prerequisite=prerequisite))
            for verdict in ("does_not_match", "uncertain"):
                with self.subTest(prerequisite=prerequisite, verdict=verdict):
                    graph, index, preflight = self.material(verdict, prerequisite=prerequisite)
                    # Ordinary evidence/integrity graphs still preserve adverse findings.
                    self.assertFalse(graph.projection()["acceptance_credential"])
                    with self.subTest(boundary="builder"), self.assertRaisesRegex(AcceptedObligationGraphError, "nonpositive"):
                        self.accept(graph, index, preflight)
                    # Reseal a portable root to test the reader independently of its builder.
                    payload = dict(base.closure_leaf.semantic_payload)
                    payload.update(semantic_graph_sha256=graph.graph_sha256,
                                   paper_index_sha256=index.index_sha256,
                                   semantic_root_leaf_sha256s=graph.root_leaf_sha256s,
                                   terminal_verification_sha256=paper_obligation_terminal_verification_sha256(
                                       index, graph, final_holistic_audit_surface_sha256=sha("6"),
                                       source_assurance_sha256=sha("7")))
                    closure = paper_closure_leaf(contract_sha256=base.closure_leaf.contract_sha256, **payload)
                    serialized = build_obligation_graph([*graph.leaves.values(), closure],
                                                        root_leaf_sha256s=[closure.leaf_sha256])
                    with self.subTest(boundary="reader"), self.assertRaisesRegex(AcceptedObligationGraphError, "nonpositive"):
                        validate_accepted_obligation_graph(serialized, index, preflight=preflight,
                                                          authenticated_authority_sha256s=[sha("4")])

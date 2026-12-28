from __future__ import annotations

from dataclasses import replace
import unittest
import tempfile
from pathlib import Path
from unittest.mock import patch

from scripts.obligation_evidence_issuance import (
    TERMINAL_PAPER_CLOSURE_ASSURANCE_SHA256,
    issue_obligation_evidence_attestation,
)
from scripts import obligation_evidence_store as evidence_store
from scripts.obligation_evidence_store import (
    current_bundle_path,
    load_paper_obligation_bundle,
    store_paper_obligation_bundle,
)
from scripts.obligation_paper_bundle import (
    PaperObligationBundleError,
    build_accepting_paper_obligation_bundle,
    build_paper_obligation_bundle,
    paper_obligation_terminal_verification_sha256,
    validate_paper_obligation_bundle,
)
from scripts.tests.test_obligation_paper_index import PaperObligationIndexTests, sha


class PaperObligationBundleTests(unittest.TestCase):
    def fixture(self):
        graph = PaperObligationIndexTests().complete_graph()
        index, preflight = PaperObligationIndexTests().complete_index(graph)
        authority = sha("4")
        issuances = [
            issue_obligation_evidence_attestation(
                leaf_sha256=leaf.leaf_sha256,
                assurance_contract_sha256=sha("5"),
                authority_sha256=authority,
                evidence_record_sha256=sha("6"),
            )
            for leaf in graph.leaves.values()
        ]
        return graph, index, issuances, preflight

    def test_argument_terminal_binds_every_transition_input_and_preserves_prior_formats(self):
        graph, index, _issuances, _preflight = self.fixture()
        fields = {
            "final_holistic_audit_surface_sha256": sha("6"),
            "source_assurance_sha256": sha("7"),
            "predecessor_accepted_graph_sha256": sha("8"),
            "argument_attachment_sha256s": [sha("9"), sha("a")],
            "argument_transition_authority_sha256": sha("b"),
        }
        terminal = paper_obligation_terminal_verification_sha256(index, graph, **fields)
        reordered = {**fields, "argument_attachment_sha256s": list(reversed(fields["argument_attachment_sha256s"]))}
        self.assertEqual(terminal, paper_obligation_terminal_verification_sha256(index, graph, **reordered))
        for key in fields:
            changed = {**fields, key: [sha("9"), sha("c")] if key == "argument_attachment_sha256s" else sha("c")}
            with self.subTest(key=key):
                self.assertNotEqual(terminal, paper_obligation_terminal_verification_sha256(index, graph, **changed))
        legacy = paper_obligation_terminal_verification_sha256(index, graph)
        strict = paper_obligation_terminal_verification_sha256(index, graph,
            final_holistic_audit_surface_sha256=fields["final_holistic_audit_surface_sha256"],
            source_assurance_sha256=fields["source_assurance_sha256"])
        self.assertEqual(len({terminal, legacy, strict}), 3)
        self.assertEqual(legacy, paper_obligation_terminal_verification_sha256(index, graph,
            predecessor_accepted_graph_sha256=None, argument_attachment_sha256s=None,
            argument_transition_authority_sha256=None))

    def test_argument_terminal_refuses_partial_duplicate_or_empty_selection(self):
        graph, index, _issuances, _preflight = self.fixture()
        fields = {
            "final_holistic_audit_surface_sha256": sha("6"),
            "source_assurance_sha256": sha("7"),
            "predecessor_accepted_graph_sha256": sha("8"),
            "argument_attachment_sha256s": [sha("9")],
            "argument_transition_authority_sha256": sha("a"),
        }
        for key in fields:
            with self.subTest(missing=key), self.assertRaises(PaperObligationBundleError):
                paper_obligation_terminal_verification_sha256(index, graph, **{**fields, key: None})
        for values in ([], [sha("9"), sha("9")], [True], ["not-a-digest"]):
            with self.subTest(attachments=values), self.assertRaises(PaperObligationBundleError):
                paper_obligation_terminal_verification_sha256(index, graph,
                    **{**fields, "argument_attachment_sha256s": values})

    def test_argument_terminal_binds_full_index_while_semantic_identity_allows_navigation(self):
        from scripts.obligation_paper_index import validate_paper_obligation_index

        graph, index, _issuances, preflight = self.fixture()
        renamed = replace(index, route_leaf_sha256s_by_source_item={
            "renamed_" + key: value
            for key, value in index.route_leaf_sha256s_by_source_item.items()
        })
        validated = validate_paper_obligation_index(renamed.projection(), graph=graph,
            preflight=preflight, require_complete=True, require_current_aggregate_identity=False)
        self.assertEqual(validated.index_sha256, index.index_sha256)
        inherited = {"final_holistic_audit_surface_sha256": sha("6"), "source_assurance_sha256": sha("7")}
        self.assertEqual(paper_obligation_terminal_verification_sha256(index, graph, **inherited),
                         paper_obligation_terminal_verification_sha256(validated, graph, **inherited))
        arguments = {"predecessor_accepted_graph_sha256": sha("8"),
                     "argument_attachment_sha256s": [sha("9")],
                     "argument_transition_authority_sha256": sha("a")}
        self.assertNotEqual(paper_obligation_terminal_verification_sha256(index, graph, **inherited, **arguments),
                            paper_obligation_terminal_verification_sha256(validated, graph, **inherited, **arguments))

    def test_complete_bundle_round_trips_exact_selected_issuances(self) -> None:
        graph, index, issuances, preflight = self.fixture()
        bundle = build_paper_obligation_bundle(
            index, graph, issuances, preflight=preflight
        )
        loaded = validate_paper_obligation_bundle(
            bundle.projection(),
            paper_index=index,
            graph=graph,
            issuances={item.issuance_sha256: item for item in issuances},
            preflight=preflight,
        )
        self.assertEqual(loaded, bundle)
        self.assertFalse(loaded.projection()["acceptance_credential"])

    def test_bundle_refuses_unattested_leaf(self) -> None:
        graph, index, issuances, preflight = self.fixture()
        with self.assertRaisesRegex(
            PaperObligationBundleError, "unattested leaves"
        ):
            build_paper_obligation_bundle(
                index, graph, issuances[:-1], preflight=preflight
            )

    def test_accepting_bundle_requires_exact_terminal_issuance_per_leaf(self) -> None:
        graph, index, _issuances, preflight = self.fixture()
        terminal = paper_obligation_terminal_verification_sha256(index, graph)
        issuances = [
            issue_obligation_evidence_attestation(
                leaf_sha256=leaf.leaf_sha256,
                assurance_contract_sha256=TERMINAL_PAPER_CLOSURE_ASSURANCE_SHA256,
                authority_sha256=sha("4"),
                evidence_record_sha256=terminal,
            )
            for leaf in graph.leaves.values()
        ]
        bundle = build_accepting_paper_obligation_bundle(
            index, graph, issuances, preflight=preflight
        )
        self.assertEqual(bundle.schema, 2)
        self.assertTrue(bundle.acceptance_credential)
        self.assertEqual(bundle.terminal_verification_sha256, terminal)
        loaded = validate_paper_obligation_bundle(
            bundle.projection(),
            paper_index=index,
            graph=graph,
            issuances={item.issuance_sha256: item for item in issuances},
            preflight=preflight,
        )
        self.assertEqual(loaded, bundle)

        wrong = [
            issue_obligation_evidence_attestation(
                leaf_sha256=leaf.leaf_sha256,
                assurance_contract_sha256=sha("5"),
                authority_sha256=sha("4"),
                evidence_record_sha256=terminal,
            )
            for leaf in graph.leaves.values()
        ]
        with self.assertRaisesRegex(
            PaperObligationBundleError, "terminal verification issuance"
        ):
            build_accepting_paper_obligation_bundle(
                index, graph, wrong, preflight=preflight
            )

    def test_complete_bundle_store_is_portable_and_round_trips(self) -> None:
        graph, index, issuances, preflight = self.fixture()
        with tempfile.TemporaryDirectory() as first, tempfile.TemporaryDirectory() as second:
            roots = (Path(first), Path(second))
            pointers = []
            for root in roots:
                (root / "papers" / "Fixture").mkdir(parents=True)
                pointers.append(
                    store_paper_obligation_bundle(
                        root,
                        "Fixture",
                        index,
                        graph,
                        issuances,
                        preflight=preflight,
                    )
                )
                loaded = load_paper_obligation_bundle(root, "Fixture")
                self.assertEqual(loaded.graph, graph)
                self.assertEqual(loaded.paper_index, index)
                self.assertEqual(set(loaded.issuances), {
                    item.issuance_sha256 for item in issuances
                })
            self.assertEqual(pointers[0].read_bytes(), pointers[1].read_bytes())
            self.assertNotIn(str(roots[0]).encode(), pointers[0].read_bytes())

    def test_distinct_preflights_keep_both_exact_index_documents(self):
        from dataclasses import replace
        graph, index, iss, preflight = self.fixture()
        # The reviewed leaves stay fixed. Only the inventory projection changed.
        changes = dict(source_inventory_sha256=sha("2"), structural_preflight_sha256=sha("3"))
        revised = replace(index, **changes)
        current = replace(preflight, **changes)
        self.assertEqual(revised.index_sha256, index.index_sha256)
        self.assertNotEqual(revised.projection(), index.projection())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "papers" / "Fixture").mkdir(parents=True)
            store_paper_obligation_bundle(root, "Fixture", index, graph, iss, preflight=preflight)
            prior = load_paper_obligation_bundle(root, "Fixture")
            with self.assertRaises(evidence_store.ObligationEvidenceStoreError):
                store_paper_obligation_bundle(root, "Fixture", revised, graph, iss, preflight=preflight)
            self.assertEqual(prior, load_paper_obligation_bundle(root, "Fixture"))
            store_paper_obligation_bundle(root, "Fixture", revised, graph, iss, preflight=current)
            latest = load_paper_obligation_bundle(root, "Fixture")
            self.assertEqual(latest.paper_index, revised)
            self.assertFalse(latest.bundle.acceptance_credential)
            self.assertEqual(latest.bundle.paper_index_sha256, prior.bundle.paper_index_sha256)
            self.assertNotEqual(latest.bundle.bundle_sha256, prior.bundle.bundle_sha256)
            self.assertEqual(prior, load_paper_obligation_bundle(
                root, "Fixture", bundle_sha256=prior.bundle.bundle_sha256))
            with self.assertRaises(PaperObligationBundleError):
                validate_paper_obligation_bundle(
                    latest.bundle.projection(), paper_index=index,
                    graph=graph, issuances=prior.issuances)
            path = evidence_store._paper_index_path(
                root, "Fixture", latest.bundle.paper_index_document_sha256)
            path.write_bytes(evidence_store._encoded(index.projection()))
            with self.assertRaises(evidence_store.ObligationEvidenceStoreError):
                load_paper_obligation_bundle(root, "Fixture")
            with self.assertRaisesRegex(evidence_store.ObligationEvidenceStoreError, "conflicting bytes"):
                store_paper_obligation_bundle(root, "Fixture", revised, graph, iss, preflight=current)
            self.assertEqual(prior, load_paper_obligation_bundle(
                root, "Fixture", bundle_sha256=prior.bundle.bundle_sha256))

    def test_read_legacy_integrity_bundle_after_new_issuance(self):
        from scripts.portable_evidence_identity import portable_evidence_sha256
        graph, index, iss, preflight = self.fixture()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "papers" / "Fixture").mkdir(parents=True)
            store_paper_obligation_bundle(root, "Fixture", index, graph, iss, preflight=preflight)
            current = load_paper_obligation_bundle(root, "Fixture")
            self.assertEqual(current.bundle.schema, 3)
            material = current.bundle.projection()
            self.assertEqual(material.pop("paper_index_document_sha256"),
                             portable_evidence_sha256(index.projection()))
            material.pop("bundle_sha256")
            material["schema"] = 1
            key = portable_evidence_sha256(material)
            material["bundle_sha256"] = key
            # Legacy files are located by the semantic index identity.
            for path, value in (
                (evidence_store._paper_index_path(root, "Fixture", index.index_sha256), index.projection()),
                (evidence_store._bundle_path(root, "Fixture", key), material),
            ):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(evidence_store._encoded(value))
            prior = load_paper_obligation_bundle(root, "Fixture", bundle_sha256=key)
            self.assertEqual(prior.bundle.projection(), material)
            self.assertEqual(prior.paper_index, current.paper_index)
            self.assertFalse(prior.bundle.acceptance_credential)
            self.assertEqual(load_paper_obligation_bundle(root, "Fixture"), current)
            for invalid in (None, "", "a"*64, 1, [], ".."):
                forged = dict(current.bundle.projection(), paper_index_document_sha256=invalid)
                with self.assertRaises(PaperObligationBundleError):
                    validate_paper_obligation_bundle(forged, paper_index=index, graph=graph,
                                                      issuances=current.issuances)

    def test_interrupted_republication_preserves_prior_current_bundle(self) -> None:
        graph, index, issuances, preflight = self.fixture()
        with tempfile.TemporaryDirectory() as temp_dir:
            root = Path(temp_dir)
            (root / "papers" / "Fixture").mkdir(parents=True)
            store_paper_obligation_bundle(
                root,
                "Fixture",
                index,
                graph,
                issuances,
                preflight=preflight,
            )
            prior = load_paper_obligation_bundle(root, "Fixture").bundle
            changed_issuances = [
                issue_obligation_evidence_attestation(
                    leaf_sha256=item.leaf_sha256,
                    assurance_contract_sha256=item.assurance_contract_sha256,
                    authority_sha256=item.authority_sha256,
                    evidence_record_sha256=sha("7"),
                )
                for item in issuances
            ]
            original_atomic_write = evidence_store._atomic_write

            def fail_current_pointer(path, payload):
                if path == current_bundle_path(root, "Fixture"):
                    raise OSError("simulated interruption before pointer publication")
                return original_atomic_write(path, payload)

            with patch.object(
                evidence_store,
                "_atomic_write",
                side_effect=fail_current_pointer,
            ):
                with self.assertRaisesRegex(OSError, "simulated interruption"):
                    store_paper_obligation_bundle(
                        root,
                        "Fixture",
                        index,
                        graph,
                        changed_issuances,
                        preflight=preflight,
                    )
            self.assertEqual(
                load_paper_obligation_bundle(root, "Fixture").bundle,
                prior,
            )


if __name__ == "__main__":
    unittest.main()

# Final Validation Report: Capacity Constraints Make Admissions Processes Less Predictable

Updated: 2026-12-27

## 1. Human Verdict

The paper asks how much an admissions decision can change when one new applicant enters the pool. Lean proves the bounds for priority queues, score thresholds and linear assignments. The New York City results concern the admission rules as modeled in the paper.

## 2. Closeout Status

- Completion status: formalized.
- The review covers 42 statements, including five for Proposition 2, and the assignment model with real-valued weights.

## 3. Source and Scope

The primary review artifact is the pinned AAAI-26/arXiv source surface with
SHA-256 `e550e1a07d28f2b59bd55f1733964d0a5b7db85bdff60e3b20b788e3a842130d`.
The public source is https://arxiv.org/abs/2601.11513.
The audit read the canonical archived TeX surface before comparing the selected
source claims with the Lean interface. Scope includes the selected definitions,
displayed model formulas, and named results, including the five Proposition 2
claims as abstract queue-procedure results.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| Theorem 1, tight examples | **Exact.** For every integer from $1$ through $2q$, some rule has exactly that level of instability. |
| [Theorem 1, zero instability and substitutability](docs/SOURCE_CLARIFICATIONS.md#capacity-variability-and-queue-representation) | **Exact under additional assumptions (very minor).** The lower bound needs more applicants than seats and at least one seat. With zero seats or room for everyone, rejecting or admitting everyone gives zero instability. With those conditions, instability is one exactly for substitutable rules. |
| Proposition 1, fixed-threshold clause | **Exact with source clarification.** The prediction concerns an applicant in the pool being evaluated. A fixed score threshold makes that decision independent of the other applicants. |
| [Proposition 1, rank-threshold clauses](docs/SOURCE_CLARIFICATIONS.md#scores-strict-orders-and-assignment-choices) | **Exact with source clarification.** A fixed order breaks ties at the last seat. The rank cutoff is defined for pools with at least $q$ applicants and $q>0$. |
| [Theorem 2, one queue](docs/SOURCE_CLARIFICATIONS.md#capacity-variability-and-queue-representation) | **Exact under additional assumptions (very minor); source clarification.** Variability one means a single priority order can implement the rule. Repeating that order does not change the rule. As in Theorem 1, capacity must be positive and smaller than the number of possible applicants. |
| [Theorem 2, bounds](docs/SOURCE_CLARIFICATIONS.md#capacity-variability-and-queue-representation) | **Exact under additional assumptions (very minor).** With $n$ queues, variability is between $1$ and $n$ when $0<q<\lvert U\rvert$. At either capacity extreme it can be zero. |
| Proposition 2 | **Exact with source clarification.** The four admissions procedures are the abstract queue rules in the paper. The calculations do not describe the implementation at each school. |
| Theorem A.1 | **Exact.** |
| Theorem A.2 | **Exact.** |
| [Theorem A.3](docs/SOURCE_CLARIFICATIONS.md#capacity-variability-and-queue-representation) | **Exact with source clarification.** The exact-one characterization concerns positive capacity below the size of the applicant pool. |
| Theorem A.4 | **Exact.** |
| [Theorem A.5](docs/SOURCE_CLARIFICATIONS.md#exact-appendix-corrections) | **Exact.** **Proof correction (very minor).** The comparison with the admitted set means the new applicant does not belong to it. |
| [Theorem A.6](docs/SOURCE_CLARIFICATIONS.md#exact-appendix-corrections) | **Exact.** **Proof correction (very minor).** The combined pool consists of the original applicants and all the selected additions. |
| [Theorem A.7](docs/SOURCE_CLARIFICATIONS.md#capacity-variability-and-queue-representation) | **Exact with source clarification.** The one-queue characterization uses a positive number of seats, fewer than the number of possible applicants. |
| Theorem A.8 | **Exact.** |
| Theorem A.9 | **Exact.** |
| [Lemma A.1](docs/SOURCE_CLARIFICATIONS.md#capacity-variability-and-queue-representation) | **Exact.** **Proof correction (very minor).** The proof asks for two disjoint groups of $q$ applicants. Two different groups suffice, so $q+1$ applicants are enough. |
| Lemma A.2 | **Exact.** |
| Lemma A.3 | **Exact.** |
| Lemma A.4 | **Exact.** |
| Lemma A.5 | **Exact.** |
| [Lemma A.6, consistency of removable sets](docs/SOURCE_CLARIFICATIONS.md#exact-appendix-corrections) | **Exact with typos (very minor).** The printed equality compares a set with itself. If two pools have the same admitted applicants, the sets of applicants who can be displaced are equal across the two pools. |
| [Lemma A.7](docs/SOURCE_CLARIFICATIONS.md#exact-appendix-corrections) | **Exact.** **Proof correction (very minor).** Deleting the new applicant from the enlarged pool recovers the original pool. |
| Corollary A.1 | **Exact.** |
| [Corollary A.2](docs/SOURCE_CLARIFICATIONS.md#capacity-variability-and-queue-representation) | **Exact under additional assumptions (very minor).** The impossibility of zero instability requires a positive number of seats below the number of possible applicants. |
| [Corollary A.3, no consistent tightly-even instability](docs/SOURCE_CLARIFICATIONS.md#exact-appendix-corrections) | **Exact with typos (very minor).** The undefined expression $dk$ should read $d=2k$ with $k>0$. |
| [Lemma A.8 and Theorems A.10–A.11, linear-assignment admissions](docs/SOURCE_CLARIFICATIONS.md#scores-strict-orders-and-assignment-choices) | **Exact with source clarification.** Two assignments can have the same total weight even if individual weights differ. A fixed tie rule picks one admitted set. **Proof corrections (very minor).** Theorem A.10 compares the admitted sets before and after an addition. Theorem A.11 compares two different applicants. [A.10 comparison](docs/SOURCE_CLARIFICATIONS.md#exact-appendix-corrections); [A.11 indices](docs/SOURCE_CLARIFICATIONS.md#exact-appendix-corrections); [Exchange proof (integer case)](docs/SOURCE_CLARIFICATIONS.md#theorem-a11-exchange-proof). |

## 5. Remaining Boundaries and Gaps

The checks cover the abstract admissions procedures in Proposition 2. The simulations and the implementation at each school are outside their scope.

## 6. Additional Assumptions Beyond Paper

The exact instability claims in Theorem 1 need [positive capacity smaller than the full applicant population](docs/SOURCE_CLARIFICATIONS.md#capacity-variability-and-queue-representation). With zero seats everyone is rejected. With enough seats for every possible applicant everyone is admitted. Either policy can have zero instability.

## 7. Proof-Strategy Deviations

**Proof correction, Lemma A.1.** The proof can use a single pool of $q+1$ people. The [capacity argument](docs/SOURCE_CLARIFICATIONS.md#capacity-variability-and-queue-representation) preserves the statement. The [appendix note](docs/SOURCE_CLARIFICATIONS.md#exact-appendix-corrections) lists the other local repairs.

For Theorem A.11, the proof follows the chain of assignments that changes when one applicant enters. Counting distinct priority orders gives the bound. The [exchange proof for the integer case](docs/LAP_VARIABILITY_CLEAN_PROOF.pdf) assumes integer weights and a unique global optimum.

## 8. Proof Tricks Worth Reusing

- Derive the parity bridge from capacity/cardinality accounting rather than
  accepting inserted-applicant nonselection as an extra premise.
- Represent pool-dependent ML claims through an explicit binary membership
  label and prove predictor equality pointwise; this makes the fixed/rank
  threshold consequences small extensional arguments.
- State realized variability with both an upper bound and a concrete witness.
  This prevents an at-most theorem from masquerading as an exact paper claim.
- For finite program examples, define the queue runner computationally and use
  kernel `decide` on small exact carriers. The proof remains replayable by Lean
  and does not rely on `native_decide` or an external certificate.
- For LAP counting, quotient slots by extensional equality of their induced
  strict orders and count the canonical image. This avoids confusing the raw
  number of slots with the number of distinct realized order classes.
- Generalizing the LAP weights from integers to reals required no change in the
  combinatorial proof architecture once the arithmetic assumptions were stated
  at the right abstraction level.

## 9. Generalizations, Conjectures, and Extensions

The checked real-weight LAP argument suggests a reusable generalization to
other linearly ordered additive weight domains, but this was left paper-local
because the present source claims real weights and a generic library API would
need a deliberate design review. The sequential-composition and canonical
order-image lemmas are plausible library-lift candidates for a future cleanup.

No stronger empirical or runtime claim is inferred. The paper describes
training, top-q inference, deferred acceptance, and simulation procedures, but
does not state an asymptotic theorem for them; the formalization therefore
audits their mathematical formulas and choice consequences without inventing a
complexity result.

## 10. Source Clarifications and Exact Readings

Rank selection uses a fixed ex-ante tie order; assignment choices use a fixed
generic refinement of the primary objective. These specify choices when scores
or optimal assignment totals tie. [Tie rules](docs/SOURCE_CLARIFICATIONS.md#scores-strict-orders-and-assignment-choices).

The [appendix corrections](docs/SOURCE_CLARIFICATIONS.md#exact-appendix-corrections) replace the removable-set self-equality, tightly-even parameter, and local set/index expressions. Capacity restrictions are discussed in Section 6.

## 11. Paper Issues or Caveats

The tie rules and local proof repairs are listed with the results they affect in Section 4. The incompatibility proof needs only one more applicant than the number of seats.

## 12. Detailed Formalization Evidence

### Source pin and inventory

- Published paper: AAAI-26, DOI `10.1609/aaai.v40i45.41179`.
- Formula/proof source: arXiv `2601.11513v1`.
- Pinned archive: `cited publication`, SHA-256
  `0d57324d02fc64c4c6b627c71c71cbbf93610b7f0b4b2138da1b436bb9234434`.
- `audit/paper_statement_map.json`: the current typed source map. It sets
  `source_coverage_mode` to `named_theoretical_statements` and records 42
  direct source-to-Spec semantic contracts.
- `audit/v11_raw_source_spec_screening.json`: the current independent
  source-to-expanded-Spec screening ledger for those 42 contracts.

The current source map is anchored in `audit/cited publication` and
compared with the current `PaperInterface.lean` surface. The checked-in TeX
agrees with the pinned archive modulo whitespace. Its inventory also records
the model definitions, which are reviewed directly as semantic prerequisites.

### Review surface and semantic matching

The current source-facing surface has 42 direct source-to-Spec routes,
including the five abstract Proposition 2 procedure rows. The current v11
screening binds the exact source
anchors, expanded Specs, and their source-model contexts, while the Lean graph
checks the recursive proof, declaration, and axiom closure.

The v11 screening records 36 `matches` judgments and six
`matches_approved_corrected_target` judgments. The six paper prerequisites
record `matches`; the 22 library prerequisites record 21 `matches` and one
`matches_approved_corrected_target`. The canonical closure receipt describes
the most recently completed terminal transaction.

### Lean build and proof closure

The typed Lean graph checks all 42 proof contracts and their recursive
dependencies. The strict closeout performs the focused paper build and checks
for proof placeholders and nonstandard axioms.

## 13. Paper Assumption Provenance

No paper-local assumption declarations are needed. Source model and
nondegeneracy conditions are stated directly on the reviewed definitions and
theorems, and their recursive inputs have current source provenance.

<!-- BEGIN GENERATED ASSUMPTION PROVENANCE LEDGER -->
### Current Canonical Evidence
Generated from the configured source-condition surface and exact current statement digests in the canonical assumption-provenance sidecar. Model, agent, and automated checks are identified as such; no human review is inferred.

| Assumption declaration | Lean declaration | Source location / statement | Assumption validators | Comments |
| --- | --- | --- | --- | --- |
| None | `none` | None | None | No paper-facing assumption declarations are configured. |
<!-- END GENERATED ASSUMPTION PROVENANCE LEDGER -->

## 14. Displayed Formula Provenance

The application scores, queue formulas, instability quantities, parity
relations, and real-valued assignment objectives have direct formula or theorem
rows. Local index and parenthesis repairs remain visible in the fidelity ledger.

### Current typed formula records

The fixed-threshold classifier, binary admissions-label formula, and
cohort-dependent rank-threshold formula remain in the typed source inventory.
Their actual functions are reviewed in the semantic-prerequisite lane;
identity restatements are not counted as additional theorem contracts.

## 15. Library Lift Pass

The finite-choice, queue, and assignment infrastructure is reusable. All
paper-specific bridges needed by the selected results are constructed in Lean;
no external certificate remains.

## 16. DAG Audit

`docs/DependencyDAG.tex` groups the selected results and model definitions,
including the abstract Proposition 2 queue procedures. Its status note records
fixed generic tie-breaking as a source-model clarification, not an economic
restriction. `docs/DependencyDAG.pdf` is rebuilt from that TeX and visually
inspected during this closeout for legibility, complete labels, and arrows that
do not cross node text.

## 17. Validation Checks

The current source-to-Spec and prerequisite judgments bind the saved Lean
graph. The strict closeout checks the focused paper build, source coverage,
semantic and proof evidence, document completeness, and accepted graph. The
canonical receipt records the most recently completed transaction.

## 18. Paper Definitions Checked

The checked definitions cover feasible and q-acceptant choice rules,
instability, substitutability, consistency, independence, q-representative
queues, sequential queue variability, parity encodings, and the real-valued
linear-assignment application.

## 19. Named Theorem Statements Checked

All selected named main-text and appendix results have current direct proof
routes, including the no-zero and tight-instability results, inconsistency
equivalences, q-representative characterization, all Proposition 2 queue
procedure results, and the assignment variability endpoint.

## 20. Statement Review Evidence

The [source inventory](audit/paper_statement_map.json) identifies the statements in the [review packet](docs/HUMAN_REVIEW_PACKET.pdf). The [historical closure receipt](FINAL_CLOSURE_RECEIPT.md) identifies the original checks.

## 21. Source-Coverage Audit Ledger

The source inventory covers the selected results and governing model
definitions. There are 42 direct result judgments and 28 prerequisite
judgments across paper and library declarations. Sections 12 and 14 describe
those records; Section 2 states the paper's completion status.

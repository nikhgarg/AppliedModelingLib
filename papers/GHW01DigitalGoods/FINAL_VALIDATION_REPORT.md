# Final Validation Report: Competitive Auctions and Digital Goods

## 1. Human Verdict

A seller can supply a digital good to any number of buyers. How much revenue can an auction earn compared with the best single price chosen after seeing all the bids? The paper gives guarantees for two randomized auctions. For deterministic auctions in the model, the share of that benchmark can be arbitrarily small.

## 2. Closeout Status

- Completion status: Formalized.

Lean proves the 12 statements listed below. Human review covers 0 of 12.

## 3. Source and Scope

Andrew V. Goldberg, Jason D. Hartline and Andrew Wright, [*Competitive Auctions and Digital Goods*](https://www.cs.miami.edu/home/burt/learning/Csc597.052/docs/goldberg.pdf), SODA 2001.

We use the conference version except for the auction comparison in Section 8. There we use [journal Definition 8.1 and Theorem 8.2](https://doi.org/10.1016/j.geb.2006.02.003). Lemma 8.1 retains its conference number and compares winning probabilities under the journal definition.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| Theorem 4.1 | **Exact under additional assumptions (very minor).** The printed bound can fail when bids are close together. Lean proves it when the highest bid is at least twice the lowest. A smaller ratio can suffice. |
| Theorem 6.2 | **Exact with source clarification.** The auction draws exactly half the bidders to set a price for the other half. The parameter $\alpha$ is an integer lower bound on the number of buyers at the best fixed price. |
| Theorem 7.1 (weighted pairing) | **Exact.** |
| Theorem 7.2 (lower bound) | **Exact.** |
| Theorem 7.2 (tightness) | **Exact.** |
| Theorem 8.2 | **Exact.** |
| Theorem 9.1 | **Exact.** |
| Theorem 9.3 | **Exact with source clarification.** The auction treats bidders anonymously. Equal bids receive the same outcome, winners pay nonnegative prices and losing bidders pay nothing. |
| Lemma 6.1 | **Exact.** |
| Lemma 8.1 | **Exact.** |
| Lemma 9.2 | **Exact with source clarification.** The auction is deterministic. A winner pays a nonnegative price no higher than their bid, and a losing bidder pays nothing. |
| Corollary 4.2 | **Exact under additional assumptions (very minor).** There must be at least two bidders. With one bidder the denominator is zero. |

## 5. Remaining Boundaries and Gaps

The eight unnumbered claims in Section 11 on limited supply fall outside the selected results.

## 6. Additional Assumptions Beyond Paper

For [Theorem 4.1](docs/SOURCE_CLARIFICATIONS.md#finite-bid-range), the checked inequality assumes a highest bid at least twice the lowest. The printed inequality fails for some smaller ratios. [Corollary 4.2](docs/SOURCE_CLARIFICATIONS.md#number-of-bidders) requires at least two bidders.

## 7. Proof-Strategy Deviations

**Theorem 8.2, proof correction.** The proof uses a [generalized inverse](docs/SOURCE_CLARIFICATIONS.md#jumps-in-offer-prices) to draw prices even when the distribution has jumps. The correspondence between this step and the published proof has not been independently reviewed.

## 8. Proof Structure Worth Reusing

One uniform random draw can generate a price for each bidder while preserving the distribution of prices each bidder faces. The resulting offers are easier to compare.

## 9. Generalizations, Conjectures, and Extensions

The proofs of Theorems 7.1 and 7.2 give explicit constants for the weighted-pairing guarantees. The [total bid bound](docs/SOURCE_CLARIFICATIONS.md#total-bid-bound) loses a logarithmic factor. The [fixed-price bound](docs/SOURCE_CLARIFICATIONS.md#fixed-price-bound) loses only its square root.

## 10. Source Clarifications and Exact Readings

Theorem 6.2 uses [equal halves](docs/SOURCE_CLARIFICATIONS.md#sampling-convention). Theorem 9.3 uses [anonymous bidding](docs/SOURCE_CLARIFICATIONS.md#anonymous-bidding) and the [payment convention](docs/SOURCE_CLARIFICATIONS.md#nonnegative-sale-prices) in Lemma 9.2.

## 11. Paper Issues or Caveats

Theorems 7.1 and 7.2 give rates as the ratio of the highest to the lowest bid grows. The explicit [total bid bound](docs/SOURCE_CLARIFICATIONS.md#total-bid-bound) and [fixed-price bound](docs/SOURCE_CLARIFICATIONS.md#fixed-price-bound) both start at a ratio of 2.

## 12. Detailed Formalization Evidence

[Lean statements](PaperInterface.lean) and [proofs](ProofInterface.lean) include both the guarantee and the matching example for Theorem 7.2.

## 13. Paper Assumption Provenance

The [journal condition on offers](docs/SOURCE_CLARIFICATIONS.md#revenue-bound) applies to both results. For Lemma 8.1, the [general statement](PaperInterface.lean#L564) and [proof](ProofInterface.lean#L230) allow arbitrary offer distributions. The [finite-price proof](ProofInterface.lean#L66) remains in the index. [Theorem 8.2](PaperInterface.lean#L212) permits arbitrary distributions over nonnegative prices.

## 14. Displayed Formula Provenance

The fixed-price benchmark $F$ maximizes the price times the number of buyers willing to pay it. The total $T$ is the sum of all bids. The ratio $h$ is the highest bid after normalizing the lowest bid to one.

## 15. Library Lift Pass

The generalized inverse argument applies to probability distributions over real prices, including discrete and continuous distributions.

## 16. DAG Audit

Lemma 6.1 supplies the sampling bound for Theorem 6.2. Lemma 9.2 gives the critical-price description used to extend the deterministic auction example to Theorem 9.3.

## 17. Validation Checks

Build with `lake build GHW01DigitalGoods`.

## 18. Paper Definitions Checked

The definitions cover auction outcomes, truthfulness, payments, revenue, fixed-price benchmarks, and the sampling and weighted-pairing mechanisms.

## 19. Named Theorem Statements Checked

Theorems 4.1, 6.2, 7.1, 7.2, 8.2, 9.1 and 9.3, Lemmas 6.1, 8.1 and 9.2, and Corollary 4.2.

## 20. Paper-Facing Statement Validator Ledger

| Result | Lean |
| --- | --- |
| Theorem 4.1 | [Statement](PaperInterface.lean#L76) · [Proof](ProofInterface.lean#L37) |
| Theorem 6.2 | [Statement](PaperInterface.lean#L118) · [Proof](ProofInterface.lean#L46) |
| Theorem 7.1 (weighted pairing) | [Statement](PaperInterface.lean#L160) · [Proof](ProofInterface.lean#L57) |
| Theorem 7.2 (lower bound) | [Statement](PaperInterface.lean#L174) · [Proof](ProofInterface.lean#L60) |
| Theorem 7.2 (tightness) | [Statement](PaperInterface.lean#L190) · [Proof](ProofInterface.lean#L63) |
| Theorem 8.2 | [Statement](PaperInterface.lean#L212) · [Proof](ProofInterface.lean#L69) · [Uses journal version](https://doi.org/10.1016/j.geb.2006.02.003) |
| Theorem 9.1 | [Statement](PaperInterface.lean#L250) · [Proof](ProofInterface.lean#L92) |
| Theorem 9.3 | [Statement](PaperInterface.lean#L277) · [Proof](ProofInterface.lean#L98) |
| Lemma 6.1 | [Statement](PaperInterface.lean#L102) · [Proof](ProofInterface.lean#L43) |
| Lemma 8.1 | [Statement](PaperInterface.lean#L198) · [Proof](ProofInterface.lean#L66) |
| Lemma 9.2 | [Statement](PaperInterface.lean#L264) · [Proof](ProofInterface.lean#L95) |
| Corollary 4.2 | [Statement](PaperInterface.lean#L88) · [Proof](ProofInterface.lean#L40) |

## 21. Source-Coverage Audit Ledger

The formalization covers 37 model and definition items and 12 result statements. Theorem 7.2 contributes two statements, the guarantee and its tightness.

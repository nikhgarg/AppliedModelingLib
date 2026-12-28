# Final Validation Report: Designing Informative Rating Systems: Evidence from an Online Labor Market
Updated: 2026-12-27

## 1. Human Verdict

The finite-rating model's convergence and exponential ranking-error rate are
formalized.

## 2. Closeout Status

- Completion status: formalized
- One-sentence recap: Average ratings distinguish seller qualities over time,
  with the exponential ranking-error rate given by Theorem 1.

## 3. Source and Scope

Garg and Johari, [*Designing Informative Rating Systems: Evidence from an
Online Labor Market*](https://doi.org/10.1287/msom.2020.0921). The checked
model has finitely many ordered seller types and rating levels. Ratings are
independent conditional on seller quality, and sellers' rating histories are
independent. The scope covers ranking objectives, convergence, and Theorem 1.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| [Theorem 1](docs/GOVERNING_MODEL_CLARIFICATION.md#theorem-1-reading) | **Exact under additional assumptions (very minor); typos (very minor); source clarification.** The minimum ends at the second-to-last seller type because the last type has no next neighbor. Strict comparisons exclude the bottom rating, which everyone reaches. Each type receives ratings at a positive rate on a scale with at least two levels. Ratings are independent given quality. [Averages and probabilities](docs/GOVERNING_MODEL_CLARIFICATION.md#average-scores-and-the-probability-calculation); [Population model](docs/GOVERNING_MODEL_CLARIFICATION.md#from-individual-ratings-to-the-seller-population); [Rating histories](docs/GOVERNING_MODEL_CLARIFICATION.md#model-readings). |
| [Appendix Lemma 1](docs/GOVERNING_MODEL_CLARIFICATION.md#average-scores-and-the-probability-calculation) | **Exact with typos (very minor); source clarification.** The average of $n$ ratings uses exactly $n$ terms. Sellers have independent rating histories. **Proof correction (minor).** The probability bound counts discrete outcomes directly. [Theorem 1 indices](docs/GOVERNING_MODEL_CLARIFICATION.md#theorem-1-reading); [Population model](docs/GOVERNING_MODEL_CLARIFICATION.md#from-individual-ratings-to-the-seller-population); [Rating histories](docs/GOVERNING_MODEL_CLARIFICATION.md#model-readings). |
| [Appendix Lemma 2](docs/GOVERNING_MODEL_CLARIFICATION.md#average-scores-and-the-probability-calculation) | **Exact with typos (very minor); source clarification.** The same indexing change and independence convention apply. Upper and lower bounds differing by a fixed factor give the same exponential rate. [Theorem 1 indices](docs/GOVERNING_MODEL_CLARIFICATION.md#theorem-1-reading); [Population model](docs/GOVERNING_MODEL_CLARIFICATION.md#from-individual-ratings-to-the-seller-population); [Rating histories](docs/GOVERNING_MODEL_CLARIFICATION.md#model-readings). |
| [Pairwise and uniform-ranking objectives](docs/GOVERNING_MODEL_CLARIFICATION.md#from-individual-ratings-to-the-seller-population) | **Exact with source clarification.** The measures average over the seller population and each seller’s rating history. |

## 5. Remaining Boundaries and Gaps

None for the stated independent-rating model.

## 6. Additional Assumptions Beyond Paper

Each seller type must receive ratings at a [positive rate](docs/GOVERNING_MODEL_CLARIFICATION.md#model-readings). The scale must have at least two levels.

## 7. Proof-Strategy Deviations

The probability proof works directly with finite rating histories; see the
[Appendix calculation](docs/GOVERNING_MODEL_CLARIFICATION.md#average-scores-and-the-probability-calculation).

## 8. Proof Tricks Worth Reusing

Assign infinite cost to impossible scores before minimizing the rate function.
Use actual support endpoints to prove score separation without requiring every
rating to occur with positive probability.

## 9. Generalizations, Conjectures, and Extensions

None recorded.

## 10. Source Clarifications and Exact Readings

The [memo](docs/GOVERNING_MODEL_CLARIFICATION.md#model-readings) explains the
positive rating-arrival rates and independence conventions. It also gives the
[index and endpoint clarifications](docs/GOVERNING_MODEL_CLARIFICATION.md#theorem-1-reading)
and clarifies the [time indices in the population update](docs/GOVERNING_MODEL_CLARIFICATION.md#from-individual-ratings-to-the-seller-population).

## 11. Paper Issues or Caveats

In Theorem 1 the last seller type has no next neighbor, and every seller reaches the bottom rating. The [indexing typos](docs/GOVERNING_MODEL_CLARIFICATION.md#theorem-1-reading) exclude these two comparisons. Section 6 gives the conditions on rating rates and the number of levels.

## 12. Detailed Formalization Evidence

[PaperInterface.lean](PaperInterface.lean) states the model and selected
results; [ProofInterface.lean](ProofInterface.lean) connects them to their
proofs.

## 13. Paper Assumption Provenance

The model review covers independent
rating histories and positive rating-arrival rates. The
library review checks the definitions
used from the shared library.

## 14. Displayed Formula Provenance

The [source map](audit/paper_statement_map.json) links rating counts, average
scores, ranking measures, and rate formulas to their paper passages and
formal statements.

## 15. Library Lift Pass

Reusable results cover probability on finite sets, averages of ordered
ratings, and exponential probability bounds.

## 16. DAG Audit

The [dependency diagram](docs/DependencyDAG.pdf) traces the model and Appendix
lemmas to Theorem 1.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

Build and mathematical-review evidence is recorded in the
[closeout record](FINAL_CLOSURE_RECEIPT.md) and its linked records.
Independent human sign-off has not yet been recorded.

## 18. Paper Definitions Checked

Checked definitions include rating counts, average scores, pairwise and overall
ranking measures, the joint distribution of seller types and scores, and the
rate functions used in Theorem 1.

## 19. Named Theorem Statements Checked

- Appendix Lemmas 1–2 establish score separation and the rate of ranking error.
- Pairwise and uniform-ranking measures converge to one under the stated
  separation conditions.
- Theorem 1 gives the exponential ranking-error rate in the independent-rating
  model.

## 20. Paper-Facing Statement Validator Ledger

The statement review compares the
selected results with the source. Further formula comparisons appear in the
formula review, with source clarifications in
the source-fidelity record.

## 21. Source-Coverage Audit Ledger

The [source inventory](audit/paper_statement_map.json) lists the model,
formulas, Appendix claims, convergence statements, and Theorem 1. The
coverage review records how these are covered
by the formalization.

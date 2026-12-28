# Final Validation Report: Monoculture in Matching Markets
Updated: 2026-12-27

## 1. Human Verdict

Lean proves the matching and welfare comparisons under the conditions below. The weak top-choice comparison still needs the one-college case. The application-game proof covers independent admissions and leaves the common-score case open.

## 2. Closeout Status

- Completion status: formalized.
- The [closure receipt](FINAL_CLOSURE_RECEIPT.md) records the earlier checks. Theorem 2(i) omits the one-college case. Proposition 6 covers independent admissions only.

## 3. Source and Scope

The source is [*Monoculture in Matching Markets*](https://arxiv.org/abs/2312.09841)
by Kenny Peng and Nikhil Garg. The formalized scope includes:

- the continuum applicant, score, ranking, mono/polyculture noise, matching,
  stability, demand, and clearing model;
- the source definitions of maximum order statistics and
  maximum-concentrating noise;
- the appendix support observations, cutoff-lattice proposition, and the
  paper's three-part threshold lemma;
- the Supply and Demand and Equal Cutoffs lemmas, probability formula, and
  Corollary 4;
- Theorems 1--3, including the differential-application-access model; and
- the finite no-profitable-deviation result for the prescribed application
  set.

Simulations, computational experiments, figures, and narrative conclusion
prose are outside the mathematical formalization scope.

## 4. Researcher Summary of Checked Results

| Result | Comparison with the paper |
| --- | --- |
| Lemma 1 | **Exact.** |
| [Lemma 2](docs/SOURCE_CLARIFICATIONS.md#lemma-2) | **Exact under additional assumptions (very minor).** Total capacity lies strictly between zero and the applicant mass. No positive fraction of applicants has exactly the same score at a college. |
| [Proposition 3](docs/SOURCE_CLARIFICATIONS.md#proposition-3) | **Exact under additional assumptions (very minor).** The paper admits applicants who meet the cutoff but uses a strict inequality in its formula. With no point masses in the noise, these probabilities agree. |
| [Corollary 4](docs/SOURCE_CLARIFICATIONS.md#corollary-4) | **Exact under additional assumptions (very minor).** Noise must vary, and no individual score may have positive probability. With constant noise the two cutoffs can be equal. |
| [Theorem 1](docs/SOURCE_CLARIFICATIONS.md#theorem-1) | **Exact under additional assumptions (very minor).** The proof rules out point masses in values and noise. The welfare calculation needs a finite mean absolute value, and strict welfare loss requires variation in noise. |
| [Theorem 2](docs/SOURCE_CLARIFICATIONS.md#theorem-2) | **Formalization gap (very minor); corrected result (very minor); additional assumptions (very minor).** With one college, both systems give the same chance of a first choice. This rules out strict improvement and leaves the weak case to formalize. The proof uses atomless noise and, for the eventual advantage, atomless values. |
| [Lemma 5](docs/SOURCE_CLARIFICATIONS.md#lemma-5) | **Exact under additional assumptions (very minor).** Even when students can apply to different numbers of colleges, the proof requires zero probability of any exact score at a college. |
| [Theorem 3](docs/SOURCE_CLARIFICATIONS.md#theorem-3) | **Exact under additional assumptions (very minor); source clarification.** The proof rules out point masses in applicant values. It compares application counts that occur in the market and holds total capacity fixed. |
| [Proposition 6](docs/SOURCE_CLARIFICATIONS.md#proposition-6) | **Formalization gap (substantive); source clarification.** Students choose a fixed number of colleges before seeing their scores and value their best offer. The proof covers independent decisions at equal cutoffs. Admissions based on a common score remain open. |
| [Uniform maximum example](docs/SOURCE_CLARIFICATIONS.md#uniform-maximum-concentration-example) | **Exact with typos (very minor).** The maximum of n independent uniform draws on [0, 1] has mean n/(n+1). The probability bound divides by the square of the tolerance. |
| [Proposition 7](docs/SOURCE_CLARIFICATIONS.md#proposition-7) | **Exact.** The proof needs a correction at the lower endpoint. The statement concerns only the interior. |
| [Proposition 8](docs/SOURCE_CLARIFICATIONS.md#proposition-8) | **Exact under additional assumptions (very minor).** The claim applies to open intervals that meet the interior of the support. A single point can have probability zero. |
| Proposition 9 | **Exact.** |
| Lemma 10 | **Exact.** |

## 5. Remaining Boundaries and Gaps

With one college, the two systems coincide. The [top-choice comparison](docs/SOURCE_CLARIFICATIONS.md#theorem-2) still needs that case for the weak inequality. For [Proposition 6](docs/SOURCE_CLARIFICATIONS.md#proposition-6), the missing case is different. Multiple colleges use the same score, so their decisions can coincide even when the chance of admission at each college lies strictly between zero and one.

## 6. Additional Assumptions Beyond Paper

[Proposition 8](docs/SOURCE_CLARIFICATIONS.md#proposition-8) concerns open intervals that meet the interior of the support. The cutoff arguments require zero probability at individual score levels. The strict comparisons require noise that can take at least two values. The welfare limit also requires a finite mean absolute applicant value. The [probability calculations](docs/SOURCE_CLARIFICATIONS.md#cutoff-probabilities-and-support-arguments) identify where each condition enters.

## 7. Proof-Strategy Deviations

[Proposition 7](docs/SOURCE_CLARIFICATIONS.md#proposition-7) uses only interior points. A direct argument avoids a claim about the distribution function at the lower endpoint.

## 8. Proof Tricks Worth Reusing

- State strict interval facts on the interior of a distributional support; the
  same theorem then covers bounded and unbounded supports.
- Keep weak market clearing separate from the zero-boundary-mass lemma until a
  strict probability formula is actually needed.
- Use relabeling closure of the clearing-cutoff lattice to obtain a common
  coordinate before proving scalar uniqueness.
- Separate the finite application combinatorics from the probabilistic success
  law, so the no-deviation comparison becomes a reusable monotonicity argument.

## 9. Generalizations, Conjectures, and Extensions

The support-interior and strict-tail lemmas should transfer to other continuum
cutoff models. The finite application-set comparison may also admit a reusable
library abstraction once a second paper needs the same ex-ante success-law
semantics.

## 10. Source Clarifications and Exact Readings

The [cutoff calculations](docs/SOURCE_CLARIFICATIONS.md#cutoff-probabilities-and-support-arguments) distinguish ties at a threshold from positive probability on an interval. In [Proposition 6](docs/SOURCE_CLARIFICATIONS.md#proposition-6), the paper fixes the number of applications and students apply before learning their scores.

## 11. Paper Issues or Caveats

Constant noise in Corollary 4 and a single college in Theorem 2 can turn a strict inequality into equality. Proposition 8 needs an open interval that meets the interior of the noise distribution’s support. Whether every additional continuity condition is necessary remains open.

## 12. Detailed Formalization Evidence

[PaperInterface.lean](PaperInterface.lean) presents each of the 13 selected
results once as a transparent target, paired with a checked endpoint in
[ProofInterface.lean](ProofInterface.lean). The literal continuum market,
mono- and polyculture laws, rankings, scores, demand, matching, stability,
market clearing, cutoff characterization, and analytic theorem chain are
implemented in the paper-local files cited by that interface. Supply and Demand
and the coordinatewise cutoff lattice cover arbitrary applicant-type probability
laws under the cited Azevedo--Leshno market assumptions. Lemma 10 derives cutoff
convergence from weak market clearing, including atoms.

For Theorem 3, the [original target](PaperInterface.lean#L447) assumes the
baseline demand equation. The [supplement](SourceSupplement.lean#L14)
derives that equation from market clearing. The [original proof](ProofInterface.lean#L1693)
then identifies the two monoculture cutoffs at the same supply. Both
supplementary results use atomless values and connected value and noise
supports. The [conditional comparison](SourceSupplement.lean#L19) also
assumes that the differential polyculture market clears at that supply
and that application counts with positive probability never exceed the
number of colleges. With $k$ applications the polyculture matching
probability is $1-\Pr[X<P-v]^k$, including boundary atoms. It increases
strictly with $k$ when $P-v$ lies in the interior of the noise support.

For Proposition 6, the [application-game target](PaperInterface.lean#L620)
uses independent admissions with equal success probabilities. The
[proof](ProofInterface.lean#L1762) compares application sets of the same
size by expected utility. Utility respects the student’s ranking. The
payoff is the utility of the best offer, or the outside option when no
offer arrives. The shared-score case remains open.

## 13. Paper Assumption Provenance

[Assumptions.lean](Assumptions.lean) selects no standalone paper-facing
assumption. Source conditions and clarifications appear directly in the
expanded targets. The governing Azevedo--Leshno assumptions are separately
source-pinned. The current paper prerequisite ledger
records the independent review of all 37 routed model and definition declarations.

## 14. Displayed Formula Provenance

The [statement map](audit/paper_statement_map.json) routes the market,
maximum-order-statistic, cutoff, probability, and differential-access
definitions and formulas. The corrected-target distinctions are explained in
the [source clarification memo](docs/SOURCE_CLARIFICATIONS.md) and recorded in
the source-to-Spec ledger.

## 15. Library Lift Pass

The formalization reuses the Azevedo--Leshno cutoff-market layer and general
probability infrastructure. PG23-specific value and noise laws,
differential-access semantics, and theorem routes remain paper-local. No
paper-numbered conclusion is exported as a reusable assumption or certificate.

## 16. DAG Audit

The [dependency diagram](docs/DependencyDAG.pdf) marks the one-college case of Theorem 2 and the common-score case of Proposition 6 as open.

The rendered PDF was visually inspected on December 27, 2026.

## 17. Validation Checks

The recorded source comparisons, build, independent audit, and strict closeout
cover the earlier selected-target surface. The Theorem 1–2 successor comparisons
and the application-game source bridge remain pending. The closure receipt
identifies the recorded evidence; Sections 4–6 state the current scope.

## 18. Paper Definitions Checked

The checked source definitions are the concrete type-law market, maximum order
statistics, and maximum concentration, together with the paper-local cutoff,
ranking, matching, stability, market-clearing, and differential-access
objects used in the expanded targets. Exact routes appear in the
[statement map](audit/paper_statement_map.json).

## 19. Named Theorem Statements Checked

The 13 selected results comprise two Appendix support observations, the
cutoff-lattice proposition, the three-part threshold lemma, Supply and Demand,
Equal Cutoffs, the probability formula, Corollary 4, Theorems 1--3,
differential-access Equal Cutoffs, and the finite application-game proposition.
The maximum-order-statistic and maximum-concentration definitions remain
reviewed model inputs.

## 20. Paper-Facing Statement Validator Ledger

The source-to-Spec ledger
records 13 result comparisons. The two changed Theorem 1--2 endpoints require
successor review. The [source clarification memo](docs/SOURCE_CLARIFICATIONS.md)
explains the qualified targets.

## 21. Source-Coverage Audit Ledger

The current [statement map](audit/paper_statement_map.json) records 13 selected
results and 15 governing prerequisite items routed to 37 Lean declarations.
It distinguishes result claims from source definitions and cited model assumptions.

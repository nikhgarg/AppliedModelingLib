# Final Validation Report: Algorithmic Monoculture and Social Welfare

## 1. Human Verdict

For every positive level of human accuracy, a more accurate shared algorithm can be strictly dominant for both firms even though two independent human evaluations yield higher expected total welfare. This comparison uses the paper’s two preference conditions and the regularity assumptions below. The general Mallows likelihood-ratio inequality in Appendix D.1 remains open.

## 2. Closeout Status

- Completion status: Formalized.

All nine numbered theorems and eight lemmas have proofs in the stated domains. The separate likelihood-ratio comparison in Appendix D.1 covers three candidates.

## 3. Source and Scope

The comparison uses [*Algorithmic Monoculture and Social Welfare*, arXiv v2](https://arxiv.org/abs/2101.05853v2), dated June 1, 2021, by Jon Kleinberg and Manish Raghavan. The paper appeared in PNAS in 2021.

The two firms hire in random order. Each is equally likely to move first, independently of candidate values, rankings and strategy choices. Welfare is the sum of the values of the hires. The results also cover sequential hiring, Gaussian and Laplace noise, and the Mallows and Plackett–Luce ranking models.

## 4. Researcher Summary of Checked Results

Theorems 1–4 and the accompanying model and payoff comparisons come first. Theorems 5–9, Lemmas 1–8 and the remaining examples and formulas are in the appendices.

| Result | Comparison with the paper |
| --- | --- |
| Theorem 1 | **Exact under additional assumptions (very minor).** Expected candidate values must be finite. Two rankings must sometimes disagree on the first choice, and ranking probabilities must satisfy the same regularity conditions even for value profiles that never occur. |
| Theorem 2 | **Exact under additional assumptions (very minor).** For three candidates with Gaussian or Laplace noise, averaging over candidate values uses finite first moments. Fixed-value and variance results do not need them. |
| Theorem 3 | **Exact under additional assumptions (very minor).** The strict gain from independent rankings requires at least three candidates. With two the gain is zero. Each candidate’s value must have a finite first moment. |
| Theorem 4 | **Exact under additional assumptions (very minor); source clarification.** There must be fewer firms than candidates, and expected values must be finite. With equal numbers the last firm has no choice, so its best strategy need not be unique. Each round uses fresh rankings of the remaining candidates. |
| Gumbel–Plackett–Luce identification | **Exact with typos (very minor).** Gumbel noise of scale $s$ gives Plackett–Luce accuracy $\theta/s$. |
| Plackett–Luce strategy comparison | **Exact under additional assumptions (very minor).** With finite first moments, choosing the more accurate ranking weakly dominates the alternative against either strategy. |
| Plackett–Luce zero monoculture effect | **Exact under additional assumptions (very minor).** With finite first moments and equal accuracy, the second firm has the same expected payoff from a shared or independent ranking. |
| Equations (1), (4)–(5) and (7)–(8) | **Exact.** |
| Equation (2) | **Exact under additional assumptions (very minor).** Conditioning on first-choice disagreement requires positive probability. The proof uses measurable ranking probabilities and integrable payoffs. |
| Equation (3) | **Exact under additional assumptions (very minor); source clarification.** The payoff identity compares two rankings of equal accuracy and uses measurable ranking probabilities and integrable payoffs. |
| Equation (6) | **Exact under additional assumptions (very minor).** Expected values must be finite. As accuracy increases, rankings must approach the same fixed order even for value profiles that never occur. |
| Theorem 5 | **Exact under additional assumptions (minor); source clarification.** The proof uses local absolute continuity and an integrable derivative. Reading positive support as an everywhere positive density is tentative. |
| Theorem 6 | **Exact.** |
| Theorem 7 | **Exact.** |
| Theorem 8 | **Exact.** |
| Theorem 9 | **Exact.** |
| Lemma 1 | **Corrected result (minor).** The paper claims strict inequality for Laplace noise. Equality holds when the two intervals do not overlap. The weak inequality suffices for the proof of Theorem 2 with three candidates. The Gaussian inequality is strict as stated. |
| Lemma 2 | **Exact.** |
| Lemma 3 | **Exact.** |
| Lemma 4 | **Exact with source clarification.** The interpretation assumes at least two indices, positive probability weights and a strictly decreasing ratio. The intended scope is uncertain. |
| Lemma 5 | **Exact.** |
| Lemma 6 | **Exact.** |
| Lemma 7 | **Exact.** |
| Lemma 8 | **Exact.** |
| Appendix B counterexamples and smoothing | **Exact.** |
| Equations (A.1), (B.1)–(B.2) and (C.1)–(C.10) | **Exact.** |
| Appendix D.1 | **Formalization gap (substantive).** The comparison covers every nonempty subset of three candidates. The proof for larger populations is open. Theorem 9 compares expected values directly. |
| Equation (E.1) | **Exact under additional assumptions (very minor).** The strict gain requires at least three candidates. With two it is zero. |
| Equation (E.2) | **Exact under additional assumptions (very minor).** The proof assumes at least three candidates to obtain a strict pair. The displayed weak inequality also holds with two. |
| Equation (E.3) | **Exact under additional assumptions (very minor).** There must be at least three candidates for one pair to give a strict inequality. With two, the only pair gives equality. |

## 5. Remaining Boundaries and Gaps

**Appendix D.1.** The [likelihood-ratio inequality](docs/SOURCE_CLARIFICATIONS.md#likelihood-ratios) covers every nonempty remaining set in a population of three candidates. Its extension to arbitrary populations and exclusion sets is unproved. The proof of Theorem 9 establishes the required expected-value comparison without this stronger inequality.

## 6. Additional Assumptions Beyond Paper

- **Averaging over candidate pools.** Theorems 1–4 and the Plackett–Luce comparisons use [finite first moments](docs/SOURCE_CLARIFICATIONS.md#expected-payoffs). Theorem 1 and equation (6) also impose [regularity on every value profile](docs/SOURCE_CLARIFICATIONS.md#ranking-probabilities). Necessity of these conditions is unresolved.
- **Conditioning.** The comparison in Definition 2 requires [positive first-choice disagreement](docs/SOURCE_CLARIFICATIONS.md#first-choices). Equations (2) and (3) use measurable ranking probabilities and integrable payoffs.
- **Number of candidates.** [Theorem 3 and Appendix E](docs/SOURCE_CLARIFICATIONS.md#mallows-gains) require at least three candidates for a strict gain. [Theorem 4](docs/SOURCE_CLARIFICATIONS.md#sequential-hiring) requires more candidates than firms for uniqueness.
- **Theorem 5.** Local absolute continuity and an integrable derivative suffice for differentiating ranking probabilities. Their necessity is [unresolved](docs/SOURCE_CLARIFICATIONS.md#density-conditions).

## 7. Proof-Strategy Deviations

- **Appendix C.** The Gaussian proof corrects the sign in Lemma 1 and the factorization in (C.8)–(C.9). A separate argument establishes strict improvement at each finite cutoff. The [Laplace proof](docs/SOURCE_CLARIFICATIONS.md#laplace-inequality) uses a weak density comparison.
- **Theorem 9.** The proof compares cumulative probabilities of choosing better candidates directly, bypassing [the general likelihood-ratio claim](docs/SOURCE_CLARIFICATIONS.md#likelihood-ratios).
- **Appendix E.** The expansion for (E.3) changes the sign of one term. The [local calculations](docs/SOURCE_CLARIFICATIONS.md#local-proof-corrections) separate these proof repairs from the restrictions on strictness.

## 8. Proof Tricks Worth Reusing

Write the gain from independent rankings as an unconditional expectation with an indicator of first-choice disagreement. This separates the payoff identity from the positive-probability condition needed to interpret a conditional average.

## 9. Generalizations, Conjectures, and Extensions

[Theorem 4](docs/SOURCE_CLARIFICATIONS.md#sequential-hiring) allows weakly ordered values for weak optimality. [Lemma 4](docs/SOURCE_CLARIFICATIONS.md#weighted-averages) extends to real normalized weights when every ordered cross-product difference is nonnegative and at least one is positive.

## 10. Source Clarifications and Exact Readings

The Gumbel identification requires a [scale conversion](docs/SOURCE_CLARIFICATIONS.md#noise-scale). The readings of “positive support” in [Theorem 5](docs/SOURCE_CLARIFICATIONS.md#density-conditions) and “decreasing” in [Lemma 4](docs/SOURCE_CLARIFICATIONS.md#weighted-averages) are tentative. Equation (3) compares rankings of [equal accuracy](docs/SOURCE_CLARIFICATIONS.md#first-choices).

## 11. Paper Issues or Caveats

The two-candidate example limits the [strict Mallows gain](docs/SOURCE_CLARIFICATIONS.md#mallows-gains), and the last hire limits [strict uniqueness](docs/SOURCE_CLARIFICATIONS.md#sequential-hiring). The [paired-peak argument for Theorem 5](docs/SOURCE_CLARIFICATIONS.md#density-conditions) is a proposed counterexample outside the formalization.

## 12. Detailed Formalization Evidence

[PaperInterface.lean](PaperInterface.lean) contains the statements and proofs for the 48 entries in the [checked result index](audit/checked_results.json). Section 14 links the formulas, examples and other comparisons. Section 19 links the numbered theorems and lemmas.

## 13. Paper Assumption Provenance

The paper fixes a strict order on candidate values. This also applies almost surely when drawing a pool. [PaperDefinitions.lean](PaperDefinitions.lean) specifies the ranking families and preference conditions. The extra conditions for averaging, conditioning and differentiating are identified in Section 6.

## 14. Displayed Formula Provenance

Each numbered equation below has its own statement and proof. Equation (F.2) is the first-choice formula in Lemma 6, listed once in Section 19. The links for (D.1) apply to three candidates.

| Result | Statement | Proof |
| --- | --- | --- |
| Gumbel–Plackett–Luce identification | [Statement](PaperInterface.lean#L11215) | [Proof](PaperInterface.lean#L6906) |
| Plackett–Luce strategy comparison | [Statement](PaperInterface.lean#L11179) | [Proof](PaperInterface.lean#L6219) |
| Plackett–Luce zero monoculture effect | [Statement](PaperInterface.lean#L6820) | [Proof](PaperInterface.lean#L6694) |
| Equation (1) | [Statement](PaperInterface.lean#L10953) | [Proof](PaperInterface.lean#L289) |
| Equation (4) | [Statement](PaperInterface.lean#L11028) | [Proof](PaperInterface.lean#L427) |
| Equation (5) | [Statement](PaperInterface.lean#L11046) | [Proof](PaperInterface.lean#L442) |
| Equation (7) | [Statement](PaperInterface.lean#L11155) | [Proof](PaperInterface.lean#L6144) |
| Equation (8) | [Statement](PaperInterface.lean#L11912) | [Proof](PaperInterface.lean#L554) |
| Equation (2) | [Statement](PaperInterface.lean#L9645) | [Proof](PaperInterface.lean#L9601) |
| Equation (3) | [Statement](PaperInterface.lean#L9755) | [Proof](PaperInterface.lean#L9707) |
| Equation (6) | [Statement](PaperInterface.lean#L13465) | [Proof](PaperInterface.lean#L13331) |
| Appendix B (Definition 2) | [Statement](PaperInterface.lean#L10551) | [Proof](PaperInterface.lean#L7250) |
| Appendix B (Definition 3) | [Statement](PaperInterface.lean#L10585) | [Proof](PaperInterface.lean#L7389) |
| Appendix B (Gaussian mixture) | [Statement](PaperInterface.lean#L12413) | [Proof](PaperInterface.lean#L8159) |
| Equation (A.1) | [Statement](PaperInterface.lean#L12029) | [Proof](PaperInterface.lean#L2409) |
| Equation (B.1) | [Statement](PaperInterface.lean#L10630) | [Proof](PaperInterface.lean#L7506) |
| Equation (B.2) | [Statement](PaperInterface.lean#L10666) | [Proof](PaperInterface.lean#L7598) |
| Equation (C.1) | [Statement](PaperInterface.lean#L12063) | [Proof](PaperInterface.lean#L2839) |
| Equation (C.2) | [Statement](PaperInterface.lean#L12104) | [Proof](PaperInterface.lean#L2956) |
| Equation (C.3) | [Statement](PaperInterface.lean#L10853) | [Proof](PaperInterface.lean#L3086) |
| Equation (C.4) | [Statement](PaperInterface.lean#L11968) | [Proof](PaperInterface.lean#L3137) |
| Equation (C.5) | [Statement](PaperInterface.lean#L12352) | [Proof](PaperInterface.lean#L3165) |
| Equation (C.6) | [Statement](PaperInterface.lean#L11985) | [Proof](PaperInterface.lean#L3262) |
| Equation (C.7) | [Statement](PaperInterface.lean#L12008) | [Proof](PaperInterface.lean#L3309) |
| Equation (C.8) | [Statement](PaperInterface.lean#L12615) | [Proof](PaperInterface.lean#L3329) |
| Equation (C.9) | [Statement](PaperInterface.lean#L12640) | [Proof](PaperInterface.lean#L3398) |
| Equation (C.10) | [Statement](PaperInterface.lean#L12681) | [Proof](PaperInterface.lean#L3437) |
| Appendix D.1 (three candidates) | [Statement](PaperInterface.lean#L12729) | [Proof](PaperInterface.lean#L8655) |
| Equation (E.1) | [Statement](PaperInterface.lean#L12776) | [Proof](PaperInterface.lean#L8726) |
| Equation (E.2) | [Statement](PaperInterface.lean#L12801) | [Proof](PaperInterface.lean#L8799) |
| Equation (E.3) | [Statement](PaperInterface.lean#L12839) | [Proof](PaperInterface.lean#L8877) |

## 15. Library Lift Pass

Finite permutations, expectations, order comparisons and product probabilities support several ranking models. The two-firm payoffs, the random order of hiring and the sequential hiring experiment are specific to this application.

## 16. DAG Audit

The [Mallows proof](MallowsFirstHitMLR.lean) and [Theorem 9](MallowsDefinition1.lean) distinguish the likelihood-ratio comparison from monotonicity of the top remaining value. The [theorem interface](PaperInterface.lean) exposes these conclusions separately. This report includes no separate dependency diagram.

## 17. Validation Checks

For each of the 48 results, the statement and proof locations in Sections 14 and 19 match the [index](audit/checked_results.json). A proof entry applies to the statement with its listed hypotheses. The source comparison in Section 4 identifies every restricted or corrected result.

## 18. Paper Definitions Checked

Definition 1 describes how ranking probabilities and selection quality vary with accuracy. Definitions 2 and 3 describe preference for the first position and for weaker competition. Definition 4 is the four-point inequality used in the comparison of noise densities.

## 19. Named Theorem Statements Checked

| Result | Statement | Proof |
| --- | --- | --- |
| Theorem 1 | [Statement](PaperInterface.lean#L13701) | [Proof](PaperInterface.lean#L13578) |
| Theorem 2 | [Statement](PaperInterface.lean#L11620) | [Proof](PaperInterface.lean#L14012) |
| Theorem 3 | [Statement](PaperInterface.lean#L10356) | [Proof](PaperInterface.lean#L14029) |
| Theorem 4 | [Statement](PaperInterface.lean#L10477) | [Proof](PaperInterface.lean#L9102) |
| Theorem 5 | [Statement](PaperInterface.lean#L12202) | [Proof](PaperInterface.lean#L6085) |
| Theorem 6 | [Statement](PaperInterface.lean#L12158) | [Proof](PaperInterface.lean#L1884) |
| Theorem 7 | [Statement](PaperInterface.lean#L12258) | [Proof](PaperInterface.lean#L2533) |
| Theorem 8 | [Statement](PaperInterface.lean#L12313) | [Proof](PaperInterface.lean#L3485) |
| Theorem 9 | [Statement](PaperInterface.lean#L12694) | [Proof](PaperInterface.lean#L4559) |
| Lemma 1 | [Statement](PaperInterface.lean#L11940) | [Proof](PaperInterface.lean#L1488) |
| Lemma 2 | [Statement](PaperInterface.lean#L10733) | [Proof](PaperInterface.lean#L1998) |
| Lemma 3 | [Statement](PaperInterface.lean#L10786) | [Proof](PaperInterface.lean#L2217) |
| Lemma 4 | [Statement](PaperInterface.lean#L12863) | [Proof](PaperInterface.lean#L4132) |
| Lemma 5 | [Statement](PaperInterface.lean#L12906) | [Proof](PaperInterface.lean#L4175) |
| Lemma 6 | [Statement](PaperInterface.lean#L12934) | [Proof](PaperInterface.lean#L12948) |
| Lemma 7 | [Statement](PaperInterface.lean#L12995) | [Proof](PaperInterface.lean#L4232) |
| Lemma 8 | [Statement](PaperInterface.lean#L13017) | [Proof](PaperInterface.lean#L4277) |

## 20. Paper-Facing Statement Validator Ledger

The [index](audit/checked_results.json) identifies a source item, target and proof for each selected result. The four clauses supporting Theorem 2 share one entry. The comparisons for the three-candidate form of (D.1) and the domain of Lemma 4 are qualified in Section 4.

## 21. Source-Coverage Audit Ledger

The 48 selected results comprise 17 numbered theorems and lemmas, 25 displayed equations including (D.1), and six additional comparisons or examples. Numerical experiments, universal claims about simulation efficiency, and the proposed weakening for finite support are outside this coverage.

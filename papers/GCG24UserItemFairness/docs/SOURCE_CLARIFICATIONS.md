# User–item fairness tradeoffs

**Typos (very minor).** The model description miscounts new users and the center formula in Lemma 15 misses one type. Theorem 4’s guarantees are unchanged. The extra argument for unequal populations concerns the proof.

Source: [*User-Item Fairness Tradeoffs in Recommendations*](https://openreview.net/pdf?id=ZOZjMs3JTs).

## Theorem 4: population masses and positive tolerance ([Section 5, p. 7](https://openreview.net/pdf?id=ZOZjMs3JTs#page=7); [Appendix E, p. 39](https://openreview.net/pdf?id=ZOZjMs3JTs#page=39))

- Cold-start mass `1-beta` → `1-2 beta`, alongside two known-type masses of `beta` each. The corrected masses sum to one and match Appendix E's item equation. Theorem 4 retains `1/n < beta < 1/2`, where `n` is the number of items.

The high-fairness conclusion concerns positive tolerances. Both results allow any split of the new users between the two true preference types.

## Theorem 4: realized true-type proportions and proof route

**Without item fairness.** Recommend the two items in a mirror pair with equal probability, choosing a pair that maximizes the estimated value for new users. Known users receive their favorite item. Each new user gets at least half of the best possible utility whichever type they turn out to be. This gives the one-half bound for every realized population.

**With item fairness.** Appendix E computes a benchmark when the two true types have equal shares. Each known group already has share `beta`, so the proof can instead bound the benchmark for every realization. With $n$ items, maximal item fairness gives each type at least $1/(2n)$ of the probability on its favorite item under the construction. The true optimum is at least $1/(2n)$. The policy based on the estimated types gives some new user less than $\epsilon/(2n)$ in true normalized utility, so the price of misestimation exceeds $1-\epsilon$.

## Appendix E Lemma 15: center display (Appendix E, p. 38)

- The center formula omitting one mirrored known type → `lambda=1/(1+L_t)`, where `lambda` is the common normalized item utility and `L_t` the center pivot's utility-ratio sum. The [center-equation note](APPENDIX_E_LEMMA15_SOURCE_NOTE.md) compares the two formulas numerically.

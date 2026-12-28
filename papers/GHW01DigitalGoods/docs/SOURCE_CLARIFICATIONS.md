# Competitive Auctions and Digital Goods

The [SODA paper](https://www.cs.miami.edu/home/burt/learning/Csc597.052/docs/goldberg.pdf) supplies the numbering. For the comparison in Lemma 8.1 and the revenue bound in Theorem 8.2 we use the journal definition of monotonicity. The proof of Theorem 8.2 has a separate correction.

## Logarithmic domains

Write $T$ for the sum of the bids, $F$ for the best revenue from one price offered to all bidders, and $h$ for the highest bid after normalizing the lowest to one. The logarithms are base two.

### Finite bid range

**Theorem 4.1, additional assumption (very minor).** Some restriction is necessary. The cutoff of 2 is sufficient and can be lowered. If the highest bid is only 1.25 times the lowest, then $2\log_2(1.25)<1$. The printed bound would require the seller to collect more than the sum of all bids.

Lean proves $T\le(1+\ln h)F$ for all $h\ge1$. The indexed theorem uses $h\ge2$ to get $T\le2\log_2(h)F$. Solving $1+\ln h\le2\log_2(h)$ shows that $h\ge \exp(\ln 2/(2-\ln 2))\approx1.6996$ already suffices.

Here is a separate mathematical argument for sharpness across all bidder counts. With $n\ge h$ bidders, take bids $b_i=\min(h,n/i)$ for $i=1,\ldots,n$. Selling at 1 earns $n$, and a price attracting $i$ buyers earns at most $i b_i\le n$. Thus $F=n$. As $n$ grows, $T/F$ tends to the integral of $\min(h,1/x)$ from 0 to 1, which equals $1+\ln h$. Below the stated threshold some finite bid list therefore violates the printed bound.

### Number of bidders

**Corollary 4.2, additional assumption (very minor).** With $n$ bidders, the bound is $F \ge T/(4\log_2 n)$. At $n=1$ the denominator vanishes. The formal statement starts at $n=2$.

### Total bid bound

**Theorem 7.1, exact rate.** Let $W$ be the expected revenue from weighted pairing. The paper gives the order of growth as the bid ratio increases. The proof supplies a constant and a starting point. Its guarantee is $T \le 576\log_2(h) W$ when $T \ge 4h$ and $h \ge 2$.

### Fixed-price bound

**Theorem 7.2, exact rate.** With $F \ge 2h$ and $h \ge 2$, the explicit guarantee is $F \le 2304\sqrt{\log_2(h)} W$. The paper gives the rate as $h$ grows. The constant and starting point describe the finite inequality proved here.

### Matching example

**Theorem 7.2, tightness.** For integers $s \ge 2$, the example has $h=2^{s^2+2}$ and $W \le 6F/\sqrt{\log_2(h)}$. Thus the dependence on the square root of the logarithm occurs in both directions.

## Sampling convention

**Theorem 6.2, source clarification.** With $2m$ bidders, every set of $m$ bidders is equally likely to be the sample. A price chosen from the sample applies to the other $m$ bidders. The proof uses an integer $\alpha$ satisfying $\alpha h \le F$. Since each buyer pays at most $h$, at least $\alpha$ bidders buy at the best fixed price.

## Lemma 8.1 and Theorem 8.2

### Winning probabilities

**Lemma 8.1, journal Definition 8.1.** A bidder wins when the offer is at or below their bid. At the lower bid, the higher bidder is at least as likely to receive an affordable offer. Raising the threshold to the higher bid can only increase that probability. The proof works for any distribution of offer prices.

### Revenue bound

**Theorem 8.2, journal version.** We use [Definition 8.1 and Theorem 8.2 in *Competitive Auctions*](https://doi.org/10.1016/j.geb.2006.02.003). Suppose two bidders bid $b_i \le b_j$. At any price $x \le b_i$, bidder $j$ is at least as likely as bidder $i$ to receive an offer at or below $x$. Under this definition, expected revenue is at most $F$.

The result allows arbitrary probability distributions over nonnegative real prices, including prices that occur with positive probability.

### Jumps in offer prices

**Theorem 8.2, proof correction.** To draw an offer, choose a number $u$ uniformly between zero and one. Select the first price at which the probability of an offer at or below that price reaches or exceeds $u$. If the probability jumps past $u$, this still selects a price. Using the same $u$ for each bidder preserves each bidder’s distribution. The revenue bound is unchanged.

## Two-bid example

**Theorems 9.1 and 9.3, exact bound in the example.** Both bids $1$ and $H$ occur. For every integer $H \ge 2$ and every $\alpha>0$, the example has $F \ge \alpha H$ and the auction earns at most $2F/H$. As $H$ increases, the share of the benchmark can become arbitrarily small.

## Nonnegative sale prices

**Lemma 9.2 and Theorem 9.3, source clarification.** In these deterministic auctions a winner pays between zero and their bid. A losing bidder pays zero. The critical price in Lemma 9.2 is the threshold a bidder faces once the other bids are fixed.

## Anonymous bidding

**Theorem 9.3, source clarification.** The outcome for one bidder depends on their bid and the collection of other bids, including repetitions. Relabeling the bidders relabels the outcomes. In particular, two bidders submitting the same bid receive the same outcome.

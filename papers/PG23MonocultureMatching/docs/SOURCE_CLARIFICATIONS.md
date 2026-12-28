# Monoculture in Matching Markets

**Two formalization gaps.** Theorem 2 leaves one case of the weak comparison open. Proposition 6 establishes incentives for independent decisions. It leaves the common-score model open.

## Cutoff probabilities and support arguments

Connected support means there are no gaps between possible scores. It still permits point masses. For example, assign half the probability to zero and spread the rest uniformly over $[0,1]$. The support is the whole interval, yet half of all scores equal zero.

### Lemma 2

**Additional assumptions.** The supply of seats is positive and smaller than the mass of applicants. Each exact score at a college has probability zero. The latter rules out an entire group of applicants tying at the cutoff. The proof uses these conditions to obtain a unique common cutoff.

### Proposition 3

**Additional assumption (very minor).** At cutoff $P$, an applicant with value $v$ meets the threshold if $v+X\ge P$. The formula uses $v+X>P$. The difference in probabilities is $\Pr(X=P-v)$, which vanishes when the noise has no point masses.

### Corollary 4

**Additional assumptions (very minor).** With two colleges, uniform values on $[0,1]$, total supply $S$ and zero noise, both systems set the cutoff at $1-S$. A strict comparison needs variation in the noise. The proof also assumes no positive mass at any score.

### Theorem 1

**Additional assumptions (very minor).** The argument excludes point masses in applicant values and in noise. The welfare limit uses $\mathbb E[|v|]<\infty$, so average welfare exists. The strict comparison uses two distinct points in the noise support.

### Theorem 2

**Formalization gap, statement correction and additional assumptions.** With one college there is only one score. The two systems give every applicant the same probability of admission to that college. This satisfies the weak inequality but contradicts strict improvement. The [checked statement](../PaperInterface.lean#L887) requires at least two colleges for both comparisons in part (i).

The proof uses noise with no point masses to equate the two cutoff probabilities in Proposition 3. The eventual advantage in part (iii) also uses values with no point masses.

### Lemma 5

**Additional assumption (very minor).** Here some students can apply to more colleges than others. As in Lemma 2, the proof rules out a positive mass of applicants at an exact score.

### Theorem 3

**Additional assumption (very minor) and source clarification.** Compare students with different application limits in the same market. The comparison uses feasible numbers of applications that occur with positive probability. The [supplement](../SourceSupplement.lean#L14) derives the baseline cutoff equation for the same total supply from market clearing. It assumes values have no atoms.

Noise may have atoms. An applicant with value $v$ and $k$ independent attempts succeeds with probability $1-\Pr(X<P-v)^k$. This probability grows strictly with $k$ when $P-v$ lies inside the noise support.

### Proposition 7

**Proof correction.** The claim concerns two interior points of the support. The interval between them has positive mass, so the distribution function increases. The proof need not assign a value of zero to the distribution function at the lower endpoint. A point mass there makes that value positive.

### Proposition 8

**Additional assumption (very minor).** The uniform law on $[0,1]$ assigns zero probability to the singleton $\{1/2\}$. The checked claim covers open intervals that meet the interior of the support.

## Welfare and the application game

### Proposition 6

**Formalization gap (substantive) and source clarification.** Students choose exactly $k$ colleges before they learn their scores. They receive the value of their best offer or the outside option if no offer arrives. The [proof](../ProofInterface.lean#L1762) shows that switching applications cannot raise expected utility when admission decisions are independent with the same probability of success.

For two applications with admission probability $p$ at each college, independent decisions give at least one offer with probability $1-(1-p)^2$. A shared score and equal cutoffs give an offer with probability $p$. That dependence is the missing case. Switching between sets with the same favorite need not cause a strict loss.

## Uniform maximum-concentration example

**Formula correction (very minor).** The footnote means $1-n/(n+1)$ and $(n-1)/n$ →
  $\mathbb E[X^{(n)}]=n/(n+1)$; Chebyshev
  denominator $\varepsilon$ → $\varepsilon^2$. Here $X^{(n)}$ is the
  maximum of $n$ iid uniform-$[0,1]$ draws. Its variance is
  $n/[(n+1)^2(n+2)]$, so the corrected tail bound is
  $n/[\varepsilon^2(n+1)^2(n+2)]\to0$ for every $\varepsilon>0$.
  The illustrative maximum-concentration conclusion follows; this is not a
  premise of the named results.

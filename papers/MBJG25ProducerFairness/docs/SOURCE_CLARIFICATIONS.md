# Prior-weighted ratings

## Theorem 3.1: variance at Bernoulli endpoints

**Statement correction.** The model allows every quality $0\le q_v\le1$. Theorem 3.1 claims that conditional variance decreases strictly as prior strength increases throughout this quality range. The strict decrease holds for $0<q_v<1$.

At $q_v=0$ every rating is negative. At $q_v=1$ every rating is positive. In either case the observed count is certain, so variance is zero at every prior strength. The squared-bias conclusion is unchanged. In both Theorems 3.1 and 3.2, time counts a positive number of binary ratings.

## Appendix D, Equation (20): Beta prior shape

**Typo.** The prior with mean $C$ and unit strength is $\mathrm{Beta}(C,1-C)$. The paper prints $\mathrm{Beta}(C,1)$. With prior strength $m>0$ and $0<C<1$, the distribution is $\mathrm{Beta}(mC,m(1-C))$. This yields the displayed posterior mean $(k+mC)/(n+m)$ after $k$ positive reviews among $n$ ratings.

## Appendix E, Equation (21): Dirichlet posterior average

**Formula correction.** The printed average depends only on the observed counts $N_j$. Including the prior counts $\hat{\alpha}_j$ for each rating $r_j$ gives
$$
\frac{\sum_j(\hat{\alpha}_j+N_j) r_j}{\sum_j(\hat{\alpha}_j+N_j)}.
$$
Setting the prior counts to zero recovers the sample average whenever the sample is nonempty. The all-zero vector does not define a proper Dirichlet prior.

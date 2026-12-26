# Source Formula Domains

Source: Freund and Schapire, [*A Decision-Theoretic Generalization of On-Line
Learning and an Application to Boosting*](https://doi.org/10.1006/jcss.1997.1504).

## Lemma 1 and Theorem 2: the Hedge parameter endpoints

Figure 1 allows $\beta\in[0,1]$. The checked execution uses
$0<\beta\leq1$: at $\beta=0$, a positive-loss round can eliminate every
weight and leave the next normalized allocation undefined. The source does
not specify that endpoint execution. This is an algorithm-definition
clarification; it does not refute an extended endpoint guarantee.

Theorem 2's logarithm and divisor have the ordinary finite-real domain
$0<\beta<1$. A zero initial comparator mass gives the vacuous extended-real
bound $+\infty$, so no positive comparator-mass assumption is added.

## Theorem 6 and Equations (21)–(22): endpoint executions

The source permits observed errors $\epsilon_t\in[0,1]$. Its finite
Figure 2 execution uses $\beta_t=\epsilon_t/(1-\epsilon_t)$ and logarithmic
voting weights. The checked product and KL bounds use
$0<\epsilon_t<1$, including errors above one half. Equation (22) therefore
has $-1/2<\gamma<1/2$ when $\epsilon_t=1/2-\gamma$.

At closed-error endpoints, the product bound still has a meaningful value,
but a final-hypothesis or stopping convention is needed to define the
execution. The source does not supply one. The clarification concerns that
missing algorithm definition, rather than the use of finite real numbers
alone or a demonstrated false error bound.

## Theorems 10–12: endpoints in the variant algorithms

The checked M1 and regression executions use $0<\epsilon_t\leq1/2$;
M2 uses $0<\epsilon_t<1$. The upper-half stopping regime of M1 and
regression is already in Figures 3 and 5. Their admitted zero-error case
still needs a return or vote convention; Figure 4 likewise leaves its
pseudo-loss endpoints without a classifier or continuation convention.
These are the same kind of execution ambiguity as in Figure 2. No
necessity for excluding endpoints from every possible extension is claimed.

## Lemma 4 and Theorem 5: tuning domains and closed formulas

Theorem 5's displayed tuning $g(\widetilde L/\log N)$ similarly exposes
$\widetilde L>0$ and $N>1$ on its effective finite domain.

Lemma 4 agrees with the printed tuning on its positive-loss-bound domain.
The checked target also supplies the closed branch $\beta=0$ at
$\overline L=0$; its hypotheses force $L=0$, and the conclusion reduces to
$R\leq R$. That stronger algebraic branch does not replace the source
formula with a different guarantee or claim that the authors supplied a
value for $g(0)$.

Equation (23) uses the source's positive weak-bias convention and the
nontrivial accuracy regime $0<\epsilon<1$. The omitted accuracy endpoint
is the trivial probability bound; no endpoint execution theorem is inferred.

## Theorem 9: the normalized soft vote

The source divides by the total logarithmic vote and applies
$F:[0,1]\to[0,1]$. The checked statement records a nonzero denominator and
normalized votes in that stated domain. These make the source expression
well-defined; they do not assert that arbitrary signed vote averages always
lie in $[0,1]$ or establish such a range implication from generic AdaBoost
admissibility.

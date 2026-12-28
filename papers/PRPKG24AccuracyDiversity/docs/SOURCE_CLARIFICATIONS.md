# Source Clarifications: Accuracy-Diversity

## Clarified regularity conditions

This memo explains the model readings, additional conditions and statement
repairs distinguished in the report's result table. Their roles differ by
result; a condition used by the checked theorem need not be necessary for every
formulation of the source claim.

- For Corollary 1 and Theorem 1(ii)--(iv), the checked all-coordinate
  statement uses $p_t>0$ for every named type, a fixed $k>0$, and one selected
  optimal recommendation sequence at each total. Fixed $k$ is explicit in
  Section 3 and Corollary 1; Section 1.1 defines a selected maximizing set,
  and Appendix D.1 selects a maximizing allocation at each budget. Positive
  type probabilities are additional conditions in these checked results.
  The nonnegative-weight notation also admits zero weights, but their
  all-coordinate power profile needs a support convention, including $0^0$
  when $\gamma=0$. No claim about those coordinates or every tied optimizer
  is inferred from the selected positive-support result.
- Lemma 1 represents “has a probability density” by an actual probability
  measure with nonnegative, measurable, integrable density relative to
  Lebesgue volume. This is the usual meaning of a density. Separately, its
  checked top-$k$ loss asymptotic assumes support on a finite nondegenerate
  interval $[L,M]$. The archival lemma says only bounded above, so the finite
  lower endpoint is an additional assumption. Nonnegativity of a density
  does not imply nonnegativity of the values. The checked statement does not
  establish the full lower-unbounded source claim; neither necessity of the
  lower endpoint nor a counterexample to that claim is established here.
- Theorem 1(ii)'s direct bounded-density statement additionally uses
  nonnegative conditional values almost surely and a finite interval $[L,M]$
  with $0<M$ and $0<M-L$. The source states an upper endpoint and a density
  tail; the checked theorem uses the nonnegative item-value interpretation.
  The full result for arbitrary translated or lower-unbounded laws is not
  established by this reading, nor is a counterexample to those cases claimed.
- Lemma D.2's integral asymptotic uses a law supported on a finite interval
  $[L,M]$, with $L<M$. The finite lower endpoint is additional to the appendix's
  bounded-above formulation. The checked result retains the stated
  $a^{-1/\beta}$ asymptotic with an explicit coefficient; the density/tail
  convention is separate from this support condition.
- For Proposition 4, write the preference measure as normalized sphere volume
  with an a.e.-measurable density that is positive almost everywhere, and take
  the nonconstant radial kernel to be continuous with values in $(0,1]$. The
  density need not be continuous: it transfers sphere-volume null sets to the
  preference law, while kernel continuity rules out a pointwise Laplace
  supremum supported only on a null spike.

## Value and type-support restrictions

- **Theorem 1(i), additional assumptions (very minor) and source clarification.** The number of items a user consumes stays fixed and positive. Each type has positive probability. Item values are nonnegative, with positive probability both at the maximum and below it. If every item has the same value, many different allocations can be optimal once each type has enough items.

## Proposition 2 and the finite uniform model

- Relaxed allocation $a_t=N s_t-1$ → $(N+T)s_t-1$, where $s_t=\sqrt{p_t}/\sum_j\sqrt{p_j}$, $p_t$ is type weight, $T$ the type count, and $N$ the budget. The printed coordinates sum to $N-T$, not $N$.
- **Finite constant and sequence limit:** $(T+1)/N$ → $(2T+1)/N$ for each positive $(N,k)$ satisfying $k+1\le N\min_t s_t-T$. The printed bound fails on a source-admissible instance: `Proposition2Counterexample.lean` gives $T=10$, $N=2000$, $k=1$, positive probabilities, and a globally optimal allocation whose fifth-type error exceeds $11/2000$. For any optimal allocation sequence whose $k(N)$ is positive and satisfies the same eligibility inequality eventually, the checked corrected bound yields the square-root-share limit.
- **Source clarification.** the source writes $p_m$ in the eligibility threshold. The proof supports reading it as the least type likelihood after relabeling, although the setup does not explicitly order the labels.

## Theorem 2: independent rank-varying Bernoulli values

**Source clarification and very minor additional assumptions for parts (i)–(iii).** Items succeed independently. At a given rank the probability is the same across types. It can vary from one rank to the next, as the formula before Theorem 2 specifies.

- For rank $i$ starting at one, the success probability is $c(i+d)^{-\alpha}$. Lean uses $c>0$, $d\geq 0$ and a first probability strictly below one. If the first item always succeeds, one item per type achieves the maximum payoff. There is no constraint on how to allocate the remaining items.
- Lean assumes every type has positive probability. In part (i) a type that nobody prefers can get no items, contradicting equal limiting shares. In parts (ii) and (iii) the exponent on the preference probability is positive, so the formula assigns such a type a zero share.
- To see why the latter formula extends, move an item from a type nobody prefers to one with positive probability. Its chance of success is positive and every earlier item has some chance of failing. The move strictly increases expected payoff. Thus an optimum uses only the positive-probability types. Applying the checked formula to those types gives the same denominator because every omitted term is zero. This last step is a mathematical observation outside the Lean proof.
- The all-consumed $p_t^{1/\alpha}$ formula at $\alpha=0$ → choose a type of maximal $p_t$ separately at zero exponent. In part (iv), the first success probability may equal one. At a positive exponent the checked power law uses positive type probabilities and positive scale. In this all-consumed case, cross-type independence is unnecessary because the objective conditions on the selected type.

## Theorem 1 and Appendix Lemma D.1 share asymptotics

Here $h(a)$ is one type's expected top-$k$ value from an allocation of $a$ items (or the abstract one-type objective in D.1), and $p_t$ is type $t$'s selection probability.

- The all-type finite-discrete Theorem 1(i) route explicitly uses positive type weights and a nonnegative common value law with a positive top value, a strictly lower nonnegative second bound, and positive mass at the top and below it. These conditions support divergence of every optimal allocation coordinate; the present theorem does not establish an all-coordinate limit without them.
- D.1(i)'s $B>0,\ \sigma<0$ in $\log(A-h(a))/(B a^\sigma)\to1$ → $B<0,\ \sigma>0$ and eventually $A-h(a)>0$, describing approach to saturation $A$. Under the printed signs, weights $(1/4,3/4)$, $h(a)=1-1/(a+1)$, $A=2$, $B=1$, and $\sigma=-1$ satisfy the limit but give square-root shares rather than uniform shares.
- D.1's power-branch comparison of original objectives → comparison of deficits $A-h(a)$; a strict deficit ratio need not reverse the objective ratio as both objectives tend to $A\sum_t p_t$. The logarithmic branch maximizes, rather than minimizes, $\sum_t p_t\log(x_t)$, where $x_t$ are allocation shares. The logarithmic and sublinear-power branches use strict discrete concavity, and all four branches require positive weights for asserted coordinates.

## Order statistics and integer rounding

- Exponential/Pareto marginal and strict-concavity statements → eventual statements on valid order-statistic ranks. The exponential rate is $\lambda>0$; for fixed upper-rank offset $r$, $\mu(q-r,q)-\log(q)/\lambda\to(\gamma_{\mathrm{EM}}-H_r)/\lambda$, where $\mu$ is the expected order statistic and $H_r$ the harmonic number; $\gamma_{\mathrm{EM}}$ is the Euler–Mascheroni constant. The Pareto density is $\alpha x^{-\alpha-1}$ on its support, with $\alpha>1$.
- Lemma D.5's convex maximization wording → strictly concave maximization. For real/integer fixed-sum maximizers $x,a$ across $m$ coordinates, the checked window is $\lfloor x_t\rfloor<a_t+m$ and $a_t<\lfloor x_t\rfloor+m$. A derivative-free strict-concavity comparison supplies the rounding argument.

## Proposition 4

- Equation (18)'s membership in an infimum → the real inequality $\Gamma(\pi)\le\Gamma(\alpha)$ for every profile $\alpha$, with $\pi$ uniform and $\Gamma$ the source objective. Equation (20)'s unweighted surface integral → the preference-weighted measure in Equation (17); full support does not equate those finite integrals.
- The checked Proposition 4 endpoint uses the additional density and radial
  continuity conditions above. Their necessity is not established by the
  supplied comparison evidence. They have distinct roles;
  neither asserts continuity of the preference density. The separate Equation
  (18) type correction and Equation (20) finite-measure repair remain visible
  in the preceding bullet.

## All-consumed and Bernoulli endpoints

- **Theorem 1(v), additional assumption (very minor) and source clarification.** A nonnegative common mean makes it optimal to allocate everything to one of the most likely types. This describes an optimum. If the mean is zero, all allocations tie. A negative mean reverses the ordering.

- Theorem 3's log-share formula → $0<q_t<1$ for every Bernoulli parameter, so $1/\log(1/(1-q_t))$ is finite and defined.
- **Corollary 3, additional assumptions (very minor) and source clarification.** Shares approach equality as the number of items grows. Each type must have positive probability and $0<q<1$. With at least two types and $q=1$, one item per type suffices and the remaining items can be split unevenly.
- The logarithmic share in Theorem 3 and the equal share in Corollary 3 are
  positive for every type when its success probability lies between zero and
  one. If nobody prefers a type, allocating no items to it can be optimal.
  Both results therefore require every type to have positive probability.
  This issue is separate from a success probability of one.

# Qualifications to the hiring results

These notes use [Kleinberg and Raghavan, arXiv v2](https://arxiv.org/abs/2101.05853v2). In the two-firm model, each firm hires its highest-ranked available candidate. A shared algorithm gives both firms the same ranking. Human evaluators draw independent rankings conditional on the same candidate values.

## Expected payoffs

Theorems 1–4, equation (6) and the Plackett–Luce payoff comparisons assume that each candidate value has a finite first absolute moment. The absolute value of any hire is bounded by the sum of absolute candidate values. This condition suffices for integrability. Its necessity for every comparison is unknown.

For Plackett–Luce rankings, increasing accuracy weakly improves a firm's payoff whichever method its competitor uses. Equal accuracies can tie. With independent rankings of equal positive accuracy, the expected first-minus-second value conditional on different top choices is zero. The second firm therefore has no expected gain from switching between shared and independent rankings.

## First choices

Definition 2 first draws candidate values, then two independent rankings conditional on those values. The conditional gain is the expected difference between the first and second values in one ranking, given that the two rankings disagree on first place. This reading requires positive probability of disagreement at each positive accuracy. The paper gives no convention when this event has probability zero.

Equation (2) equates positivity of that gain with a strict preference by the second firm for an independent ranking. Equation (3) uses equal accuracy for the two rankings. The independent-minus-shared payoff difference equals the unconditional expectation of the first-minus-second value times the indicator of disagreement. Both formulas use measurable ranking probabilities and integrable payoffs.

## Ranking probabilities

For Theorem 1 and equation (6), the probability of each ranking must vary measurably with candidate values. As accuracy increases, those probabilities are continuous and differentiable at positive accuracy and converge to a point mass on a fixed central order. The proof imposes all three accuracy conditions on every value profile, including those outside the support of the candidate distribution. Whether that extra scope is needed remains open.

Equation (6) gives an intermediate algorithm accuracy at which a firm facing the algorithm is indifferent between the two methods. The equality holds after averaging over candidate values.

## Three candidates

Theorem 2 uses Gaussian or Laplace noise with standard deviation $1/\theta$ at accuracy $\theta>0$. For three candidates, both laws yield positive first-choice disagreement and the two preferences in Definitions 2 and 3. The outer averages use [finite first moments](#expected-payoffs). Ranking events are finite intersections of measurable score comparisons, and the bound on hire values also controls the joint payoffs. The results for a fixed value profile and for the variance use no distribution over values.

## Mallows gains

With two candidates of values 1 and 0, both are hired and total welfare is always 1. Conditional on two independent rankings disagreeing on first place, each ordering of their two top choices is equally likely. The conditional gain is zero. Theorem 3 and equation (E.1) therefore require at least three candidates for strict gain.

For independent Mallows rankings $\pi,\tau$ and candidates $i,j$ in central order, the comparison in (E.3) is

$$
\Pr(\pi_1=i,\pi_2=j)\Pr(\tau_1\ne i)
\ \geq\
\Pr(\pi_1=j,\pi_2=i)\Pr(\tau_1\ne j).
$$

The proof needs at least one strict pair. It obtains one when there are at least three candidates. With two candidates the only pair gives equality. The weaker comparison in (E.2) also holds then, but the checked statement includes a strict pair and uses at least three candidates.

## Sequential hiring

Theorem 4 compares the choices of $K$ firms hiring from $N$ candidates, with $K<N$. At a fixed remaining set the firm evaluates fresh rankings before observing them. The Mallows center stays fixed. These are ex ante comparisons, without updating a posterior from earlier hires.

Write $\phi_H$ and $\phi_A$ for human and algorithm accuracy. If $\phi_H\geq\phi_A$, having every firm choose a human evaluator is optimal even with weakly ordered values. Strict uniqueness uses $\phi_H>\phi_A$ and strictly ordered values. With $K=N$, the last firm has just one candidate, so strict uniqueness fails even if human accuracy is higher. The proof of weak optimality also uses $K<N$.

## Noise scale

Section 3.1 identifies Gumbel and Plackett–Luce rankings using the same numerical accuracy. With noise scale $s$, the actual weights are $\exp(\theta x_i/s)$ for candidate values $x_i$. A scale-one Gumbel has variance $\pi^2/6$, so unit variance gives $s=\sqrt{6}/\pi$ and inverse temperature $\pi\theta/\sqrt{6}$.

## Density conditions

Theorem 5 states differentiability of the density and positive support on the real line. The checked proof uses local absolute continuity and an integrable almost-everywhere derivative. It reads positive support as an everywhere positive density. This interpretation is tentative. Full topological support alone does not require positivity at every point.

Ranking $x_i+\varepsilon_i/\theta$ is equivalent to ranking $\theta x_i+\varepsilon_i$. The probability of each ranking is then an integral over a fixed region of translated densities. The stated regularity allows differentiation of these translations in $L^1$, including for Laplace density at its corner. Their necessity remains open.

A proposed counterexample uses a smooth positive density with narrow peaks in pairs one unit apart. Put bumps of height $k^6$ and width proportional to $k^{-12}$ at $4k$ and $4k+1$ for $k\geq2$, add a Gaussian background and normalize. Each pair contributes order $k^{-6}$ to the mass but order one to the overlap of the density with a translate by one. For two candidates that overlap controls the derivative of the probability of ranking the better candidate first. This is a proposed argument about the printed hypotheses, outside the formal proof.

## Laplace inequality

**Lemma 1, corrected result (minor).** The paper states a strict inequality for Laplace noise. The weak inequality suffices for the three-candidate proof of Theorem 2. In Appendix C, let $f(x)=\exp(-\lambda\lvert x\rvert)$ with $\lambda>0$. For $a>b$ and $c>d$ the valid comparison is

$$
f(a-c)f(b-d)\geq f(a-d)f(b-c).
$$

It is strict exactly when the open intervals $(b,a)$ and $(d,c)$ overlap. At $(a,b,c,d)=(3,2,1,0)$ the two absolute-value sums both equal 4. This gives equality even for the unit-variance Laplace rate $\lambda=\sqrt{2}$. The later three-candidate argument uses the weak density comparison and proves strict payoff improvement separately.

## Weighted averages

Lemma 4 assumes normalized weights and says $p_i/q_i$ decreases. One possible reading uses at least two indices, positive probability weights and a strictly decreasing ratio. The wording does not settle each convention.

The proof works for real weights each summing to one, provided $p_iq_j-p_jq_i\geq0$ for all $i<j$ and at least one pair gives a strict inequality. For strictly increasing outcomes $y_i$, this gives $\sum_i p_i y_i<\sum_i q_i y_i$. Positive denominators and strictly decreasing ratios imply the cross-product conditions.

## Likelihood ratios

In (D.1), let $P_\phi(i)$ be the chance that candidate $i$ is ranked first among the remaining candidates under the Mallows law of accuracy $\phi$. For $\phi'>\phi>1$ and remaining candidates $i,j$ in that central order, the displayed comparison is

$$
\frac{P_\phi(i)}{P_{\phi'}(i)}<\frac{P_\phi(j)}{P_{\phi'}(j)}.
$$

The proof covers arbitrary exclusions within a three-candidate population. The general inequality for arbitrary population sizes and exclusion sets remains unproved. Theorem 9 establishes monotonicity of the expected best remaining value directly from cumulative selection probabilities. That conclusion does not imply the stronger likelihood-ratio assertion.

## Local proof corrections

- **Lemma 1, Gaussian case.** The squared-distance difference $(a-c)^2+(b-d)^2-(a-d)^2-(b-c)^2$ equals $-2(a-b)(c-d)<0$. This reverses the last comparison in the printed calculation and proves the strict density inequality.
- **Appendix C.1.** A nonnegative derivative that is positive somewhere need not keep a function strictly below its limit at every finite cutoff. The Laplace argument proves a strict gap for each cutoff directly. For Gaussian noise the derivative is positive at every cutoff.
- **Equations (C.8) and (C.9).** Factoring out the positive prefactor gives the bracket $g(t)[\delta\sqrt{\pi}+1/g(t+\delta)]-1$, where $g(t)=(1+\operatorname{erf}(t))e^{t^2}$ and $\delta$ is the positive normalized value difference. The printed later rewrite has these parentheses.
- **Equation (E.3).** In the swapped-term expansion, the coefficient of $\Pr(\tau_1=i)$ contributed by the second product is $+\phi^{-(\lvert i-j\rvert+1)}$, replacing the printed negative sign. The restriction on strictness is separate.

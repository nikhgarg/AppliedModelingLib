# Loss functions, majority rankings and tie-breaking

These notes compare the formalized results with the [NeurIPS 2024 paper](https://proceedings.neurips.cc/paper_files/paper/2024/hash/9328208f88ec69420031647e6ff97727-Abstract-Conference.html). A ranking is feasible if a linear reward can put the candidates in that order. A pairwise majority consistent (PMC) ranking follows the strict majority on every pair.

## Loss assumptions

Lemma 3.2 occurs in the proof of Theorem 3.1 after the authors choose a negative $x$ with $\ell(x)<\ell(0)$. It inherits the theorem's nonnegative loss, which is either nondecreasing and convex or strictly convex. The proof treats improvement at a positive input separately.

## Perturbing the copies

In the six-candidate construction, a candidate and its copy have identical features at perturbation $\varepsilon=0$. The weak comparison in Lemma 3.4 holds with equality at every parameter. It gives no margin for changing $\varepsilon$.

Lemma 3.5 uses the stronger inequalities $\theta_1>0$ and $\delta\theta_2<\theta_1$ for every minimizer of the original three-candidate loss. Lemma 3.3 gives $\theta_1>A_3>0$ and $\theta_2<A_4$. Choosing $\delta>0$ with $\delta A_4<A_3$ proves both inequalities in this construction.

For every sufficiently small positive perturbation, the infimum on the closed half-space where the copy weakly outranks its original strictly exceeds the unrestricted infimum. The proof bounds the loss outside a compact set and uses uniform continuity inside it. The argument does not derive this strict gap from the weak comparison alone.

## Local proof corrections

- **Theorem 3.1, positive input.** The displayed comparison becomes $\inf_{y\leq 0}\ell(y)>\inf_y\ell(y)$. Nonpositive inputs have loss at least $\ell(0)$, and some positive input does better.
- **Appendix A.1.** The four-point argument uses one-sided derivatives of the convex loss. The points in the threshold calculation are $-w,-w/2,w/2,w$, replacing the later shorthand $-2w,-w,w,2w$.
- **Footnote 7.** The parameter $(\delta,2)$ gives the required order $a\succ a'\succ b\succ b'\succ c'\succ c$. The printed $(1,1)$ reverses the last pair because $c'$ has features $(-\varepsilon,\delta\varepsilon)$ and $0<\delta<1$.

## Majority examples

The paragraph after Theorem 3.7 places the infeasible majority ranking in the wrong example. In Appendix A.6, strict majority comparisons form a cycle, so no PMC ranking exists. In Appendix B every submitted ranking is feasible and the unique PMC ranking is infeasible. The C1 impossibility in Theorem 3.7 uses the first example.

## Copeland ties

Theorem 4.3 uses Leximax Copeland subject to Pareto optimality (LCPO). When several eligible candidates have the same Copeland score, one priority order decides between them for every profile. Consider two copies each of $BAC$, $ACB$ and $CBA$, with all rankings feasible. Every candidate wins one pairwise contest. Change one $BAC$ ballot to $ABC$. Candidates $A$ and $C$ still tie for first. The rule could pick $A$ before the change and $C$ afterward, even though the voter raised $A$. The proof does not establish that a fixed priority is the weakest sufficient condition.

## Kemeny ties

Theorem C.3 interprets consistent tie-breaking as follows. When other minimizers disappear, the selected ranking stays selected if it still minimizes disagreement. If two electorates choose the same ranking, additivity makes the minimizers for the combined electorate the intersection of their two minimizer sets. This consistency then gives separability. A fixed priority over rankings suffices.

Theorem C.5 uses a different argument for the Pareto-constrained rule. In the first profile, every minimizer has disagreement 30. Equality requires exactly one reversed cyclic block and no inversions across blocks, leaving the six submitted ballots. For each choice, the second profile contains two copies of the chosen ballot and a third ballot reversing the comparison between candidates 1 and 2. It imposes no global tie-breaking rule.

## Plurality ties

Theorem C.6 fixes one priority for equal first-place totals. To see what can go wrong with arbitrary tie choices, start with ballots $CBA$ and $ABC$, written from best to worst. Raise $A$ on the first ballot to obtain $CAB$. The first-place counts stay tied at one each for $A$ and $C$. A profile-dependent choice can select $A$ before the change and $C$ afterward, violating winner monotonicity. This does not settle which weaker consistency conditions suffice.

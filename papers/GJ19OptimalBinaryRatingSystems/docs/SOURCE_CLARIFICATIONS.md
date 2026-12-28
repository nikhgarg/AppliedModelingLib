# Source Clarifications: GJ19 Optimal Binary Rating Systems

Source line numbers refer to the retained publication text and supplement.

## Local formulas and proof clarifications

- **KL footnote 6, main lines 519–526:** $a\log(b/a)+(1-a)\log((1-b)/(1-a))$ →
  $a\log(a/b)+(1-a)\log((1-a)/(1-b))$. Both ratios are reversed.
  The latter is the standard nonnegative divergence used in the proof; this
  is a local definition typo, with no added premise.
- **C.5 endpoints, Appendix C lines 1593–1599:** repeated $t_0=1$ →
  $t_{M-1}=1$, alongside $t_0=0$, for an $M$-level rating vector.
- **Algorithm 1, Appendix B lines 779–837:** outer midpoint →
  $j_{M-2}=(u+\ell)/2$, where $u,\ell$ are the current bounds; both endpoint
  rates use the candidate vector, and the final helper call includes its
  target-rate argument. The main-paper description determines these choices.
- **First endpoint rate, Appendix C lines 2206–2226:**
  $-g_1\log t_1$ → $-g_1\log(1-t_1)$, where $g_1$ is the first matching rate
  and $t_1$ the first interior level.
- **Lower-bound notation, Appendix C lines 1586–1597:**
  $t_1\ge O(M^{-3})$ is read as $t_1\ge c/M^3$ for some fixed $c>0$.
  This is an intermediate lower bound on the first positive rating level;
  the runtime proof derives the grid-to-source-logarithm bound below.
- **Uniformity, Appendix C lines 1081–1141:** full-square uniform rate
  convergence → separated-cell or weighted essential-infimum arguments.
  The full-square claim fails near the diagonal; the rate proof uses the
  separated domain.
- **Remark C.2, Appendix C lines 1321–1325:** joint strict convexity →
  interior continuity, zero value on the diagonal, positivity off it, and
  strict coordinatewise separation. Multiple diagonal minima preclude joint
  strict convexity.

## Lemma C.7: finite-rate refinement

The unqualified dyadic display is read on its finite-rate domain: at least
three rating levels ($N\ge2$ in that display). The deterministic two-level
endpoint has zero error and extended rate $+\infty$ and is treated separately.
This is a Very minor endpoint-domain clarification. The checked one-fifth
refinement bound also applies to all integer level counts in the finite-rate
domain.

## Theorem 3.2: an explicit grid and runtime bound

- **Fixed-matching-function bound:** for each fixed source matching
  function $g$, one constant $C_g>0$ works for every proper quality partition,
  every $M=m+2\ge2$, and every $\epsilon>0$. The selected target bounds search
  calls by $M C_g[\log_2(M/\min\{\epsilon,1\})]^2$ and proves additive
  epsilon-optimality for the actual cross-bin rate. For $0<\epsilon\le1$,
  this is the advertised $O(M\log^2(M/\epsilon))$ bound. The constant may
  depend on $g$; a single constant over all admissible $g$ is not asserted.
- **Cost and source-comparison scope:** the count is one outer comparison per
  outer iteration plus $(M-3)$ inner comparisons per inner depth. The
  all-level target includes $M=2$ with zero search calls and the exact
  three-level branch. Primary-cut search, coefficient evaluation and writing
  the output are outside this count. The polynomial source-grid bound and
  logarithm comparison are proved in `SourceRuntimeBound.lean`; the selected
  theorem uses essential matching coefficients under the essential-coefficient
  reading and evaluates the cross-bin population objective. Both are
  source clarifications. The matching law and epsilon units are retained.

<a id="additional-premises-in-the-current-comparisons"></a>

## Learning and measurable-question scope

The selected Lemmas B.2–B.3 learning contracts use finite question experiments. Their current result comparisons are Exact. The repeated-sampling
indicator conditions, exposure/response means, representative-quality meshes and
stated Lipschitz conditions belong to the source experiment and proof context.
These explicit conditions are not counted as additional premises.

The general question model permits $Y=[0,1]$ in source footnote 7. Equation (5)
therefore specifies empirical L1 minimization over probability laws on a measurable
question space. Measurable probability-valued response estimates make every
competing law feasible. For a finite set of questions, this gives the simplex formulation.
Equation (5) also covers a continuum of questions. It states the objective
without claiming that a minimizer exists, that a solver finds it, or that it
fits the data exactly or generalizes to the population.

The supplementary positive-atom learning results have a separate questionwise
convergence scope. Thresholds may depend on the question. Neither the finite
learning Specs nor those supplementary results assert uniform recovery over
arbitrary infinite question sets or response identification on an atomless
question continuum.

<a id="lemma-c4-the-two-objective-comparisons"></a>

## Theorem 3.1 and Lemmas C.3–C.4: cross-bin ranking rates

- **Rate-comparison domain:** the paper's cross-bin reading is made explicit as
  $\beta_1\ne\beta_2$, where $\beta_i$ is item $i$'s assigned rating
  probability. Items in the same bin are not asymptotically distinguished by
  the rating system. For the paper's pair weight $w$ and signed ranking
  accuracy $P_k$, the limiting and finite objectives are
  $$
  W^{\mathrm{cross}}=\int_{\beta_1\ne\beta_2}w,\qquad
  W_k^{\mathrm{cross}}=\int_{\beta_1\ne\beta_2}wP_k.
  $$
  Therefore
  $$
  W^{\mathrm{cross}}-W_k^{\mathrm{cross}}
  =\int_{\beta_1\ne\beta_2}w(1-P_k),
  $$
  exactly the error quantity analyzed in Appendix C. Theorem 3.1 and Lemmas
  C.3–C.4 use models with this intended reading; their source comparisons
  are recorded in the current result table. No assumption that
  matching rates are constant within bins is needed.

- **Complement notation (supplement lines 1150–1171):** read
  $\bar P_k=1-P_k$ on cross-bin pairs, with zero contribution from same-bin
  pairs. Applying the complement formula to every pair would give a different
  quantity: identical score laws and counts have signed $P_k=0$, hence
  $1-P_k=1$. Nor can same-bin signed contributions always be canceled when
  counts differ: with common rating probability $1/3$, two samples beat one
  by signed ordering probability $2/27$. These observations explain the
  domain convention; they do not change the intended rate conclusion.

- **Two-level endpoint:** a real-valued rate formula for at least three
  rating levels → a separate extended-rate statement for two levels. Uniform
  positive matching rates make the two-level error eventually zero, so its
  exponential rate is $+\infty$. This is an endpoint clarification.

- **Cell coefficients (Appendix C.3, line 2238):** raw cutpoint values →
  values of the canonical right-limit representative $g^+$. For each
  positive-length cell $S_i=[s_i,s_{i+1})$, its coefficient is
  $g_i=g^+(s_i)=\operatorname*{ess\,inf}_{\theta\in S_i}g(\theta)$.
  Extend $g$ constantly outside $[0,1]$ and take its limits from the right.
  Monotonicity makes $g^+=g$ almost everywhere for the uniform quality
  population (model lines 205–249), retaining the same source bounds. The
  actual conditional score-gap law agrees almost everywhere at every finite
  horizon, and the cross-bin welfare gap is unchanged. This adds no continuity
  assumption to $g$. The raw ordinary infimum still equals $g(s_i)$, but
  can differ from the essential coefficient at a right jump. Conditional
  experiments at those exceptional qualities may change; the population
  objective does not. The essential-coefficient convention is a Very minor source clarification, without a continuity premise. Eventual zero
  error and its infinite-rate endpoint are separate source clarifications.

## Uniform matching proof witness

The supporting multiplicative estimate in `Theorem32Appendix.lean` concerns
the proof's named uniform-matching bisection witness. Here $r_⋆>0$ is the
rate of the uniform doubled reference design and $ρ>0$ is the relative error
tolerance (take $0<ρ<1$ for a positive guarantee). Substituting the additive
tolerance $ε=ρ r_⋆>0$ yields a returned rate of at least $(1-ρ)r_⋆$ with
the same operation-count bound. This proof technique is narrower than a
source-level multiplicative approximation guarantee for every matching law.
It is not one of the independently compared extensions in Section 9.

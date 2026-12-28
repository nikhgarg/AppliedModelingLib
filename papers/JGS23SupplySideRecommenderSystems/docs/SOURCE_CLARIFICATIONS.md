# Source Clarifications

**Statement corrections, additional assumptions and proof changes.** Theorem 2 covers perpendicular users when the number of producers is finite. The two-genre construction for infinitely many producers still requires a strictly acute angle. Both arguments allow any finite dimension.

In the [paper](https://arxiv.org/abs/2206.13489v3), a producer chooses a content vector. Its direction is the genre and its size is the quality. A user prefers content with a higher score. Write $N$ for the number of users, $P$ for the number of producers and $\beta$ for the exponent in the production cost.

## One-dimensional law and genre convention

### Theorem 1

A genre is a direction. Only nonzero content can be normalized, even if zero is a limit of content choices. The [single-genre criterion](../MinimaxSourceBridge.lean#L306) takes ratios with positive denominators. It allows zero scores for the competing direction.

### Propositions 1 to 3

For the paper’s finite-dimensional norms, [no pure equilibrium](../FiniteDimensionalSourceNorm.lean#L1095), [existence of a mixed equilibrium](../FiniteDimensionalSourceNorm.lean#L1180) and [absence of atoms](../FiniteDimensionalSourceNorm.lean#L1072) follow from the same market assumptions.

### Corollary 1 and Lemma 3

**Typo in Corollary 1 (minor).** The probability of quality at most $q$ is $(q^\beta/N)^{1/(P-1)}$ on the stated interval. At its upper endpoint $N^{1/\beta}$ this equals one. The printed version generally fails that check. [Lemma 3](../FiniteDimensionalSourceNorm.lean#L936) gives the corrected distribution for a single genre.

### Example 1

With one user and one content dimension, the power-law quality distribution is the unique symmetric mixed equilibrium.

### Lemma 4

**Statement correction.** The proof needs a [positive score for each user](../FiniteDimensionalSourceNorm.lean#L1113). The additional claim that the genre lies in the span of the users can fail. For one user $(1,2)$, two producers and cost $p_1+p_2$, a producer can choose $(0,Q)$ with $Q$ uniform on $[0,1]$. It gets zero expected profit and no other content does better. The direction $(0,1)$ has positive score but lies outside the user’s span.

## Single-genre optimization and thresholds

### Lemmas 1 and 5 to 7

The denominator in a score ratio must be positive. On that domain the [optimization result](../PositiveRatioAttainment.lean#L339) proves the criterion for a single genre. The existence of the optimum follows from the norm and the restrictions on users.

### Lemma 8

**Statement correction (very minor).** On the positive half-line $(0,\infty)$, every fixed numerator can be divided by an arbitrarily large denominator. The inner infimum is zero, so the claimed value one is false. The [ratio argument](../ProofInterface.lean#L681) works if the product of the coordinates attains its maximum. In this market, the full image of the nonnegative unit ball under the powered score map is compact. The [maximizing point](../FiniteDimensionalSourceNorm.lean#L1030) gives every user a strictly positive score. It therefore also maximizes the product on the positive subset used in the paper.

### Corollary 2

At exponent one a [single-genre equilibrium](../BetaOneSourceBridge.lean#L8) exists. The compactness and convexity needed by the argument follow from the finite-dimensional norm.

### Corollary 3

**Formalization gap (minor) and additional assumption (very minor).** For finite $q\ge1$ the threshold is at least $q$. The maximum norm, $q=\infty$, is a separate open case. With one basis user a single genre works at every exponent, so the equality example requires at least two basis users.

### Corollary 5

**Notation correction.** In the maximization over content, hold the user vector fixed. The [upper bound](../SourceDualNormBridge.lean#L252) is finite for $1\le Z<N$. At $Z=N$ it gives no finite upper bound. That alone does not show the threshold is infinite.

### Corollary 4

With two equally sized populations the threshold is $2/(1-\cos\theta)$, where $\theta$ is the angle between their preferences. The proof uses the product criterion to compute the threshold.

### Corollary 6

**Statement correction.** The sole genre in a single-genre equilibrium maximizes welfare. In a [two-user example](../WelfareArgmaxCounterexample.lean#L25), a second direction also maximizes welfare but is absent from equilibrium.

## Two-user characterization, phase results, and profit

### Lemma 2

**Statement correction and additional assumption.** The checked characterization requires best responses and zero probability of score ties. To see why ties matter, take one user and two producers who both choose zero. Each gets half a user. A producer can win the whole user by spending less than half. The three displayed conditions on score distributions alone do not rule this out.

### Theorem 2 and Proposition 9

**Additional assumptions (minor).** Two equally sized populations have nonnegative preference vectors at angle $0<\theta\le\pi/2$ in any finite dimension. With $P\ge2$ producers and Euclidean cost $\lVert p\rVert_2^\beta$, $\beta\ge1$, the [phase result](../PaperInterface.lean#L552) concerns symmetric mixed equilibria. Below $\beta^*=2/(1-\cos\theta)$, the [only genre](../SupplementalResults.lean#L352) bisects the angle. Above it, Theorem 2 excludes finite mixtures of genres with positive weights and smooth quality distributions in any finite dimension. Neither conclusion covers equality. The score laws must be absolutely continuous and their CDFs twice continuously differentiable at every support point. The paper’s phrase “within their supports” may allow weaker conditions at the endpoints.

### Proposition 10

**Formalization gap and additional assumptions.** The [separate statement](../PaperInterface.lean#L1030) uses two dimensions. The [upper regime of Theorem 2](../ProofInterface.lean#L201) already excludes [finite mixtures in any dimension](../MainTheorems.lean#L53262). The proof assumes that the strategy is a [mixture](../MainTheorems.lean#L44388) over distinct directions with positive weights and a continuously differentiable quality CDF for each direction. It remains to check that the paper’s assumptions imply these precise conditions. The proof does not rule out equilibria with infinitely many genres.

### Lemma 9

**Statement correction.** The minimum-cost formula holds in the two-dimensional model. In higher dimension, the cheapest vector giving two scores can have negative coordinates, which are infeasible. For users $(3/5,4/5,0)$ and $(3/5,0,4/5)$, achieving scores $(4/5,0)$ forces content $(0,1,0)$. Its squared cost is one. The unrestricted formula gives $25/34$.

### Lemma 10

**Formalization gap.** The first-order equations for optimal scores hold under differentiability and interior conditions in the two-dimensional model. The general-dimensional argument remains open.

### Lemma 11

**Formalization gap.** Lean factors the displayed expression at positive radius. It remains to prove that this expression is the mixed derivative of the minimum cost and to specify what happens at zero.

### Lemma 12

**Formalization gap.** Comparing four nearby score pairs proves the slope bound in two dimensions. The proof still needs to cover general users. The angle locates a point on the curve. The derivative is with respect to the first score.

### Proposition 4

Take two equally sized populations in two dimensions with linearly independent user vectors, cost $\lVert p\rVert_2^\beta$ for $\beta\ge1$ and absolutely continuous score distributions. Except when $\beta=2$ and the users are perpendicular, the [equilibrium support contains no open ball](../SupportRestrictionSourceBridge.lean#L115). This proves the displayed proposition. Empty interior alone does not imply the paper’s further claim that the support is a union of one-dimensional curves.

### Proposition 7

**Corrected result (minor).** The printed normalization can predict positive profit incorrectly. With one user $(1,2)$, two producers and cost $p_1+p_2$, the [printed test](../UtilityCounterexample.lean#L23) predicts positive profit because its score bound is $2/3<1$. Both producers earn zero in the example. Instead divide each user’s scores by the highest score attainable with nonnegative content at cost at most one. Let [Q](../FiniteDimensionalSourceNorm.lean#L283) be the best minimum normalized score across users on that same budget. If $Q<(1/N)^{P/\beta}$, [every producer earns positive expected profit](../FiniteDimensionalSourceNorm.lean#L893) in symmetric equilibrium.

### Proposition 8

In a single-genre equilibrium the [expected profit](../FiniteDimensionalSourceNorm.lean#L1141) of each producer is zero.

### Theorem 2: reduction to the two-user plane

**Proof correction.** The equilibrium argument first confines the relevant content directions to the cone between the two user vectors. It then transfers scores and costs to the two-dimensional model. This avoids applying Lemma 9’s cost formula to every feasible score pair in the original space. The reduction uses equilibrium conditions and therefore does not by itself extend the standalone calculus lemmas.

## Infinite-producer limit

### Definition 1

**Notation correction and additional assumption.** The payoff formula indexes each weight by genre. The [corrected definition](../SupplementalResults.lean#L33) requires positive scores in the denominators. The [two-genre proof](../InfiniteModelBridge.lean#L78) verifies this and shows that each quality in each genre’s support gives a best response among all nonnegative content choices.

### Theorem 3

**Formalization gap and additional assumption.** The [earlier proof](../ProofInterface.lean#L252) gives the angular description. The [general construction](../GeneralInfiniteGenreBridge.lean#L101) gives two actual directions. Against the two normalized users their score pairs are $(\cos\phi,\cos(\theta-\phi))$ and its reverse, where $\phi$ maximizes $\cos^\beta x+\cos^\beta(\theta-x)$ on $[0,\theta/2]$. Identifying the directions with the exact planar coordinates printed in the main text and treating perpendicular users remain open.

### Theorem 4

**Statement and formula corrections.** Above the threshold, the [two genres](../GeneralInfiniteGenreBridge.lean#L101) are distinct for any two nonzero nonnegative user vectors with $0<\theta<\pi/2$ in any finite dimension. They satisfy the [corrected equilibrium definition](../InfiniteModelBridge.lean#L78) in the infinite-producer model. The proof makes no claim that finite-producer equilibria converge to it.

**Formula corrections in Theorem 4.** The angle between the users is positive. Equal probability weights are $1/2$ each. Write $\phi$ for the maximizing genre angle and $C_2=\cos(\theta-\phi)/\cos\phi$. Equal payoffs at qualities used in equilibrium require $C_1=1+C_2^\beta$ in the stated distribution family. With these conventions the checked constant is $\sin\theta/(\cos\phi\,\sin(\theta-\phi))$, with the factor $\cos\phi$ in the denominator.

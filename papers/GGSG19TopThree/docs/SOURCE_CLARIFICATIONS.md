# Voting rates and finite-sample bounds

**Source clarifications for the finite-sample bounds.** Suppose every possible ballot gives A more points than B. The chance of getting that comparison wrong is zero, even with just one voter.

## Proposition 2: pairwise rate and finite-sample bound

Suppose each ballot gives A at least as many points as B and ties them with probability $p_0$. With $N$ independent ballots, a tie has probability $p_0^N$. A fair coin decides ties, so B wins with probability $p_0^N/2$. For $0<p_0<1$ both quantities decay at rate $-\log p_0$.

If A always gets more points, the exponential decay rate is infinite. The [pairwise bound](../FiniteSampleBound.lean#L18) gives zero probability of error for every positive number of voters.

## Proposition 3: approval scores

**Source clarification.** If a voter approves A but not B, the score gap increases by one. Approving only B decreases it by one. All other ballots leave the gap unchanged. If every voter approves only A of the pair, the gap increases by one on every ballot. The probability that B ties or wins is zero, giving an infinite rate in the [pairwise bound](#proposition-2-pairwise-rate-and-finite-sample-bound).

## Proposition 4: outcome rate and $M^2$ bound

With three candidates, suppose three quarters of ballots rank A above B above C. The others rank C above A above B. Give the three places 1, ½ and 0 points. A always beats B by ½ point per ballot. A can still lose to C.

Suppose the goal is to elect A. Only A’s comparison with C can go wrong. The [election bound](../FiniteSampleBound.lean#L66) therefore uses the A–C rate. If every comparison is certain, the bound is zero.

## Theorem 1: scoring rules

**Additional proof.** Instead of choosing a scoring rule at random, use its average scores. The [rate comparison](../Theorem1ExtendedRateBridge.lean#L54) allows a pair to be error-free under the average rule, even when another pair determines a finite rate for the whole election. This removes the need to assume that every pair has a finite rate. The average scoring rule need not be an approval cutoff.

## Theorem 2: approval cutoffs

**Source clarification and additional proof.** Ties between the candidates are broken uniformly. Fix a pair in different tiers. Some cutoff in a finite menu does at least as well as randomizing over that menu. The [proof with uniform tie-breaking](../Theorem2SourceRateBridge.lean#L861) includes infinite rates. A different pair may call for a different cutoff.

## Mallows corollary

**Source clarification.** The candidates just above and below the winner boundary determine the rate across cutoffs. The argument uses strict ordering at intermediate noise. At zero noise every ballot gives the same ranking. Approving the first $W$ candidates then selects the $W$ winners without error. At maximal noise rankings are uniform, so the required strict ordering of the probabilities of appearing among the first $k$ candidates fails.

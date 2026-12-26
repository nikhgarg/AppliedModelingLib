# Source Clarifications

Source: Haim Mendelson and Seungjin Whang, *Optimal Incentive-Compatible Priority Pricing for the M/M/1 Queue*, *Operations Research* 38(5), 1990, pp. 870–883.

## Positive-flow interior reading

- **Theorem 1, pp.872–874:** the ordinary first-order calculation applies to a selected class with positive optimal arrival rate. The preliminary demand model assumes an internal solution (p.872), and the proof combines the welfare first-order equality with the marginal-user demand equality (p.873, equations (5)–(7)). Thus the optimal charge is the marginal delay externality for the participating class. Other class rates remain nonnegative.
- **Theorems 2–4, pp.875–881:** the strict priority comparisons concern the stable stationary interior with positive arrival rates for every class. With the source's strict delay-cost-to-service-mean order, the adjacent cost comparisons give strict assigned-priority preference. The cheating penalty is zero at the truthful priority, positive at every different priority, and increases strictly away from truth in either direction. This makes the intended participating-class domain explicit.

These are source-domain interpretations; they add no value, demand, scheduling, or price conclusion as a premise.

## Theorem 2 cost difference

- **Proof, p.876:** `(p_i + v_i W_i) + (p_k + v_i W_k)` → `(p_i + v_i W_i) - (p_k + v_i W_k)` in the first expansion of `TC_i^i - TC_i^k`. The left side and the following line both require subtraction. The checked proof uses the corresponding total-cost differences and strict single-crossing comparisons. This is a local proof typo; the strict assigned-priority statement and its participating-class domain are unchanged.

## Stationary welfare domain

The welfare programs in Theorems 1 and 3 compare nonnegative stationary flows, with positive class service means and total offered work strictly below capacity. A selected participating class has positive flow, so a sufficiently small variation of that coordinate remains feasible. The constrained optimum therefore supplies the ordinary local maximum used in Theorem 1's derivative argument. The comparison domain is the one on which the source's steady-state population objective is defined.

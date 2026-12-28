# Theorem 3: full-space result and constrained-space alternative

**Corrected result (substantive).** The change concerns what we can conclude when
the voting process converges on a bounded decision space.

<a id="the-two-formal-results"></a>

## Original and revised statements

**Original statement.** If the voting process converges to $x^*$, the voters’
average direction of improvement at $x^*$ is zero. The paper calls such a
point a directional equilibrium. Theorem 3 states this for a bounded, closed,
convex set of feasible decisions.

**Revised statement.** In full space, convergence still implies that the
average direction is zero. On a bounded domain, the finite-voter result
allows a second possibility. Either the average direction is zero, or the
boundary prevents a step in that direction as the process approaches its limit.

For example, suppose the current budget is already at its cap. A voter asks
to increase it. Bringing the proposal back within the cap leaves the budget
unchanged, even though the voter asked to move it. The proof in Appendix C.6
adds the proposed steps. Algorithm 1 adds the steps after projection.

## Checked cases

Each voter proposes a direction of improvement. We average the voters’
utility gradients after scaling each nonzero gradient to unit length.
Write $G(x)$ for this average at $x$. Both cases concern Model B with
Euclidean steps and a uniformly continuous $G$.

### Full-space result

When every direction is feasible, almost surely every convergent trajectory
has $G(x^*)=0$. The [proof](../SupplementaryResults.lean#L605) allows a
general voter population and a limit that depends on the voters drawn.

### Constrained-space alternative

On a bounded convex domain, the [finite-voter proof](../PaperInterface.lean#L3841)
gives $G(x^*)=0$ or failure of the [feasibility condition](SOURCE_CLARIFICATIONS.md#theorem-3s-full-space-and-projected-readings).
The condition asks whether some positive step along $G(x^*)$ remains feasible
from each relevant late iterate. The second case concerns those iterates,
so it need not mean that every direction is blocked at the limit.

## Relation to the paper

The change is specific to the projected voting process. The definition of
directional equilibrium stays the same. Extending the constrained proof to
the paper’s general voter distribution remains open.

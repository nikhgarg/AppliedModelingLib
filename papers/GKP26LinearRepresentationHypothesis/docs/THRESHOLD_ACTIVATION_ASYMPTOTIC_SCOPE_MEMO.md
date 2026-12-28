# Theorem 12 and Corollary 13: Threshold and Activation Bounds

**Proof correction for Theorem 12.** The paper’s submatrix argument needs more features than its statement requires. A second rank bound covers the remaining range. Corollary 13 uses the same bound after converting activation to a threshold. Neither proof needs [Lemma 7](ALON_RANK_COROLLARY_SOURCE_NOTE.md).

## Theorem 12

**Parameter range.** For [thresholds](../SourceAllSparsityThresholdBounds.lean#L9) and [monotone activations](../SourceAllSparsityThresholdBounds.lean#L22), Lean proves $d\ge (k^2/\log k)\log(m/k)/12288$ for every $k\ge 2$ with $k^2<m$. The same constant works when $k$ stays fixed as $m$ grows.

**Source:** Theorem 12 and Corollary 13. Here $m$ is the number of features, $k$ the sparsity bound, and $d$ the representation dimension.

- **Submatrix condition:** $m>k^2$ does not ensure that a submatrix of size approximately $m/(4k+1)$ exceeds $k^2$, as needed for the rank step. The formalized split uses $q=k-1$ and $(4q+1)q^2<m$ for that branch.

- **Added argument:** after row normalization, $C=B^\top A$ has $C_{ii}=1$. Threshold separation gives $\sum_{j\in T}|C_{ij}|\leq2$ for every off-diagonal set $|T|\leq q=k-1$. Therefore $\|C\|_F^2\leq m(5+4m/q^2)$. For $H=(C+C^\top)/2$, use $\operatorname{tr}H=m$, $\operatorname{rank}H\leq2d$, and $\|H\|_F\leq\|C\|_F$ to obtain
  $$
  d\geq\frac{m}{2(5+4m/q^2)},\qquad k^2\leq42d
  \quad(k\geq3,\ m>k^2).
  $$

- **Intermediate range:** when $k^2<m\leq(4(k-1)+1)(k-1)^2$, the source scale satisfies $(k^2/\log k)\log(m/k)\leq4k^2\leq168d$. The Lean argument combines this with the symmetric-power branch for larger $m$ along the original-regime filter.

## Corollary 13

**Proof by reduction.** If a monotone activation separates the two classes, thresholding its input also separates them. The [activation bound](../SourceAllSparsityThresholdBounds.lean#L22) therefore follows from Theorem 12, including the same fixed-sparsity cases.

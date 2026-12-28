# Lemma 7 and Corollary 8: Alon Rank Bound

**Lemma 7, formalization gap (substantive).** The cited rank theorem remains unproved. Theorems 3 and 12 and Corollary 13 have independent proofs.

## Lemma 7

Lemma 7 restates Alon (2003), Theorem 9.3. Lean takes this bound as a hypothesis for the [restatement](../PaperInterface.lean#L2177) and the [proof of Corollary 8](../PaperInterface.lean#L2198).

The unproved premise is the near-identity rank bound
  $$
  D_{ii}=1,\quad |D_{ij}|<\epsilon\ (i\ne j),\quad
  n^{-1/2}<\epsilon<1/2
  \quad\Longrightarrow\quad
  \operatorname{rank}D=\Omega\!\left(\frac{\log n}{\epsilon^2\log(1/\epsilon)}\right).
  $$

## Corollary 8

Positive diagonal row scaling proves the source corollary from this premise. It supplies no proof of the premise itself.

## Main lower bounds

The three lower bounds hold even when the sparsity $k$ stays fixed. [Theorem 3](../SourceMainPointwiseBounds.lean#L314) combines a packing argument for small $k$ with a symmetric-power argument for large $k$. [Theorem 12](../SourceAllSparsityThresholdBounds.lean#L9) uses a second rank bound where the submatrix argument falls short. [Corollary 13](../SourceAllSparsityThresholdBounds.lean#L22) follows from Theorem 12.

**Source:** Lemma 7, citing Alon (2003), Theorem 9.3, and Corollary 8.

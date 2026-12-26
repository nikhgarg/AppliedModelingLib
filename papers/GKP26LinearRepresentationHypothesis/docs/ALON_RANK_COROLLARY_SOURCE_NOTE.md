# Lemma 7 and Corollary 8: Alon Rank Bound

- **Proof boundary:** the paper invokes Alon (2003), Theorem 9.3. The cited theorem is an explicit hypothesis of its separate Lean restatement and Corollary 8; it has no native or proof-checked imported proof yet. The checked endpoints for Theorem 3, Theorem 12, and Corollary 13 instead use a symmetric-power argument and do not depend on this hypothesis. Their source-scope comparisons remain pending.

- The unproved premise is the near-identity rank bound
  $$
  D_{ii}=1,\quad |D_{ij}|<\epsilon\ (i\ne j),\quad
  n^{-1/2}<\epsilon<1/2
  \quad\Longrightarrow\quad
  \operatorname{rank}D=\Omega\!\left(\frac{\log n}{\epsilon^2\log(1/\epsilon)}\right).
  $$

- **What remains conditional:** positive diagonal row scaling proves the source corollary from this premise. It supplies no proof of the premise itself.

**Source:** Lemma 7, citing Alon (2003), Theorem 9.3, and Corollary 8.

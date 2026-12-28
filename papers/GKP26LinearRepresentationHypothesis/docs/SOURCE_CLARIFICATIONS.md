# Source clarifications for the linear representation hypothesis

<a id="geometry-proposition-1-choosing-the-coherence-scale"></a>

## Proposition 9: choosing the coherence scale

- **Proof correction.** Replace $\mu=\epsilon/[k(1+\lambda^2)]$ by
  $$
  \mu=\frac{\epsilon\lambda^2}
  {4(k+1)(1+\lambda)^2(1+\lambda^2)(1+2\lambda)},
  \qquad \lambda=\sqrt{1/\delta-1}.
  $$
  The printed choice gives recovery bound $\epsilon(1+\lambda)^2/(1+\lambda^2)>\epsilon$ for $\lambda>0$. The smaller choice proves recovery and keeps normalization denominators positive. For fixed $0<\epsilon,\delta<1$, it preserves the $O_{\epsilon,\delta}(k^2\log m)$ dimension rate. This is a sufficient construction, not a counterexample to the proposition.

**Source:** Proposition 9, `cited publication:547-610`; scale choice, `:580-597`.

## Nondegenerate parameter domains

- **Theorem 1 (compressed sensing):** the finite construction is proved for $1\leq k$ and $2k\leq m$. The paper identifies $k=O(\log m)$ as its intended regime in [Section 1.2](https://arxiv.org/html/2602.11246v1#S1.SS2); since $k/m\to0$, the finite cutoff holds for all sufficiently large $m$. The checked bound therefore proves the stated $d=O(k\log(m/k))$ asymptotic conclusion in that regime.
- **Theorem 3 (lower bound):** the [proof](../SourceMainPointwiseBounds.lean#L314) covers every $k\ge2$ with $5k^3<\epsilon^2m$ and $0<\epsilon<1$, including fixed $k$. Since features lie in $[-1,1]$, tolerance $\epsilon>1$ already permits the zero predictor. The endpoint $\epsilon=1$ is outside the checked result.
- **Proposition 11:** retain $0<\epsilon<1$, the printed $\gamma\ge1$, and the ordinary positive-integer sparsity convention $1\le k$. Both printed one-power denominators are proved on that range by a pairwise-pivot argument. The source's own sparsity-level uses of $k$, including divisions by $k$ and explicit $k\ge1$ uses in the same framework, support this convention; proof use of $e_i$ alone is not treated as a theorem-statement amendment. Separately, $\epsilon=2$, $\gamma=1$, and $A=B=I_2$ satisfy full recovery but violate both printed inequalities, so the unrestricted literal $\epsilon>0$ wording needs the recorded very-minor range qualification.

**Source:** compressed sensing, `cited publication:184-199`, intended regime `:227`; lower bound, `:220-227`; Proposition 11, `:638-680`.

## Proposition 11 and the lower-bound proof

- [Proposition 11](GEOMETRY2_DENOMINATOR_SOURCE_NOTE.md): recover the printed first denominator $1-\epsilon$ for the ordinary $1\le k$, $0<\epsilon<1$ regime using a pairwise-pivot alternative proof. The unrestricted-tolerance counterexample is separate retained wording evidence.
- [Theorem 12 and Corollary 13](THRESHOLD_ACTIVATION_ASYMPTOTIC_SCOPE_MEMO.md): add a complementary rank argument for the part of $k<\sqrt m$ not covered by the printed submatrix argument.
- [Lemma 7 (cited Alon theorem)](ALON_RANK_COROLLARY_SOURCE_NOTE.md): remains an external proof boundary for its separate restatement and Corollary 8, while the three lower-bound endpoints do not depend on it.

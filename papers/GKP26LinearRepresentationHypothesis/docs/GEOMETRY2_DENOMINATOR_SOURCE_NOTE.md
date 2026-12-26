# Proposition 11: Normalized correlation bound

The checked theorems recover the printed denominator $1-\epsilon$ in parts (ii)–(iii) for $1\le k$, $0<\epsilon<1$, and the source's stated $\gamma\ge1$. The squared-denominator estimate remains a true weaker bound under these same hypotheses; it is unnecessary as a replacement on this checked range.

The governing bundle defines $k$-sparse as at most $k$ nonzero coordinates.
The surrounding source treats $k$ as an ordinary positive sparsity level: its
dimension and lower-bound formulas use $m/k$, $\epsilon/k$, and $\log k$, and
the related construction explicitly states $k\ge1$. This supports the
positive-integer convention for Proposition 11 without turning the proof's use
of $e_i$ alone into a theorem-statement amendment. The literal $k=0$ examples
remain retained boundary evidence rather than a separate paper correction.

Choose the pair ordering $\|a_i\|\le\|a_j\|$ and use $b_i$ as pivot. Diagonal recovery gives
$$1-\epsilon<\langle b_i,a_i\rangle\le\|b_i\|\|a_i\|\le\|b_i\|\|a_j\|.$$
Consequently the chosen normalized cross term is at most $\epsilon/(1-\epsilon)$. The aligned pivot has normalized inner product at least $(1-\epsilon)/\gamma^2$, so projection onto its orthogonal complement gives
$$\operatorname{corr}(a_i,a_j)\le\frac{\epsilon}{1-\epsilon}+\sqrt{1-((1-\epsilon)/\gamma^2)^2}\le\frac{\epsilon\gamma^2}{1-\epsilon}+\sqrt{1-((1-\epsilon)/\gamma^2)^2}.$$
Reverse the pair when its norm ordering is reversed; swap the two families for part (iii). This uses full sparse-box recovery, with no equal-norm or unproved product premise. The final inequality uses $\gamma\ge1$ explicitly.

The unrestricted printed range $\epsilon>0$ is a separate issue. With $\epsilon=2$, $\gamma=1$, $k=1$, and $A=B=I_2$, recovery is exact for every feature vector, each norm is one, and each distinct correlation is zero. The printed right-hand side equals $-2$, so both inequalities fail. Thus the positive-range theorem does not establish the unrestricted printed statement. This is a very minor clarification of the intended small-error range.

**Lean:** `SourceGeometryCorrelationRecovery.proposition11_representation_printed_bound`, `proposition11_probe_printed_bound`, and `unrestricted_tolerance_counterexample`; the two selected transparent `printed_positive_rangeSpec` targets expose the positive-range statements. The pairwise recovery proof has only standard Lean axioms.

**Source:** Proposition 11(ii)–(iii), `cited publication:638-680`; line 639 explicitly states $\gamma\ge1$ and $\epsilon>0$.

## Direct normalization and the pivot choice

For $1\le k$ and $0<\epsilon<1$, the two individual norm bounds give
$$\|a_i\|,\|b_i\|>(1-\epsilon)/\gamma.$$
Using only those bounds on an arbitrary directed pair yields the true weaker estimate
$$|\operatorname{corr}(b_i,a_j)|<\epsilon\gamma^2/(1-\epsilon)^2.$$
The printed denominator `1 - epsilon` would require the stronger product lower bound $(1-\epsilon)/\gamma^2$ for that normalization argument. It is unnecessary to establish such a bound for every directed pair: ordering the same-family norms supplies the useful pivot product in the proof above. Thus the weaker directed estimate does not refute the printed same-family bounds under the checked hypotheses. The whole prior weaker targets and approval records remain retained separately.

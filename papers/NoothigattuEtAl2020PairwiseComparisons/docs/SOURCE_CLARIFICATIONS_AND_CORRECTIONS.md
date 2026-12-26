# Source Clarifications: Axioms for Learning from Pairwise Comparisons

## Lemma 2.3 distinct alternatives

Section 2 defines comparisons on distinct ordered pairs. Lemma 2.3 therefore requires positive counts between distinct alternatives. The zero diagonal in the finite count representation adds no restriction. With a fixed reference score, its bound is the source sup-norm bound. Complementary probabilities give opposite perfect-fit distances for the two directions of a pair, so adjoining a diagonal distance of zero does not change the maximum when distinct pairs exist.

## Counterexample proofs for Theorems 5.3 and 6.3

The source uses continuity of the maximizer to retain a strict score reversal under a small positive perturbation. The supplied proof uses a common compact score set and a strict likelihood gap on scores with the wrong order. A sufficiently small positive rational perturbation cannot close that gap; integer scaling realizes it as natural comparison counts. This observation concerns the proof of the source conclusions and gives no additional theorem credit.

## Finite concavity proof for monotonicity

For a concave real function $f$ and $a,b\geq0$,

$$f(t+a+b)+f(t)\leq f(t+a)+f(t+b).$$

This inequality bounds a concave increment after a nonnegative shift. Applied to the paired likelihood terms and summed across the source's two blocks of alternatives, it supplies the increment comparison in Appendix D without a derivative integral. Count transposition and score negation give the loser inequality from the winner inequality. Definition 4.1 still requires the single-count change and the existence and uniqueness of both compared maximum likelihood estimates.

## Differentiability under the source link assumptions

Theorem 4.2 explicitly assumes differentiability. In its full source model, that property already follows from strict increase, complementary symmetry and log-concavity.

For every real $x$, the range $[0,1]$ and strict increase give
$0\leq F(x-1)<F(x)<F(x+1)\leq1$, hence $0<F(x)<1$.
Thus $g=\log F$ is a finite concave function on the whole real line. Its finite one-sided derivatives satisfy $g'_-(x)\geq g'_+(x)$; finiteness follows by bounding local secant slopes using the secants to $x-1$ and $x+1$. Since $F=\exp g$, the one-sided chain rule gives
$F'_-(x)=F(x)g'_-(x)\geq F(x)g'_+(x)=F'_+(x)$.

Source symmetry gives $F(-x)=1-F(x)$, so
$k(x)=\log(1-F(x))=g(-x)$ is also finite and concave. Its one-sided derivative inequality is

$$-\frac{F'_-(x)}{1-F(x)}\geq-\frac{F'_+(x)}{1-F(x)}.$$

Because $1-F(x)>0$, this gives $F'_-(x)\leq F'_+(x)$. Both finite slopes therefore agree, proving differentiability at every real $x$. The logarithms use strictly positive arguments throughout. This proves ordinary differentiability, as required by Theorem 4.2; the twice-differentiable assumption in footnote 5 concerns only its three-alternative illustration.

# Appendix B.1: the forward state law

The main paper specifies a uniform distribution of qualities and, conditional
on quality, a scaled binomial reputation score after the received ratings.
The state is this one-time joint distribution. Exactly \(n\) ratings enter
the score; its value is zero when no rating has arrived.

Write \(n_k(\theta)=\lfloor k g(\theta)\rfloor\) and

\[
A_k=\{\theta:n_{k+1}(\theta)=n_k(\theta)+1\}.
\]

For the forward step from \(k\) to \(k+1\), the transition from an old score
\(x'\), with \(n=n_k(\theta)\), is the probability measure

\[
K_{n,p}(x',\cdot)
=p\,\delta_{(nx'+1)/(n+1)}+(1-p)\,\delta_{nx'/(n+1)},
\qquad p=\beta(\theta).
\]

For Borel quality and score sets \(\Theta,X\), the state therefore obeys

\[
\mu_{k+1}(\Theta\times X)
=\int_{(\Theta\cap A_k)\times\mathbb R}
 K_{n_k(\theta),\beta(\theta)}(x',X)\,d\mu_k(\theta,x')
 +\mu_k((\Theta\setminus A_k)\times X).
\]

The supplement's displayed formula needs three local changes: its two-point
probabilities are integrated as an atomic measure, its forward active set is
the printed \(E_{k+1}\), and both quality terms are restricted to the queried
\(\Theta\). Each change has a finite check. With \(g=\beta=1\) and \(k=2\),
Lebesgue integration of the singleton values gives zero instead of total mass
one. With \(g=\beta=1/2\), \(k=3\), and \(X=\{1/2\}\), the printed \(E_3\) is
empty and the old one-rating score has zero mass in \(X\), while the time-four
two-rating score has mass \(1/2\). After the first two changes, an empty
\(\Theta\) still requires the quality restrictions to give zero mass.

The probability function is Borel measurable on actual qualities; the source's
monotone and stepwise designs satisfy this condition. A finite independent
Bernoulli construction proves the stated conditional binomial laws and their
forward equation. It adds no claim that every possible rating history with
those one-time laws has the same conditional transitions, and requires no
independence across a continuum of items. No multitime or pathwise continuum
population statement is asserted. The formula does not cover arbitrary
nonmeasurable probability maps or supply an almost-everywhere replacement
theorem for completed-measure representatives.

Source: main paper, page 3, “Aggregating ratings and ranking sellers” and
“System state”; supplement, page 7, Appendix B.1.

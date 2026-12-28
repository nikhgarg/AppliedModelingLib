# Whole-sequence convergence under uniform matching

Under uniform matching, uniform convergence of one actual cut family's
interval quantiles determines the limit of its entire integer sequence of
optimal rating levels. The quantile premise concerns that same family; it
cannot be transferred between different optimizer selections.

For \(M\ge2\), let \(i\) be the actual cell index. Its interval quantile is
\(q_M=i/M\), whereas its canonical optimal rating is

\[
\beta_M=\sin^2\!\left(\frac\pi2\frac{i}{M-1}\right).
\]

The two normalized coordinates differ by at most \(1/(M-1)\). Since
\(u\mapsto\sin^2((\pi/2)u)\) is \(\pi\)-Lipschitz,

\[
\sup_\theta\left|
\beta_M(\theta)-\sin^2\!\left(\frac\pi2 q_M(\theta)\right)
\right|\le\frac\pi{M-1}.
\]

Thus uniform convergence \(q_M\to q\) implies uniform convergence of the
whole sequence \(\beta_M\) to \(\sin^2((\pi/2)q)\). The estimate uses the
actual cell index and does not require equispaced cuts or a proper-partition
premise in the generic conditional theorem. The corollaries for the
weight-selected source family also use its existing positive-weight and
greatest-primary-cut construction.

When quantile convergence is given only on \([0,1)\), the endpoint bridge
assigns quantile one at quality one and gives rating one there. The limiting
formula on \([0,1]\) uses this extension; it does not assert a value for an
unused original \(q(1)\).

This proves the whole-sequence strengthening discussed after Theorem B.1
under uniform matching and the stated quantile-convergence premise. The
separate conjecture for general nonuniform matching remains unproved.

Source: supplement, Appendix B.4, Theorem B.1 and its following discussion.

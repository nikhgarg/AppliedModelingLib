# Seat shares under two-party voting

## Initial candidate list

**Source clarification for Proposition 1.** The proposition gives a minimum number of candidates per party. It leaves implicit which candidates are in the count at the start. We read the two party lists as disjoint and exhaustive. Everyone on either list starts in the count.

## Proposition 1: floor-Droop arithmetic

**Proof adjustment.** Appendix C simplifies the calculation by taking the number of voters $V$ to be divisible by $M+1$, where $M$ is the number of seats. The proposition allows any $V\ge M(M+1)$. The proof uses the rounded quota $Q=\lfloor V/(M+1)\rfloor+1$ directly. The inequalities
$$
(M+1)(Q-1)\le V < (M+1)Q
$$
give the same seat guarantee even when the division leaves a remainder.

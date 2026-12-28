# Wisdom and Foolishness of Noisy Matching Markets

**The four main conclusions are unchanged.** The proof repairs concern intermediate steps. The appendix also has two formula corrections, extra assumptions for some rates and an open question about how the proof orders colleges.

## Appendix Proposition 1: lower-tail orientation and polynomial rate

**Typo (very minor).** Here $v_S$ is the cutoff that would fill the available seats without noise. The displayed integral counts students above that cutoff. The following sentence and the argument need the mass of students who match despite having value below the cutoff. The checked integral runs over the lower tail, with the printed polynomial rate.

**Additional assumption.** The rate uses a finite second moment for a single draw of the noise. The paper controls the variability of the maximum of many draws. The calculation here needs a bound for one draw.

## Appendix Propositions 7(ii) and 8: one-draw Chebyshev condition

**Additional assumption for Proposition 7(ii).** The probability estimate applies Chebyshev’s inequality to one noise draw. The proof assumes its second moment is finite. It uses a squared denominator and counts equality on the correct side of the cutoff. The rate is unchanged.

**Additional assumption for Proposition 8.** Integrating the estimate from Proposition 7(ii) over students below $v_S$ uses the same second moment. The exponent in the paper is unchanged.

## Appendix Propositions 3 and 4: the high-cutoff block at the pivot

**Source clarification.** Both calculations include colleges at the pivot cutoff in the high-cutoff group. The dense group in the proof starts at the pivot. Excluding colleges tied there would change the group being counted.

**Proposition 4, formalization gap (substantive).** The proof of the rate assumes that in large enough markets the upper bound on noise in the dense group lies strictly below the pivot minus $v_S$. Whether the rate holds without this separation is open. None of the four main theorems uses the rate.

## Appendix Propositions 10, 14, and 15: actual affordance probabilities and local inputs

**Proposition 10.** A student clears a group of colleges if the student’s noisy score passes at least one of their cutoffs. The [first proof](../Theorem2EndpointEstimates.lean#L406) takes bounds at the two ends of a range of student values as inputs. The [market proof](../Theorem2LiteralSortedLargeFirmAdapter.lean#L168) derives a bound throughout that range when it contains at least $1-\epsilon$ of the population. Colleges are ordered by cutoff, and the share of seats $S$ satisfies $S+\epsilon<1$. It remains to match the group of colleges and the constants in this bound to the choices in the paper.

**Formalization gap in Proposition 14.** The [strict probability bound](../Theorem2TrueValueSourceTransport.lean#L80) now starts with a market, capacities, preferences and a clearing cutoff vector. The colleges must already be in order of increasing cutoff. For $m$ colleges the [formal split](../Theorem2SourceIndexBridge.lean#L24) rounds $\epsilon m$ down. The proof still needs to identify the paper’s block after sorting an arbitrary stable matching.

**Proof correction in Proposition 14.** If the noise has positive probability exactly at the cutoff, the complement of “strictly above” includes equality. The [probability calculation](../Theorem2EndpointEstimates.lean#L175) keeps this boundary in the complement.

**Proposition 15.** The [market proof](../Theorem2LiteralSortedSmallFirmAdapter.lean#L149) bounds the probability of clearing a college in the smaller group. It uses the same ordering and seat constraint. At least $1-\epsilon$ of students must lie at or above the lower value bound and at least $\sqrt{\epsilon}$ must lie in a specified interval. The two proofs may choose different constants. It remains to check the groups and constants against the paper.

## Other appendix proof corrections

**Theorem 1.** The attenuation proof considers colleges whose cutoffs are clustered together and the complementary case with a large gap. It repairs the intermediate estimates below. The final conclusion still separates students above and below the efficient threshold.

**Propositions 2 and 5 and Lemma 6.** The capacity calculation uses the corrected sign. The maximum-growth proof uses a triangle inequality and independent samples to get the same $o(\log n)$ conclusion.

**Propositions 3 and 4.** The probability bound uses the correct inclusion of events at the cutoff before applying Chebyshev’s inequality.

**Theorem 2 and Proposition 9.** A bound on a central interval extends to any fixed real value by shifting the threshold a finite distance and using the long tail of the noise. The [proof for stable matchings](../Theorem2CanonicalSourceUniverse.lean#L640) starts from student values and rankings, capacities and the clearing rule. The probability of matching tends to the share of seats.

**Lemmas 11–13.** The preliminary bounds control the ordered cutoffs and the probability of crossing one of them. The later proof uses those bounds for the colleges with higher cutoffs.

## Coalition conditional laws

**Source clarification for Theorems 3 and 4.** The noise law conditional on students’ values needs to hold for almost every value profile that the model generates. Choices on sets of probability zero do not affect the matching probabilities.

## Appendix Proposition 9: epsilon order and upper endpoint

**Very minor typos.** Choose the desired accuracy $\epsilon$ first. The market size needed to reach that accuracy may depend on $\epsilon$, as in the main theorem and its proof. The upper endpoint in the tail equation is $v_\epsilon^+$.

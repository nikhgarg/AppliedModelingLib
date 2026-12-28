# Test-optional policies

**Source clarifications and proof corrections.** Access to testing is independent of skill and background throughout the model. The participation rules below describe the intended equilibria. The main open questions concern randomized estimates in Theorem 3.2 and the extension from access to reporting.

## Who has access

**Source clarification.** Students with and without access come from the same underlying population. Access is independent of skill and of the noise in the observed features and test score. This is why the [fairness implications](../PaperInterface.lean#L999) can average over the same distributions in both groups. Zero correlation alone would not justify that step.

## Equilibrium timing, population laws, and active branches

**Source clarification for Theorem 3.1.** Students decide whether to test before seeing their score. If reporting is optional, they decide whether to report after seeing it. To check for local entry, the school recalculates its estimates for reporters and nonreporters after a proposed change by a group of positive probability. The intended equilibrium rules out entry that the group can sustain under those new estimates. The [access assumption](#who-has-access) applies throughout. Section 4 uses the [voluntary participation rule](#voluntary-participation).

With [optional reporting](../HiddenAccessTheorem31SourceTimedCandidateEntry.lean#L152), students may start testing or start reporting scores they previously withheld. With [required reporting](../HiddenAccessTheorem31ReportRequiredLocalTailCloseout.lean#L158), the entry condition applies to groups defined by background features where almost nobody currently tests.

**Scope of the proof.** Under either rule, [every equilibrium satisfying the local entry condition](../GeneralSourceBridge.lean#L31) violates latent-skill, observable and demographic fairness. The [two examples](../HiddenAccessTheorem31OptionalEquilibriumExistence.lean#L669) establish different facts about entry. The required-reporting example satisfies the condition. In the optional example, everyone with access tests and each student makes a best response after seeing the score. This individual comparison leaves open what happens when a group changes its reports and the school recalculates its estimates.

The cutoff descriptions apply with probability one. Under required reporting, almost every combination of background features has a cutoff that governs almost every skill level in that group. The proof leaves behavior at ties unspecified.

## Voluntary participation

**Source clarification for Section 4.** With access observed, the school updates its estimates for the participating group. This group consists of students who report a score when reporting is optional, or who test when reporting is required. A group is maximal if no larger group containing it can sustain participation under the same rules. The result concerns students’ actions with probability one. It assigns no payoff to an event that never occurs.

## Theorem 3.1: nonreport mixture and fixed point

**Proof correction (very minor).** Let $C$ be the fraction with access and let $A(c)$ be the fraction of those students who report at cutoff $c$. The school sees no score from students without access or from those who withhold it. The share with access among all nonreporters is therefore

$$
\frac{C(1-A(c))}{1-C+C(1-A(c))}.
$$

The term $C A(c)$ would count reporters. Since some students lack access, the denominator stays positive.

**Proof correction (minor).** Finiteness alone does not imply continuity. The [Gaussian calculation](../HiddenAccessTheorem31OptionalEquilibriumExistence.lean#L21) supplies the continuity and endpoint inequalities needed to find a cutoff at which the student is indifferent.

## Theorem 3.2: policy scope and operational blankness

**Formalization gap (substantive).** The proof covers deterministic estimates when a student reports a score. The estimate when a score is missing may still be random. The [optional](../PaperInterface.lean#L370) and [required](../PaperInterface.lean#L395) arguments use finite expectations.

For each of the two rules, the proof shows that either nobody reports (or tests, when reporting is required) or the distribution of estimates agrees with the no-score distribution almost everywhere on the inputs students actually generate. The proof leaves unused inputs open. It also leaves open the appendix claim that the unique equilibrium under required reporting has nobody testing.

**Why randomness matters.** An estimate always equal to zero and one equally likely to be $-1$ or $1$ have the same mean. Students who care about their expected estimate may be indifferent even though the distributions differ. The checked example illustrates this distinction in a restricted model. It does not settle the full theorem.

## Appendix summary of Theorem 3.2

**Typo (very minor).** The argument uses observable fairness where the appendix summary says demographic fairness. Observable fairness is stronger. The named theorem already assumes latent-skill or observable fairness. The paper leaves the hidden-access demographic question open.

## Proposition 4.2

**Source clarification.** With access observed, the estimate for a student who can test depends on the score even after fixing the background features. Its distribution changes with true skill. A school using only background features for students without access cannot match both distributions. The [three testing rules](../PaperInterface.lean#L517) use the same population and the voluntary rules use the participation convention above.

## Lemma 4.1 and Proposition 4.3: calculations

**Proof correction for Lemma 4.1.** If the estimate at score $s$ is $a+bs$ with $b>0$, a student indifferent to the no-test estimate $\tilde q$ satisfies $a+bc=\tilde q$. The cutoff in score units is $c=(\tilde q-a)/b$.

**Proof correction for Proposition 4.3.** Different conditional distributions can give the same population distribution. The proof instead calculates the variance of the estimate over the entire population. For prior variance $v>0$ and combined signal precision $J$, the variance is $v-(1/v+J)^{-1}$. An informative test increases $J$ and therefore increases that variance.

## Theorem 4.4: access groups and variances

**Source clarification.** The proof of Theorem 3.1 takes the share of students with access strictly between zero and one. Both access groups therefore have positive probability. The Gaussian formulas use the reciprocal of each variance. These variances are positive throughout. Resampling uses the same [participation rule](#voluntary-participation) as the other results in Section 4.

## Reporting-conditioned results

**Formalization gap in the discussion.** Theorem 4.4 uses access to the test to define the two groups. The discussion proposes grouping students by whether they report a score. These groups can differ because a student with access can withhold a score. The [current proof](../ProofInterface.lean#L25526) renames the fairness conditions. The equilibrium and fairness claims still need to be proved for the new groups.

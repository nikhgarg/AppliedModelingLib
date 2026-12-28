# Bias, prediction error and optimal decisions

A rule can maximize accuracy and still predict one class too often. A joint rule can balance accuracy against how closely the predicted shares match a reference distribution.

## Theorem 1(iii): the tightness example

**Formalization gap.** The [equality example](../MainTheorems.lean#L385) has two labels but only one possible feature value. The paper requires features that vary. A matching example with a nonconstant feature remains open.

## Theorem 1(iii): calibration reading

- **Source reading:** the source's calibration display at score values with
  positive probability, $\Pr(Y=y\mid q_y=c)=c$, uses the standard
  conditional-expectation meaning on every measurable score event $B$:
  $\mathbb E[1_{\{q_y\in B\}}1_{\{Y=y\}}]=\mathbb E[1_{\{q_y\in B\}}q_y]$.
- **Scope:** this is the ordinary calibration definition intended by the
  source proof, including continuous score distributions. It is a source
  clarification rather than an additional theorem assumption.
- **Formalization gap.** The paper averages $1-q_Y(X)$, the probability the classifier assigns to labels other than the true label $Y$. The [proved bound](../ProofInterface.lean#L95) uses the [average of a score-based quantity](../ProofBridge.lean#L301), $\sum_y q_y(X)(1-q_y(X))$. The equality of those averages under calibration still needs a proof.

## Theorem 2(i): expectation and Bayes bridge

**Optimal joint decisions.** For each accuracy weight from zero to one, a rule can choose the labels for the entire dataset to maximize the expected weighted score. The [supplementary proof](../SupplementaryResults.lean#L332) compares it with every measurable rule that sees the same class probabilities and reference distribution. A competitor can randomize and coordinate its predictions across rows.

**Original population law.** Starting with any joint distribution of features and finitely many labels, the proof [constructs conditional label probabilities](../FiniteLabelSourceLawBridge.lean#L230). Sampling the features first and then the labels from these probabilities [reproduces the original distribution of independent observations](../FiniteLabelSourceLawBridge.lean#L280). The [resulting optimization theorem](../FiniteLabelSourceLawBridge.lean#L349) uses a measurable reference distribution that may depend on the dataset.

**Scope.** The [earlier statement](../PaperInterface.lean#L164) supplied an expectation for every function and a Bayes identity for every choice of label. The supplement works directly with measurable rules. Its construction gives one version of the conditional probabilities. Equating a separately supplied classifier with that version almost surely requires a separate argument.

## Theorem 2(ii): expected accuracy

**Accuracy alone.** With Bayes probabilities, choosing a most likely label for each observation maximizes expected accuracy. The [supplementary proof](../SupplementaryResults.lean#L377) fixes a consistent order for ties. It compares against all measurable rules that see the full dataset of class probabilities, including rules that randomize jointly. The comparison uses the [true labels](../SourceJointPolicyObjectives.lean#L57).

**Information available to competitors.** The [statement](../SupplementaryResults.lean#L120) supplies the competitors with class probabilities alone. The reference distribution drops out of the accuracy score. The statement does not give a competitor extra information through a separate reference input.

## Theorem 2(iii) weighted-objective wording

**Statement correction (minor).** An independent rule can be optimal when the weight on accuracy is below one. For the paper’s reference distributions, any such optimum must choose the most likely class almost surely, using the fixed order for ties. The [necessary condition](../SourceWeightedNecessityRepair.lean#L53) includes weight zero. Agreement alone does not establish optimality.

**Example.** Take three observations and two classes. Every observation has class probabilities $(3/5,2/5)$, which also give the [aggregate reference](../SourceAggregateReferenceWitness.lean#L39). At accuracy weight $19/20$, the [four scores](../SourceAggregateReferenceWitness.lean#L75) for choosing the second class zero, one, two or three times are $53/100$, $1/2$, $5/12$ and $8/25$. [Always choosing the first class is optimal](../SourceAggregateReferenceWitness.lean#L243), even against randomized joint decisions.

**When a rule is optimal.** For any positive accuracy weight up to one, the [criterion](../SupplementaryResults.lean#L519) allows an independent rule to randomize. It is optimal exactly when, for almost every dataset, every prediction vector it selects with positive probability maximizes that dataset’s weighted score.

## Theorem 2(iii): ties at full accuracy weight

**Open question about uniqueness.** Suppose two classes tie for the largest probability. Choosing either gives the same expected accuracy. When accuracy has weight one, a better match to the reference cannot break the tie. The [criterion permits tied maximizers](../SupplementaryResults.lean#L293). The paper’s claim that only the fixed tie-breaking rule can be optimal still needs separate treatment.

## Pareto-optimal terminology

The paper calls a rule [Pareto optimal](../SupplementaryResults.lean#L326) if it maximizes the weighted score for some accuracy weight greater than zero and at most one. Nondominance asks whether another rule can improve one objective without worsening the other.

The [dominance proof](../SupplementaryResults.lean#L446) gives a measurable joint rule that improves the match to the reference without reducing expected accuracy if the independent rule differs from the fixed most likely choice with positive probability. This comparison uses the paper’s reference family. It does not establish uniqueness when accuracy alone matters.

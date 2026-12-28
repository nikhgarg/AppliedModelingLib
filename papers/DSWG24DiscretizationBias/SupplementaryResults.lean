import DSWG24DiscretizationBias.ProofInterface
import DSWG24DiscretizationBias.FiniteLabelSourceLawBridge
import DSWG24DiscretizationBias.SourceAggregateReferenceWitness
import DSWG24DiscretizationBias.SourceWeightedNecessityRepair

/-! Additional source statements and proofs for the discretization model. -/

namespace DSWG24DiscretizationBias
namespace ProofBridge

open scoped BigOperators ProbabilityTheory
open MeasureTheory

noncomputable section

/--
The paper's *terminology* for Pareto-optimal decision-making: a rule maximizes
Equation (3) for some practitioner-selected weight `γ ∈ (0, 1]`.

This is deliberately separate from the standard nondominance predicate
`paretoOptimal` above.  The two predicates are not identified here: supported
weighted optimality and nondominance need not agree for arbitrary metric pairs.

Section 3.1.2, lines 626–632, gives the definition
of weighted optimality used here.
-/
def sourceWeightedParetoOptimal {Rule : Type*}
    (accuracyMetric fidelityMetric : Rule → ℝ) (rule : Rule) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
    ∀ other : Rule,
      γ * accuracyMetric other + (1 - γ) * fidelityMetric other ≤
        γ * accuracyMetric rule + (1 - γ) * fidelityMetric rule

/-- Exact Equation (3) formula for the source's Pareto-optimal vocabulary. -/
theorem sourceWeightedParetoOptimal_formula {Rule : Type*}
    (accuracyMetric fidelityMetric : Rule → ℝ) (rule : Rule) :
    sourceWeightedParetoOptimal accuracyMetric fidelityMetric rule ↔
      ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
        ∀ other : Rule,
          γ * accuracyMetric other + (1 - γ) * fidelityMetric other ≤
            γ * accuracyMetric rule + (1 - γ) * fidelityMetric rule :=
  Iff.rfl

/-- Equivalent maximality formulation using the shared weighted-objective name. -/
theorem sourceWeightedParetoOptimal_iff_weightedObjective {Rule : Type*}
    (accuracyMetric fidelityMetric : Rule → ℝ) (rule : Rule) :
    sourceWeightedParetoOptimal accuracyMetric fidelityMetric rule ↔
      ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
        ∀ other : Rule,
          Pareto.weightedObjective γ accuracyMetric fidelityMetric other ≤
            Pareto.weightedObjective γ accuracyMetric fidelityMetric rule :=
  Iff.rfl

end

end ProofBridge
end DSWG24DiscretizationBias

namespace DSWG24DiscretizationBias

namespace PaperInterface

open scoped BigOperators ProbabilityTheory
open MeasureTheory
open DSWG24DiscretizationBias.ProofBridge
noncomputable section

/--
Source-facing semantic target for the paper's weighted-optimality use of
“Pareto optimal.”  This intentionally does not equate it with nondominance.
-/
def source_weighted_pareto_optimality_definitionSpec {Rule : Type*}
    (accuracyMetric fidelityMetric : Rule → ℝ) (rule : Rule) : Prop :=
  DSWG24DiscretizationBias.ProofBridge.sourceWeightedParetoOptimal
      (Rule := Rule) accuracyMetric fidelityMetric rule ↔
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      ∀ other : Rule,
        γ * accuracyMetric other + (1 - γ) * fidelityMetric other ≤
          γ * accuracyMetric rule + (1 - γ) * fidelityMetric rule

/-- Source-domain endpoint for Theorem 2(i).

Unlike the reusable conditional optimizer lemma above, this target fixes the
original iid Bayesian population, simplex-valued dataset reference, true-label
accuracy, and the paper's `0 ≤ gamma ≤ 1` weight regime.  The joint policy
observes only the posterior dataset and supplied reference, as in Equation
(1), and may correlate its finite decisions across rows.
-/
def theorem2i_source_joint_rule_existsSpec
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hK : 2 ≤ K) (hNK : K < N) (γ : ℝ)
    (hγnonneg : 0 ≤ γ) (hγle_one : γ ≤ 1) : Prop :=
  ∃ joint : SourceWeightedOptimizerCharacterization.Input N K →
      PMF (SourcePolicyAdmissibility.Decision N K),
    (∀ a, Measurable (fun input => joint input a)) ∧
      ∀ other : SourceWeightedOptimizerCharacterization.Input N K →
          PMF (SourcePolicyAdmissibility.Decision N K),
        (∀ a, Measurable (fun input => other input a)) →
          Pareto.weightedObjective γ
              (SourceJointPolicyObjectives.trueAccuracy μ κ)
              (SourceJointPolicyObjectives.fidelity μ pref)
              (SourceJointPolicyObjectives.evaluatePolicy κ pref other) ≤
            Pareto.weightedObjective γ
              (SourceJointPolicyObjectives.trueAccuracy μ κ)
              (SourceJointPolicyObjectives.fidelity μ pref)
              (SourceJointPolicyObjectives.evaluatePolicy κ pref joint)

/-- Source-domain endpoint for Theorem 2(ii).

At `γ = 1`, the source objective is true-label accuracy alone, so a reference
distribution is intentionally absent.  The competitor observes the whole
posterior dataset and may randomize and correlate its finite decisions; the
rowwise fixed-order argmax remains accuracy-maximizing under the original IID
feature and Bayes-label laws. -/
def theorem2ii_source_argmax_accuracy_maximizingSpec
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (hK : 2 ≤ K) (hNK : K < N)
    (argmaxRule : SourcePolicyAdmissibility.Posterior K → Fin K)
    (hargmax : ∀ q, isFirstArgmax q.1 (argmaxRule q)) : Prop :=
  ∀ other : (Fin N → SourcePolicyAdmissibility.Posterior K) →
      PMF (SourcePolicyAdmissibility.Decision N K),
    (∀ a, Measurable (fun q => other q a)) →
    SourceJointPolicyObjectives.trueAccuracy μ κ (fun sample =>
      other (fun i => SourcePolicyAdmissibility.posteriorOfPMF (κ (sample i)))) ≤
      SourceJointPolicyObjectives.trueAccuracy μ κ
        (SourceJointPolicyObjectives.independentPolicy (N := N) κ
          (fun q => PMF.pure (argmaxRule q)))

/-- Source IID joint-law expected dataset bias, including both reference choices. -/
def theorem1i_source_joint_expected_biasSpec
    {X : Type*} [MeasurableSpace X] {K N : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (hN : 0 < N)
    (q : X → Fin K → ℝ) (rule : X → Fin K) (z y : Fin K)
    (hnoInformation : ∀ x a, q x a = ContinuousTheorem1.continuousJointPrior μ a)
    (hrule : ∀ x, ProofBridge.isFirstArgmax (q x) (rule x))
    (hz : ProofBridge.isFirstArgmax (ContinuousTheorem1.continuousJointPrior μ) z) : Prop :=
    (∫ sample, ProofBridge.bias (fun i : Fin N => rule (sample i).1)
      (ContinuousTheorem1.continuousJointPrior μ) y ∂sourceIidJointLaw μ N) =
      (if z = y then 1 - ContinuousTheorem1.continuousJointPrior μ y
        else -ContinuousTheorem1.continuousJointPrior μ y) ∧
    (∫ sample, ProofBridge.bias (fun i : Fin N => rule (sample i).1)
      (ProofBridge.aggregatePosterior (fun i : Fin N => q (sample i).1)) y
      ∂sourceIidJointLaw μ N) =
      (if z = y then 1 - ContinuousTheorem1.continuousJointPrior μ y
        else -ContinuousTheorem1.continuousJointPrior μ y)

/-- Source IID joint-law expected dataset bias, including both reference choices. -/
def theorem1ii_source_joint_expected_zero_biasSpec
    {X : Type*} [MeasurableSpace X] {K N : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (hN : 0 < N)
    (q : X → Fin K → ℝ) (rule : X → Fin K)
    (hargmax : ProofBridge.isArgmaxRule q rule)
    (hperfect : ∀ᵐ xy ∂μ, ∀ a, q xy.1 a = if a = xy.2 then 1 else 0)
    (y : Fin K) : Prop :=
    (∫ sample, ProofBridge.bias (fun i : Fin N => rule (sample i).1)
      (ContinuousTheorem1.continuousJointPrior μ) y ∂sourceIidJointLaw μ N) = 0 ∧
    (∫ sample, ProofBridge.bias (fun i : Fin N => rule (sample i).1)
      (ProofBridge.aggregatePosterior (fun i : Fin N => q (sample i).1)) y
      ∂sourceIidJointLaw μ N) = 0

/-- Finite augmented-atom source endpoint using actual true-label accuracy. -/
def theorem2iii_bayes_non_argmax_not_paretoSpec
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {N K : ℕ}
    (ν : PMF Z) (feature : Z → X) (κ : X → PMF (Fin K))
    (rule : Z → Fin K) (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax
      (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < AppliedModelingLib.pmfProb ν (fun z => rule z ≠ argmaxRule (feature z)))
    (aggregateArgmax : (Fin N → X) → Fin K)
    (prefAt : (Fin N → X) → Fin K → ℝ)
    (hPNq : ProofBridge.sourcePNq (Sample := Fin N → X) (N := N) (K := K)
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    (hNpos : 0 < N) : Prop :=
    (¬ Pareto.ParetoOptimal
      (sourceIidExpectedAccuracy ν feature κ)
      (Theorem2iii.expectedDatasetFidelityAt (Theorem2iii.iidSamplePMF ν N)
        (fun sample => prefAt (fun i => feature (sample i))))
      (fun sample => Theorem2iii.sampledDecision rule sample))

/-- Finite augmented-atom source endpoint using actual true-label accuracy. -/
def theorem2iii_bayes_weighted_objective_maximizer_agrees_argmaxSpec
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {N K : ℕ}
    (ν : PMF Z) (feature : Z → X) (κ : X → PMF (Fin K))
    (rule : Z → Fin K) (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax
      (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < AppliedModelingLib.pmfProb ν (fun z => rule z ≠ argmaxRule (feature z)))
    (aggregateArgmax : (Fin N → X) → Fin K)
    (prefAt : (Fin N → X) → Fin K → ℝ)
    (hPNq : ProofBridge.sourcePNq (Sample := Fin N → X) (N := N) (K := K)
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    {γ : ℝ} (hγnonneg : 0 ≤ γ) (hγlt : γ < 1) (hNpos : 0 < N) : Prop :=
    (¬ ∀ other : (Fin N → Z) → Fin N → Fin K,
      Pareto.weightedObjective γ
        (sourceIidExpectedAccuracy ν feature κ)
        (Theorem2iii.expectedDatasetFidelityAt (Theorem2iii.iidSamplePMF ν N)
          (fun sample => prefAt (fun i => feature (sample i)))) other ≤
      Pareto.weightedObjective γ
        (sourceIidExpectedAccuracy ν feature κ)
        (Theorem2iii.expectedDatasetFidelityAt (Theorem2iii.iidSamplePMF ν N)
          (fun sample => prefAt (fun i => feature (sample i))))
        (fun sample => Theorem2iii.sampledDecision rule sample))

/-- A measurable joint rule on posterior scores and the supplied reference
improves fidelity without losing actual true-label accuracy. The original
independent rule uses the same posterior-input row kernel at every point. -/
def theorem2iii_admissible_joint_dominanceSpec
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : SourcePolicyAdmissibility.Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < SourcePolicyAdmissibility.augmentedLaw μ κ hκ row hrow
      {z | z.2 ≠ argmaxRule z.1})
    (aggregateArgmax : (Fin N → X) → Fin K)
    (prefAt : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => prefAt sample y))
    (hPNq : ProofBridge.sourcePNq
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    (hK : 2 ≤ K) (hNK : K < N) : Prop :=
  ∃ policy : ((Fin N → SourcePolicyAdmissibility.Posterior K) × (Fin K → ℝ)) →
      PMF (Fin N → Fin K),
    (∀ a, Measurable (fun u => policy u a)) ∧
    SourceJointPolicyObjectives.trueAccuracy μ κ
        (SourceJointPolicyObjectives.independentPolicy (N := N) κ row) ≤
      SourceJointPolicyObjectives.trueAccuracy μ κ
        (SourceJointPolicyObjectives.evaluatePolicy κ prefAt policy) ∧
    SourceJointPolicyObjectives.fidelity μ prefAt
        (SourceJointPolicyObjectives.independentPolicy (N := N) κ row) <
      SourceJointPolicyObjectives.fidelity μ prefAt
        (SourceJointPolicyObjectives.evaluatePolicy κ prefAt policy)

/-- General observable-space endpoint with actual IID true-label accuracy. -/
def theorem2iii_general_bayes_non_argmax_not_paretoSpec
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ} [NeZero K]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y))
    (rule argmaxRule : Z → Fin K) (hrule : Measurable rule)
    (hargmax : ∀ z, ProofBridge.isFirstArgmax (fun y => (κ z y).toReal) (argmaxRule z))
    (hdisagree : 0 < ν {z | rule z ≠ argmaxRule z})
    (aggregateArgmax : (Fin N → Z) → Fin K)
    (prefAt : (Fin N → Z) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => prefAt sample y))
    (hPNq : ProofBridge.sourcePNq (Sample := Fin N → Z) (N := N) (K := K)
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    (hNpos : 0 < N) : Prop :=
  ¬ Pareto.ParetoOptimal (sourceGeneralTrueAccuracy (N := N) ν κ hκ)
    (sourceGeneralDatasetFidelity ν κ hκ prefAt) (Theorem2iii.sampledDecision rule)

/-- General observable-space weighted-objective exclusion for positive
disagreement and weights strictly below one. -/
def theorem2iii_general_bayes_weighted_objective_maximizer_agrees_argmaxSpec
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ} [NeZero K]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y))
    (rule argmaxRule : Z → Fin K) (hrule : Measurable rule)
    (hargmax : ∀ z, ProofBridge.isFirstArgmax (fun y => (κ z y).toReal) (argmaxRule z))
    (hdisagree : 0 < ν {z | rule z ≠ argmaxRule z})
    (aggregateArgmax : (Fin N → Z) → Fin K)
    (prefAt : (Fin N → Z) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => prefAt sample y))
    (hPNq : ProofBridge.sourcePNq (Sample := Fin N → Z) (N := N) (K := K)
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    {γ : ℝ} (hγnonneg : 0 ≤ γ) (hγlt : γ < 1) (hNpos : 0 < N) : Prop :=
  ¬ ∀ other : (Fin N → Z) → Fin N → Fin K,
    Pareto.weightedObjective γ (sourceGeneralTrueAccuracy ν κ hκ)
        (sourceGeneralDatasetFidelity ν κ hκ prefAt) other ≤
      Pareto.weightedObjective γ (sourceGeneralTrueAccuracy ν κ hκ)
        (sourceGeneralDatasetFidelity ν κ hκ prefAt) (Theorem2iii.sampledDecision rule)

/-- General Bayes factorization on every measurable observable event. -/
def general_bayes_optimal_definitionSpec
    {Z : Type*} [MeasurableSpace Z] {K : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y)) : Prop :=
  ∀ event : Set Z, MeasurableSet event → ∀ y : Fin K,
    (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) (event ×ˢ {y}) =
      ∫⁻ z in event, κ z y ∂ν

/-- An independent randomized rule maximizes the weighted population objective
over measurable posterior/reference-input joint policies exactly when its
product law is almost surely supported on dataset weighted-score maximizers.
All tied maximizers are permitted. -/
def theorem2iii_weighted_optimizer_criterionSpec
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : SourcePolicyAdmissibility.Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (aggregateArgmax : (Fin N → X) → Fin K)
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax pref)
    (hK : 2 ≤ K) (hNK : K < N)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : Prop :=
  (∀ other : SourceWeightedOptimizerCharacterization.Input N K →
      PMF (Fin N → Fin K),
    (∀ a, Measurable (fun u => other u a)) →
    Pareto.weightedObjective γ
        (SourceJointPolicyObjectives.trueAccuracy μ κ)
        (SourceJointPolicyObjectives.fidelity μ pref)
        (SourceJointPolicyObjectives.evaluatePolicy κ pref other) ≤
      Pareto.weightedObjective γ
        (SourceJointPolicyObjectives.trueAccuracy μ κ)
        (SourceJointPolicyObjectives.fidelity μ pref)
        (SourceJointPolicyObjectives.independentPolicy (N := N) κ row)) ↔
  ∀ᵐ sample ∂Theorem2iii.iidSampleMeasure μ N, ∀ a,
    SourceJointPolicyObjectives.independentPolicy (N := N) κ row sample a ≠ 0 →
      ∀ b,
        SourceWeightedOptimizerCharacterization.weightedScore γ
            (SourceWeightedOptimizerCharacterization.observe κ pref sample) b ≤
          SourceWeightedOptimizerCharacterization.weightedScore γ
            (SourceWeightedOptimizerCharacterization.observe κ pref sample) a

/-- The source's weighted-optimality vocabulary is exactly Equation (3). -/
theorem source_weighted_pareto_optimality_definition {Rule : Type*}
    (accuracyMetric fidelityMetric : Rule → ℝ) (rule : Rule) :
    source_weighted_pareto_optimality_definitionSpec
      (Rule := Rule) accuracyMetric fidelityMetric rule := by
  rfl

theorem theorem2i_source_joint_rule_exists
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hK : 2 ≤ K) (hNK : K < N) (γ : ℝ)
    (hγnonneg : 0 ≤ γ) (hγle_one : γ ≤ 1) :
    theorem2i_source_joint_rule_existsSpec μ κ hκ pref hpref hprefSimplex
      hK hNK γ hγnonneg hγle_one := by
  unfold theorem2i_source_joint_rule_existsSpec
  have hKpos : 0 < K := by omega
  have hNpos : 0 < N := lt_trans hKpos hNK
  letI : IsProbabilityMeasure (Theorem2iii.iidSampleMeasure μ N) := by
    unfold Theorem2iii.iidSampleMeasure
    infer_instance
  let score := SourceWeightedOptimizerCharacterization.weightedScore (N := N) (K := K) γ
  let hscore : ∀ a : SourcePolicyAdmissibility.Decision N K,
      Measurable (fun input : SourceWeightedOptimizerCharacterization.Input N K => score input a) :=
    SourceWeightedOptimizerCharacterization.measurable_weightedScore (N := N) (K := K) γ
  refine ⟨WeightedOptimizer.argmaxKernel score hscore,
    fun a => WeightedOptimizer.measurable_argmaxKernel_mass score hscore a, ?_⟩
  intro other hother
  have hmax := WeightedOptimizer.isMaximizer_argmaxKernel
    (Theorem2iii.iidSampleMeasure μ N)
    (SourceWeightedOptimizerCharacterization.observe κ pref)
    (SourceWeightedOptimizerCharacterization.measurable_observe κ hκ pref hpref)
    score hscore
    (‖γ‖ + ‖1 - γ‖ * (2 * (K : ℝ)))
    (fun sample a =>
      SourceWeightedOptimizerCharacterization.weightedScore_observe_norm_le
        κ pref hprefSimplex hNpos γ sample a)
  have hcomparison := hmax other hother
  rw [SourceWeightedOptimizerCharacterization.expectedScore_eq_source_objective
        μ κ hκ pref hpref hprefSimplex hNpos γ other hother,
      SourceWeightedOptimizerCharacterization.expectedScore_eq_source_objective
        μ κ hκ pref hpref hprefSimplex hNpos γ
        (WeightedOptimizer.argmaxKernel score hscore)
        (fun a => WeightedOptimizer.measurable_argmaxKernel_mass score hscore a)] at hcomparison
  exact hcomparison

/-- The original-law theorem behind source Theorem 2(ii).  Unlike the older
generic conditional wrapper, this fixes the source IID Bayes model and derives
measurability of the source's fixed-order rowwise argmax internally. -/
theorem theorem2ii_source_argmax_accuracy_maximizing
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (hK : 2 ≤ K) (hNK : K < N)
    (argmaxRule : SourcePolicyAdmissibility.Posterior K → Fin K)
    (hargmax : ∀ q, isFirstArgmax q.1 (argmaxRule q)) :
    theorem2ii_source_argmax_accuracy_maximizingSpec μ κ hκ hK hNK argmaxRule hargmax := by
  have hN : 0 < N := by omega
  have hargmaxMeas := source_measurable_firstArgmax (fun q y => q.1 y)
    argmaxRule
    (fun y => (measurable_pi_apply y).comp measurable_subtype_coe) hargmax
  exact SourceWeightedOptimizerCharacterization.source_independent_argmax_accuracy_maximal
    μ κ hκ hN argmaxRule hargmaxMeas (fun q b => (hargmax q).1 b)

theorem theorem1i_source_joint_expected_bias
    {X : Type*} [MeasurableSpace X] {K N : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (hN : 0 < N)
    (q : X → Fin K → ℝ) (rule : X → Fin K) (z y : Fin K)
    (hnoInformation : ∀ x a, q x a = ContinuousTheorem1.continuousJointPrior μ a)
    (hrule : ∀ x, ProofBridge.isFirstArgmax (q x) (rule x))
    (hz : ProofBridge.isFirstArgmax (ContinuousTheorem1.continuousJointPrior μ) z) :
    theorem1i_source_joint_expected_biasSpec μ hN q rule z y hnoInformation hrule hz := by
  exact source_theorem1i_expectedDatasetBias μ hN q rule z y hnoInformation hrule hz

theorem theorem1ii_source_joint_expected_zero_bias
    {X : Type*} [MeasurableSpace X] {K N : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (hN : 0 < N)
    (q : X → Fin K → ℝ) (rule : X → Fin K)
    (hargmax : ProofBridge.isArgmaxRule q rule)
    (hperfect : ∀ᵐ xy ∂μ, ∀ a, q xy.1 a = if a = xy.2 then 1 else 0)
    (y : Fin K) :
    theorem1ii_source_joint_expected_zero_biasSpec μ hN q rule hargmax hperfect y := by
  exact source_theorem1ii_expectedDatasetBias_zero μ hN q rule hargmax hperfect y

theorem theorem2iii_bayes_non_argmax_not_pareto
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {N K : ℕ}
    (ν : PMF Z) (feature : Z → X) (κ : X → PMF (Fin K))
    (rule : Z → Fin K) (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax
      (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < AppliedModelingLib.pmfProb ν (fun z => rule z ≠ argmaxRule (feature z)))
    (aggregateArgmax : (Fin N → X) → Fin K)
    (prefAt : (Fin N → X) → Fin K → ℝ)
    (hPNq : ProofBridge.sourcePNq (Sample := Fin N → X) (N := N) (K := K)
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    (hNpos : 0 < N) :
    @theorem2iii_bayes_non_argmax_not_paretoSpec Z X ‹Fintype Z› ‹DecidableEq Z› N K ν feature κ rule argmaxRule hargmax hdisagree aggregateArgmax prefAt hPNq hNpos := by
  have endpoints := source_theorem2iii_bayes_augmented_endpoints ν feature κ rule argmaxRule hargmax hdisagree aggregateArgmax prefAt hPNq (γ := 0) (by norm_num) (by norm_num) hNpos
  exact endpoints.1

theorem theorem2iii_bayes_weighted_objective_maximizer_agrees_argmax
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {N K : ℕ}
    (ν : PMF Z) (feature : Z → X) (κ : X → PMF (Fin K))
    (rule : Z → Fin K) (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax
      (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < AppliedModelingLib.pmfProb ν (fun z => rule z ≠ argmaxRule (feature z)))
    (aggregateArgmax : (Fin N → X) → Fin K)
    (prefAt : (Fin N → X) → Fin K → ℝ)
    (hPNq : ProofBridge.sourcePNq (Sample := Fin N → X) (N := N) (K := K)
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    {γ : ℝ} (hγnonneg : 0 ≤ γ) (hγlt : γ < 1) (hNpos : 0 < N) :
    @theorem2iii_bayes_weighted_objective_maximizer_agrees_argmaxSpec Z X ‹Fintype Z› ‹DecidableEq Z› N K ν feature κ rule argmaxRule hargmax hdisagree aggregateArgmax prefAt hPNq γ hγnonneg hγlt hNpos := by
  have endpoints := source_theorem2iii_bayes_augmented_endpoints ν feature κ rule argmaxRule hargmax hdisagree aggregateArgmax prefAt hPNq hγnonneg hγlt hNpos
  exact endpoints.2

/-- The posterior/reference joint-policy witness dominates the original
independently randomized row rule under the original population law. -/
theorem theorem2iii_admissible_joint_dominance
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : SourcePolicyAdmissibility.Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < SourcePolicyAdmissibility.augmentedLaw μ κ hκ row hrow
      {z | z.2 ≠ argmaxRule z.1})
    (aggregateArgmax : (Fin N → X) → Fin K)
    (prefAt : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => prefAt sample y))
    (hPNq : ProofBridge.sourcePNq
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    (hK : 2 ≤ K) (hNK : K < N) :
    theorem2iii_admissible_joint_dominanceSpec μ κ hκ row hrow argmaxRule
      hargmax hdisagree aggregateArgmax prefAt hpref hPNq hK hNK := by
  unfold theorem2iii_admissible_joint_dominanceSpec
  exact SourceJointPolicyObjectives.source_admissible_joint_dominance
    μ κ hκ row hrow argmaxRule hargmax hdisagree aggregateArgmax prefAt hpref
    hPNq (lt_trans (NeZero.pos K) hNK)

theorem theorem2iii_general_bayes_non_argmax_not_pareto
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ} [NeZero K]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y))
    (rule argmaxRule : Z → Fin K) (hrule : Measurable rule)
    (hargmax : ∀ z, ProofBridge.isFirstArgmax (fun y => (κ z y).toReal) (argmaxRule z))
    (hdisagree : 0 < ν {z | rule z ≠ argmaxRule z})
    (aggregateArgmax : (Fin N → Z) → Fin K)
    (prefAt : (Fin N → Z) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => prefAt sample y))
    (hPNq : ProofBridge.sourcePNq (Sample := Fin N → Z) (N := N) (K := K)
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    (hNpos : 0 < N) :
    @theorem2iii_general_bayes_non_argmax_not_paretoSpec Z ‹MeasurableSpace Z› N K ‹NeZero K› ν ‹IsProbabilityMeasure ν› κ hκ rule argmaxRule hrule hargmax hdisagree aggregateArgmax prefAt hpref hPNq hNpos := by
  unfold theorem2iii_general_bayes_non_argmax_not_paretoSpec
  have endpoints := source_theorem2iii_general_bayes_endpoints (Z := Z) (N := N) (K := K) ν κ hκ rule argmaxRule hrule hargmax hdisagree aggregateArgmax prefAt hpref hPNq hNpos
  exact endpoints.1

theorem theorem2iii_general_bayes_weighted_objective_maximizer_agrees_argmax
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ} [NeZero K]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y))
    (rule argmaxRule : Z → Fin K) (hrule : Measurable rule)
    (hargmax : ∀ z, ProofBridge.isFirstArgmax (fun y => (κ z y).toReal) (argmaxRule z))
    (hdisagree : 0 < ν {z | rule z ≠ argmaxRule z})
    (aggregateArgmax : (Fin N → Z) → Fin K)
    (prefAt : (Fin N → Z) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => prefAt sample y))
    (hPNq : ProofBridge.sourcePNq (Sample := Fin N → Z) (N := N) (K := K)
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    {γ : ℝ} (hγnonneg : 0 ≤ γ) (hγlt : γ < 1) (hNpos : 0 < N) :
    @theorem2iii_general_bayes_weighted_objective_maximizer_agrees_argmaxSpec
      Z ‹MeasurableSpace Z› N K ‹NeZero K› ν ‹IsProbabilityMeasure ν› κ hκ rule argmaxRule hrule hargmax hdisagree aggregateArgmax prefAt hpref hPNq γ hγnonneg hγlt hNpos := by
  unfold theorem2iii_general_bayes_weighted_objective_maximizer_agrees_argmaxSpec
  have endpoints := source_theorem2iii_general_bayes_endpoints (Z := Z) (N := N) (K := K) ν κ hκ rule argmaxRule hrule hargmax hdisagree aggregateArgmax prefAt hpref hPNq hNpos
  exact endpoints.2 γ hγnonneg hγlt

theorem general_bayes_optimal_definition
    {Z : Type*} [MeasurableSpace Z] {K : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y)) :
    general_bayes_optimal_definitionSpec ν κ hκ := by
  intro event hevent y
  rw [Measure.compProd_apply_prod hevent (measurableSet_singleton y)]
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall (fun z =>
    PMF.toMeasure_apply_singleton (κ z) y (measurableSet_singleton y))

/-- The independent-rule criterion follows from the complete weighted-score
support characterization under the original population and reference law. -/
theorem theorem2iii_weighted_optimizer_criterion
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : SourcePolicyAdmissibility.Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (aggregateArgmax : (Fin N → X) → Fin K)
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax pref)
    (hK : 2 ≤ K) (hNK : K < N)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    theorem2iii_weighted_optimizer_criterionSpec μ κ hκ row hrow
      aggregateArgmax pref hpref hPNq hK hNK γ hγ0 hγ1 := by
  unfold theorem2iii_weighted_optimizer_criterionSpec
  exact SourceWeightedOptimizerCharacterization.independent_weighted_maximal_iff_support
    μ κ hκ pref hpref hPNq.1 (lt_trans (NeZero.pos K) hNK) γ row hrow

end

end PaperInterface
end DSWG24DiscretizationBias

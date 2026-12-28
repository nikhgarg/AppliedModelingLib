import DSWG24DiscretizationBias.SourceRandomizedWeightedWitness
import DSWG24DiscretizationBias.SourceJointPolicyObjectives

/-!
# An interior weighted optimum with the aggregate-posterior reference

There are three IID observations and two noisy labels. The conditional label
law is constant with probabilities `3/5` and `2/5`. The reference is exactly
that aggregate posterior, so both reference coordinates are positive.

At weight `19/20`, the all-zero Bayes decision has weighted score `53/100`.
Every other three-row decision has a smaller score. Averaging this finite
comparison proves maximality against every measurable joint randomized
dataset policy under the original IID feature and true-label law.
-/

namespace DSWG24DiscretizationBias.AggregateReferenceWitness

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal
open Theorem2iii

abbrev Decision := Fin 3 → Fin 2

/-- The supplied reference is the actual posterior, not a point mass. -/
noncomputable def reference (y : Fin 2) : ℝ :=
  (WeightedNecessityWitness.posterior y).toReal

theorem reference_simplex : (∀ y, 0 ≤ reference y) ∧ ∑ y, reference y = 1 := by
  constructor
  · intro y
    exact ENNReal.toReal_nonneg
  · norm_num [reference, WeightedNecessityWitness.posterior_toReal, Fin.sum_univ_two]

theorem reference_full_support (y : Fin 2) : 0 < reference y ∧ reference y < 1 := by
  fin_cases y <;> norm_num [reference, WeightedNecessityWitness.posterior_toReal]

/-- Every feature dataset has this same aggregate posterior. -/
theorem reference_eq_aggregate {Z : Type*} (sample : Fin 3 → Z) :
    reference = ProofBridge.aggregatePosterior
      (fun (_ : Fin 3) y => (WeightedNecessityWitness.posterior y).toReal) := by
  funext y
  simp [reference, ProofBridge.aggregatePosterior]

/-- The selected aggregate argmax has mass `3/5`, in particular at least `1/3`. -/
theorem reference_sourcePNq {Z : Type*} :
    ProofBridge.sourcePNq
      (fun (_ : Fin 3 → Z) (_ : Fin 3) y =>
        (WeightedNecessityWitness.posterior y).toReal)
      (fun _ => 0) (fun _ => reference) := by
  refine ⟨fun _ => reference_simplex, ?_, ?_⟩
  · intro sample
    have hagg : ProofBridge.aggregatePosterior
        (fun (_ : Fin 3) y => (WeightedNecessityWitness.posterior y).toReal) =
        fun y => (WeightedNecessityWitness.posterior y).toReal := by
      funext y
      simp [ProofBridge.aggregatePosterior]
    simpa only [ProofBridge.isAggregateFirstArgmax, hagg] using
      WeightedNecessityWitness.argmax
  · intro sample
    norm_num [reference, WeightedNecessityWitness.posterior_toReal]

def allA : Decision := fun _ => 0

/-- The number of decisions assigned to the second label. -/
def bCount (a : Decision) : ℕ := ∑ i : Fin 3, if a i = 1 then 1 else 0

/-- The source accuracy/fidelity score with the aggregate-posterior reference. -/
noncomputable def score (a : Decision) : ℝ :=
  (19 / 20 : ℝ) * datasetAccuracyScore
      (fun (_ : Fin 3) y => (WeightedNecessityWitness.posterior y).toReal) a +
    (1 - 19 / 20) * datasetFidelity reference a

/-- All eight decision vectors fall into these four exact score classes. -/
theorem score_table (a : Decision) :
    (bCount a = 0 ∧ score a = 53 / 100) ∨
    (bCount a = 1 ∧ score a = 1 / 2) ∨
    (bCount a = 2 ∧ score a = 5 / 12) ∨
    (bCount a = 3 ∧ score a = 8 / 25) := by
  have binary (y : Fin 2) : y = 0 ∨ y = 1 := by
    fin_cases y <;> simp
  rcases binary (a (0 : Fin 3)) with h0 | h0 <;>
    rcases binary (a (1 : Fin 3)) with h1 | h1 <;>
    rcases binary (a (2 : Fin 3)) with h2 | h2 <;>
    simp only [bCount, score, reference, WeightedNecessityWitness.posterior_toReal,
      datasetAccuracyScore, AppliedModelingLib.Decision.averageScore,
      datasetFidelity, datasetLabelShare, Fin.sum_univ_succ] <;>
    norm_num [h0, h1, h2]

theorem score_le (a : Decision) : score a ≤ 53 / 100 := by
  rcases score_table a with h | h | h | h <;> rw [h.2] <;> norm_num

theorem score_allA : score allA = 53 / 100 := by
  norm_num [score, allA, reference, WeightedNecessityWitness.posterior_toReal,
    datasetAccuracyScore, AppliedModelingLib.Decision.averageScore,
    datasetFidelity, datasetLabelShare, Fin.sum_univ_succ]

variable {Z : Type*} [MeasurableSpace Z]

/-- The deterministic row rule always chooses the unique Bayes label. -/
noncomputable def rowRule (_ : SourcePolicyAdmissibility.Posterior 2) : PMF (Fin 2) :=
  PMF.pure 0

theorem measurable_rowRule (y : Fin 2) : Measurable (fun q => rowRule q y) :=
  measurable_const

/-- Independent applications of the row rule produce exactly the all-zero vector. -/
theorem independentPolicy_eq_argmaxPolicy :
    SourceJointPolicyObjectives.independentPolicy (N := 3)
      (fun _ : Z => WeightedNecessityWitness.posterior) rowRule =
        RandomizedWeightedWitness.argmaxPolicy := by
  funext sample
  ext a
  simp only [SourceJointPolicyObjectives.independentPolicy,
    SourcePolicyAdmissibility.oldDecisionLaw, rowRule, AppliedModelingLib.pmfPi_apply,
    RandomizedWeightedWitness.argmaxPolicy]
  by_cases ha : a = allA
  · subst a
    simp [allA, PMF.pure_apply] <;> rfl
  · have hex : ∃ i : Fin 3, a i ≠ 0 := by
      by_contra h
      apply ha
      funext i
      simpa only [allA] using not_not.mp (not_exists.mp h i)
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ j : Fin 3, PMF.pure (0 : Fin 2) (a j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])
    have ha' : a ≠ (fun _ : Fin 3 => (0 : Fin 2)) := by
      simpa only [allA] using ha
    simpa only [PMF.pure_apply, if_neg ha'] using hprod

private theorem integrable_expectation (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) (f : Decision → ℝ) :
    Integrable (fun sample => AppliedModelingLib.pmfExp (policy sample) f)
      (iidSampleMeasure ν 3) := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν 3) := by
    unfold iidSampleMeasure
    infer_instance
  have hm (a : Decision) : Integrable (fun sample => (policy sample a).toReal)
      (iidSampleMeasure ν 3) := by
    apply Integrable.of_bound (hp a).ennreal_toReal.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro sample
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact AppliedModelingLib.pmf_apply_toReal_le_one (policy sample) a
  unfold AppliedModelingLib.pmfExp
  exact integrable_finset_sum _ (fun a _ => (hm a).mul_const (f a))

/-- Finite-mixture and integral linearity identify the score with the existing
original-law objective, including its actual true-label accuracy definition. -/
theorem expected_score_eq_source_objective (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    (∫ sample, AppliedModelingLib.pmfExp (policy sample) score ∂iidSampleMeasure ν 3) =
      Pareto.weightedObjective (19 / 20)
        (SourceJointPolicyObjectives.trueAccuracy ν
          (fun _ : Z => WeightedNecessityWitness.posterior))
        (SourceJointPolicyObjectives.fidelity ν (fun _ => reference)) policy := by
  have ha := integrable_expectation ν policy hp
    (datasetAccuracyScore
      (fun (_ : Fin 3) y => (WeightedNecessityWitness.posterior y).toReal))
  have hf := integrable_expectation ν policy hp (datasetFidelity reference)
  unfold score Pareto.weightedObjective
  simp_rw [AppliedModelingLib.pmfExp_add, AppliedModelingLib.pmfExp_const_mul]
  rw [integral_add (ha.const_mul (19 / 20)) (hf.const_mul (1 - 19 / 20)),
    integral_const_mul, integral_const_mul,
    SourceJointPolicyObjectives.true_accuracy_eq_posterior]
  rfl

/-- Randomized, correlated decisions cannot improve the pointwise maximum. -/
theorem expected_score_le (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    (∫ sample, AppliedModelingLib.pmfExp (policy sample) score ∂iidSampleMeasure ν 3) ≤
      53 / 100 := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν 3) := by
    unfold iidSampleMeasure
    infer_instance
  calc
    _ ≤ ∫ _sample : Fin 3 → Z, (53 / 100 : ℝ) ∂iidSampleMeasure ν 3 :=
      integral_mono_ae (integrable_expectation ν policy hp score) (integrable_const _)
        (Filter.Eventually.of_forall (fun sample =>
          AppliedModelingLib.pmfExp_le_of_forall_le _ _ _ score_le))
    _ = _ := by simp

theorem expected_score_argmax (ν : Measure Z) [IsProbabilityMeasure ν] :
    (∫ sample, AppliedModelingLib.pmfExp
      (RandomizedWeightedWitness.argmaxPolicy sample) score ∂iidSampleMeasure ν 3) =
        53 / 100 := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν 3) := by
    unfold iidSampleMeasure
    infer_instance
  change (∫ _sample : Fin 3 → Z, AppliedModelingLib.pmfExp (PMF.pure allA) score
    ∂iidSampleMeasure ν 3) = 53 / 100
  simp only [AppliedModelingLib.pmfExp_pure]
  simp [score_allA]

/-- The all-zero independent Bayes rule maximizes the actual source objective
over every measurable joint decision law on the feature dataset. -/
theorem weighted_maximal (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    Pareto.weightedObjective (19 / 20)
      (SourceJointPolicyObjectives.trueAccuracy ν
        (fun _ : Z => WeightedNecessityWitness.posterior))
      (SourceJointPolicyObjectives.fidelity ν (fun _ => reference)) policy ≤
    Pareto.weightedObjective (19 / 20)
      (SourceJointPolicyObjectives.trueAccuracy ν
        (fun _ : Z => WeightedNecessityWitness.posterior))
      (SourceJointPolicyObjectives.fidelity ν (fun _ => reference))
      (SourceJointPolicyObjectives.independentPolicy (N := 3)
        (fun _ : Z => WeightedNecessityWitness.posterior) rowRule) := by
  rw [independentPolicy_eq_argmaxPolicy,
    ← expected_score_eq_source_objective ν policy hp,
    ← expected_score_eq_source_objective ν RandomizedWeightedWitness.argmaxPolicy
      RandomizedWeightedWitness.measurable_argmaxPolicy,
    expected_score_argmax]
  exact expected_score_le ν policy hp

/-- The existing actual-label accuracy is the joint-law correctness integral. -/
theorem true_accuracy_eq_joint_integral (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    SourceJointPolicyObjectives.trueAccuracy ν
      (fun _ : Z => WeightedNecessityWitness.posterior) policy =
      ∫ z, AppliedModelingLib.Decision.datasetAccuracy z.2 z.1.2
        ∂RandomizedWeightedWitness.jointLaw ν policy hp := by
  exact RandomizedWeightedWitness.true_accuracy_eq_joint_integral ν policy hp

/-- Dropping the decisions leaves the original IID feature/true-label law intact. -/
theorem original_feature_label_marginal (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    (RandomizedWeightedWitness.jointLaw ν policy hp).map (fun z => (z.1.1, z.2)) =
      sourceGeneralBayesDatasetLaw (N := 3) ν
        (fun _ : Z => WeightedNecessityWitness.posterior)
        WeightedNecessityWitness.measurable_posterior :=
  RandomizedWeightedWitness.original_feature_label_marginal ν policy hp

/-- A continuous-feature, noisy-label instance with a full-support aggregate
reference and an interior-weight optimum against all measurable joint kernels. -/
theorem continuous_example_interior_weight_maximal :
    (2 < 3) ∧ (0 < (19 / 20 : ℝ) ∧ (19 / 20 : ℝ) < 1) ∧
    (∀ y : Fin 2, 0 < reference y ∧ reference y < 1) ∧
    ProofBridge.sourcePNq
      (fun (_ : Fin 3 → ℝ) (_ : Fin 3) y =>
        (WeightedNecessityWitness.posterior y).toReal)
      (fun _ => 0) (fun _ => reference) ∧
    (∀ policy : (Fin 3 → ℝ) → PMF Decision,
      (∀ a, Measurable (fun sample => policy sample a)) →
      Pareto.weightedObjective (19 / 20)
        (SourceJointPolicyObjectives.trueAccuracy WeightedNecessityWitness.featureLaw
          (fun _ : ℝ => WeightedNecessityWitness.posterior))
        (SourceJointPolicyObjectives.fidelity WeightedNecessityWitness.featureLaw
          (fun _ => reference)) policy ≤
      Pareto.weightedObjective (19 / 20)
        (SourceJointPolicyObjectives.trueAccuracy WeightedNecessityWitness.featureLaw
          (fun _ : ℝ => WeightedNecessityWitness.posterior))
        (SourceJointPolicyObjectives.fidelity WeightedNecessityWitness.featureLaw
          (fun _ => reference))
        (SourceJointPolicyObjectives.independentPolicy (N := 3)
          (fun _ : ℝ => WeightedNecessityWitness.posterior) rowRule)) := by
  refine ⟨by norm_num, by norm_num, reference_full_support, reference_sourcePNq, ?_⟩
  intro policy hp
  exact weighted_maximal WeightedNecessityWitness.featureLaw policy hp

end DSWG24DiscretizationBias.AggregateReferenceWitness

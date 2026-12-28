import DSWG24DiscretizationBias.GeneralParetoSwitch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A Bayes argmax can maximize an interior weighted objective

There are two labels and three observations. The conditional label law is
constant, with probabilities `3/5` and `2/5`, and the reference puts all mass
on the unique Bayes argmax. The constant argmax rule simultaneously attains
the largest possible accuracy and fidelity. Consequently it maximizes the
source weighted objective even at weight `1/2`.

The statements use the original IID feature/true-label law, not an arbitrary
pair of objective functions. The observable probability space is unrestricted
and may include the randomness of a competing policy.
-/

namespace DSWG24DiscretizationBias

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal
open Theorem2iii

namespace WeightedNecessityWitness

/-- A genuinely noisy binary conditional label law. -/
noncomputable def posterior : PMF (Fin 2) :=
  PMF.ofFintype (fun y => if y = 0 then (3 / 5 : ℝ≥0∞) else 2 / 5)
    (by norm_num [Fin.sum_univ_two, ← ENNReal.add_div, ENNReal.div_self])

theorem posterior_toReal (y : Fin 2) :
    (posterior y).toReal = if y = 0 then (3 / 5 : ℝ) else 2 / 5 := by
  fin_cases y <;> norm_num [posterior, PMF.ofFintype_apply, ENNReal.toReal_div]

/-- The reference agrees with the unique posterior maximizer. -/
def reference (y : Fin 2) : ℝ := if y = 0 then 1 else 0

theorem reference_simplex : (∀ y, 0 ≤ reference y) ∧ ∑ y, reference y = 1 := by
  constructor
  · intro y
    simp only [reference]
    split_ifs <;> norm_num
  · norm_num [reference, Fin.sum_univ_two]

theorem argmax : ProofBridge.isFirstArgmax (fun y => (posterior y).toReal) 0 := by
  constructor
  · intro y
    fin_cases y <;> norm_num [posterior_toReal]
  · intro y _
    exact Nat.zero_le _

theorem unique_argmax (y : Fin 2) (hy : y ≠ 0) :
    (posterior y).toReal < (posterior 0).toReal := by
  simp only [posterior_toReal, if_neg hy]
  norm_num

/-- The reference satisfies the paper's exact dataset-dependent `P_N^q`. -/
theorem reference_sourcePNq {Z : Type*} :
    ProofBridge.sourcePNq
      (fun (_ : Fin 3 → Z) (_ : Fin 3) y => (posterior y).toReal)
      (fun _ => 0) (fun _ => reference) := by
  refine ⟨fun _ => reference_simplex, ?_, ?_⟩
  · intro sample
    have hagg : ProofBridge.aggregatePosterior
        (fun (_ : Fin 3) y => (posterior y).toReal) =
        fun y => (posterior y).toReal := by
      funext y
      simp [ProofBridge.aggregatePosterior]
    simpa only [ProofBridge.isAggregateFirstArgmax, hagg] using argmax
  · intro sample
    norm_num [reference]

theorem accuracy_score_le (decision : Fin 3 → Fin 2) :
    datasetAccuracyScore (fun (_ : Fin 3) y => (posterior y).toReal) decision ≤ 3 / 5 := by
  unfold datasetAccuracyScore AppliedModelingLib.Decision.averageScore
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  have hcoord (i : Fin 3) : (posterior (decision i)).toReal ≤ (3 / 5 : ℝ) := by
    rw [posterior_toReal]
    split_ifs <;> norm_num
  calc
    _ ≤ ∑ _i : Fin 3, (3 / 5 : ℝ) := Finset.sum_le_sum (fun i _ => hcoord i)
    _ = _ := by norm_num

theorem accuracy_score_argmax :
    datasetAccuracyScore (fun (_ : Fin 3) y => (posterior y).toReal)
      (fun _ => 0) = 3 / 5 := by
  norm_num [datasetAccuracyScore, AppliedModelingLib.Decision.averageScore, posterior_toReal]

theorem fidelity_le_zero (decision : Fin 3 → Fin 2) :
    datasetFidelity reference decision ≤ 0 := by
  unfold datasetFidelity
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem fidelity_argmax : datasetFidelity reference (fun (_ : Fin 3) => 0) = 0 := by
  norm_num [datasetFidelity, datasetLabelShare, reference, Fin.sum_univ_two]

variable {Z : Type*} [MeasurableSpace Z]

/-- A constant kernel is measurable on every observable space. -/
theorem measurable_posterior (y : Fin 2) :
    Measurable (fun (_ : Z) => posterior y) := measurable_const

/-- Every measurable joint policy has true-label accuracy at most `3/5`. -/
theorem true_accuracy_le (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → Fin 3 → Fin 2) (hp : Measurable policy) :
    sourceGeneralTrueAccuracy ν (fun _ => posterior) measurable_posterior policy ≤ 3 / 5 := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν 3) := by
    unfold iidSampleMeasure
    infer_instance
  rw [source_general_trueAccuracy_eq_posterior ν (fun _ => posterior)
    measurable_posterior policy hp (by norm_num)]
  unfold measureExpectedDatasetAccuracy
  have hf : Integrable (fun sample : Fin 3 → Z =>
      datasetAccuracyScore (fun (_ : Fin 3) y => (posterior y).toReal) (policy sample))
      (iidSampleMeasure ν 3) := by
    apply Integrable.of_bound
      (source_measurable_dataset_accuracy
        (fun (_ : Fin 3 → Z) (_ : Fin 3) y => (posterior y).toReal)
        policy (fun _ _ => measurable_const) hp).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro sample
    have hb := source_dataset_accuracy_mem_unitInterval
      (fun (_ : Fin 3) y => (posterior y).toReal) (policy sample) (by norm_num)
      (fun _ y => ⟨ENNReal.toReal_nonneg,
        AppliedModelingLib.pmf_apply_toReal_le_one posterior y⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  calc
    _ ≤ ∫ _sample : Fin 3 → Z, (3 / 5 : ℝ) ∂iidSampleMeasure ν 3 :=
      integral_mono_ae hf (integrable_const _) (Filter.Eventually.of_forall
        (fun sample => accuracy_score_le (policy sample)))
    _ = _ := by simp

/-- The constant argmax rule attains the accuracy bound under the original law. -/
theorem true_accuracy_argmax (ν : Measure Z) [IsProbabilityMeasure ν] :
    sourceGeneralTrueAccuracy (N := 3) ν (fun _ => posterior) measurable_posterior
      (fun _ _ => 0) = 3 / 5 := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν 3) := by
    unfold iidSampleMeasure
    infer_instance
  rw [source_general_trueAccuracy_eq_posterior ν (fun _ => posterior)
    measurable_posterior _ measurable_const (by norm_num)]
  simp only [measureExpectedDatasetAccuracy, accuracy_score_argmax]
  simp

/-- Fidelity is nonpositive for every policy under the same original joint law. -/
theorem expected_fidelity_le (ν : Measure Z)
    (policy : (Fin 3 → Z) → Fin 3 → Fin 2) :
    sourceGeneralDatasetFidelity ν (fun _ => posterior) measurable_posterior
      (fun _ => reference) policy ≤ 0 := by
  unfold sourceGeneralDatasetFidelity
  exact integral_nonpos_of_ae (Filter.Eventually.of_forall
    (fun rows => fidelity_le_zero (policy (fun i => (rows i).1))))

/-- The reference fidelity of the argmax rule is zero under the original law. -/
theorem expected_fidelity_argmax (ν : Measure Z) :
    sourceGeneralDatasetFidelity (N := 3) ν (fun _ => posterior) measurable_posterior
      (fun _ => reference) (fun _ _ => 0) = 0 := by
  simp only [sourceGeneralDatasetFidelity, fidelity_argmax, integral_zero]

/-- The genuine Bayes argmax maximizes every nonnegative accuracy/fidelity
weight, including weights strictly between zero and one. -/
theorem weighted_maximal (ν : Measure Z) [IsProbabilityMeasure ν]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (policy : (Fin 3 → Z) → Fin 3 → Fin 2) (hp : Measurable policy) :
    Pareto.weightedObjective γ
      (sourceGeneralTrueAccuracy (N := 3) ν (fun _ => posterior) measurable_posterior)
      (sourceGeneralDatasetFidelity (N := 3) ν (fun _ => posterior) measurable_posterior (fun _ => reference))
      policy ≤
    Pareto.weightedObjective γ
      (sourceGeneralTrueAccuracy (N := 3) ν (fun _ => posterior) measurable_posterior)
      (sourceGeneralDatasetFidelity (N := 3) ν (fun _ => posterior) measurable_posterior (fun _ => reference))
      (fun _ _ => 0) := by
  unfold Pareto.weightedObjective
  rw [true_accuracy_argmax, expected_fidelity_argmax]
  exact add_le_add (mul_le_mul_of_nonneg_left (true_accuracy_le ν policy hp) hγ0)
    (mul_le_mul_of_nonneg_left (expected_fidelity_le ν policy) (sub_nonneg.mpr hγ1))

/-- With `K = 2 < N = 3` and the exact source reference family, an interior
weight has a maximizing independent Bayes rule. In particular, maximality
does not imply that the accuracy weight equals one. -/
theorem interior_weight_counterexample (ν : Measure Z) [IsProbabilityMeasure ν] :
    (2 < 3) ∧
    ProofBridge.sourcePNq
      (fun (_ : Fin 3 → Z) (_ : Fin 3) y => (posterior y).toReal)
      (fun _ => 0) (fun _ => reference) ∧
    ((1 / 2 : ℝ) ≠ 1) ∧
    (∀ policy : (Fin 3 → Z) → Fin 3 → Fin 2, Measurable policy →
      Pareto.weightedObjective (1 / 2)
        (sourceGeneralTrueAccuracy (N := 3) ν (fun _ => posterior) measurable_posterior)
        (sourceGeneralDatasetFidelity (N := 3) ν (fun _ => posterior) measurable_posterior (fun _ => reference))
        policy ≤
      Pareto.weightedObjective (1 / 2)
        (sourceGeneralTrueAccuracy (N := 3) ν (fun _ => posterior) measurable_posterior)
        (sourceGeneralDatasetFidelity (N := 3) ν (fun _ => posterior) measurable_posterior (fun _ => reference))
        (fun _ _ => 0)) := by
  refine ⟨by norm_num, reference_sourcePNq, by norm_num, ?_⟩
  intro policy hp
  exact weighted_maximal ν (1 / 2) (by norm_num) (by norm_num) policy hp

/-- Uniform features on the unit interval give a concrete nonconstant,
nonatomic observable distribution. -/
noncomputable def featureLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure featureLaw := by
  constructor
  norm_num [featureLaw, Real.volume_Icc]

instance : NoAtoms featureLaw := by
  unfold featureLaw
  infer_instance

/-- Neither conditional class is deterministic. Both labels have positive
conditional probability at every feature, while class zero is uniquely best. -/
theorem posterior_nondegenerate :
    0 < (posterior 0).toReal ∧ (posterior 0).toReal < 1 ∧
    0 < (posterior 1).toReal ∧ (posterior 1).toReal < 1 := by
  norm_num [posterior_toReal]

/-- The interior-weight maximum holds, in particular, for the continuous
feature example and every measurable joint competitor. -/
theorem continuous_example_weighted_maximal
    (policy : (Fin 3 → ℝ) → Fin 3 → Fin 2) (hp : Measurable policy) :
    Pareto.weightedObjective (1 / 2)
      (sourceGeneralTrueAccuracy (N := 3) featureLaw (fun _ => posterior) measurable_posterior)
      (sourceGeneralDatasetFidelity (N := 3) featureLaw (fun _ => posterior)
        measurable_posterior (fun _ => reference)) policy ≤
    Pareto.weightedObjective (1 / 2)
      (sourceGeneralTrueAccuracy (N := 3) featureLaw (fun _ => posterior) measurable_posterior)
      (sourceGeneralDatasetFidelity (N := 3) featureLaw (fun _ => posterior)
        measurable_posterior (fun _ => reference)) (fun _ _ => 0) :=
  weighted_maximal featureLaw (1 / 2) (by norm_num) (by norm_num) policy hp

end WeightedNecessityWitness

end DSWG24DiscretizationBias

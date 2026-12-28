import DSWG24DiscretizationBias.SourceWeightedCounterexample

/-!
# An interior weighted maximum over randomized joint dataset policies

For the noisy binary posterior `(3/5, 2/5)` and the reference concentrated on
class zero, the constant Bayes rule maximizes both source metrics. The
competitors below are arbitrary measurable probability laws on the entire
three-row decision vector. Their coordinates need not be independent.

The true labels are independent posterior draws under the original IID feature
law. Sampling a joint decision vector does not change that feature/label law.
-/

namespace DSWG24DiscretizationBias

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal
open Theorem2iii WeightedNecessityWitness

namespace RandomizedWeightedWitness

abbrev Decision := Fin 3 → Fin 2

variable {Z : Type*} [MeasurableSpace Z]

/-- A dataset policy may assign any joint distribution to its decision vector. -/
noncomputable def datasetKernel (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    ProbabilityTheory.Kernel (Fin 3 → Z) Decision :=
  AppliedModelingLib.pmfToMeasureKernelOfFinite policy hp

instance datasetKernel_isMarkovKernel (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    ProbabilityTheory.IsMarkovKernel (datasetKernel policy hp) :=
  AppliedModelingLib.isMarkovKernel_pmfToMeasureKernelOfFinite policy hp

/-- The actual three-label law has independent noisy posterior coordinates. -/
noncomputable def trueLabelPMF : PMF Decision :=
  AppliedModelingLib.pmfPi (fun _ => posterior)

/-- Labels are drawn independently of the randomized decision, conditional on
the feature dataset; their posterior is constant in this example. -/
noncomputable def trueLabelKernel :
    ProbabilityTheory.Kernel ((Fin 3 → Z) × Decision) Decision :=
  AppliedModelingLib.pmfToMeasureKernelOfFinite (fun _ => trueLabelPMF)
    (fun _ => measurable_const)

instance trueLabelKernel_isMarkovKernel :
    ProbabilityTheory.IsMarkovKernel (trueLabelKernel (Z := Z)) :=
  AppliedModelingLib.isMarkovKernel_pmfToMeasureKernelOfFinite _ _

/-- Sample IID features, an arbitrary joint decision, and then the true labels. -/
noncomputable def jointLaw (ν : Measure Z)
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    Measure (((Fin 3 → Z) × Decision) × Decision) :=
  (iidSampleMeasure ν 3 ⊗ₘ datasetKernel policy hp) ⊗ₘ trueLabelKernel

instance jointLaw_isProbabilityMeasure (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    IsProbabilityMeasure (jointLaw ν policy hp) := by
  unfold jointLaw iidSampleMeasure
  infer_instance

/-- Dropping the simulated decisions recovers exactly the source Bayes dataset
law, including the original IID feature and independent true-label marginal. -/
theorem original_feature_label_marginal (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    (jointLaw ν policy hp).map (fun z => (z.1.1, z.2)) =
      sourceGeneralBayesDatasetLaw (N := 3) ν (fun _ => posterior)
        measurable_posterior := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν 3) := by
    unfold iidSampleMeasure
    infer_instance
  have hmap : Measurable
      (fun z : ((Fin 3 → Z) × Decision) × Decision => (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hmap hs, jointLaw,
    Measure.compProd_apply (hs.preimage hmap)]
  change (∫⁻ z : (Fin 3 → Z) × Decision,
      sourceGeneralBayesDatasetKernel (N := 3) (fun _ : Z => posterior)
        measurable_posterior z.1 {y | (z.1, y) ∈ s}
      ∂iidSampleMeasure ν 3 ⊗ₘ datasetKernel policy hp) = _
  have hf : Measurable (fun z : (Fin 3 → Z) × Decision =>
      sourceGeneralBayesDatasetKernel (N := 3) (fun _ : Z => posterior)
        measurable_posterior z.1 {y | (z.1, y) ∈ s}) :=
    ((sourceGeneralBayesDatasetKernel (N := 3) (fun _ : Z => posterior)
      measurable_posterior).measurable_kernel_prodMk_left hs).comp measurable_fst
  rw [Measure.lintegral_compProd hf, sourceGeneralBayesDatasetLaw,
    Measure.compProd_apply hs]
  simp
  rfl

private theorem integrable_finite_observation
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Finite A] [MeasurableSingletonClass A]
    (μ : Measure S) [IsFiniteMeasure μ] (g : S → A) (hg : Measurable g)
    (f : A → ℝ) : Integrable (fun s => f (g s)) μ := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun a => ‖f a‖)
  exact Integrable.of_bound ((measurable_of_countable f).comp hg).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun s => hC (g s)))

/-- The actual normalized joint measure realizes the nested decision and
true-label expectations for every finite decision/label statistic. -/
theorem jointLaw_integral (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a))
    (f : Decision → Decision → ℝ) :
    (∫ z, f z.1.2 z.2 ∂jointLaw ν policy hp) =
      ∫ sample, AppliedModelingLib.pmfExp (policy sample) (fun a =>
        AppliedModelingLib.pmfExp trueLabelPMF (f a)) ∂iidSampleMeasure ν 3 := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν 3) := by
    unfold iidSampleMeasure
    infer_instance
  have hstat : Integrable (fun z => f z.1.2 z.2) (jointLaw ν policy hp) :=
    integrable_finite_observation _
      (fun z : ((Fin 3 → Z) × Decision) × Decision => (z.1.2, z.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      (fun p => f p.1 p.2)
  rw [jointLaw, Measure.integral_compProd hstat]
  change (∫ z : (Fin 3 → Z) × Decision,
    ∫ truth, f z.2 truth ∂trueLabelPMF.toMeasure
    ∂iidSampleMeasure ν 3 ⊗ₘ datasetKernel policy hp) = _
  simp_rw [← AppliedModelingLib.pmfExp_eq_integral_toMeasure]
  rw [Measure.integral_compProd (integrable_finite_observation _ Prod.snd measurable_snd
    (fun a => AppliedModelingLib.pmfExp trueLabelPMF (f a)))]
  change (∫ sample, ∫ a, AppliedModelingLib.pmfExp trueLabelPMF (f a)
    ∂(policy sample).toMeasure ∂iidSampleMeasure ν 3) = _
  simp_rw [← AppliedModelingLib.pmfExp_eq_integral_toMeasure]

/-- Actual correctness first averages independent true labels, then the
arbitrary joint decisions, and finally the IID observed dataset. -/
noncomputable def trueAccuracy (ν : Measure Z)
    (policy : (Fin 3 → Z) → PMF Decision) : ℝ :=
  ∫ sample, AppliedModelingLib.pmfExp (policy sample) (fun decision =>
    AppliedModelingLib.pmfExp trueLabelPMF (fun truth =>
      AppliedModelingLib.Decision.datasetAccuracy truth decision))
    ∂iidSampleMeasure ν 3

/-- Fidelity averages the actual randomized decision vector and feature law. -/
noncomputable def expectedFidelity (ν : Measure Z)
    (policy : (Fin 3 → Z) → PMF Decision) : ℝ :=
  ∫ sample, AppliedModelingLib.pmfExp (policy sample)
    (datasetFidelity reference) ∂iidSampleMeasure ν 3

/-- Accuracy is the expected actual number of correct decisions under the
joint feature/decision/true-label law, rather than an assumed score identity. -/
theorem true_accuracy_eq_joint_integral (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    trueAccuracy ν policy = ∫ z,
      AppliedModelingLib.Decision.datasetAccuracy z.2 z.1.2 ∂jointLaw ν policy hp := by
  exact (jointLaw_integral ν policy hp (fun a truth =>
    AppliedModelingLib.Decision.datasetAccuracy truth a)).symm

theorem expected_fidelity_eq_joint_integral (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    expectedFidelity ν policy = ∫ z, datasetFidelity reference z.1.2
      ∂jointLaw ν policy hp := by
  rw [jointLaw_integral ν policy hp (fun a _ => datasetFidelity reference a)]
  simp [expectedFidelity, AppliedModelingLib.pmfExp_const]

/-- Integrating the actual true labels gives precisely the source posterior
score for every possible joint decision vector. -/
theorem true_accuracy_eq_posterior (ν : Measure Z)
    (policy : (Fin 3 → Z) → PMF Decision) :
    trueAccuracy ν policy = ∫ sample,
      AppliedModelingLib.pmfExp (policy sample)
        (datasetAccuracyScore (fun (_ : Fin 3) y => (posterior y).toReal))
      ∂iidSampleMeasure ν 3 := by
  unfold trueAccuracy trueLabelPMF
  simp only [source_expected_dataset_correctness]

theorem measurable_finite_expectation
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) (f : Decision → ℝ) :
    Measurable (fun sample => AppliedModelingLib.pmfExp (policy sample) f) := by
  unfold AppliedModelingLib.pmfExp
  exact Finset.measurable_fun_sum _ (fun a _ => (hp a).ennreal_toReal.mul_const (f a))

theorem accuracy_expectation_nonneg (p : PMF Decision) :
    0 ≤ AppliedModelingLib.pmfExp p
      (datasetAccuracyScore (fun (_ : Fin 3) y => (posterior y).toReal)) := by
  apply AppliedModelingLib.pmfExp_nonneg_of_forall_nonneg
  intro a
  exact (source_dataset_accuracy_mem_unitInterval
    (fun (_ : Fin 3) y => (posterior y).toReal) a (by norm_num)
    (fun _ y => ⟨ENNReal.toReal_nonneg,
      AppliedModelingLib.pmf_apply_toReal_le_one posterior y⟩)).1

theorem accuracy_expectation_le (p : PMF Decision) :
    AppliedModelingLib.pmfExp p
      (datasetAccuracyScore (fun (_ : Fin 3) y => (posterior y).toReal)) ≤ 3 / 5 :=
  AppliedModelingLib.pmfExp_le_of_forall_le _ _ _ accuracy_score_le

/-- No measurable joint randomized policy can exceed the Bayes accuracy. -/
theorem true_accuracy_le (ν : Measure Z) [IsProbabilityMeasure ν]
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    trueAccuracy ν policy ≤ 3 / 5 := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν 3) := by
    unfold iidSampleMeasure
    infer_instance
  rw [true_accuracy_eq_posterior]
  have hf : Integrable (fun sample => AppliedModelingLib.pmfExp (policy sample)
      (datasetAccuracyScore (fun (_ : Fin 3) y => (posterior y).toReal)))
      (iidSampleMeasure ν 3) := by
    apply Integrable.of_bound (measurable_finite_expectation policy hp _).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro sample
    rw [Real.norm_eq_abs, abs_of_nonneg (accuracy_expectation_nonneg _)]
    exact (accuracy_expectation_le _).trans (by norm_num)
  calc
    _ ≤ ∫ _sample : Fin 3 → Z, (3 / 5 : ℝ) ∂iidSampleMeasure ν 3 :=
      integral_mono_ae hf (integrable_const _) (Filter.Eventually.of_forall
        (fun sample => accuracy_expectation_le (policy sample)))
    _ = _ := by simp

/-- Fidelity is nonpositive even when the decision coordinates are correlated. -/
theorem expected_fidelity_le (ν : Measure Z)
    (policy : (Fin 3 → Z) → PMF Decision) :
    expectedFidelity ν policy ≤ 0 := by
  unfold expectedFidelity
  apply integral_nonpos_of_ae
  exact Filter.Eventually.of_forall (fun sample =>
    AppliedModelingLib.pmfExp_le_of_forall_le _ _ _ fidelity_le_zero)

/-- The deterministic Bayes rule is also a normalized randomized joint policy. -/
noncomputable def argmaxPolicy : (Fin 3 → Z) → PMF Decision :=
  fun _ => PMF.pure (fun _ => 0)

theorem measurable_argmaxPolicy (a : Decision) :
    Measurable (fun sample : Fin 3 → Z => argmaxPolicy sample a) := measurable_const

theorem true_accuracy_argmax (ν : Measure Z) [IsProbabilityMeasure ν] :
    trueAccuracy ν argmaxPolicy = 3 / 5 := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν 3) := by
    unfold iidSampleMeasure
    infer_instance
  rw [true_accuracy_eq_posterior]
  simp [argmaxPolicy, accuracy_score_argmax]

theorem expected_fidelity_argmax (ν : Measure Z) :
    expectedFidelity ν argmaxPolicy = 0 := by
  simp [expectedFidelity, argmaxPolicy, fidelity_argmax]

/-- The Bayes rule attains the weighted maximum against every measurable
joint randomized dataset kernel, for every weight between zero and one. -/
theorem weighted_maximal (ν : Measure Z) [IsProbabilityMeasure ν]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (policy : (Fin 3 → Z) → PMF Decision)
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    Pareto.weightedObjective γ (trueAccuracy ν) (expectedFidelity ν) policy ≤
      Pareto.weightedObjective γ (trueAccuracy ν) (expectedFidelity ν) argmaxPolicy := by
  unfold Pareto.weightedObjective
  rw [true_accuracy_argmax, expected_fidelity_argmax]
  exact add_le_add (mul_le_mul_of_nonneg_left (true_accuracy_le ν policy hp) hγ0)
    (mul_le_mul_of_nonneg_left (expected_fidelity_le ν policy) (sub_nonneg.mpr hγ1))

/-- Continuous nonatomic features, noisy true labels, the exact source `P_N^q`
reference and an interior-weight maximum over all measurable joint kernels. -/
theorem continuous_example_interior_weight_maximal :
    (2 < 3) ∧
    ProofBridge.sourcePNq
      (fun (_ : Fin 3 → ℝ) (_ : Fin 3) y => (posterior y).toReal)
      (fun _ => 0) (fun _ => reference) ∧
    ((1 / 2 : ℝ) ≠ 1) ∧
    (∀ policy : (Fin 3 → ℝ) → PMF Decision,
      (∀ a, Measurable (fun sample => policy sample a)) →
      Pareto.weightedObjective (1 / 2) (trueAccuracy featureLaw) (expectedFidelity featureLaw)
        policy ≤
      Pareto.weightedObjective (1 / 2) (trueAccuracy featureLaw) (expectedFidelity featureLaw)
        argmaxPolicy) := by
  refine ⟨by norm_num, reference_sourcePNq, by norm_num, ?_⟩
  intro policy hp
  exact weighted_maximal featureLaw (1 / 2) (by norm_num) (by norm_num) policy hp

end RandomizedWeightedWitness

end DSWG24DiscretizationBias

import DSWG24DiscretizationBias.SourcePolicyAdmissibility

/-!
# Original-law objectives for posterior/reference-input joint policies

A policy assigns a joint decision PMF to the observed posterior dataset and
the supplied reference. Accuracy integrates the actual independent true labels
under the original feature law. The original rule draws its decisions
independently from one common posterior-input row kernel; the improving joint
policy is allowed to correlate its coordinates.
-/

namespace DSWG24DiscretizationBias.SourceJointPolicyObjectives

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal
open Theorem2iii SourcePolicyAdmissibility

variable {X : Type*} [MeasurableSpace X] {N K : ℕ}

/-- The original independent rule evaluated at the actual posterior dataset. -/
noncomputable def independentPolicy (κ : X → PMF (Fin K))
    (row : Posterior K → PMF (Fin K)) (sample : Fin N → X) : PMF (Decision N K) :=
  oldDecisionLaw row (fun i => posteriorOfPMF (κ (sample i)))

/-- A joint policy receives only the posterior dataset and the supplied
reference vector; the reference may depend on the whole feature dataset. -/
noncomputable def evaluatePolicy (κ : X → PMF (Fin K))
    (pref : (Fin N → X) → Fin K → ℝ)
    (joint : ((Fin N → Posterior K) × (Fin K → ℝ)) → PMF (Decision N K))
    (sample : Fin N → X) : PMF (Decision N K) :=
  joint ((fun i => posteriorOfPMF (κ (sample i))), pref sample)

theorem measurable_independentPolicy_mass
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) (a : Decision N K) :
    Measurable (fun sample => independentPolicy (N := N) κ row sample a) := by
  unfold independentPolicy oldDecisionLaw
  simp only [AppliedModelingLib.pmfPi_apply]
  exact Finset.measurable_prod Finset.univ (fun i _ =>
    (hrow (a i)).comp ((measurable_posteriorOfPMF κ hκ).comp (measurable_pi_apply i)))

theorem measurable_evaluatePolicy_mass
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (joint : ((Fin N → Posterior K) × (Fin K → ℝ)) → PMF (Decision N K))
    (hjoint : ∀ a, Measurable (fun u => joint u a)) (a : Decision N K) :
    Measurable (fun sample => evaluatePolicy κ pref joint sample a) :=
  (hjoint a).comp ((measurable_pi_lambda _ (fun i =>
    (measurable_posteriorOfPMF κ hκ).comp (measurable_pi_apply i))).prodMk
      (measurable_pi_lambda _ hpref))

/-- Actual correctness averages joint decisions and independent posterior
true labels, followed by the original IID feature dataset. -/
noncomputable def trueAccuracy (μ : Measure X) (κ : X → PMF (Fin K))
    (policy : (Fin N → X) → PMF (Decision N K)) : ℝ :=
  ∫ sample, AppliedModelingLib.pmfExp (policy sample) (fun a =>
    AppliedModelingLib.pmfExp (AppliedModelingLib.pmfPi (fun i => κ (sample i)))
      (fun truth => AppliedModelingLib.Decision.datasetAccuracy truth a))
    ∂iidSampleMeasure μ N

/-- Fidelity is evaluated on the original feature dataset and joint decisions. -/
noncomputable def fidelity (μ : Measure X)
    (pref : (Fin N → X) → Fin K → ℝ)
    (policy : (Fin N → X) → PMF (Decision N K)) : ℝ :=
  ∫ sample, AppliedModelingLib.pmfExp (policy sample)
    (datasetFidelity (pref sample)) ∂iidSampleMeasure μ N

/-- Every measurable PMF-valued dataset policy defines a normalized kernel. -/
noncomputable def decisionKernel (policy : (Fin N → X) → PMF (Decision N K))
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    ProbabilityTheory.Kernel (Fin N → X) (Decision N K) :=
  AppliedModelingLib.pmfToMeasureKernelOfFinite policy hp

instance decisionKernel_isMarkovKernel
    (policy : (Fin N → X) → PMF (Decision N K))
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    ProbabilityTheory.IsMarkovKernel (decisionKernel policy hp) :=
  AppliedModelingLib.isMarkovKernel_pmfToMeasureKernelOfFinite policy hp

/-- True labels depend on the feature dataset and not on the simulated
decisions. This is the concrete source posterior-product kernel. -/
noncomputable def labelKernel (κ : X → PMF (Fin K))
    (hκ : ∀ y, Measurable (fun x => κ x y)) :
    ProbabilityTheory.Kernel ((Fin N → X) × Decision N K) (Decision N K) :=
  (sourceGeneralBayesDatasetKernel κ hκ).comap Prod.fst measurable_fst

instance labelKernel_isMarkovKernel (κ : X → PMF (Fin K))
    (hκ : ∀ y, Measurable (fun x => κ x y)) :
    ProbabilityTheory.IsMarkovKernel (labelKernel (N := N) κ hκ) := by
  unfold labelKernel
  infer_instance

/-- The actual joint law draws original features, joint decisions, then the
independent true labels from the original conditional label PMFs. -/
noncomputable def jointLaw (μ : Measure X) (κ : X → PMF (Fin K))
    (hκ : ∀ y, Measurable (fun x => κ x y))
    (policy : (Fin N → X) → PMF (Decision N K))
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    Measure (((Fin N → X) × Decision N K) × Decision N K) :=
  (iidSampleMeasure μ N ⊗ₘ decisionKernel policy hp) ⊗ₘ labelKernel κ hκ

instance jointLaw_isProbabilityMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (policy : (Fin N → X) → PMF (Decision N K))
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    IsProbabilityMeasure (jointLaw μ κ hκ policy hp) := by
  unfold jointLaw iidSampleMeasure
  infer_instance

/-- Removing randomized decisions retains exactly the original feature and
true-label dataset law, with its source IID row-law identification. -/
theorem original_feature_label_marginal (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (policy : (Fin N → X) → PMF (Decision N K))
    (hp : ∀ a, Measurable (fun sample => policy sample a)) :
    (jointLaw μ κ hκ policy hp).map (fun z => (z.1.1, z.2)) =
      sourceGeneralBayesDatasetLaw (N := N) μ κ hκ := by
  haveI : IsProbabilityMeasure (iidSampleMeasure μ N) := by
    unfold iidSampleMeasure
    infer_instance
  have hmap : Measurable
      (fun z : ((Fin N → X) × Decision N K) × Decision N K => (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hmap hs, jointLaw, Measure.compProd_apply (hs.preimage hmap)]
  change (∫⁻ z : (Fin N → X) × Decision N K,
    sourceGeneralBayesDatasetKernel κ hκ z.1 {y | (z.1, y) ∈ s}
    ∂iidSampleMeasure μ N ⊗ₘ decisionKernel policy hp) = _
  have hf : Measurable (fun z : (Fin N → X) × Decision N K =>
      sourceGeneralBayesDatasetKernel κ hκ z.1 {y | (z.1, y) ∈ s}) :=
    ((sourceGeneralBayesDatasetKernel κ hκ).measurable_kernel_prodMk_left hs).comp measurable_fst
  rw [Measure.lintegral_compProd hf, sourceGeneralBayesDatasetLaw, Measure.compProd_apply hs]
  simp
  rfl

/-- The posterior-score formula follows by integrating the actual independent
true-label PMF, for every feature dataset and every decision vector. -/
theorem true_accuracy_eq_posterior (μ : Measure X) (κ : X → PMF (Fin K))
    (policy : (Fin N → X) → PMF (Decision N K)) :
    trueAccuracy μ κ policy = ∫ sample,
      AppliedModelingLib.pmfExp (policy sample)
        (datasetAccuracyScore (fun i y => (κ (sample i) y).toReal))
      ∂iidSampleMeasure μ N := by
  unfold trueAccuracy
  simp only [source_expected_dataset_correctness]

private theorem kernel_expectation_eq (μ : Measure X) [IsProbabilityMeasure μ]
    (policy : (Fin N → X) → PMF (Decision N K))
    (hp : ∀ a, Measurable (fun sample => policy sample a))
    (f : ((Fin N → X) × Decision N K) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ z, ‖f z‖ ≤ C) :
    (∫ sample, AppliedModelingLib.pmfExp (policy sample) (fun a => f (sample, a))
      ∂iidSampleMeasure μ N) =
      ∫ z, f z ∂iidSampleMeasure μ N ⊗ₘ decisionKernel policy hp := by
  haveI : IsProbabilityMeasure (iidSampleMeasure μ N) := by
    unfold iidSampleMeasure
    infer_instance
  have hi : Integrable f (iidSampleMeasure μ N ⊗ₘ decisionKernel policy hp) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hbound)
  rw [Measure.integral_compProd hi]
  simp only [decisionKernel, AppliedModelingLib.pmfToMeasureKernelOfFinite_apply,
    ← AppliedModelingLib.pmfExp_eq_integral_toMeasure]

private theorem expectation_transport {A : Type*} [MeasurableSpace A]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure A)
    (policy : (Fin N → X) → PMF (Decision N K))
    (hp : ∀ a, Measurable (fun sample => policy sample a))
    (g : A → ((Fin N → X) × Decision N K)) (hg : Measurable g)
    (hlaw : ν.map g = iidSampleMeasure μ N ⊗ₘ decisionKernel policy hp)
    (f : ((Fin N → X) × Decision N K) → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ z, ‖f z‖ ≤ C) :
    (∫ sample, AppliedModelingLib.pmfExp (policy sample) (fun a => f (sample, a))
      ∂iidSampleMeasure μ N) = ∫ a, f (g a) ∂ν := by
  rw [kernel_expectation_eq μ policy hp f hf C hbound, ← hlaw]
  exact integral_map hg.aemeasurable hf.aestronglyMeasurable

private theorem measurable_accuracy_statistic
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y)) :
    Measurable (fun z : (Fin N → X) × Decision N K =>
      datasetAccuracyScore (fun i y => (κ (z.1 i) y).toReal) z.2) :=
  source_measurable_dataset_accuracy _ _
    (fun i y => (hκ y).ennreal_toReal.comp ((measurable_pi_apply i).comp measurable_fst))
    measurable_snd

omit [MeasurableSpace X] in
private theorem accuracy_statistic_bound
    (κ : X → PMF (Fin K)) (hN : 0 < N) (z : (Fin N → X) × Decision N K) :
    ‖datasetAccuracyScore (fun i y => (κ (z.1 i) y).toReal) z.2‖ ≤ 1 := by
  have hb := source_dataset_accuracy_mem_unitInterval
    (fun i y => (κ (z.1 i) y).toReal) z.2 hN
    (fun i y => ⟨ENNReal.toReal_nonneg, AppliedModelingLib.pmf_apply_toReal_le_one _ _⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private theorem measurable_fidelity_statistic
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) :
    Measurable (fun z : (Fin N → X) × Decision N K => datasetFidelity (pref z.1) z.2) :=
  source_measurable_dataset_fidelity _ _ (fun y => (hpref y).comp measurable_fst) measurable_snd

private theorem independent_dataset_law (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) :
    (sourceIidJointLaw (augmentedLaw μ κ hκ row hrow) N).map
        (fun sample => (featureDataset sample,
          sampledDecision (Prod.snd : X × Fin K → Fin K) sample)) =
      iidSampleMeasure μ N ⊗ₘ decisionKernel (independentPolicy κ row)
        (measurable_independentPolicy_mass κ hκ row hrow) := by
  change (sourceIidJointLaw (augmentedLaw μ κ hκ row hrow) N).map
    sourceGeneralDatasetSplit = _
  rw [augmented_iid_split]
  rfl

private theorem joint_dataset_law [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) :
    (sourceIidJointLaw (augmentedLaw μ κ hκ row hrow) N).map
        (fun sample => (featureDataset sample,
          realizedPolicy (fun z : X × Fin K => κ z.1) Prod.snd
            (augmentedReference pref) sample)) =
      iidSampleMeasure μ N ⊗ₘ decisionKernel (evaluatePolicy κ pref (jointPolicy row))
        (measurable_evaluatePolicy_mass κ hκ pref hpref _
          (measurable_jointPolicy_mass row hrow)) :=
  realized_joint_dataset_law μ κ hκ row hrow pref hpref

/-- The original independent policy's true accuracy is its actual augmented
row-sampling expectation, transported back to the original feature dataset. -/
theorem independent_accuracy_transport (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) (hN : 0 < N) :
    trueAccuracy μ κ (independentPolicy (N := N) κ row) =
      sourceGeneralTrueAccuracy (augmentedLaw μ κ hκ row hrow)
        (fun z : X × Fin K => κ z.1) (fun y => (hκ y).comp measurable_fst)
        (sampledDecision (N := N) (Prod.snd : X × Fin K → Fin K)) := by
  have hold : Measurable (sampledDecision (N := N) (Prod.snd : X × Fin K → Fin K)) :=
    measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  rw [true_accuracy_eq_posterior, source_general_trueAccuracy_eq_posterior
    (augmentedLaw μ κ hκ row hrow) (fun z : X × Fin K => κ z.1)
    (fun y => (hκ y).comp measurable_fst) _ hold hN]
  exact expectation_transport μ (sourceIidJointLaw (augmentedLaw μ κ hκ row hrow) N)
    (independentPolicy κ row) (measurable_independentPolicy_mass κ hκ row hrow)
    (fun sample => (featureDataset sample, sampledDecision Prod.snd sample))
    (measurable_featureDataset.prodMk hold)
    (independent_dataset_law μ κ hκ row hrow)
    (fun z => datasetAccuracyScore (fun i y => (κ (z.1 i) y).toReal) z.2)
    (measurable_accuracy_statistic κ hκ) 1 (accuracy_statistic_bound κ hN)

/-- The explicit joint policy's true accuracy is the original-law accuracy of
the realized posterior/reference postprocessor. -/
theorem joint_accuracy_transport [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) (hN : 0 < N) :
    trueAccuracy μ κ (evaluatePolicy κ pref (jointPolicy row)) =
      sourceGeneralTrueAccuracy (augmentedLaw μ κ hκ row hrow)
        (fun z : X × Fin K => κ z.1) (fun y => (hκ y).comp measurable_fst)
        (realizedPolicy (fun z : X × Fin K => κ z.1) Prod.snd (augmentedReference pref)) := by
  have hbetter := measurable_realizedPolicy (fun z : X × Fin K => κ z.1)
    (fun y => (hκ y).comp measurable_fst) Prod.snd measurable_snd
    (augmentedReference pref) (measurable_augmentedReference pref hpref)
  rw [true_accuracy_eq_posterior, source_general_trueAccuracy_eq_posterior
    (augmentedLaw μ κ hκ row hrow) (fun z : X × Fin K => κ z.1)
    (fun y => (hκ y).comp measurable_fst) _ hbetter hN]
  exact expectation_transport μ (sourceIidJointLaw (augmentedLaw μ κ hκ row hrow) N)
    (evaluatePolicy κ pref (jointPolicy row))
    (measurable_evaluatePolicy_mass κ hκ pref hpref _ (measurable_jointPolicy_mass row hrow))
    (fun sample => (featureDataset sample,
      realizedPolicy (fun z : X × Fin K => κ z.1) Prod.snd (augmentedReference pref) sample))
    (measurable_featureDataset.prodMk hbetter)
    (joint_dataset_law μ κ hκ row hrow pref hpref)
    (fun z => datasetAccuracyScore (fun i y => (κ (z.1 i) y).toReal) z.2)
    (measurable_accuracy_statistic κ hκ) 1 (accuracy_statistic_bound κ hN)

/-- The independent policy's original-feature fidelity equals the actual
augmented-law expectation with the same supplied reference. -/
theorem independent_fidelity_transport (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hsimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ ∑ y, pref sample y = 1)
    (hN : 0 < N) :
    fidelity μ pref (independentPolicy κ row) =
      sourceGeneralDatasetFidelity (augmentedLaw μ κ hκ row hrow)
        (fun z : X × Fin K => κ z.1) (fun y => (hκ y).comp measurable_fst)
        (augmentedReference pref) (sampledDecision (N := N) (Prod.snd : X × Fin K → Fin K)) := by
  have hold : Measurable (sampledDecision (N := N) (Prod.snd : X × Fin K → Fin K)) :=
    measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  unfold sourceGeneralDatasetFidelity
  rw [source_general_iid_fidelity_eq_observable (augmentedLaw μ κ hκ row hrow)
    (fun z : X × Fin K => κ z.1) (fun y => (hκ y).comp measurable_fst)
    (augmentedReference pref) (measurable_augmentedReference pref hpref) _ hold]
  exact expectation_transport μ (sourceIidJointLaw (augmentedLaw μ κ hκ row hrow) N)
    (independentPolicy κ row) (measurable_independentPolicy_mass κ hκ row hrow)
    (fun sample => (featureDataset sample, sampledDecision Prod.snd sample))
    (measurable_featureDataset.prodMk hold)
    (independent_dataset_law μ κ hκ row hrow)
    (fun z => datasetFidelity (pref z.1) z.2) (measurable_fidelity_statistic pref hpref)
    (2 * (K : ℝ)) (fun z => source_dataset_fidelity_norm_le _ _ hN (hsimplex z.1))

/-- The explicit joint policy retains the actual fidelity improvement when its
objective is evaluated on the original feature dataset and joint PMF. -/
theorem joint_fidelity_transport [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hsimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ ∑ y, pref sample y = 1)
    (hN : 0 < N) :
    fidelity μ pref (evaluatePolicy κ pref (jointPolicy row)) =
      sourceGeneralDatasetFidelity (augmentedLaw μ κ hκ row hrow)
        (fun z : X × Fin K => κ z.1) (fun y => (hκ y).comp measurable_fst)
        (augmentedReference pref)
        (realizedPolicy (fun z : X × Fin K => κ z.1) Prod.snd (augmentedReference pref)) := by
  have hbetter := measurable_realizedPolicy (fun z : X × Fin K => κ z.1)
    (fun y => (hκ y).comp measurable_fst) Prod.snd measurable_snd
    (augmentedReference pref) (measurable_augmentedReference pref hpref)
  unfold sourceGeneralDatasetFidelity
  rw [source_general_iid_fidelity_eq_observable (augmentedLaw μ κ hκ row hrow)
    (fun z : X × Fin K => κ z.1) (fun y => (hκ y).comp measurable_fst)
    (augmentedReference pref) (measurable_augmentedReference pref hpref) _ hbetter]
  exact expectation_transport μ (sourceIidJointLaw (augmentedLaw μ κ hκ row hrow) N)
    (evaluatePolicy κ pref (jointPolicy row))
    (measurable_evaluatePolicy_mass κ hκ pref hpref _ (measurable_jointPolicy_mass row hrow))
    (fun sample => (featureDataset sample,
      realizedPolicy (fun z : X × Fin K => κ z.1) Prod.snd (augmentedReference pref) sample))
    (measurable_featureDataset.prodMk hbetter)
    (joint_dataset_law μ κ hκ row hrow pref hpref)
    (fun z => datasetFidelity (pref z.1) z.2) (measurable_fidelity_statistic pref hpref)
    (2 * (K : ℝ)) (fun z => source_dataset_fidelity_norm_le _ _ hN (hsimplex z.1))

/-- A common measurable posterior-input independent row rule with positive
disagreement is dominated by an actual measurable joint policy of the source's
posterior dataset and supplied reference. Both objectives use the original
feature law and the actual conditional true-label PMFs. -/
theorem source_admissible_joint_dominance [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < augmentedLaw μ κ hκ row hrow {z | z.2 ≠ argmaxRule z.1})
    (aggregateArgmax : (Fin N → X) → Fin K)
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq (fun sample i y => (κ (sample i) y).toReal)
      aggregateArgmax pref) (hN : 0 < N) :
    ∃ joint : ((Fin N → Posterior K) × (Fin K → ℝ)) → PMF (Decision N K),
      (∀ a, Measurable (fun u => joint u a)) ∧
      trueAccuracy μ κ (independentPolicy (N := N) κ row) ≤
        trueAccuracy μ κ (evaluatePolicy κ pref joint) ∧
      fidelity μ pref (independentPolicy κ row) <
        fidelity μ pref (evaluatePolicy κ pref joint) := by
  have hi := source_admissible_joint_improvement μ κ hκ row hrow argmaxRule hargmax
    hdisagree aggregateArgmax pref hpref hPNq hN
  refine ⟨jointPolicy row, measurable_jointPolicy_mass row hrow, ?_, ?_⟩
  · rw [independent_accuracy_transport μ κ hκ row hrow hN,
      joint_accuracy_transport μ κ hκ row hrow pref hpref hN]
    exact hi.2.1
  · rw [independent_fidelity_transport μ κ hκ row hrow pref hpref hPNq.1 hN,
      joint_fidelity_transport μ κ hκ row hrow pref hpref hPNq.1 hN]
    exact hi.2.2.1

end DSWG24DiscretizationBias.SourceJointPolicyObjectives

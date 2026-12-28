import DSWG24DiscretizationBias.GeneralParetoSwitch

/-!
# Joint policies on posterior scores and a supplied reference

A joint policy can simulate the original independent row rule and postprocess
its finite decision vector. The postprocessor uses only the posterior scores,
the simulated decisions and the supplied reference distribution. Its measurable
finite choice preserves accuracy and improves fidelity whenever the source
one-row switch is available.
-/

namespace DSWG24DiscretizationBias.SourcePolicyAdmissibility

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal
open Theorem2iii

abbrev Decision (N K : ℕ) := Fin N → Fin K
abbrev PosteriorDataset (N K : ℕ) := Fin N → Fin K → ℝ
abbrev ImprovementInput (N K : ℕ) :=
  PosteriorDataset N K × Decision N K × (Fin K → ℝ)

/-- A finite decision improves fidelity without decreasing posterior accuracy. -/
def Good {N K : ℕ} (u : ImprovementInput N K) (decision : Decision N K) : Prop :=
  datasetAccuracyScore u.1 u.2.1 ≤ datasetAccuracyScore u.1 decision ∧
    datasetFidelity u.2.2 u.2.1 < datasetFidelity u.2.2 decision

theorem measurableSet_good {N K : ℕ} (decision : Decision N K) :
    MeasurableSet {u : ImprovementInput N K | Good u decision} := by
  have hq : ∀ i y, Measurable (fun u : ImprovementInput N K => u.1 i y) :=
    fun i y => (measurable_pi_apply y).comp ((measurable_pi_apply i).comp measurable_fst)
  have hold : Measurable (fun u : ImprovementInput N K => u.2.1) :=
    measurable_fst.comp measurable_snd
  have hpref : ∀ y, Measurable (fun u : ImprovementInput N K => u.2.2 y) :=
    fun y => (measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)
  exact (measurableSet_le
    (source_measurable_dataset_accuracy (fun u : ImprovementInput N K => u.1)
      (fun u => u.2.1) hq hold)
    (source_measurable_dataset_accuracy (fun u : ImprovementInput N K => u.1)
      (fun _ => decision) hq measurable_const)).inter
    (measurableSet_lt
      (source_measurable_dataset_fidelity (fun u : ImprovementInput N K => u.2.2)
        (fun u => u.2.1) hpref hold)
      (source_measurable_dataset_fidelity (fun u : ImprovementInput N K => u.2.2)
        (fun _ => decision) hpref measurable_const))

private noncomputable def TotalChoice {N K : ℕ} (u : ImprovementInput N K)
    (decision : Decision N K) : Prop := by
  classical
  exact if ∃ better, Good u better then Good u decision else decision = u.2.1

private theorem exists_measurable_total_choice {N K : ℕ} [NeZero K] :
    ∃ choose : ImprovementInput N K → Decision N K,
      Measurable choose ∧ ∀ u, TotalChoice u (choose u) := by
  classical
  have hex : MeasurableSet {u : ImprovementInput N K | ∃ b, Good u b} := by
    have heq : {u : ImprovementInput N K | ∃ b, Good u b} =
        ⋃ b : Decision N K, {u | Good u b} := by
      ext u
      simp
    rw [heq]
    exact MeasurableSet.iUnion measurableSet_good
  have hchoice (b : Decision N K) :
      MeasurableSet {u : ImprovementInput N K | TotalChoice u b} := by
    have heq : {u : ImprovementInput N K | TotalChoice u b} =
        ({u | ∃ c, Good u c} ∩ {u | Good u b}) ∪
          ({u | ∃ c, Good u c}ᶜ ∩ {u | b = u.2.1}) := by
      ext u
      by_cases h : ∃ c, Good u c <;> simp [TotalChoice, h]
    rw [heq]
    exact (hex.inter (measurableSet_good b)).union
      (hex.compl.inter (measurableSet_eq_fun measurable_const
        (measurable_fst.comp measurable_snd)))
  apply ContinuousTheorem1.exists_measurable_selector_finite TotalChoice
    (fun _ => (0 : Fin K)) hchoice
  intro u
  by_cases h : ∃ b, Good u b
  · rcases h with ⟨b, hb⟩
    exact ⟨b, by simp [TotalChoice, show ∃ b, Good u b from ⟨b, hb⟩, hb]⟩
  · exact ⟨u.2.1, by simp [TotalChoice, h]⟩

/-- A total measurable policy on scores, old decisions and the reference vector. -/
noncomputable def transform {N K : ℕ} [NeZero K] :
    ImprovementInput N K → Decision N K :=
  Classical.choose exists_measurable_total_choice

theorem measurable_transform {N K : ℕ} [NeZero K] :
    Measurable (transform (N := N) (K := K)) :=
  (Classical.choose_spec exists_measurable_total_choice).1

private theorem transform_choice {N K : ℕ} [NeZero K] (u : ImprovementInput N K) :
    TotalChoice u (transform u) :=
  (Classical.choose_spec exists_measurable_total_choice).2 u

theorem transform_good_of_exists {N K : ℕ} [NeZero K]
    (u : ImprovementInput N K) (h : ∃ b, Good u b) : Good u (transform u) := by
  simpa [TotalChoice, h] using transform_choice u

theorem transform_accuracy_mono {N K : ℕ} [NeZero K] (u : ImprovementInput N K) :
    datasetAccuracyScore u.1 u.2.1 ≤ datasetAccuracyScore u.1 (transform u) := by
  classical
  by_cases h : ∃ b, Good u b
  · exact (transform_good_of_exists u h).1
  · have heq : transform u = u.2.1 := by simpa [TotalChoice, h] using transform_choice u
    rw [heq]

theorem transform_fidelity_mono {N K : ℕ} [NeZero K] (u : ImprovementInput N K) :
    datasetFidelity u.2.2 u.2.1 ≤ datasetFidelity u.2.2 (transform u) := by
  classical
  by_cases h : ∃ b, Good u b
  · exact (transform_good_of_exists u h).2.le
  · have heq : transform u = u.2.1 := by simpa [TotalChoice, h] using transform_choice u
    rw [heq]

/-- The source posterior simplex, with its inherited measurable structure. -/
abbrev Posterior (K : ℕ) :=
  {q : Fin K → ℝ // (∀ y, 0 ≤ q y) ∧ (∑ y, q y) = 1}

/-- A conditional label PMF supplies an actual posterior vector. -/
noncomputable def posteriorOfPMF {K : ℕ} (κ : PMF (Fin K)) : Posterior K :=
  ⟨fun y => (κ y).toReal, fun _ => ENNReal.toReal_nonneg,
    AppliedModelingLib.pmfToRealSum κ⟩

theorem measurable_posteriorOfPMF {X : Type*} [MeasurableSpace X] {K : ℕ}
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y)) :
    Measurable (fun x => posteriorOfPMF (κ x)) := by
  exact (measurable_pi_lambda _ (fun y => (hκ y).ennreal_toReal)).subtype_mk

/-- Independent row draws from the source's common posterior-input kernel. -/
noncomputable def oldDecisionLaw {N K : ℕ}
    (row : Posterior K → PMF (Fin K)) (q : Fin N → Posterior K) : PMF (Decision N K) :=
  AppliedModelingLib.pmfPi (fun i => row (q i))

/-- Simulate the independent rule and jointly improve its realized decisions. -/
noncomputable def jointPolicy {N K : ℕ} [NeZero K]
    (row : Posterior K → PMF (Fin K))
    (u : (Fin N → Posterior K) × (Fin K → ℝ)) : PMF (Decision N K) :=
  (oldDecisionLaw row u.1).map (fun a => transform (fun i => (u.1 i).val, a, u.2))

theorem oldDecisionLaw_real_independent {N K : ℕ}
    (row : Posterior K → PMF (Fin K)) :
    ProofBridge.isIndependentRandomizedRule
      (fun (q : Fin N → Posterior K) a => (oldDecisionLaw row q a).toReal) := by
  refine ⟨fun q y => (row q y).toReal, fun _ _ => ENNReal.toReal_nonneg,
    fun q => AppliedModelingLib.pmfToRealSum (row q), ?_⟩
  intro q a
  simp only [oldDecisionLaw, AppliedModelingLib.pmfPi_apply, ENNReal.toReal_prod]

theorem measurable_jointPolicy_mass {N K : ℕ} [NeZero K]
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) (decision : Decision N K) :
    Measurable (fun u : (Fin N → Posterior K) × (Fin K → ℝ) =>
      jointPolicy row u decision) := by
  classical
  have hT (a : Decision N K) : Measurable
      (fun u : (Fin N → Posterior K) × (Fin K → ℝ) =>
        transform (fun i => (u.1 i).val, a, u.2)) := by
    apply measurable_transform.comp
    refine (measurable_pi_lambda _ (fun i => ?_)).prodMk
      (measurable_const.prodMk measurable_snd)
    exact measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)
  simp only [jointPolicy, PMF.map_apply, tsum_fintype]
  apply Finset.measurable_sum Finset.univ
  intro a _
  apply Measurable.ite (measurableSet_eq_fun measurable_const (hT a))
    _ measurable_const
  simp only [oldDecisionLaw, AppliedModelingLib.pmfPi_apply]
  exact Finset.measurable_prod Finset.univ (fun i _ =>
    (hrow (a i)).comp ((measurable_pi_apply i).comp measurable_fst))

/-- The joint postprocessor is applied to the scores and decisions actually observed. -/
noncomputable def realizedPolicy {X : Type*} {N K : ℕ} [NeZero K]
    (κ : X → PMF (Fin K)) (rule : X → Fin K)
    (pref : (Fin N → X) → Fin K → ℝ) (sample : Fin N → X) : Decision N K :=
  transform (fun i y => (κ (sample i) y).toReal, sampledDecision rule sample, pref sample)

theorem measurable_realizedPolicy {X : Type*} [MeasurableSpace X]
    {N K : ℕ} [NeZero K] (κ : X → PMF (Fin K))
    (hκ : ∀ y, Measurable (fun x => κ x y))
    (rule : X → Fin K) (hrule : Measurable rule)
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) :
    Measurable (realizedPolicy κ rule pref) := by
  apply measurable_transform.comp
  refine (measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun y => ?_))).prodMk
    ((measurable_pi_lambda _ (fun i => hrule.comp (measurable_pi_apply i))).prodMk
      (measurable_pi_lambda _ hpref))
  exact (hκ y).ennreal_toReal.comp (measurable_pi_apply i)

/-- The posterior/reference-input postprocessor improves the actual Bayes-law
objectives. Its improving decision is constructed on the permitted inputs,
rather than supplied as an admissibility or expected-improvement premise. -/
theorem realizedPolicy_original_law_improvement
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (rule argmaxRule : X → Fin K) (hrule : Measurable rule)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < ν {x | rule x ≠ argmaxRule x})
    (aggregateArgmax : (Fin N → X) → Fin K)
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq (fun sample i y => (κ (sample i) y).toReal)
      aggregateArgmax pref) (hN : 0 < N) :
    sourceGeneralTrueAccuracy (N := N) ν κ hκ (sampledDecision rule) ≤
        sourceGeneralTrueAccuracy ν κ hκ (realizedPolicy κ rule pref) ∧
      sourceGeneralDatasetFidelity ν κ hκ pref (sampledDecision rule) <
        sourceGeneralDatasetFidelity ν κ hκ pref (realizedPolicy κ rule pref) := by
  have hq : ∀ y, Measurable (fun x => (κ x y).toReal) :=
    fun y => (hκ y).ennreal_toReal
  have hargmaxMeas := source_measurable_firstArgmax (fun x y => (κ x y).toReal)
    argmaxRule hq hargmax
  rcases source_exists_measurable_joint_improvement ν (fun x y => (κ x y).toReal)
    rule argmaxRule hq hrule hargmaxMeas hargmax hdisagree aggregateArgmax pref hpref hPNq hN
    with ⟨witness, _hwitness, hwacc, _hwfid, hwstrict⟩
  have hold : Measurable (sampledDecision (N := N) rule) :=
    measurable_pi_lambda _ (fun i => hrule.comp (measurable_pi_apply i))
  have hnew := measurable_realizedPolicy κ hκ rule hrule pref hpref
  haveI : IsProbabilityMeasure (iidSampleMeasure ν N) := by
    unfold iidSampleMeasure
    infer_instance
  have hpost : ∀ i y, Measurable (fun sample : Fin N → X => (κ (sample i) y).toReal) :=
    fun i y => (hq y).comp (measurable_pi_apply i)
  have hacc (sample : Fin N → X) :
      datasetAccuracyScore (fun i y => (κ (sample i) y).toReal) (sampledDecision rule sample) ≤
        datasetAccuracyScore (fun i y => (κ (sample i) y).toReal)
          (realizedPolicy κ rule pref sample) :=
    transform_accuracy_mono
      ((fun i y => (κ (sample i) y).toReal), sampledDecision rule sample, pref sample)
  have hfid (sample : Fin N → X) :
      datasetFidelity (pref sample) (sampledDecision rule sample) ≤
        datasetFidelity (pref sample) (realizedPolicy κ rule pref sample) :=
    transform_fidelity_mono
      ((fun i y => (κ (sample i) y).toReal), sampledDecision rule sample, pref sample)
  have hstrict : 0 < iidSampleMeasure ν N {sample |
      datasetFidelity (pref sample) (sampledDecision rule sample) <
        datasetFidelity (pref sample) (realizedPolicy κ rule pref sample)} := by
    apply lt_of_lt_of_le hwstrict
    apply measure_mono
    intro sample hs
    exact (transform_good_of_exists
      ((fun i y => (κ (sample i) y).toReal), sampledDecision rule sample, pref sample)
      ⟨witness sample, hwacc sample, hs⟩).2
  have haccInt (policy : (Fin N → X) → Decision N K) (hp : Measurable policy) :
      Integrable (fun sample => datasetAccuracyScore
        (fun i y => (κ (sample i) y).toReal) (policy sample)) (iidSampleMeasure ν N) := by
    apply Integrable.of_bound
      (source_measurable_dataset_accuracy (fun sample i y => (κ (sample i) y).toReal)
        policy hpost hp).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro sample
    have hb := source_dataset_accuracy_mem_unitInterval
      (fun i y => (κ (sample i) y).toReal) (policy sample) hN
      (fun i y => ⟨ENNReal.toReal_nonneg, AppliedModelingLib.pmf_apply_toReal_le_one _ _⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hfidInt (policy : (Fin N → X) → Decision N K) (hp : Measurable policy) :
      Integrable (fun sample => datasetFidelity (pref sample) (policy sample))
        (iidSampleMeasure ν N) :=
    Integrable.of_bound (source_measurable_dataset_fidelity pref policy hpref hp).aestronglyMeasurable
      (2 * (K : ℝ)) (Filter.Eventually.of_forall (fun sample =>
        source_dataset_fidelity_norm_le (pref sample) (policy sample) hN (hPNq.1 sample)))
  constructor
  · rw [source_general_trueAccuracy_eq_posterior ν κ hκ _ hold hN,
      source_general_trueAccuracy_eq_posterior ν κ hκ _ hnew hN]
    exact integral_mono (haccInt _ hold) (haccInt _ hnew) hacc
  · unfold sourceGeneralDatasetFidelity
    rw [source_general_iid_fidelity_eq_observable ν κ hκ pref hpref _ hold,
      source_general_iid_fidelity_eq_observable ν κ hκ pref hpref _ hnew]
    exact integral_lt_integral_of_ae_le_of_measure_setOf_lt_pos (iidSampleMeasure ν N)
      (hfidInt _ hold) (hfidInt _ hnew) (Filter.Eventually.of_forall hfid) hstrict

 /-- The original row kernel is evaluated at the actual Bayes posterior. -/
noncomputable def rowDecisionPMF {X : Type*} {K : ℕ}
    (κ : X → PMF (Fin K)) (row : Posterior K → PMF (Fin K)) (x : X) : PMF (Fin K) :=
  row (posteriorOfPMF (κ x))

theorem measurable_rowDecisionPMF {X : Type*} [MeasurableSpace X] {K : ℕ}
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) (y : Fin K) :
    Measurable (fun x => rowDecisionPMF κ row x y) :=
  (hrow y).comp (measurable_posteriorOfPMF κ hκ)

/-- Draw the observable feature and then the original row decision. -/
noncomputable def augmentedLaw {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ : Measure X) (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) : Measure (X × Fin K) :=
  μ ⊗ₘ sourceGeneralBayesKernel (rowDecisionPMF κ row) (measurable_rowDecisionPMF κ hκ row hrow)

instance augmentedLaw_isProbabilityMeasure {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) :
    IsProbabilityMeasure (augmentedLaw μ κ hκ row hrow) := by
  unfold augmentedLaw
  infer_instance

def featureDataset {X : Type*} {N K : ℕ} (sample : Fin N → X × Fin K) : Fin N → X :=
  fun i => (sample i).1

theorem measurable_featureDataset {X : Type*} [MeasurableSpace X] {N K : ℕ} :
    Measurable (featureDataset (X := X) (N := N) (K := K)) :=
  measurable_pi_lambda _ (fun i => (measurable_pi_apply i).fst)

/-- The supplied reference depends on the feature dataset, not the row draws. -/
def augmentedReference {X : Type*} {N K : ℕ}
    (pref : (Fin N → X) → Fin K → ℝ) (sample : Fin N → X × Fin K) : Fin K → ℝ :=
  pref (featureDataset sample)

theorem measurable_augmentedReference {X : Type*} [MeasurableSpace X] {N K : ℕ}
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) (y : Fin K) :
    Measurable (fun sample => augmentedReference pref sample y) :=
  (hpref y).comp measurable_featureDataset

/-- Projecting out the simulated row decision recovers the original Bayes joint
feature/true-label law. The conditional label law is not altered by randomization. -/
theorem augmented_true_label_marginal
    {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) :
    (augmentedLaw μ κ hκ row hrow ⊗ₘ
        sourceGeneralBayesKernel (fun z : X × Fin K => κ z.1)
          (fun y => (hκ y).comp measurable_fst)).map
        (fun z => (z.1.1, z.2)) = μ ⊗ₘ sourceGeneralBayesKernel κ hκ := by
  have hmap : Measurable (fun z : (X × Fin K) × Fin K => (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hmap hs, Measure.compProd_apply (hs.preimage hmap)]
  change (∫⁻ z : X × Fin K, sourceGeneralBayesKernel κ hκ z.1
      {y | (z.1, y) ∈ s} ∂augmentedLaw μ κ hκ row hrow) = _
  have hf : Measurable (fun z : X × Fin K => sourceGeneralBayesKernel κ hκ z.1
      {y | (z.1, y) ∈ s}) :=
    ((sourceGeneralBayesKernel κ hκ).measurable_kernel_prodMk_left hs).comp measurable_fst
  rw [augmentedLaw, Measure.lintegral_compProd hf, Measure.compProd_apply hs]
  simp
  rfl

/-- The dataset law of simulated decisions is the product of the same common
row kernel, sampled independently at the observed posterior vectors. -/
theorem augmented_iid_split
    {X : Type*} [MeasurableSpace X] {N K : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) :
    (sourceIidJointLaw (augmentedLaw μ κ hκ row hrow) N).map sourceGeneralDatasetSplit =
      sourceGeneralBayesDatasetLaw (N := N) μ (rowDecisionPMF κ row)
        (measurable_rowDecisionPMF κ hκ row hrow) :=
  source_general_iid_bayes_split μ (rowDecisionPMF κ row)
    (measurable_rowDecisionPMF κ hκ row hrow)

/-- Conditional on the feature dataset, the realized improving policy has
exactly the posterior/reference-input joint-policy law. -/
theorem jointPolicy_realization {X : Type*} {N K : ℕ} [NeZero K]
    (κ : X → PMF (Fin K)) (row : Posterior K → PMF (Fin K))
    (pref : (Fin N → X) → Fin K → ℝ) (sample : Fin N → X) :
    jointPolicy row ((fun i => posteriorOfPMF (κ (sample i))), pref sample) =
      (oldDecisionLaw row (fun i => posteriorOfPMF (κ (sample i)))).map
        (fun a => realizedPolicy (fun z : X × Fin K => κ z.1) Prod.snd
          (augmentedReference pref) (fun i => (sample i, a i))) := rfl

private theorem measurable_policyInput {X : Type*} [MeasurableSpace X] {N K : ℕ}
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) :
    Measurable (fun sample => ((fun i => posteriorOfPMF (κ (sample i))), pref sample)) :=
  (measurable_pi_lambda _ (fun i =>
    (measurable_posteriorOfPMF κ hκ).comp (measurable_pi_apply i))).prodMk
    (measurable_pi_lambda _ hpref)

/-- The joint posterior/reference policy is a genuine finite-output Markov kernel. -/
noncomputable def jointDatasetKernel {X : Type*} [MeasurableSpace X]
    {N K : ℕ} [NeZero K]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) :
    ProbabilityTheory.Kernel (Fin N → X) (Decision N K) :=
  AppliedModelingLib.pmfToMeasureKernelOfFinite
    (fun sample => jointPolicy row ((fun i => posteriorOfPMF (κ (sample i))), pref sample))
    (fun a => (measurable_jointPolicy_mass row hrow a).comp (measurable_policyInput κ hκ pref hpref))

instance jointDatasetKernel_isMarkovKernel {X : Type*} [MeasurableSpace X]
    {N K : ℕ} [NeZero K]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) :
    ProbabilityTheory.IsMarkovKernel (jointDatasetKernel κ hκ row hrow pref hpref) := by
  unfold jointDatasetKernel
  exact AppliedModelingLib.isMarkovKernel_pmfToMeasureKernelOfFinite _ _

/-- Postprocessing retains the observed dataset and changes only its decisions. -/
noncomputable def postprocessSplit {X : Type*} {N K : ℕ} [NeZero K]
    (κ : X → PMF (Fin K)) (pref : (Fin N → X) → Fin K → ℝ)
    (split : (Fin N → X) × Decision N K) : (Fin N → X) × Decision N K :=
  (split.1, transform (fun i y => (κ (split.1 i) y).toReal, split.2, pref split.1))

theorem measurable_postprocessSplit {X : Type*} [MeasurableSpace X]
    {N K : ℕ} [NeZero K]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) :
    Measurable (postprocessSplit κ pref) := by
  apply measurable_fst.prodMk
  apply measurable_transform.comp
  refine (measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun y => ?_))).prodMk
    (measurable_snd.prodMk ((measurable_pi_lambda _ hpref).comp measurable_fst))
  exact (hκ y).ennreal_toReal.comp ((measurable_pi_apply i).comp measurable_fst)

/-- The conditional kernel obtained by actual simulation and postprocessing is
the same joint posterior/reference policy used in the source comparison. -/
theorem postprocess_dataset_law
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) :
    (sourceGeneralBayesDatasetLaw (N := N) μ (rowDecisionPMF κ row)
        (measurable_rowDecisionPMF κ hκ row hrow)).map (postprocessSplit κ pref) =
      iidSampleMeasure μ N ⊗ₘ jointDatasetKernel κ hκ row hrow pref hpref := by
  haveI : IsProbabilityMeasure (iidSampleMeasure μ N) := by
    unfold iidSampleMeasure
    infer_instance
  have hmap := measurable_postprocessSplit κ hκ pref hpref
  ext s hs
  rw [Measure.map_apply hmap hs, sourceGeneralBayesDatasetLaw,
    Measure.compProd_apply (hs.preimage hmap), Measure.compProd_apply hs]
  apply lintegral_congr
  intro sample
  change (oldDecisionLaw row (fun i => posteriorOfPMF (κ (sample i)))).toMeasure
      {a | (sample, transform (fun i y => (κ (sample i) y).toReal, a, pref sample)) ∈ s} =
    (jointPolicy row ((fun i => posteriorOfPMF (κ (sample i))), pref sample)).toMeasure
      (Prod.mk sample ⁻¹' s)
  symm
  exact PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
    (hs.preimage measurable_prodMk_left)

/-- IID augmented draws followed by the actual joint postprocessor have exactly
the feature-dataset/joint-policy kernel law. -/
theorem realized_joint_dataset_law
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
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
      iidSampleMeasure μ N ⊗ₘ jointDatasetKernel κ hκ row hrow pref hpref := by
  calc
    _ = ((sourceIidJointLaw (augmentedLaw μ κ hκ row hrow) N).map
        sourceGeneralDatasetSplit).map (postprocessSplit κ pref) := by
      rw [Measure.map_map (measurable_postprocessSplit κ hκ pref hpref)
        sourceGeneralDatasetSplit.measurable]
      rfl
    _ = _ := by rw [augmented_iid_split, postprocess_dataset_law]

/-- Removing the simulated decisions from every IID labeled row leaves exactly
the original source IID feature/true-label law. -/
theorem augmented_true_label_iid_marginal
    {X : Type*} [MeasurableSpace X] {N K : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) :
    (sourceIidJointLaw
        (augmentedLaw μ κ hκ row hrow ⊗ₘ sourceGeneralBayesKernel
          (fun z : X × Fin K => κ z.1) (fun y => (hκ y).comp measurable_fst)) N).map
        (fun sample i => ((sample i).1.1, (sample i).2)) =
      sourceIidJointLaw (μ ⊗ₘ sourceGeneralBayesKernel κ hκ) N := by
  unfold sourceIidJointLaw
  have hproj : Measurable (fun z : (X × Fin K) × Fin K => (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  calc
    _ = Measure.pi (fun _ : Fin N =>
        (augmentedLaw μ κ hκ row hrow ⊗ₘ sourceGeneralBayesKernel
          (fun z : X × Fin K => κ z.1) (fun y => (hκ y).comp measurable_fst)).map
          (fun z => (z.1.1, z.2))) :=
      Measure.pi_map_pi (f := fun _ : Fin N => fun z : (X × Fin K) × Fin K => (z.1.1, z.2))
        (fun _ => hproj.aemeasurable)
    _ = _ := by simp_rw [augmented_true_label_marginal]

/-- A source-admissible joint policy strictly improves original-law fidelity
without losing original-law accuracy. Its randomization is the original common
row kernel followed by the explicit posterior/reference-input postprocessor. -/
theorem source_admissible_joint_improvement
    {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]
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
    let ν := augmentedLaw μ κ hκ row hrow
    let κ' := fun z : X × Fin K => κ z.1
    let hκ' := fun y => (hκ y).comp measurable_fst
    let old := sampledDecision (N := N) (Prod.snd : X × Fin K → Fin K)
    let better := realizedPolicy κ' Prod.snd (augmentedReference pref)
    Measurable better ∧
      sourceGeneralTrueAccuracy ν κ' hκ' old ≤ sourceGeneralTrueAccuracy ν κ' hκ' better ∧
      sourceGeneralDatasetFidelity ν κ' hκ' (augmentedReference pref) old <
        sourceGeneralDatasetFidelity ν κ' hκ' (augmentedReference pref) better ∧
      ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
        Pareto.weightedObjective γ (sourceGeneralTrueAccuracy ν κ' hκ')
            (sourceGeneralDatasetFidelity ν κ' hκ' (augmentedReference pref)) old <
          Pareto.weightedObjective γ (sourceGeneralTrueAccuracy ν κ' hκ')
            (sourceGeneralDatasetFidelity ν κ' hκ' (augmentedReference pref)) better := by
  let ν := augmentedLaw μ κ hκ row hrow
  let κ' := fun z : X × Fin K => κ z.1
  have hκ' : ∀ y, Measurable (fun z : X × Fin K => κ' z y) :=
    fun y => (hκ y).comp measurable_fst
  have hpref' := measurable_augmentedReference pref hpref
  have hPNq' : ProofBridge.sourcePNq
      (fun sample i y => (κ' (sample i) y).toReal)
      (fun sample => aggregateArgmax (featureDataset sample)) (augmentedReference pref) := by
    constructor
    · intro sample
      exact hPNq.1 (featureDataset sample)
    · constructor
      · intro sample
        exact hPNq.2.1 (featureDataset sample)
      · intro sample
        exact hPNq.2.2 (featureDataset sample)
  have himprove := realizedPolicy_original_law_improvement ν κ' hκ' Prod.snd
    (fun z => argmaxRule z.1) measurable_snd (fun z => hargmax z.1) hdisagree
    (fun sample => aggregateArgmax (featureDataset sample)) (augmentedReference pref)
    hpref' hPNq' hN
  refine ⟨measurable_realizedPolicy κ' hκ' Prod.snd measurable_snd
    (augmentedReference pref) hpref', himprove.1, himprove.2, ?_⟩
  intro γ hγ hγlt
  exact Pareto.weightedObjective_lt_of_weakAccuracy_strictFidelity _ _ hγ hγlt
    himprove.1 himprove.2

end DSWG24DiscretizationBias.SourcePolicyAdmissibility

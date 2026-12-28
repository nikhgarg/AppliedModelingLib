import DSWG24DiscretizationBias.SourceBayesAccuracy
import DSWG24DiscretizationBias.SourceMeasureBridge
import AppliedModelingLib.Foundations.Probability.PMFKernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Independence.Integration

/-!
# A measurable joint-policy improvement on the source disagreement event

The observable space may include the realized randomness of the independent
rule. A finite measurable selector chooses an actual one-row improvement on
the positive-measure event where every row has the same argmax label and the
independent rule never chooses it. Outside that event the rule is unchanged.
The reference remains the source's dataset-dependent simplex in `P_N^q`.
-/

namespace DSWG24DiscretizationBias

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal
open Theorem2iii

/-- A measurable finite-valued choice can be substituted into measurable coordinates. -/
theorem source_measurable_finite_lookup
    {S : Type*} [MeasurableSpace S] {K : ℕ}
    (q : S → Fin K → ℝ) (r : S → Fin K)
    (hq : ∀ y, Measurable (fun s => q s y)) (hr : Measurable r) :
    Measurable (fun s => q s (r s)) := by
  classical
  have heq : (fun s => q s (r s)) =
      fun s => ∑ y : Fin K, if r s = y then q s y else 0 := by
    funext s
    simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ (fun y _ =>
    Measurable.ite (hr (measurableSet_singleton y)) (hq y) measurable_const)

/-- The source's fixed-order argmax is measurable from measurable finite
posterior coordinates, so its measurability is not an additional premise. -/
theorem source_measurable_firstArgmax
    {Z : Type*} [MeasurableSpace Z] {K : ℕ} [NeZero K]
    (q : Z → Fin K → ℝ) (argmaxRule : Z → Fin K)
    (hq : ∀ y, Measurable (fun z => q z y))
    (hargmax : ∀ z, ProofBridge.isFirstArgmax (q z) (argmaxRule z)) :
    Measurable argmaxRule := by
  have hp : ∀ target : Fin K,
      MeasurableSet {z | ProofBridge.isFirstArgmax (q z) target} := by
    intro target
    simp only [ProofBridge.isFirstArgmax, Set.setOf_and, Set.setOf_forall]
    refine (MeasurableSet.iInter (fun y => measurableSet_le (hq y) (hq target))).inter ?_
    apply MeasurableSet.iInter
    intro y
    by_cases h : target.val ≤ y.val
    · simp only [h, implies_true, Set.setOf_true]
      exact MeasurableSet.univ
    · simpa only [h, imp_false] using (measurableSet_eq_fun (hq y) (hq target)).compl
  rcases ContinuousTheorem1.exists_measurable_selector_finite
    (fun z y => ProofBridge.isFirstArgmax (q z) y) (0 : Fin K) hp
    (fun z => ⟨argmaxRule z, hargmax z⟩) with ⟨selected, hselected, hfirst⟩
  have heq : selected = argmaxRule := funext (fun z =>
    ProofBridge.isFirstArgmax_unique (hfirst z) (hargmax z))
  simpa only [heq] using hselected

/-- The posterior score is measurable for every measurable joint policy. -/
theorem source_measurable_dataset_accuracy
    {S : Type*} [MeasurableSpace S] {N K : ℕ}
    (q : S → Fin N → Fin K → ℝ) (policy : S → Fin N → Fin K)
    (hq : ∀ i y, Measurable (fun s => q s i y)) (hp : Measurable policy) :
    Measurable (fun s => datasetAccuracyScore (q s) (policy s)) := by
  unfold datasetAccuracyScore AppliedModelingLib.Decision.averageScore
  exact (Finset.measurable_sum Finset.univ (fun i _ =>
    source_measurable_finite_lookup (fun s => q s i) (fun s => policy s i)
      (hq i) (hp.eval))).div_const _

/-- A measurable policy has measurable empirical label shares. -/
theorem source_measurable_dataset_label_share
    {S : Type*} [MeasurableSpace S] {N K : ℕ}
    (policy : S → Fin N → Fin K) (hp : Measurable policy) (y : Fin K) :
    Measurable (fun s => datasetLabelShare (policy s) y) := by
  classical
  unfold datasetLabelShare
  exact (Finset.measurable_sum Finset.univ (fun i _ =>
    Measurable.ite (hp.eval (measurableSet_singleton y))
      measurable_const measurable_const)).div_const _

/-- Source fidelity is measurable for a measurable dataset-dependent reference. -/
theorem source_measurable_dataset_fidelity
    {S : Type*} [MeasurableSpace S] {N K : ℕ}
    (pref : S → Fin K → ℝ) (policy : S → Fin N → Fin K)
    (hpref : ∀ y, Measurable (fun s => pref s y)) (hp : Measurable policy) :
    Measurable (fun s => datasetFidelity (pref s) (policy s)) := by
  unfold datasetFidelity
  exact (Finset.measurable_sum Finset.univ (fun y _ =>
    ((source_measurable_dataset_label_share policy hp y).sub (hpref y)).abs)).neg

/-- Positive total disagreement has a positive-measure fixed-argmax component. -/
theorem source_exists_positive_disagreement_component
    {Z : Type*} [MeasurableSpace Z] {K : ℕ}
    (ν : Measure Z) (rule argmaxRule : Z → Fin K)
    (hpos : 0 < ν {z | rule z ≠ argmaxRule z}) :
    ∃ target, 0 < ν (allDisagreementSet rule argmaxRule target) := by
  have heq : (⋃ target, allDisagreementSet rule argmaxRule target) =
      {z | rule z ≠ argmaxRule z} := by
    ext z
    simp only [Set.mem_iUnion, allDisagreementSet, allDisagreementAtom, Set.mem_setOf_eq]
    constructor
    · rintro ⟨target, htarget, hne⟩
      simpa [htarget] using hne
    · intro hne
      exact ⟨argmaxRule z, rfl, hne⟩
  apply exists_measure_pos_of_not_measure_iUnion_null
  rw [heq]
  exact hpos.ne'

/-- An actual measurable joint rule weakly improves accuracy everywhere and
strictly improves fidelity on a positive-probability source event. The
pointwise improvement is constructed from the source reference condition. -/
theorem source_exists_measurable_joint_improvement
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ} [NeZero K]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (q : Z → Fin K → ℝ) (rule argmaxRule : Z → Fin K)
    (hq : ∀ y, Measurable (fun z => q z y))
    (hrule : Measurable rule) (hargmaxMeas : Measurable argmaxRule)
    (hargmax : ∀ z, ProofBridge.isFirstArgmax (q z) (argmaxRule z))
    (hdisagree : 0 < ν {z | rule z ≠ argmaxRule z})
    (aggregateArgmax : (Fin N → Z) → Fin K)
    (pref : (Fin N → Z) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq (sampledPosterior q) aggregateArgmax pref)
    (hN : 0 < N) :
    ∃ better : (Fin N → Z) → Fin N → Fin K, Measurable better ∧
      (∀ sample, datasetAccuracyScore (sampledPosterior q sample)
          (sampledDecision rule sample) ≤
        datasetAccuracyScore (sampledPosterior q sample) (better sample)) ∧
      (∀ sample, datasetFidelity (pref sample) (sampledDecision rule sample) ≤
        datasetFidelity (pref sample) (better sample)) ∧
      0 < iidSampleMeasure ν N {sample |
        datasetFidelity (pref sample) (sampledDecision rule sample) <
          datasetFidelity (pref sample) (better sample)} := by
  classical
  rcases source_exists_positive_disagreement_component ν rule argmaxRule hdisagree with
    ⟨target, htarget⟩
  let event := allRowsSet (N := N) (allDisagreementSet rule argmaxRule target)
  let old := sampledDecision (N := N) rule
  have hold : Measurable old := measurable_pi_lambda _
    (fun i => hrule.comp (measurable_pi_apply i))
  have hpost : ∀ i y, Measurable (fun sample : Fin N → Z => sampledPosterior q sample i y) :=
    fun i y => (hq y).comp (measurable_pi_apply i)
  have hevent : MeasurableSet event := by
    apply MeasurableSet.univ_pi
    intro i
    exact (hargmaxMeas (measurableSet_singleton target)).inter
      ((hrule (measurableSet_singleton target)).compl)
  let good : (Fin N → Z) → (Fin N → Fin K) → Prop := fun sample decision =>
    if sample ∈ event then
      datasetAccuracyScore (sampledPosterior q sample) (old sample) ≤
          datasetAccuracyScore (sampledPosterior q sample) decision ∧
        datasetFidelity (pref sample) (old sample) < datasetFidelity (pref sample) decision
    else decision = old sample
  have hgoodMeas : ∀ decision, MeasurableSet {sample | good sample decision} := by
    intro decision
    have hacc := source_measurable_dataset_accuracy (sampledPosterior q) old hpost hold
    have hacc' := source_measurable_dataset_accuracy (sampledPosterior q)
      (fun _ => decision) hpost measurable_const
    have hfid := source_measurable_dataset_fidelity pref old hpref hold
    have hfid' := source_measurable_dataset_fidelity pref (fun _ => decision) hpref measurable_const
    have heq : {sample | good sample decision} =
        (event ∩ {sample | datasetAccuracyScore (sampledPosterior q sample) (old sample) ≤
          datasetAccuracyScore (sampledPosterior q sample) decision ∧
          datasetFidelity (pref sample) (old sample) < datasetFidelity (pref sample) decision}) ∪
        (eventᶜ ∩ {sample | old sample = decision}) := by
      ext sample
      by_cases hs : sample ∈ event <;> simp [good, hs, eq_comm]
    rw [heq]
    exact (hevent.inter ((measurableSet_le hacc hacc').inter (measurableSet_lt hfid hfid'))).union
      (hevent.compl.inter (hold (measurableSet_singleton decision)))
  have hgoodExists : ∀ sample, ∃ decision, good sample decision := by
    intro sample
    by_cases hs : sample ∈ event
    · have hall : ∀ i, argmaxRule (sample i) = target ∧ rule (sample i) ≠ target := by
        intro i
        exact hs i (Set.mem_univ i)
      have htargetAgg : ProofBridge.isAggregateFirstArgmax (sampledPosterior q sample) target := by
        apply ProofBridge.isFirstArgmax_aggregatePosterior_of_forall _ _ hN
        intro i
        simpa [sampledPosterior, (hall i).1] using hargmax (sample i)
      have hagg := ProofBridge.isFirstArgmax_unique (hPNq.2.1 sample) htargetAgg
      have hmass : 1 / (N : ℝ) ≤ pref sample target := by
        simpa [hagg] using hPNq.2.2 sample
      rcases exists_weak_accuracy_strict_fidelity_switch_of_independent_all_disagreement_sample
        q (pref sample) rule argmaxRule sample target hN hall
        (hPNq.1 sample).1 (hPNq.1 sample).2 hmass (fun z y => (hargmax z).1 y) with
        ⟨decision, hacc, hfid⟩
      exact ⟨decision, by simpa [good, hs, old] using And.intro hacc hfid⟩
    · exact ⟨old sample, by simp [good, hs]⟩
  rcases ContinuousTheorem1.exists_measurable_selector_finite good
      (fun _ => (0 : Fin K)) hgoodMeas hgoodExists with ⟨better, hbetter, hgood⟩
  have hacc (sample) : datasetAccuracyScore (sampledPosterior q sample) (old sample) ≤
      datasetAccuracyScore (sampledPosterior q sample) (better sample) := by
    by_cases hs : sample ∈ event
    · exact (by simpa [good, hs] using hgood sample : _ ∧ _).1
    · have heq : better sample = old sample := by simpa [good, hs] using hgood sample
      rw [heq]
  have hfid (sample) : datasetFidelity (pref sample) (old sample) ≤
      datasetFidelity (pref sample) (better sample) := by
    by_cases hs : sample ∈ event
    · have h := hgood sample
      dsimp [good] at h
      rw [if_pos hs] at h
      exact h.2.le
    · have heq : better sample = old sample := by simpa [good, hs] using hgood sample
      rw [heq]
  refine ⟨better, hbetter, hacc, hfid, ?_⟩
  apply lt_of_lt_of_le (iidSampleMeasure_allRowsSet_pos_of_event_pos ν N
    (allDisagreementSet rule argmaxRule target) htarget)
  apply measure_mono
  intro sample hs
  have hs' : sample ∈ event := hs
  have h := hgood sample
  dsimp [good] at h
  rw [if_pos hs'] at h
  exact h.2

/-- Bounded source posterior coordinates give bounded dataset accuracy. -/
theorem source_dataset_accuracy_mem_unitInterval {N K : ℕ}
    (q : Fin N → Fin K → ℝ) (decision : Fin N → Fin K) (hN : 0 < N)
    (hq : ∀ i y, 0 ≤ q i y ∧ q i y ≤ 1) :
    0 ≤ datasetAccuracyScore q decision ∧ datasetAccuracyScore q decision ≤ 1 := by
  unfold datasetAccuracyScore AppliedModelingLib.Decision.averageScore
  simp only [Fintype.card_fin]
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => (hq i (decision i)).1)) hNreal.le
  · apply (div_le_iff₀ hNreal).mpr
    calc
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hq i (decision i)).2)
      _ = _ := by simp

/-- Empirical shares lie in the probability interval. -/
theorem source_dataset_label_share_mem_unitInterval {N K : ℕ}
    (decision : Fin N → Fin K) (y : Fin K) (hN : 0 < N) :
    0 ≤ datasetLabelShare decision y ∧ datasetLabelShare decision y ≤ 1 := by
  classical
  unfold datasetLabelShare
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  constructor
  · positivity
  · apply (div_le_iff₀ hNreal).mpr
    calc
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num)
      _ = _ := by simp

/-- Source simplex references give a uniform integrable fidelity bound. -/
theorem source_dataset_fidelity_norm_le {N K : ℕ}
    (pref : Fin K → ℝ) (decision : Fin N → Fin K) (hN : 0 < N)
    (hpref : (∀ y, 0 ≤ pref y) ∧ (∑ y, pref y) = 1) :
    ‖datasetFidelity pref decision‖ ≤ 2 * (K : ℝ) := by
  have hupper (y : Fin K) : pref y ≤ 1 := by
    rw [← hpref.2]
    exact Finset.single_le_sum (fun z _ => hpref.1 z) (Finset.mem_univ y)
  unfold datasetFidelity
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
  calc
    _ ≤ ∑ _y : Fin K, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro y _
      have hs := source_dataset_label_share_mem_unitInterval decision y hN
      calc
        |datasetLabelShare decision y - pref y| ≤
            |datasetLabelShare decision y| + |pref y| := abs_sub _ _
        _ ≤ 2 := by rw [abs_of_nonneg hs.1, abs_of_nonneg (hpref.1 y)]; linarith [hupper y]
    _ = _ := by simp; ring

/-- An actual measurable joint policy improves both expected objectives under
the arbitrary observable IID law; all integrability is derived from source
posterior/reference bounds rather than supplied as a payoff certificate. -/
theorem source_exists_measurable_expected_joint_improvement
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ} [NeZero K]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (q : Z → Fin K → ℝ) (rule argmaxRule : Z → Fin K)
    (hq : ∀ y, Measurable (fun z => q z y))
    (hqBounds : ∀ z y, 0 ≤ q z y ∧ q z y ≤ 1)
    (hrule : Measurable rule) (hargmaxMeas : Measurable argmaxRule)
    (hargmax : ∀ z, ProofBridge.isFirstArgmax (q z) (argmaxRule z))
    (hdisagree : 0 < ν {z | rule z ≠ argmaxRule z})
    (aggregateArgmax : (Fin N → Z) → Fin K)
    (pref : (Fin N → Z) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq (sampledPosterior q) aggregateArgmax pref)
    (hN : 0 < N) :
    ∃ better : (Fin N → Z) → Fin N → Fin K, Measurable better ∧
      measureExpectedDatasetAccuracy (iidSampleMeasure ν N) (sampledPosterior q)
          (sampledDecision rule) ≤
        measureExpectedDatasetAccuracy (iidSampleMeasure ν N) (sampledPosterior q) better ∧
      (∫ sample, datasetFidelity (pref sample) (sampledDecision rule sample)
        ∂iidSampleMeasure ν N) <
        ∫ sample, datasetFidelity (pref sample) (better sample) ∂iidSampleMeasure ν N := by
  rcases source_exists_measurable_joint_improvement ν q rule argmaxRule hq hrule
    hargmaxMeas hargmax hdisagree aggregateArgmax pref hpref hPNq hN with
    ⟨better, hbetter, hacc, hfid, hstrict⟩
  haveI : IsProbabilityMeasure (iidSampleMeasure ν N) := by
    unfold iidSampleMeasure
    infer_instance
  have hold : Measurable (sampledDecision (N := N) rule) :=
    measurable_pi_lambda _ (fun i => hrule.comp (measurable_pi_apply i))
  have hpost : ∀ i y, Measurable (fun sample : Fin N → Z => sampledPosterior q sample i y) :=
    fun i y => (hq y).comp (measurable_pi_apply i)
  have haccInt (policy : (Fin N → Z) → Fin N → Fin K) (hp : Measurable policy) :
      Integrable (fun sample => datasetAccuracyScore (sampledPosterior q sample) (policy sample))
        (iidSampleMeasure ν N) := by
    apply Integrable.of_bound
      (source_measurable_dataset_accuracy (sampledPosterior q) policy hpost hp).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro sample
    have hb := source_dataset_accuracy_mem_unitInterval (sampledPosterior q sample)
      (policy sample) hN (fun i y => hqBounds (sample i) y)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hfidInt (policy : (Fin N → Z) → Fin N → Fin K) (hp : Measurable policy) :
      Integrable (fun sample => datasetFidelity (pref sample) (policy sample))
        (iidSampleMeasure ν N) :=
    Integrable.of_bound (source_measurable_dataset_fidelity pref policy hpref hp).aestronglyMeasurable
      (2 * (K : ℝ)) (Filter.Eventually.of_forall (fun sample =>
        source_dataset_fidelity_norm_le (pref sample) (policy sample) hN (hPNq.1 sample)))
  refine ⟨better, hbetter, integral_mono (haccInt _ hold) (haccInt _ hbetter) hacc, ?_⟩
  exact integral_lt_integral_of_ae_le_of_measure_setOf_lt_pos (iidSampleMeasure ν N)
    (hfidInt _ hold) (hfidInt _ hbetter) (Filter.Eventually.of_forall hfid) hstrict

/-- A finite product of conditional label PMFs has its ordinary product measure. -/
theorem source_bayes_pmfPi_toMeasure {N K : ℕ}
    (κ : Fin N → PMF (Fin K)) :
    (AppliedModelingLib.pmfPi κ).toMeasure = Measure.pi (fun i => (κ i).toMeasure) := by
  apply Measure.ext_of_singleton
  intro truth
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.pi_singleton]
  simp only [AppliedModelingLib.pmfPi_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)).symm

/-- The Bayes conditional label law is a genuine Markov kernel on arbitrary observables. -/
noncomputable def sourceGeneralBayesKernel
    {Z : Type*} [MeasurableSpace Z] {K : ℕ}
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y)) :
    ProbabilityTheory.Kernel Z (Fin K) :=
  AppliedModelingLib.pmfToMeasureKernelOfFinite κ hκ

instance sourceGeneralBayesKernel_isMarkovKernel
    {Z : Type*} [MeasurableSpace Z] {K : ℕ}
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y)) :
    ProbabilityTheory.IsMarkovKernel (sourceGeneralBayesKernel κ hκ) :=
  AppliedModelingLib.isMarkovKernel_pmfToMeasureKernelOfFinite κ hκ

/-- Conditional labels for the IID observed rows are independent Bayes draws. -/
noncomputable def sourceGeneralBayesDatasetKernel
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y)) :
    ProbabilityTheory.Kernel (Fin N → Z) (Fin N → Fin K) :=
  AppliedModelingLib.pmfToMeasureKernelOfFinite
    (fun sample : Fin N → Z => AppliedModelingLib.pmfPi (fun i => κ (sample i)))
    (fun truth : Fin N → Fin K => by
      simp only [AppliedModelingLib.pmfPi_apply]
      exact Finset.measurable_prod Finset.univ (fun i _ => (hκ (truth i)).comp (measurable_pi_apply i)))

instance sourceGeneralBayesDatasetKernel_isMarkovKernel
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y)) :
    ProbabilityTheory.IsMarkovKernel (sourceGeneralBayesDatasetKernel (N := N) κ hκ) := by
  unfold sourceGeneralBayesDatasetKernel
  exact AppliedModelingLib.isMarkovKernel_pmfToMeasureKernelOfFinite _ _

/-- The actual source dataset law, sampling observables and then their true labels. -/
noncomputable def sourceGeneralBayesDatasetLaw
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (ν : Measure Z) (κ : Z → PMF (Fin K))
    (hκ : ∀ y, Measurable (fun z => κ z y)) :
    Measure ((Fin N → Z) × (Fin N → Fin K)) :=
  iidSampleMeasure ν N ⊗ₘ sourceGeneralBayesDatasetKernel κ hκ

/-- Splitting the observable rows and true labels is a measurable equivalence. -/
def sourceGeneralDatasetSplit
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ} :
    (Fin N → Z × Fin K) ≃ᵐ (Fin N → Z) × (Fin N → Fin K) where
  toEquiv := sourceDatasetSplit
  measurable_toFun := by
    exact (measurable_pi_lambda _ (fun i => (measurable_pi_apply i).fst)).prodMk
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply i).snd))
  measurable_invFun := by
    exact measurable_pi_lambda _ (fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))

/-- The constructed Bayes dataset has exactly the IID original joint row law.
This equality is derived on arbitrary measurable row rectangles; it is not
assumed as an expected-accuracy or conditional-correctness premise. -/
theorem source_general_bayes_dataset_join_iid
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y)) :
    (sourceGeneralBayesDatasetLaw (N := N) ν κ hκ).map
        (sourceGeneralDatasetSplit (Z := Z) (N := N) (K := K)).symm =
      Measure.pi (fun _ : Fin N => ν ⊗ₘ sourceGeneralBayesKernel κ hκ) := by
  classical
  haveI : IsProbabilityMeasure (iidSampleMeasure ν N) := by
    unfold iidSampleMeasure
    infer_instance
  symm
  apply Measure.pi_eq
  intro sets hsets
  rw [Measure.map_apply sourceGeneralDatasetSplit.symm.measurable (MeasurableSet.univ_pi hsets)]
  rw [sourceGeneralBayesDatasetLaw, Measure.compProd_apply
    ((MeasurableSet.univ_pi hsets).preimage sourceGeneralDatasetSplit.symm.measurable)]
  let f : Fin N → Z → ℝ≥0∞ := fun i z =>
    sourceGeneralBayesKernel κ hκ z {y | (z, y) ∈ sets i}
  have hf : ∀ i, Measurable (f i) := fun i =>
    (sourceGeneralBayesKernel κ hκ).measurable_kernel_prodMk_left (hsets i)
  have heval (sample : Fin N → Z) :
      sourceGeneralBayesDatasetKernel κ hκ sample
        (Prod.mk sample ⁻¹' (sourceGeneralDatasetSplit.symm ⁻¹' Set.univ.pi sets)) =
      ∏ i, f i (sample i) := by
    change (AppliedModelingLib.pmfPi (fun i => κ (sample i))).toMeasure _ = _
    rw [source_bayes_pmfPi_toMeasure]
    have hset : Prod.mk sample ⁻¹' (sourceGeneralDatasetSplit.symm ⁻¹' Set.univ.pi sets) =
        Set.univ.pi (fun i => {y | (sample i, y) ∈ sets i}) := by
      ext truth
      rfl
    rw [hset, Measure.pi_pi]
    rfl
  have hind : ProbabilityTheory.iIndepFun
      (fun (i : Fin N) (sample : Fin N → Z) => f i (sample i))
      (Measure.pi (fun _ : Fin N => ν)) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => ν) (X := f)
      (fun i => (hf i).aemeasurable)
  calc
    _ = ∫⁻ sample : Fin N → Z, ∏ i, f i (sample i)
        ∂Measure.pi (fun _ : Fin N => ν) :=
      lintegral_congr_ae (Filter.Eventually.of_forall heval)
    _ = ∏ i : Fin N, ∫⁻ sample : Fin N → Z, f i (sample i)
        ∂Measure.pi (fun _ : Fin N => ν) :=
      ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
        (μ := Measure.pi (fun _ : Fin N => ν)) Finset.univ
        (fun i sample => f i (sample i))
        hind
        (fun i => (hf i).comp (measurable_pi_apply i))
    _ = ∏ i : Fin N, ∫⁻ z, f i z ∂ν := Finset.prod_congr rfl (fun i _ =>
      (measurePreserving_eval (fun _ : Fin N => ν) i).lintegral_comp (hf i))
    _ = _ := Finset.prod_congr rfl (fun i _ =>
      (Measure.compProd_apply (μ := ν) (κ := sourceGeneralBayesKernel κ hκ) (hsets i)).symm)

/-- IID draws of the original Bayes joint law split into observable IID draws
followed by independent conditional label draws. -/
theorem source_general_iid_bayes_split
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y)) :
    (sourceIidJointLaw (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) N).map sourceGeneralDatasetSplit =
      sourceGeneralBayesDatasetLaw (N := N) ν κ hκ := by
  unfold sourceIidJointLaw
  rw [← source_general_bayes_dataset_join_iid ν κ hκ]
  rw [Measure.map_map sourceGeneralDatasetSplit.measurable sourceGeneralDatasetSplit.symm.measurable]
  have heq : (sourceGeneralDatasetSplit (Z := Z) (N := N) (K := K)) ∘
      sourceGeneralDatasetSplit.symm = id := by
    funext x
    exact sourceGeneralDatasetSplit.apply_symm_apply x
  rw [heq, Measure.map_id]

/-- Expected true-label accuracy under the original IID Bayes joint row law. -/
noncomputable def sourceGeneralTrueAccuracy
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (ν : Measure Z) (κ : Z → PMF (Fin K))
    (hκ : ∀ y, Measurable (fun z => κ z y))
    (policy : (Fin N → Z) → Fin N → Fin K) : ℝ :=
  ∫ rows, AppliedModelingLib.Decision.datasetAccuracy (fun i => (rows i).2)
    (policy (fun i => (rows i).1)) ∂sourceIidJointLaw (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) N

/-- The original IID Bayes law has the original observable IID marginal. -/
theorem source_general_iid_observable_marginal
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y)) :
    (sourceIidJointLaw (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) N).map
      (fun rows => fun i => (rows i).1) = iidSampleMeasure ν N := by
  haveI : IsProbabilityMeasure (iidSampleMeasure ν N) := by
    unfold iidSampleMeasure
    infer_instance
  calc
    _ = ((sourceIidJointLaw (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) N).map
        sourceGeneralDatasetSplit).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst sourceGeneralDatasetSplit.measurable]
      rfl
    _ = _ := by rw [source_general_iid_bayes_split, sourceGeneralBayesDatasetLaw, Measure.fst_compProd]

/-- The actual IID true-label expectation equals the posterior functional for
every measurable joint policy, by the proved equality of sampling laws and
the conditional label identity in SourceBayesAccuracy. -/
theorem source_general_trueAccuracy_eq_posterior
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y))
    (policy : (Fin N → Z) → Fin N → Fin K) (hpolicy : Measurable policy)
    (hN : 0 < N) :
    sourceGeneralTrueAccuracy ν κ hκ policy =
      measureExpectedDatasetAccuracy (iidSampleMeasure ν N)
        (fun sample i y => (κ (sample i) y).toReal) policy := by
  classical
  haveI : IsProbabilityMeasure (iidSampleMeasure ν N) := by
    unfold iidSampleMeasure
    infer_instance
  let f : ((Fin N → Z) × (Fin N → Fin K)) → ℝ := fun labeled =>
    AppliedModelingLib.Decision.datasetAccuracy labeled.2 (policy labeled.1)
  have hf : Measurable f := by
    change Measurable (fun labeled : (Fin N → Z) × (Fin N → Fin K) => datasetAccuracyScore
      (fun i y => if y = labeled.2 i then (1 : ℝ) else 0) (policy labeled.1))
    exact source_measurable_dataset_accuracy
      (fun (labeled : (Fin N → Z) × (Fin N → Fin K)) i y =>
        if y = labeled.2 i then (1 : ℝ) else 0)
      (fun labeled => policy labeled.1)
      (fun i y => Measurable.ite
        (measurableSet_eq_fun measurable_const ((measurable_pi_apply i).comp measurable_snd))
        measurable_const measurable_const) (hpolicy.comp measurable_fst)
  have hfInt : Integrable f (sourceGeneralBayesDatasetLaw (N := N) ν κ hκ) := by
    unfold sourceGeneralBayesDatasetLaw
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro labeled
    have hb := source_dataset_accuracy_mem_unitInterval
      (fun i y => if y = labeled.2 i then (1 : ℝ) else 0)
      (policy labeled.1) hN (fun i y => by dsimp; split_ifs <;> norm_num)
    change ‖datasetAccuracyScore _ _‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  change (∫ rows, f (sourceGeneralDatasetSplit rows)
    ∂sourceIidJointLaw (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) N) = _
  rw [← integral_map_equiv sourceGeneralDatasetSplit f, source_general_iid_bayes_split]
  rw [show sourceGeneralBayesDatasetLaw (N := N) ν κ hκ =
    iidSampleMeasure ν N ⊗ₘ sourceGeneralBayesDatasetKernel κ hκ from rfl]
  rw [Measure.integral_compProd hfInt]
  change (∫ sample, ∫ truth,
    AppliedModelingLib.Decision.datasetAccuracy truth (policy sample)
      ∂(AppliedModelingLib.pmfPi (fun i => κ (sample i))).toMeasure
      ∂iidSampleMeasure ν N) = _
  simp_rw [← AppliedModelingLib.pmfExp_eq_integral_toMeasure]
  exact source_measure_trueAccuracy_eq_expectedDatasetAccuracy (iidSampleMeasure ν N)
    (fun sample i => κ (sample i)) policy

/-- Observable fidelity has the same expectation under the original joint
dataset and its observable marginal. -/
theorem source_general_iid_fidelity_eq_observable
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y))
    (pref : (Fin N → Z) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (policy : (Fin N → Z) → Fin N → Fin K) (hpolicy : Measurable policy) :
    (∫ rows, datasetFidelity (pref (fun i => (rows i).1))
      (policy (fun i => (rows i).1)) ∂sourceIidJointLaw (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) N) =
      ∫ sample, datasetFidelity (pref sample) (policy sample) ∂iidSampleMeasure ν N := by
  have hf := source_measurable_dataset_fidelity pref policy hpref hpolicy
  have hobs : Measurable (fun rows : Fin N → Z × Fin K => fun i => (rows i).1) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply i).fst)
  rw [← source_general_iid_observable_marginal (N := N) ν κ hκ]
  exact (integral_map hobs.aemeasurable hf.aestronglyMeasurable).symm

/-- One actual measurable joint policy improves true-label expected accuracy
and fidelity jointly under the original arbitrary-observable Bayes IID law. -/
theorem source_theorem2iii_general_bayes_joint_improvement
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ} [NeZero K]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y))
    (rule argmaxRule : Z → Fin K)
    (hrule : Measurable rule)
    (hargmax : ∀ z, ProofBridge.isFirstArgmax (fun y => (κ z y).toReal) (argmaxRule z))
    (hdisagree : 0 < ν {z | rule z ≠ argmaxRule z})
    (aggregateArgmax : (Fin N → Z) → Fin K)
    (pref : (Fin N → Z) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq (fun sample i y => (κ (sample i) y).toReal)
      aggregateArgmax pref) (hN : 0 < N) :
    ∃ better : (Fin N → Z) → Fin N → Fin K, Measurable better ∧
      sourceGeneralTrueAccuracy (N := N) ν κ hκ (sampledDecision rule) ≤
        sourceGeneralTrueAccuracy ν κ hκ better ∧
      (∫ rows, datasetFidelity (pref (fun i => (rows i).1))
        (sampledDecision rule (fun i => (rows i).1))
        ∂sourceIidJointLaw (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) N) <
      ∫ rows, datasetFidelity (pref (fun i => (rows i).1)) (better (fun i => (rows i).1))
        ∂sourceIidJointLaw (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) N := by
  have hargmaxMeas := source_measurable_firstArgmax (fun z y => (κ z y).toReal)
    argmaxRule (fun y => (hκ y).ennreal_toReal) hargmax
  rcases source_exists_measurable_expected_joint_improvement ν (fun z y => (κ z y).toReal)
    rule argmaxRule (fun y => (hκ y).ennreal_toReal)
    (fun z y => ⟨ENNReal.toReal_nonneg, AppliedModelingLib.pmf_apply_toReal_le_one (κ z) y⟩)
    hrule hargmaxMeas hargmax hdisagree aggregateArgmax pref hpref hPNq hN with
    ⟨better, hbetter, hacc, hfid⟩
  have hold : Measurable (sampledDecision (N := N) rule) :=
    measurable_pi_lambda _ (fun i => hrule.comp (measurable_pi_apply i))
  refine ⟨better, hbetter, ?_, ?_⟩
  · rw [source_general_trueAccuracy_eq_posterior ν κ hκ _ hold hN,
      source_general_trueAccuracy_eq_posterior ν κ hκ _ hbetter hN]
    exact hacc
  · rw [source_general_iid_fidelity_eq_observable ν κ hκ pref hpref _ hold,
      source_general_iid_fidelity_eq_observable ν κ hκ pref hpref _ hbetter]
    exact hfid

/-- Expected fidelity under the same original IID joint row law as accuracy. -/
noncomputable def sourceGeneralDatasetFidelity
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ}
    (ν : Measure Z) (κ : Z → PMF (Fin K))
    (hκ : ∀ y, Measurable (fun z => κ z y))
    (pref : (Fin N → Z) → Fin K → ℝ)
    (policy : (Fin N → Z) → Fin N → Fin K) : ℝ :=
  ∫ rows, datasetFidelity (pref (fun i => (rows i).1)) (policy (fun i => (rows i).1))
    ∂sourceIidJointLaw (ν ⊗ₘ sourceGeneralBayesKernel κ hκ) N

/-- The general Bayes-law Theorem 2(iii) endpoints, using the single constructed
measurable joint improvement for both source objectives and all `γ < 1`. -/
theorem source_theorem2iii_general_bayes_endpoints
    {Z : Type*} [MeasurableSpace Z] {N K : ℕ} [NeZero K]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ : Z → PMF (Fin K)) (hκ : ∀ y, Measurable (fun z => κ z y))
    (rule argmaxRule : Z → Fin K)
    (hrule : Measurable rule)
    (hargmax : ∀ z, ProofBridge.isFirstArgmax (fun y => (κ z y).toReal) (argmaxRule z))
    (hdisagree : 0 < ν {z | rule z ≠ argmaxRule z})
    (aggregateArgmax : (Fin N → Z) → Fin K)
    (pref : (Fin N → Z) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq (fun sample i y => (κ (sample i) y).toReal)
      aggregateArgmax pref) (hN : 0 < N) :
    (¬ Pareto.ParetoOptimal (sourceGeneralTrueAccuracy (N := N) ν κ hκ)
      (sourceGeneralDatasetFidelity ν κ hκ pref) (sampledDecision rule)) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      ¬ ∀ other : (Fin N → Z) → Fin N → Fin K,
        Pareto.weightedObjective γ (sourceGeneralTrueAccuracy ν κ hκ)
          (sourceGeneralDatasetFidelity ν κ hκ pref) other ≤
        Pareto.weightedObjective γ (sourceGeneralTrueAccuracy ν κ hκ)
          (sourceGeneralDatasetFidelity ν κ hκ pref) (sampledDecision rule)) := by
  rcases source_theorem2iii_general_bayes_joint_improvement ν κ hκ rule argmaxRule
    hrule hargmax hdisagree aggregateArgmax pref hpref hPNq hN with
    ⟨better, _hbetter, hacc, hfid⟩
  constructor
  · exact Pareto.not_paretoOptimal_of_dominated (sourceGeneralTrueAccuracy ν κ hκ)
      (sourceGeneralDatasetFidelity ν κ hκ pref)
      (Pareto.paretoDominates_of_weakAccuracy_strictFidelity _ _ hacc hfid)
  · intro γ hγ hγlt hmax
    have hlt := Pareto.weightedObjective_lt_of_weakAccuracy_strictFidelity
      (sourceGeneralTrueAccuracy ν κ hκ) (sourceGeneralDatasetFidelity ν κ hκ pref)
      hγ hγlt hacc hfid
    exact (not_lt_of_ge (hmax better)) hlt

end DSWG24DiscretizationBias

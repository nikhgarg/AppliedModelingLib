import DSWG24DiscretizationBias.ProofBridge
import Mathlib.MeasureTheory.Integral.Pi

/-!+# General joint-law bias at the two uncertainty endpoints

No-information scores select the same class under the source's fixed tie
order. Perfect one-hot scores give correct argmax decisions almost everywhere
under the joint feature/label law. Neither argument restricts the feature
space to a finite PMF or imposes correctness on null Cartesian-product points.
-/

namespace DSWG24DiscretizationBias

open MeasureTheory

/-- No-information scores give one fixed-order argmax class on every feature value. -/
theorem source_noInformation_argmax_constant
    {X : Type*} {K : ℕ} (q : X → Fin K → ℝ) (prior : Fin K → ℝ)
    (rule : X → Fin K) (z : Fin K)
    (hnoInformation : ∀ x y, q x y = prior y)
    (hrule : ∀ x, ProofBridge.isFirstArgmax (q x) (rule x))
    (hz : ProofBridge.isFirstArgmax prior z) :
    rule = fun _ => z := by
  funext x
  apply ProofBridge.isFirstArgmax_unique (hrule x)
  simpa only [ProofBridge.isFirstArgmax, hnoInformation] using hz

/-- Theorem 1(i) for a general source joint distribution and its actual label prior. -/
theorem source_theorem1i_noInformation_bias
    {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (q : X → Fin K → ℝ) (rule : X → Fin K) (z y : Fin K)
    (hnoInformation : ∀ x a, q x a = ContinuousTheorem1.continuousJointPrior μ a)
    (hrule : ∀ x, ProofBridge.isFirstArgmax (q x) (rule x))
    (hz : ProofBridge.isFirstArgmax (ContinuousTheorem1.continuousJointPrior μ) z) :
    (ProofBridge.continuousJointPriorBias μ rule y =
      if z = y then 1 - ContinuousTheorem1.continuousJointPrior μ y
        else -ContinuousTheorem1.continuousJointPrior μ y) ∧
    (ProofBridge.continuousJointAggregateBias μ q rule y =
      if z = y then 1 - ContinuousTheorem1.continuousJointPrior μ y
        else -ContinuousTheorem1.continuousJointPrior μ y) := by
  classical
  have hconstant := source_noInformation_argmax_constant q
    (ContinuousTheorem1.continuousJointPrior μ) rule z hnoInformation hrule hz
  subst rule
  have haggregate : ProofBridge.continuousJointAggregatePosterior μ q y =
      ContinuousTheorem1.continuousJointPrior μ y := by
    unfold ProofBridge.continuousJointAggregatePosterior
    simp only [hnoInformation]
    simp
  unfold ProofBridge.continuousJointPriorBias ProofBridge.continuousJointAggregateBias
  rw [haggregate]
  by_cases hzy : z = y <;>
    simp [hzy, ContinuousTheorem1.continuousJointPrior]

/-- The source one-hot condition derives argmax correctness on almost every joint outcome. -/
theorem source_perfectClassifier_argmax_eq_truth_ae
    {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ : Measure (X × Fin K)) (q : X → Fin K → ℝ) (rule : X → Fin K)
    (hargmax : ProofBridge.isArgmaxRule q rule)
    (hperfect : ∀ᵐ xy ∂μ, ∀ a, q xy.1 a = if a = xy.2 then 1 else 0) :
    ∀ᵐ xy ∂μ, rule xy.1 = xy.2 := by
  filter_upwards [hperfect] with xy hxy
  by_contra hne
  have hle := hargmax xy.1 xy.2
  rw [hxy xy.2, hxy (rule xy.1)] at hle
  simp [hne] at hle
  norm_num at hle

/--
Theorem 1(ii) under the source joint law: almost-everywhere perfect posterior
scores imply zero bias for both prior and aggregate-posterior references.
-/
theorem source_theorem1ii_perfectClassifier_zeroBias
    {X : Type*} [MeasurableSpace X] {K : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (q : X → Fin K → ℝ) (rule : X → Fin K)
    (hargmax : ProofBridge.isArgmaxRule q rule)
    (hperfect : ∀ᵐ xy ∂μ, ∀ a, q xy.1 a = if a = xy.2 then 1 else 0)
    (y : Fin K) :
    ProofBridge.continuousJointPriorBias μ rule y = 0 ∧
      ProofBridge.continuousJointAggregateBias μ q rule y = 0 := by
  classical
  have htruth := source_perfectClassifier_argmax_eq_truth_ae μ q rule hargmax hperfect
  have hdecision : (∫ xy, (if rule xy.1 = y then (1 : ℝ) else 0) ∂μ) =
      ∫ xy, (if xy.2 = y then (1 : ℝ) else 0) ∂μ := by
    apply integral_congr_ae
    filter_upwards [htruth] with xy hxy
    rw [hxy]
  have hposterior : (∫ xy, q xy.1 y ∂μ) =
      ∫ xy, (if xy.2 = y then (1 : ℝ) else 0) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hperfect] with xy hxy
    rw [hxy y]
    by_cases hlabel : xy.2 = y <;> simp [hlabel, Ne.symm]
  unfold ProofBridge.continuousJointPriorBias ProofBridge.continuousJointAggregateBias
    ProofBridge.continuousJointAggregatePosterior
  rw [hdecision, hposterior]
  constructor <;> ring

/-- The source dataset law: N independent draws of the feature-label joint distribution. -/
noncomputable def sourceIidJointLaw
    {X : Type*} [MeasurableSpace X] {K : ℕ} (μ : Measure (X × Fin K)) (N : ℕ) :
    Measure (Fin N → X × Fin K) :=
  Measure.pi (fun _ : Fin N => μ)

instance sourceIidJointLaw_isProbabilityMeasure
    {X : Type*} [MeasurableSpace X] {K N : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sourceIidJointLaw μ N) := by
  unfold sourceIidJointLaw
  infer_instance

/-- Integrable statistics have the same expectation as their IID dataset average. -/
theorem source_integral_iid_sample_average
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (f : A → ℝ) (hf : Integrable f μ) :
    (∫ sample : Fin N → A, (∑ i : Fin N, f (sample i)) / (N : ℝ)
      ∂Measure.pi (fun _ : Fin N => μ)) = ∫ a, f a ∂μ := by
  have hrows : ∀ i : Fin N,
      Integrable (fun sample : Fin N → A => f (sample i)) (Measure.pi (fun _ : Fin N => μ)) :=
    fun _ => integrable_comp_eval hf
  rw [integral_div, integral_finset_sum Finset.univ (fun i _ => hrows i)]
  have hrowintegrals : ∀ i : Fin N,
      (∫ sample : Fin N → A, f (sample i) ∂Measure.pi (fun _ : Fin N => μ)) =
        ∫ a, f a ∂μ := fun _ => integral_comp_eval hf.aestronglyMeasurable
  simp only [hrowintegrals, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')

/-- Theorem 1(ii) for the actual source IID dataset and both reference distributions. -/
theorem source_theorem1ii_expectedDatasetBias_zero
    {X : Type*} [MeasurableSpace X] {K N : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (hN : 0 < N)
    (q : X → Fin K → ℝ) (rule : X → Fin K)
    (hargmax : ProofBridge.isArgmaxRule q rule)
    (hperfect : ∀ᵐ xy ∂μ, ∀ a, q xy.1 a = if a = xy.2 then 1 else 0)
    (y : Fin K) :
    (∫ sample, ProofBridge.bias (fun i : Fin N => rule (sample i).1)
      (ContinuousTheorem1.continuousJointPrior μ) y ∂sourceIidJointLaw μ N) = 0 ∧
    (∫ sample, ProofBridge.bias (fun i : Fin N => rule (sample i).1)
      (ProofBridge.aggregatePosterior (fun i : Fin N => q (sample i).1)) y
      ∂sourceIidJointLaw μ N) = 0 := by
  classical
  have htruth := source_perfectClassifier_argmax_eq_truth_ae μ q rule hargmax hperfect
  have hsampleTruth : ∀ᵐ sample ∂sourceIidJointLaw μ N,
      ∀ i : Fin N, rule (sample i).1 = (sample i).2 := by
    exact ae_all_iff.mpr (fun i =>
      (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae htruth)
  have hsamplePerfect : ∀ᵐ sample ∂sourceIidJointLaw μ N,
      ∀ i : Fin N, ∀ a, q (sample i).1 a = if a = (sample i).2 then 1 else 0 := by
    exact ae_all_iff.mpr (fun i =>
      (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae hperfect)
  let truthShare := fun sample : Fin N → X × Fin K =>
    ProofBridge.marginalLabelShare (fun i => (sample i).2) y
  let decisionShare := fun sample : Fin N → X × Fin K =>
    ProofBridge.marginalLabelShare (fun i => rule (sample i).1) y
  let posteriorShare := fun sample : Fin N → X × Fin K =>
    ProofBridge.aggregatePosterior (fun i => q (sample i).1) y
  have hdecision_eq : decisionShare =ᵐ[sourceIidJointLaw μ N] truthShare := by
    filter_upwards [hsampleTruth] with sample hsample
    dsimp [decisionShare, truthShare, ProofBridge.marginalLabelShare]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by simp only [hsample i])
  have hposterior_eq : posteriorShare =ᵐ[sourceIidJointLaw μ N] truthShare := by
    filter_upwards [hsamplePerfect] with sample hsample
    dsimp [posteriorShare, truthShare, ProofBridge.aggregatePosterior, ProofBridge.marginalLabelShare]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hsample i y]
    by_cases hlabel : (sample i).2 = y <;> simp [hlabel, Ne.symm]
  have hlabel_integrable : Integrable
      (fun xy : X × Fin K => if xy.2 = y then (1 : ℝ) else 0) μ := by
    have hset : MeasurableSet {xy : X × Fin K | xy.2 = y} :=
      measurable_snd (measurableSet_singleton y)
    have hindicator : Integrable
        ({xy : X × Fin K | xy.2 = y}.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hset
    convert hindicator using 1
    funext xy
    simp [Set.indicator]
  have htruth_integrable : Integrable truthShare (sourceIidJointLaw μ N) := by
    dsimp [truthShare, ProofBridge.marginalLabelShare, sourceIidJointLaw]
    exact (integrable_finset_sum Finset.univ (fun i _ =>
      integrable_comp_eval (μ := fun _ : Fin N => μ) (i := i) hlabel_integrable)).div_const _
  have htruth_integral : (∫ sample, truthShare sample ∂sourceIidJointLaw μ N) =
      ContinuousTheorem1.continuousJointPrior μ y :=
    source_integral_iid_sample_average μ hN _ hlabel_integrable
  have hdecision_integrable := htruth_integrable.congr hdecision_eq.symm
  have hposterior_integrable := htruth_integrable.congr hposterior_eq.symm
  have hdecision_integral := (integral_congr_ae hdecision_eq).trans htruth_integral
  have hposterior_integral := (integral_congr_ae hposterior_eq).trans htruth_integral
  change (∫ sample, decisionShare sample - ContinuousTheorem1.continuousJointPrior μ y
    ∂sourceIidJointLaw μ N) = 0 ∧
    (∫ sample, decisionShare sample - posteriorShare sample ∂sourceIidJointLaw μ N) = 0
  constructor
  · rw [integral_sub hdecision_integrable (integrable_const _), hdecision_integral]
    simp [sourceIidJointLaw]
  · rw [integral_sub hdecision_integrable hposterior_integrable,
      hdecision_integral, hposterior_integral]
    ring

/-- Theorem 1(i) for the source IID dataset bias, with the fixed source tie order. -/
theorem source_theorem1i_expectedDatasetBias
    {X : Type*} [MeasurableSpace X] {K N : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (hN : 0 < N)
    (q : X → Fin K → ℝ) (rule : X → Fin K) (z y : Fin K)
    (hnoInformation : ∀ x a, q x a = ContinuousTheorem1.continuousJointPrior μ a)
    (hrule : ∀ x, ProofBridge.isFirstArgmax (q x) (rule x))
    (hz : ProofBridge.isFirstArgmax (ContinuousTheorem1.continuousJointPrior μ) z) :
    (∫ sample, ProofBridge.bias (fun i : Fin N => rule (sample i).1)
      (ContinuousTheorem1.continuousJointPrior μ) y ∂sourceIidJointLaw μ N) =
      (if z = y then 1 - ContinuousTheorem1.continuousJointPrior μ y
        else -ContinuousTheorem1.continuousJointPrior μ y) ∧
    (∫ sample, ProofBridge.bias (fun i : Fin N => rule (sample i).1)
      (ProofBridge.aggregatePosterior (fun i : Fin N => q (sample i).1)) y
      ∂sourceIidJointLaw μ N) =
      (if z = y then 1 - ContinuousTheorem1.continuousJointPrior μ y
        else -ContinuousTheorem1.continuousJointPrior μ y) := by
  classical
  have hconstant := source_noInformation_argmax_constant q
    (ContinuousTheorem1.continuousJointPrior μ) rule z hnoInformation hrule hz
  subst rule
  have hshare : ProofBridge.marginalLabelShare (fun _ : Fin N => z) y =
      if z = y then 1 else 0 := by
    unfold ProofBridge.marginalLabelShare
    by_cases hzy : z = y <;> simp [hzy, Nat.cast_ne_zero.mpr hN.ne']
  have haggregate : ∀ sample : Fin N → X × Fin K,
      ProofBridge.aggregatePosterior (fun i => q (sample i).1) y =
        ContinuousTheorem1.continuousJointPrior μ y := by
    intro sample
    unfold ProofBridge.aggregatePosterior
    simp only [hnoInformation, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  have hpriorPoint : ∀ sample : Fin N → X × Fin K,
      ProofBridge.bias (fun i : Fin N => (fun _ : X => z) (sample i).1)
        (ContinuousTheorem1.continuousJointPrior μ) y =
        if z = y then 1 - ContinuousTheorem1.continuousJointPrior μ y
          else -ContinuousTheorem1.continuousJointPrior μ y := by
    intro sample
    unfold ProofBridge.bias
    rw [hshare]
    by_cases hzy : z = y <;> simp [hzy]
  have haggregatePoint : ∀ sample : Fin N → X × Fin K,
      ProofBridge.bias (fun i : Fin N => (fun _ : X => z) (sample i).1)
        (ProofBridge.aggregatePosterior (fun i : Fin N => q (sample i).1)) y =
        if z = y then 1 - ContinuousTheorem1.continuousJointPrior μ y
          else -ContinuousTheorem1.continuousJointPrior μ y := by
    intro sample
    unfold ProofBridge.bias
    rw [hshare, haggregate sample]
    by_cases hzy : z = y <;> simp [hzy]
  constructor
  · exact (integral_congr_ae (Filter.Eventually.of_forall hpriorPoint)).trans (by simp)
  · exact (integral_congr_ae (Filter.Eventually.of_forall haggregatePoint)).trans (by simp)

end DSWG24DiscretizationBias

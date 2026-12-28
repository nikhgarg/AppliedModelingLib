import DSWG24DiscretizationBias.ProofBridge
import AppliedModelingLib.Foundations.Probability.IndependentProduct

/-!
# True-label accuracy under Bayes sampling

The source draws labels conditionally on the observed features. A conditional
label PMF gives the Bayes posterior; drawing the labels independently at the
sampled rows realizes the source's IID labeled dataset. The expected 0–1
accuracy of every dataset policy is its expected posterior score. In particular,
this identity applies to policies which jointly postprocess all sampled rows.
-/

namespace DSWG24DiscretizationBias

open scoped BigOperators
open AppliedModelingLib

/-- The expected correctness of one row equals its conditional label probability. -/
theorem source_expected_row_correctness {K : ℕ}
    (κ : PMF (Fin K)) (decision : Fin K) :
    pmfExp κ (fun truth => if decision = truth then (1 : ℝ) else 0) =
      (κ decision).toReal := by
  classical
  unfold pmfExp
  rw [Finset.sum_eq_single decision]
  · simp
  · intro truth _ hne
    simp [Ne.symm hne]
  · simp

/-- Conditional independent label draws give the posterior-score dataset average. -/
theorem source_expected_dataset_correctness {N K : ℕ}
    (κ : Fin N → PMF (Fin K)) (decision : Fin N → Fin K) :
    pmfExp (pmfPi κ) (fun truth => Decision.datasetAccuracy truth decision) =
      Theorem2iii.datasetAccuracyScore (fun i y => (κ i y).toReal) decision := by
  classical
  simp only [Decision.datasetAccuracy, Theorem2iii.datasetAccuracyScore,
    Decision.averageScore, pmfExp, ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change pmfExp (pmfPi κ) (fun truth => if decision i = truth i then (1 : ℝ) else 0) = _
  exact (pmfExp_pmfPi_eval_eq κ i
    (fun truth => if decision i = truth then (1 : ℝ) else 0)).trans
      (source_expected_row_correctness (κ i) (decision i))

/-- Sample an observed dataset, then its conditionally independent true labels. -/
noncomputable def sourceLabeledDatasetLaw
    {Sample : Type*} [Fintype Sample] [DecidableEq Sample] {N K : ℕ}
    (sampleLaw : PMF Sample) (κ : Sample → Fin N → PMF (Fin K)) :
    PMF (Sample × (Fin N → Fin K)) :=
  sampleLaw.bind fun sample => (pmfPi (κ sample)).map fun truth => (sample, truth)

/-- Equation (2) under actual label sampling equals the posterior functional
used by the optimization proofs, for every joint or independent policy. -/
theorem source_trueAccuracy_eq_expectedDatasetAccuracy
    {Sample : Type*} [Fintype Sample] [DecidableEq Sample] {N K : ℕ}
    (sampleLaw : PMF Sample) (κ : Sample → Fin N → PMF (Fin K))
    (policy : Sample → Fin N → Fin K) :
    pmfExp (sourceLabeledDatasetLaw sampleLaw κ)
        (fun labeled => Decision.datasetAccuracy labeled.2 (policy labeled.1)) =
      Theorem2iii.expectedDatasetAccuracy sampleLaw
        (fun sample i y => (κ sample i y).toReal) policy := by
  classical
  rw [sourceLabeledDatasetLaw, pmfExp_bind]
  simp_rw [pmfExp_map]
  simp_rw [source_expected_dataset_correctness]
  rfl

/-- The joint mass of a conditional draw is its marginal times conditional mass. -/
theorem source_bind_pair_apply
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (μ : PMF A) (κ : A → PMF B) (a : A) (b : B) :
    (μ.bind (fun x => (κ x).map (fun y => (x, y)))) (a, b) = μ a * κ a b := by
  classical
  have hmap (x : A) :
      ((κ x).map (fun y => (x, y))) (a, b) = if x = a then κ x b else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    by_cases hxa : x = a
    · subst x
      simp
    · simp [hxa, Ne.symm hxa]
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hmap]
  simp

/-- The source's feature/randomness atom followed by its Bayes label draw. -/
noncomputable def sourceJointRowLaw
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {K : ℕ}
    (ν : PMF Z) (feature : Z → X) (κ : X → PMF (Fin K)) : PMF (Z × Fin K) :=
  ν.bind fun z => (κ (feature z)).map fun y => (z, y)

/-- Separate the observed atoms and labels of an IID labeled dataset. -/
def sourceDatasetSplit {Z : Type*} {N K : ℕ} :
    (Fin N → Z × Fin K) ≃ (Fin N → Z) × (Fin N → Fin K) where
  toFun rows := (fun i => (rows i).1, fun i => (rows i).2)
  invFun split := fun i => (split.1 i, split.2 i)
  left_inv rows := by funext i; exact Prod.eta (rows i)
  right_inv split := by cases split; rfl

theorem source_map_equiv_apply
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (μ : PMF A) (e : A ≃ B) (b : B) : (μ.map e) b = μ (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ hne
    have hba : b ≠ e a := by
      intro h
      apply hne
      exact (e.symm_apply_eq.mpr h).symm
    simp [hba]
  · simp

/-- IID joint draws equal IID observed atoms followed by conditional label draws. -/
theorem source_iidJointLaw_split
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {N K : ℕ}
    (ν : PMF Z) (feature : Z → X) (κ : X → PMF (Fin K)) :
    (Theorem2iii.iidSamplePMF (sourceJointRowLaw ν feature κ) N).map
        sourceDatasetSplit =
      sourceLabeledDatasetLaw (Theorem2iii.iidSamplePMF ν N)
        (fun sample i => κ (feature (sample i))) := by
  classical
  apply PMF.ext
  rintro ⟨sample, truth⟩
  rw [source_map_equiv_apply]
  simp only [sourceLabeledDatasetLaw, source_bind_pair_apply,
    Theorem2iii.iidSamplePMF, PMF.ofFintype_apply, pmfPi_apply]
  simp only [sourceJointRowLaw, sourceDatasetSplit, Equiv.coe_fn_symm_mk,
    source_bind_pair_apply]
  rw [Finset.prod_mul_distrib]

/-- True-label accuracy for the actual IID joint sampling law is exactly the
posterior functional, without a separate row-accuracy identity assumption. -/
theorem source_iid_trueAccuracy_eq_expectedDatasetAccuracy
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {N K : ℕ}
    (ν : PMF Z) (feature : Z → X) (κ : X → PMF (Fin K))
    (policy : (Fin N → Z) → Fin N → Fin K) :
    pmfExp (Theorem2iii.iidSamplePMF (sourceJointRowLaw ν feature κ) N)
        (fun rows => Decision.datasetAccuracy (fun i => (rows i).2)
          (policy (fun i => (rows i).1))) =
      Theorem2iii.expectedDatasetAccuracy (Theorem2iii.iidSamplePMF ν N)
        (fun sample i y => (κ (feature (sample i)) y).toReal) policy := by
  have h := source_trueAccuracy_eq_expectedDatasetAccuracy
    (Theorem2iii.iidSamplePMF ν N) (fun sample i => κ (feature (sample i))) policy
  rw [← source_iidJointLaw_split ν feature κ, pmfExp_map] at h
  exact h

/-- Bayes conditional masses identify the constructed row law with a given joint law. -/
theorem sourceJointRowLaw_eq_of_bayesFactorization
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {K : ℕ}
    (μ : PMF (Z × Fin K)) (ν : PMF Z) (feature : Z → X)
    (κ : X → PMF (Fin K))
    (hBayes : ∀ z y, μ (z, y) = ν z * κ (feature z) y) :
    sourceJointRowLaw ν feature κ = μ := by
  apply PMF.ext
  rintro ⟨z, y⟩
  rw [sourceJointRowLaw, source_bind_pair_apply, hBayes]

/-- Source expected accuracy: actual IID feature/randomness and true-label draws. -/
noncomputable def sourceIidExpectedAccuracy
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {N K : ℕ}
    (ν : PMF Z) (feature : Z → X) (κ : X → PMF (Fin K))
    (policy : (Fin N → Z) → Fin N → Fin K) : ℝ :=
  pmfExp (Theorem2iii.iidSamplePMF (sourceJointRowLaw ν feature κ) N)
    (fun rows => Decision.datasetAccuracy (fun i => (rows i).2)
      (policy (fun i => (rows i).1)))

/-- The finite randomized Theorem 2(iii) conclusions for the source's true-label
accuracy, obtained by the actual sampling identity rather than assuming it. -/
theorem source_theorem2iii_bayes_augmented_endpoints
    {Z X : Type*} [Fintype Z] [DecidableEq Z] {N K : ℕ}
    (ν : PMF Z) (feature : Z → X) (κ : X → PMF (Fin K))
    (rule : Z → Fin K) (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax
      (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < pmfProb ν (fun z => rule z ≠ argmaxRule (feature z)))
    (aggregateArgmax : (Fin N → X) → Fin K)
    (prefAt : (Fin N → X) → Fin K → ℝ)
    (hPNq : ProofBridge.sourcePNq
      (fun sample i y => (κ (sample i) y).toReal) aggregateArgmax prefAt)
    {γ : ℝ} (hγnonneg : 0 ≤ γ) (hγlt : γ < 1) (hNpos : 0 < N) :
    (¬ Pareto.ParetoOptimal
      (sourceIidExpectedAccuracy ν feature κ)
      (Theorem2iii.expectedDatasetFidelityAt (Theorem2iii.iidSamplePMF ν N)
        (fun sample => prefAt (fun i => feature (sample i))))
      (fun sample => Theorem2iii.sampledDecision rule sample)) ∧
    (¬ ∀ other : (Fin N → Z) → Fin N → Fin K,
      Pareto.weightedObjective γ
        (sourceIidExpectedAccuracy ν feature κ)
        (Theorem2iii.expectedDatasetFidelityAt (Theorem2iii.iidSamplePMF ν N)
          (fun sample => prefAt (fun i => feature (sample i)))) other ≤
      Pareto.weightedObjective γ
        (sourceIidExpectedAccuracy ν feature κ)
        (Theorem2iii.expectedDatasetFidelityAt (Theorem2iii.iidSamplePMF ν N)
          (fun sample => prefAt (fun i => feature (sample i))))
        (fun sample => Theorem2iii.sampledDecision rule sample)) := by
  have hAccuracy : sourceIidExpectedAccuracy ν feature κ =
      Theorem2iii.expectedDatasetAccuracy (Theorem2iii.iidSamplePMF ν N)
        (fun sample => Theorem2iii.sampledPosterior
          (fun z y => (κ (feature z) y).toReal) sample) := by
    funext policy
    exact source_iid_trueAccuracy_eq_expectedDatasetAccuracy ν feature κ policy
  rw [hAccuracy]
  exact ProofBridge.theorem2iii_source_randomized_augmented_endpoints ν feature
    (fun x y => (κ x y).toReal) rule argmaxRule hargmax hdisagree
    aggregateArgmax prefAt hPNq hγnonneg hγlt hNpos

/-- With arbitrary observed sample spaces, conditional label sampling gives the
same integral identity. This does not assert the missing general-domain
Pareto switch construction. -/
theorem source_measure_trueAccuracy_eq_expectedDatasetAccuracy
    {Sample : Type*} [MeasurableSpace Sample] {N K : ℕ}
    (sampleLaw : MeasureTheory.Measure Sample)
    (κ : Sample → Fin N → PMF (Fin K)) (policy : Sample → Fin N → Fin K) :
    (∫ sample, pmfExp (pmfPi (κ sample))
      (fun truth => Decision.datasetAccuracy truth (policy sample)) ∂sampleLaw) =
      Theorem2iii.measureExpectedDatasetAccuracy sampleLaw
        (fun sample i y => (κ sample i y).toReal) policy := by
  unfold Theorem2iii.measureExpectedDatasetAccuracy
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall
    (fun sample => source_expected_dataset_correctness (κ sample) (policy sample))

end DSWG24DiscretizationBias

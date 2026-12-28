import DSWG24DiscretizationBias.SourceWeightedOptimizerCore
import DSWG24DiscretizationBias.SourceJointPolicyObjectives

/-!
# Weighted optimization under the original feature and true-label laws

The decision policy observes only the posterior dataset and supplied reference.
Its coordinates may be arbitrarily correlated. Finite posterior expectation
and integration identify the original weighted objective with a pointwise
finite score. Global optimality is exactly almost-sure support on the maximizing
decision vectors. This characterization also applies to tied posterior scores.
-/

namespace DSWG24DiscretizationBias.SourceWeightedOptimizerCharacterization

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal
open Theorem2iii SourcePolicyAdmissibility SourceJointPolicyObjectives

variable {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]

abbrev Input (N K : ℕ) := (Fin N → Posterior K) × (Fin K → ℝ)

/-- The policy's observable contains posterior probabilities, not true labels. -/
noncomputable def observe (κ : X → PMF (Fin K))
    (pref : (Fin N → X) → Fin K → ℝ) (sample : Fin N → X) : Input N K :=
  ((fun i => posteriorOfPMF (κ (sample i))), pref sample)

theorem measurable_observe (κ : X → PMF (Fin K))
    (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y)) :
    Measurable (observe κ pref) :=
  (measurable_pi_lambda _ (fun i =>
    (measurable_posteriorOfPMF κ hκ).comp (measurable_pi_apply i))).prodMk
      (measurable_pi_lambda _ hpref)

/-- Conditional expected correctness under the actual posterior label PMFs. -/
noncomputable def accuracyScore (u : Input N K) (a : Decision N K) : ℝ :=
  datasetAccuracyScore (fun i y => (u.1 i).1 y) a

/-- Negative total absolute deviation from the supplied reference. -/
noncomputable def fidelityScore (u : Input N K) (a : Decision N K) : ℝ :=
  datasetFidelity u.2 a

/-- The primitive finite weighted program for one observed dataset. -/
noncomputable def weightedScore (γ : ℝ) (u : Input N K) (a : Decision N K) : ℝ :=
  γ * accuracyScore u a + (1 - γ) * fidelityScore u a

/-- A competing decision is no better precisely when its weighted fidelity
gain is bounded by the weighted posterior-accuracy loss. -/
theorem weightedScore_le_iff_tradeoff (γ : ℝ) (u : Input N K)
    (a b : Decision N K) :
    weightedScore γ u b ≤ weightedScore γ u a ↔
      (1 - γ) * (fidelityScore u b - fidelityScore u a) ≤
        γ * (accuracyScore u a - accuracyScore u b) := by
  unfold weightedScore
  constructor <;> intro h <;> nlinarith

theorem measurable_accuracyScore (a : Decision N K) :
    Measurable (fun u : Input N K => accuracyScore u a) := by
  apply source_measurable_dataset_accuracy _ (fun _ => a) _ measurable_const
  intro i y
  exact (measurable_pi_apply y).comp (measurable_subtype_coe.comp
    ((measurable_pi_apply i).comp measurable_fst))

theorem measurable_fidelityScore (a : Decision N K) :
    Measurable (fun u : Input N K => fidelityScore u a) :=
  source_measurable_dataset_fidelity _ (fun _ => a)
    (fun y => (measurable_pi_apply y).comp measurable_snd) measurable_const

theorem measurable_weightedScore (γ : ℝ) (a : Decision N K) :
    Measurable (fun u : Input N K => weightedScore γ u a) :=
  ((measurable_accuracyScore a).const_mul γ).add
    ((measurable_fidelityScore a).const_mul (1 - γ))

/-- Posterior normalization supplies the accuracy bound; it is not an extra
regularity condition on the source population. -/
theorem accuracyScore_norm_le (u : Input N K) (a : Decision N K) (hN : 0 < N) :
    ‖accuracyScore u a‖ ≤ 1 := by
  have hcoords : ∀ i y, 0 ≤ (u.1 i).1 y ∧ (u.1 i).1 y ≤ 1 := by
    intro i y
    refine ⟨(u.1 i).2.1 y, ?_⟩
    calc
      (u.1 i).1 y ≤ ∑ z, (u.1 i).1 z :=
        Finset.single_le_sum (fun z _ => (u.1 i).2.1 z) (Finset.mem_univ y)
      _ = 1 := (u.1 i).2.2
  have hb := source_dataset_accuracy_mem_unitInterval _ a hN hcoords
  change ‖datasetAccuracyScore (fun i y => (u.1 i).1 y) a‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

/-- Only actual source references need be simplex-valued. No artificial bound
is imposed on reference vectors outside the source observable's image. -/
theorem fidelityScore_observe_norm_le (κ : X → PMF (Fin K))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hN : 0 < N) (sample : Fin N → X) (a : Decision N K) :
    ‖fidelityScore (observe κ pref sample) a‖ ≤ 2 * (K : ℝ) :=
  source_dataset_fidelity_norm_le (pref sample) a hN (hprefSimplex sample)

theorem weightedScore_observe_norm_le (κ : X → PMF (Fin K))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hN : 0 < N) (γ : ℝ) (sample : Fin N → X) (a : Decision N K) :
    ‖weightedScore γ (observe κ pref sample) a‖ ≤
      ‖γ‖ + ‖1 - γ‖ * (2 * (K : ℝ)) := by
  unfold weightedScore
  calc
    _ ≤ ‖γ * accuracyScore (observe κ pref sample) a‖ +
        ‖(1 - γ) * fidelityScore (observe κ pref sample) a‖ := norm_add_le _ _
    _ = ‖γ‖ * ‖accuracyScore (observe κ pref sample) a‖ +
        ‖1 - γ‖ * ‖fidelityScore (observe κ pref sample) a‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ ‖γ‖ * 1 + ‖1 - γ‖ * (2 * (K : ℝ)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (accuracyScore_norm_le _ a hN) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left
          (fidelityScore_observe_norm_le κ pref hprefSimplex hN sample a)
          (norm_nonneg _))
    _ = _ := by ring

/-- Expected primitive score is the source's true-label weighted objective.
Both integrability obligations follow from source probability bounds. -/
theorem expectedScore_eq_source_objective (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hN : 0 < N) (γ : ℝ) (joint : Input N K → PMF (Decision N K))
    (hjoint : ∀ a, Measurable (fun u => joint u a)) :
    WeightedOptimizer.expectedScore (iidSampleMeasure μ N) (observe κ pref)
        (weightedScore γ) joint =
      Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
        (evaluatePolicy κ pref joint) := by
  haveI : IsProbabilityMeasure (iidSampleMeasure μ N) := by
    unfold iidSampleMeasure
    infer_instance
  have hobs := measurable_observe κ hκ pref hpref
  have hacc := WeightedOptimizer.integrable_expectedScore_integrand
    (iidSampleMeasure μ N) (observe κ pref) hobs accuracyScore measurable_accuracyScore
    joint hjoint 1 (fun sample a => accuracyScore_norm_le _ a hN)
  have hfid := WeightedOptimizer.integrable_expectedScore_integrand
    (iidSampleMeasure μ N) (observe κ pref) hobs fidelityScore measurable_fidelityScore
    joint hjoint (2 * (K : ℝ))
    (fidelityScore_observe_norm_le κ pref hprefSimplex hN)
  unfold WeightedOptimizer.expectedScore Pareto.weightedObjective weightedScore
  simp_rw [AppliedModelingLib.pmfExp_add, AppliedModelingLib.pmfExp_const_mul]
  rw [integral_add (hacc.const_mul γ) (hfid.const_mul (1 - γ)),
    integral_const_mul, integral_const_mul, true_accuracy_eq_posterior]
  rfl

/-- A joint policy maximizes the actual source objective exactly when almost
every dataset assigns positive mass only to primitive-score maximizers.
The source range `0 < γ ≤ 1` is included; the algebraic characterization itself
holds for all real weights, including the separate endpoint extension `γ = 0`.
No independence among joint-policy decisions is assumed. -/
theorem weighted_maximal_iff_support (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hN : 0 < N) (γ : ℝ) (joint : Input N K → PMF (Decision N K))
    (hjoint : ∀ a, Measurable (fun u => joint u a)) :
    (∀ other : Input N K → PMF (Decision N K),
      (∀ a, Measurable (fun u => other u a)) →
      Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (evaluatePolicy κ pref other) ≤
        Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (evaluatePolicy κ pref joint)) ↔
    ∀ᵐ sample ∂iidSampleMeasure μ N, ∀ a,
      evaluatePolicy κ pref joint sample a ≠ 0 → ∀ b,
      weightedScore γ (observe κ pref sample) b ≤
        weightedScore γ (observe κ pref sample) a := by
  haveI : IsProbabilityMeasure (iidSampleMeasure μ N) := by
    unfold iidSampleMeasure
    infer_instance
  have hbridge := expectedScore_eq_source_objective μ κ hκ pref hpref hprefSimplex hN γ
  have hid :
      (∀ other : Input N K → PMF (Decision N K),
        (∀ a, Measurable (fun u => other u a)) →
        Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
            (evaluatePolicy κ pref other) ≤
          Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
            (evaluatePolicy κ pref joint)) ↔
      WeightedOptimizer.IsMaximizer (iidSampleMeasure μ N) (observe κ pref)
        (weightedScore γ) joint := by
    constructor
    · intro hmax other hother
      rw [hbridge other hother, hbridge joint hjoint]
      exact hmax other hother
    · intro hmax other hother
      rw [← hbridge other hother, ← hbridge joint hjoint]
      exact hmax other hother
  exact hid.trans (WeightedOptimizer.isMaximizer_iff_support
    (iidSampleMeasure μ N) (observe κ pref) (measurable_observe κ hκ pref hpref)
    (weightedScore γ) (measurable_weightedScore γ) joint hjoint
    (‖γ‖ + ‖1 - γ‖ * (2 * (K : ℝ)))
    (weightedScore_observe_norm_le κ pref hprefSimplex hN γ))

/-- Accuracy-only maximizers may randomize over tied posterior optima; they
need not agree with one chosen tie-breaking rule. -/
theorem accuracy_maximal_iff_support (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hN : 0 < N) (joint : Input N K → PMF (Decision N K))
    (hjoint : ∀ a, Measurable (fun u => joint u a)) :
    (∀ other : Input N K → PMF (Decision N K),
      (∀ a, Measurable (fun u => other u a)) →
      trueAccuracy μ κ (evaluatePolicy κ pref other) ≤
        trueAccuracy μ κ (evaluatePolicy κ pref joint)) ↔
    ∀ᵐ sample ∂iidSampleMeasure μ N, ∀ a,
      evaluatePolicy κ pref joint sample a ≠ 0 → ∀ b,
      accuracyScore (observe κ pref sample) b ≤
        accuracyScore (observe κ pref sample) a := by
  simpa only [Pareto.weightedObjective, weightedScore, one_mul, sub_self,
    zero_mul, add_zero] using
    weighted_maximal_iff_support μ κ hκ pref hpref hprefSimplex hN 1 joint hjoint

/-- At weight one, a measurable rowwise Bayes argmax maximizes the actual
source true-label accuracy against every measurable, potentially correlated
joint policy.  The statement deliberately has no reference-distribution
parameter: fidelity drops out of the `γ = 1` objective. -/
theorem source_independent_argmax_accuracy_maximal
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (hN : 0 < N) (row : Posterior K → Fin K) (hrow : Measurable row)
    (hargmax : ∀ (q : Posterior K) (b : Fin K), q.1 b ≤ q.1 (row q)) :
    ∀ other : (Fin N → Posterior K) → PMF (Decision N K),
      (∀ a, Measurable (fun q => other q a)) →
      trueAccuracy μ κ (fun sample =>
        other (fun i => posteriorOfPMF (κ (sample i)))) ≤
        trueAccuracy μ κ (independentPolicy (N := N) κ (fun q => PMF.pure (row q))) := by
  classical
  intro other hother
  letI : IsProbabilityMeasure (iidSampleMeasure μ N) := by
    unfold iidSampleMeasure
    infer_instance
  let observeAccuracy : (Fin N → X) → Fin N → Posterior K :=
    fun sample i => posteriorOfPMF (κ (sample i))
  let score : (Fin N → Posterior K) → Decision N K → ℝ :=
    fun q a => datasetAccuracyScore (fun i y => (q i).1 y) a
  let opt : (Fin N → Posterior K) → Decision N K := fun q i => row (q i)
  let base : (Fin N → Posterior K) → PMF (Decision N K) :=
    fun q => PMF.pure (opt q)
  have hobserve : Measurable observeAccuracy :=
    measurable_pi_lambda _ (fun i =>
      (measurable_posteriorOfPMF κ hκ).comp (measurable_pi_apply i))
  have hscore : ∀ a, Measurable (fun q => score q a) := by
    intro a
    apply source_measurable_dataset_accuracy _ (fun _ => a) _ measurable_const
    intro i y
    exact (measurable_pi_apply y).comp
      (measurable_subtype_coe.comp (measurable_pi_apply i))
  have hopt : Measurable opt :=
    measurable_pi_lambda _ (fun i => hrow.comp (measurable_pi_apply i))
  have hbase : ∀ a, Measurable (fun q => base q a) := by
    intro a
    have hfun : (fun q => base q a) =
        fun q => if a = opt q then (1 : ℝ≥0∞) else 0 := by
      funext q
      simp [base, PMF.pure_apply]
    rw [hfun]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hopt)
      measurable_const measurable_const
  have hbound : ∀ sample a, ‖score (observeAccuracy sample) a‖ ≤ 1 := by
    intro sample a
    change ‖datasetAccuracyScore (fun i y => (κ (sample i) y).toReal) a‖ ≤ 1
    have hb := source_dataset_accuracy_mem_unitInterval
      (fun i y => (κ (sample i) y).toReal) a hN (fun i y =>
        ⟨ENNReal.toReal_nonneg, AppliedModelingLib.pmf_apply_toReal_le_one (κ (sample i)) y⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hotherInt := WeightedOptimizer.integrable_expectedScore_integrand
    (iidSampleMeasure μ N) observeAccuracy hobserve score hscore other hother 1 hbound
  have hbaseInt := WeightedOptimizer.integrable_expectedScore_integrand
    (iidSampleMeasure μ N) observeAccuracy hobserve score hscore base hbase 1 hbound
  have hbaseEq (sample : Fin N → X) :
      independentPolicy (N := N) κ (fun q => PMF.pure (row q)) sample =
        base (observeAccuracy sample) := by
    unfold independentPolicy base observeAccuracy opt
    ext a
    simp only [oldDecisionLaw, AppliedModelingLib.pmfPi_apply, PMF.pure_apply]
    by_cases ha : a = fun i => row (posteriorOfPMF (κ (sample i)))
    · subst a
      simp
    · have hdiff : ∃ i, a i ≠ row (posteriorOfPMF (κ (sample i))) := by
        by_contra h
        apply ha
        funext i
        exact not_not.mp (not_exists.mp h i)
      obtain ⟨i, hi⟩ := hdiff
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp [ha]
      · simp [hi]
  rw [true_accuracy_eq_posterior, true_accuracy_eq_posterior]
  change (∫ sample, AppliedModelingLib.pmfExp (other (observeAccuracy sample))
      (score (observeAccuracy sample)) ∂iidSampleMeasure μ N) ≤
    ∫ sample, AppliedModelingLib.pmfExp
      (independentPolicy (N := N) κ (fun q => PMF.pure (row q)) sample)
      (score (observeAccuracy sample)) ∂iidSampleMeasure μ N
  simp_rw [hbaseEq]
  apply integral_mono_ae hotherInt hbaseInt
  filter_upwards with sample
  change AppliedModelingLib.pmfExp (other (observeAccuracy sample))
      (score (observeAccuracy sample)) ≤
    AppliedModelingLib.pmfExp (base (observeAccuracy sample))
      (score (observeAccuracy sample))
  rw [show base (observeAccuracy sample) = PMF.pure (opt (observeAccuracy sample)) by rfl,
    AppliedModelingLib.pmfExp_pure]
  apply AppliedModelingLib.pmfExp_le_of_forall_le
  intro a
  change datasetAccuracyScore (fun i y => (observeAccuracy sample i).1 y) a ≤
    datasetAccuracyScore (fun i y => (observeAccuracy sample i).1 y) (opt (observeAccuracy sample))
  apply AppliedModelingLib.Decision.averageScore_le_of_isPointwiseMax
  intro i y
  exact hargmax (observeAccuracy sample i) y

/-- An independent row rule is an observable-input kernel that ignores the
reference and draws each decision independently from its posterior row. -/
noncomputable def independentKernel (row : Posterior K → PMF (Fin K))
    (u : Input N K) : PMF (Decision N K) :=
  oldDecisionLaw row u.1

theorem measurable_independentKernel_mass (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) (a : Decision N K) :
    Measurable (fun u : Input N K => independentKernel row u a) := by
  unfold independentKernel oldDecisionLaw
  simp only [AppliedModelingLib.pmfPi_apply]
  exact Finset.measurable_prod Finset.univ (fun i _ =>
    (hrow (a i)).comp ((measurable_pi_apply i).comp measurable_fst))

/-- Exact optimality of an independent rule tests every decision vector in
its actual product support. Agreement with a Bayes rule alone is not assumed
to be sufficient for a weighted objective. -/
theorem independent_weighted_maximal_iff_support
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hN : 0 < N) (γ : ℝ) (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y)) :
    (∀ other : Input N K → PMF (Decision N K),
      (∀ a, Measurable (fun u => other u a)) →
      Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (evaluatePolicy κ pref other) ≤
        Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (independentPolicy (N := N) κ row)) ↔
    ∀ᵐ sample ∂iidSampleMeasure μ N, ∀ a,
      independentPolicy (N := N) κ row sample a ≠ 0 → ∀ b,
      weightedScore γ (observe κ pref sample) b ≤
        weightedScore γ (observe κ pref sample) a := by
  exact weighted_maximal_iff_support μ κ hκ pref hpref hprefSimplex hN γ
    (independentKernel row) (measurable_independentKernel_mass row hrow)

/-- A deterministic policy expressed on the same posterior/reference input. -/
noncomputable def pureKernel (rule : Input N K → Decision N K)
    (u : Input N K) : PMF (Decision N K) :=
  PMF.pure (rule u)

theorem measurable_pureKernel_mass (rule : Input N K → Decision N K)
    (hrule : Measurable rule) (a : Decision N K) :
    Measurable (fun u => pureKernel rule u a) := by
  classical
  convert (Measurable.ite (measurableSet_eq_fun measurable_const hrule)
      measurable_const measurable_const :
      Measurable (fun u => if a = rule u then (1 : ℝ≥0∞) else 0)) using 1
  funext u
  by_cases h : a = rule u <;> simp [pureKernel, PMF.pure_apply, h]

/-- A deterministic Bayes policy still needs the actual fidelity/accuracy
tradeoff against every competing vector. This is a primitive necessary and
sufficient criterion, not a premise asserting that Bayes is globally optimal. -/
theorem pure_weighted_maximal_iff_tradeoff
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hN : 0 < N) (γ : ℝ) (rule : Input N K → Decision N K)
    (hrule : Measurable rule) :
    (∀ other : Input N K → PMF (Decision N K),
      (∀ a, Measurable (fun u => other u a)) →
      Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (evaluatePolicy κ pref other) ≤
        Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (evaluatePolicy κ pref (pureKernel rule))) ↔
    ∀ᵐ sample ∂iidSampleMeasure μ N, ∀ b,
      (1 - γ) * (fidelityScore (observe κ pref sample) b -
          fidelityScore (observe κ pref sample) (rule (observe κ pref sample))) ≤
        γ * (accuracyScore (observe κ pref sample) (rule (observe κ pref sample)) -
          accuracyScore (observe κ pref sample) b) := by
  rw [weighted_maximal_iff_support μ κ hκ pref hpref hprefSimplex hN γ
    (pureKernel rule) (measurable_pureKernel_mass rule hrule)]
  constructor
  · intro hs
    filter_upwards [hs] with sample hs
    intro b
    apply (weightedScore_le_iff_tradeoff γ (observe κ pref sample)
      (rule (observe κ pref sample)) b).mp
    exact hs (rule (observe κ pref sample))
      (by simp [evaluatePolicy, pureKernel, observe, PMF.pure_apply]) b
  · intro hs
    filter_upwards [hs] with sample hs
    intro a ha b
    have haeq : a = rule (observe κ pref sample) := by
      by_contra hne
      apply ha
      change PMF.pure (rule (observe κ pref sample)) a = 0
      simp [PMF.pure_apply, hne]
    subst a
    exact (weightedScore_le_iff_tradeoff γ (observe κ pref sample)
      (rule (observe κ pref sample)) b).mpr (hs b)

/-- Theorem 2(i)'s joint-rule existence step over the source's measurable
posterior/reference input.  The constructed policy is a pure finite-action
argmax kernel, hence a deterministic measurable rule; the comparison class is
the larger class of all measurable joint randomized kernels.  This is the
formal counterpart of the proof construction, not an additional assumption
on the theorem statement. -/
theorem source_theorem2i_joint_rule_exists
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hN : 0 < N) (γ : ℝ) :
    ∃ joint : Input N K → PMF (Decision N K),
      (∀ a, Measurable (fun u => joint u a)) ∧
      ∀ other : Input N K → PMF (Decision N K),
        (∀ a, Measurable (fun u => other u a)) →
          Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
              (evaluatePolicy κ pref other) ≤
            Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
              (evaluatePolicy κ pref joint) := by
  let score : Input N K → Decision N K → ℝ := weightedScore γ
  let joint : Input N K → PMF (Decision N K) :=
    WeightedOptimizer.argmaxKernel score (measurable_weightedScore γ)
  have hjoint : ∀ a, Measurable (fun u => joint u a) :=
    fun a => WeightedOptimizer.measurable_argmaxKernel_mass score
      (measurable_weightedScore γ) a
  refine ⟨joint, hjoint, ?_⟩
  intro other hother
  haveI : IsProbabilityMeasure (iidSampleMeasure μ N) := by
    unfold iidSampleMeasure
    infer_instance
  rw [← expectedScore_eq_source_objective μ κ hκ pref hpref hprefSimplex hN γ other hother,
    ← expectedScore_eq_source_objective μ κ hκ pref hpref hprefSimplex hN γ joint hjoint]
  exact (WeightedOptimizer.isMaximizer_argmaxKernel
    (iidSampleMeasure μ N) (observe κ pref) (measurable_observe κ hκ pref hpref)
    score (measurable_weightedScore γ)
    (‖γ‖ + ‖1 - γ‖ * (2 * (K : ℝ)))
    (weightedScore_observe_norm_le κ pref hprefSimplex hN γ)) other hother

end DSWG24DiscretizationBias.SourceWeightedOptimizerCharacterization

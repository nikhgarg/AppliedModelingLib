import DSWG24DiscretizationBias.SourceJointPolicyObjectives

/-!
# Finite-action optimization under an observed input

A measurable input kernel is globally optimal exactly when it assigns positive
mass only to maximizing actions almost everywhere under the original source
law. The maximizing kernel is constructed from a measurable finite selector.
Bounds are required only at observed inputs, not on the entire input space.
-/

namespace DSWG24DiscretizationBias.WeightedOptimizer

open MeasureTheory
open scoped BigOperators ENNReal

variable {Ω U A : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace A]
variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

/-- The expected score of a randomized rule evaluated at the observed input. -/
noncomputable def expectedScore
    (μ : Measure Ω) (obs : Ω → U) (score : U → A → ℝ)
    (π : U → PMF A) : ℝ :=
  ∫ ω, AppliedModelingLib.pmfExp (π (obs ω)) (score (obs ω)) ∂μ

/-- Maximality among all kernels whose individual action masses are measurable. -/
def IsMaximizer
    (μ : Measure Ω) (obs : Ω → U) (score : U → A → ℝ)
    (π : U → PMF A) : Prop :=
  ∀ other : U → PMF A,
    (∀ a, Measurable (fun u => other u a)) →
    expectedScore μ obs score other ≤ expectedScore μ obs score π

/-- Measurability of the finite conditional expectation on the source space. -/
theorem measurable_expectedScore_integrand
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (hπ : ∀ a, Measurable (fun u => π u a)) :
    Measurable (fun ω =>
      AppliedModelingLib.pmfExp (π (obs ω)) (score (obs ω))) := by
  classical
  unfold AppliedModelingLib.pmfExp
  exact Finset.measurable_sum Finset.univ (fun a _ =>
    ((hπ a).comp hobs).ennreal_toReal.mul ((hscore a).comp hobs))

/-- A finite probability average preserves a common norm bound. -/
theorem norm_pmfExp_le_of_forall_norm_le
    (p : PMF A) (f : A → ℝ) (C : ℝ)
    (hbound : ∀ a, ‖f a‖ ≤ C) :
    ‖AppliedModelingLib.pmfExp p f‖ ≤ C := by
  classical
  have hb (a : A) : -C ≤ f a ∧ f a ≤ C :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hbound a)
  have hupper : AppliedModelingLib.pmfExp p f ≤ C :=
    AppliedModelingLib.pmfExp_le_of_forall_le p f C (fun a => (hb a).2)
  have hneg : AppliedModelingLib.pmfExp p (fun a => -f a) ≤ C :=
    AppliedModelingLib.pmfExp_le_of_forall_le p (fun a => -f a) C
      (fun a => by linarith [(hb a).1])
  rw [AppliedModelingLib.pmfExp_neg] at hneg
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Integrability follows from a score bound only on the image of observation. -/
theorem integrable_expectedScore_integrand
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (hπ : ∀ a, Measurable (fun u => π u a))
    (C : ℝ) (hbound : ∀ ω a, ‖score (obs ω) a‖ ≤ C) :
    Integrable (fun ω =>
      AppliedModelingLib.pmfExp (π (obs ω)) (score (obs ω))) μ := by
  apply Integrable.of_bound
    (measurable_expectedScore_integrand obs hobs score hscore π hπ).aestronglyMeasurable C
  exact Filter.Eventually.of_forall (fun ω =>
    norm_pmfExp_le_of_forall_norm_le (π (obs ω)) (score (obs ω)) C (hbound ω))

/-- A measurable finite score family has a measurable maximizing action. -/
theorem exists_measurable_argmax
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) :
    ∃ choose : U → A,
      Measurable choose ∧ ∀ u a, score u a ≤ score u (choose u) := by
  classical
  let p : U → A → Prop := fun u a => ∀ b, score u b ≤ score u a
  have hp (a : A) : MeasurableSet {u : U | p u a} := by
    simpa only [p, Set.setOf_forall] using
      (MeasurableSet.iInter (fun b : A => measurableSet_le (hscore b) (hscore a)))
  have hex (u : U) : ∃ a : A, p u a := by
    obtain ⟨a, _ha, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset A) (score u) Finset.univ_nonempty
    exact ⟨a, fun b => hmax b (Finset.mem_univ b)⟩
  exact ContinuousTheorem1.exists_measurable_selector_finite p
    (Classical.choice (inferInstance : Nonempty A)) hp hex

/-- A fixed measurable choice of a score-maximizing action. -/
noncomputable def argmaxAction
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) : U → A :=
  Classical.choose (exists_measurable_argmax score hscore)

theorem measurable_argmaxAction
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) :
    Measurable (argmaxAction score hscore) :=
  (Classical.choose_spec (exists_measurable_argmax score hscore)).1

theorem argmaxAction_spec
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) (u : U) (a : A) :
    score u a ≤ score u (argmaxAction score hscore u) :=
  (Classical.choose_spec (exists_measurable_argmax score hscore)).2 u a

/-- The finite maximum value, represented using the measurable selector. -/
noncomputable def argmaxScore
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) (u : U) : ℝ :=
  score u (argmaxAction score hscore u)

theorem score_le_argmaxScore
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) (u : U) (a : A) :
    score u a ≤ argmaxScore score hscore u :=
  argmaxAction_spec score hscore u a

theorem measurable_argmaxScore
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) :
    Measurable (argmaxScore score hscore) := by
  classical
  have heq : argmaxScore score hscore =
      fun u => ∑ a : A, if argmaxAction score hscore u = a then score u a else 0 := by
    funext u
    simp [argmaxScore]
  rw [heq]
  exact Finset.measurable_sum Finset.univ (fun a _ =>
    Measurable.ite
      (measurableSet_eq_fun (measurable_argmaxAction score hscore) measurable_const)
      (hscore a) measurable_const)

theorem integrable_argmaxScore
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (C : ℝ) (hbound : ∀ ω a, ‖score (obs ω) a‖ ≤ C) :
    Integrable (fun ω => argmaxScore score hscore (obs ω)) μ := by
  apply Integrable.of_bound
    ((measurable_argmaxScore score hscore).comp hobs).aestronglyMeasurable C
  exact Filter.Eventually.of_forall (fun ω =>
    hbound ω (argmaxAction score hscore (obs ω)))

/-- A deterministic kernel attaining the finite maximum at every input. -/
noncomputable def argmaxKernel
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) : U → PMF A :=
  fun u => PMF.pure (argmaxAction score hscore u)

theorem measurable_argmaxKernel_mass
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) (a : A) :
    Measurable (fun u => argmaxKernel score hscore u a) := by
  classical
  simpa only [argmaxKernel, PMF.pure_apply] using
    (Measurable.ite
      (measurableSet_eq_fun measurable_const (measurable_argmaxAction score hscore))
      measurable_const measurable_const :
      Measurable (fun u =>
        if a = argmaxAction score hscore u then (1 : ℝ≥0∞) else 0))

theorem expectedScore_argmaxKernel
    (μ : Measure Ω) (obs : Ω → U)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) :
    expectedScore μ obs score (argmaxKernel score hscore) =
      ∫ ω, argmaxScore score hscore (obs ω) ∂μ := by
  classical
  simp only [expectedScore, argmaxKernel, AppliedModelingLib.pmfExp_pure, argmaxScore]

theorem pmfExp_le_argmaxScore
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) (u : U) (p : PMF A) :
    AppliedModelingLib.pmfExp p (score u) ≤ argmaxScore score hscore u := by
  classical
  exact AppliedModelingLib.pmfExp_le_of_forall_le p (score u)
    (argmaxScore score hscore u) (score_le_argmaxScore score hscore u)

/-- Equality of a finite mean and an upper bound is a support condition. -/
theorem pmfExp_eq_upper_iff_support
    (p : PMF A) (f : A → ℝ) (c : ℝ) (hle : ∀ a, f a ≤ c) :
    AppliedModelingLib.pmfExp p f = c ↔ ∀ a, p a ≠ 0 → f a = c := by
  classical
  constructor
  · intro heq a ha
    apply le_antisymm (hle a)
    by_contra hnot
    have hlt : f a < c := lt_of_not_ge hnot
    have hmass : 0 < (p a).toReal := ENNReal.toReal_pos ha (p.apply_ne_top a)
    have hstrict : AppliedModelingLib.pmfExp p f < c :=
      AppliedModelingLib.pmfExp_lt_of_forall_le_exists_lt p f c hle ⟨a, hmass, hlt⟩
    exact (ne_of_lt hstrict) heq
  · intro hsupport
    calc
      AppliedModelingLib.pmfExp p f =
          AppliedModelingLib.pmfExp p (fun _ => c) := by
        unfold AppliedModelingLib.pmfExp
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : p a = 0
        · simp only [ha, ENNReal.toReal_zero, zero_mul]
        · rw [hsupport a ha]
      _ = c := AppliedModelingLib.pmfExp_const p c

/-- The finite mean reaches the maximum exactly on maximizing-action support. -/
theorem pmfExp_eq_argmaxScore_iff_support
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a)) (u : U) (p : PMF A) :
    AppliedModelingLib.pmfExp p (score u) = argmaxScore score hscore u ↔
      ∀ a, p a ≠ 0 → ∀ b, score u b ≤ score u a := by
  rw [pmfExp_eq_upper_iff_support p (score u)
    (argmaxScore score hscore u) (score_le_argmaxScore score hscore u)]
  constructor
  · intro hs a ha b
    exact (score_le_argmaxScore score hscore u b).trans (hs a ha).ge
  · intro hs a ha
    apply le_antisymm (score_le_argmaxScore score hscore u a)
    exact hs a ha (argmaxAction score hscore u)

/-- The pointwise nonnegative loss from the finite maximum. -/
noncomputable def conditionalGap
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (u : U) : ℝ :=
  argmaxScore score hscore u - AppliedModelingLib.pmfExp (π u) (score u)

theorem conditionalGap_nonneg
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (u : U) :
    0 ≤ conditionalGap score hscore π u :=
  sub_nonneg.mpr (pmfExp_le_argmaxScore score hscore u (π u))

theorem conditionalGap_eq_zero_iff_support
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (u : U) :
    conditionalGap score hscore π u = 0 ↔
      ∀ a, π u a ≠ 0 → ∀ b, score u b ≤ score u a := by
  constructor
  · intro h
    exact (pmfExp_eq_argmaxScore_iff_support score hscore u (π u)).mp
      (sub_eq_zero.mp h).symm
  · intro h
    exact sub_eq_zero.mpr
      ((pmfExp_eq_argmaxScore_iff_support score hscore u (π u)).mpr h).symm

theorem integrable_conditionalGap
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (hπ : ∀ a, Measurable (fun u => π u a))
    (C : ℝ) (hbound : ∀ ω a, ‖score (obs ω) a‖ ≤ C) :
    Integrable (fun ω => conditionalGap score hscore π (obs ω)) μ :=
  (integrable_argmaxScore μ obs hobs score hscore C hbound).sub
    (integrable_expectedScore_integrand μ obs hobs score hscore π hπ C hbound)

/-- The integral gap is the difference from the constructed maximizing kernel. -/
theorem integral_conditionalGap
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (hπ : ∀ a, Measurable (fun u => π u a))
    (C : ℝ) (hbound : ∀ ω a, ‖score (obs ω) a‖ ≤ C) :
    (∫ ω, conditionalGap score hscore π (obs ω) ∂μ) =
      expectedScore μ obs score (argmaxKernel score hscore) -
        expectedScore μ obs score π := by
  rw [expectedScore_argmaxKernel]
  change (∫ ω, argmaxScore score hscore (obs ω) -
      AppliedModelingLib.pmfExp (π (obs ω)) (score (obs ω)) ∂μ) =
    (∫ ω, argmaxScore score hscore (obs ω) ∂μ) -
      expectedScore μ obs score π
  rw [integral_sub
    (integrable_argmaxScore μ obs hobs score hscore C hbound)
    (integrable_expectedScore_integrand μ obs hobs score hscore π hπ C hbound)]
  rfl

theorem expectedScore_le_integral_argmaxScore
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (hπ : ∀ a, Measurable (fun u => π u a))
    (C : ℝ) (hbound : ∀ ω a, ‖score (obs ω) a‖ ≤ C) :
    expectedScore μ obs score π ≤
      ∫ ω, argmaxScore score hscore (obs ω) ∂μ := by
  exact integral_mono_ae
    (integrable_expectedScore_integrand μ obs hobs score hscore π hπ C hbound)
    (integrable_argmaxScore μ obs hobs score hscore C hbound)
    (Filter.Eventually.of_forall (fun ω =>
      pmfExp_le_argmaxScore score hscore (obs ω) (π (obs ω))))

/-- The measurable pure maximizing kernel is optimal without any supplied optimizer. -/
theorem isMaximizer_argmaxKernel
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (C : ℝ) (hbound : ∀ ω a, ‖score (obs ω) a‖ ≤ C) :
    IsMaximizer μ obs score (argmaxKernel score hscore) := by
  intro other hother
  rw [expectedScore_argmaxKernel]
  exact expectedScore_le_integral_argmaxScore
    μ obs hobs score hscore other hother C hbound

/-- Global optimality is equivalent to equality with the conditional maximum a.e. -/
theorem isMaximizer_iff_mean_eq_argmaxScore_ae
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (hπ : ∀ a, Measurable (fun u => π u a))
    (C : ℝ) (hbound : ∀ ω a, ‖score (obs ω) a‖ ≤ C) :
    IsMaximizer μ obs score π ↔
      ∀ᵐ ω ∂μ, AppliedModelingLib.pmfExp (π (obs ω)) (score (obs ω)) =
        argmaxScore score hscore (obs ω) := by
  constructor
  · intro hmax
    have hupper := expectedScore_le_integral_argmaxScore
      μ obs hobs score hscore π hπ C hbound
    have hlower := hmax (argmaxKernel score hscore)
      (measurable_argmaxKernel_mass score hscore)
    rw [expectedScore_argmaxKernel] at hlower
    have heq : expectedScore μ obs score π =
        ∫ ω, argmaxScore score hscore (obs ω) ∂μ :=
      le_antisymm hupper hlower
    exact (integral_eq_iff_of_ae_le
      (integrable_expectedScore_integrand μ obs hobs score hscore π hπ C hbound)
      (integrable_argmaxScore μ obs hobs score hscore C hbound)
      (Filter.Eventually.of_forall (fun ω =>
        pmfExp_le_argmaxScore score hscore (obs ω) (π (obs ω))))).mp heq
  · intro hmean other hother
    apply integral_mono_ae
      (integrable_expectedScore_integrand μ obs hobs score hscore other hother C hbound)
      (integrable_expectedScore_integrand μ obs hobs score hscore π hπ C hbound)
    filter_upwards [hmean] with ω hω
    exact (pmfExp_le_argmaxScore score hscore (obs ω) (other (obs ω))).trans hω.ge

/-- A kernel is optimal exactly when its conditional gap vanishes almost surely. -/
theorem isMaximizer_iff_gap_zero_ae
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (hπ : ∀ a, Measurable (fun u => π u a))
    (C : ℝ) (hbound : ∀ ω a, ‖score (obs ω) a‖ ≤ C) :
    IsMaximizer μ obs score π ↔
      ∀ᵐ ω ∂μ, conditionalGap score hscore π (obs ω) = 0 := by
  rw [isMaximizer_iff_mean_eq_argmaxScore_ae μ obs hobs score hscore π hπ C hbound]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact sub_eq_zero.mpr hω.symm
  · intro h
    filter_upwards [h] with ω hω
    exact (sub_eq_zero.mp hω).symm

/-- Global maximizers are exactly kernels supported on score-maximizing actions
almost everywhere on the original source law. -/
theorem isMaximizer_iff_support
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (obs : Ω → U) (hobs : Measurable obs)
    (score : U → A → ℝ)
    (hscore : ∀ a, Measurable (fun u => score u a))
    (π : U → PMF A) (hπ : ∀ a, Measurable (fun u => π u a))
    (C : ℝ) (hbound : ∀ ω a, ‖score (obs ω) a‖ ≤ C) :
    IsMaximizer μ obs score π ↔
      ∀ᵐ ω ∂μ, ∀ a, π (obs ω) a ≠ 0 →
        ∀ b, score (obs ω) b ≤ score (obs ω) a := by
  rw [isMaximizer_iff_gap_zero_ae μ obs hobs score hscore π hπ C hbound]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact (conditionalGap_eq_zero_iff_support score hscore π (obs ω)).mp hω
  · intro h
    filter_upwards [h] with ω hω
    exact (conditionalGap_eq_zero_iff_support score hscore π (obs ω)).mpr hω

end DSWG24DiscretizationBias.WeightedOptimizer

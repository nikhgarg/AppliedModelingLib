import GJ19OptimalBinaryRatingSystems.ExperimentTheorems
import Mathlib.Probability.HasLawExists
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Exact-question learning and exposure

An empirical response conditional on an exact question can learn that
response only when the question is observed. Positive-mass questions form a
countable set. An atomless question law, in contrast, almost surely never
shows any one fixed question in a countable observation stream.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

universe u

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Function

/-- The source frequency is zero if the question is absent from the prefix. -/
theorem sourceQuestionResponse_eq_zero_of_unasked
    {Ω Item Y : Type*} [DecidableEq Y]
    (E : SourceRandomQuestionExperiment Ω Item Y)
    (i : Item) (y : Y) (N : ℕ) (ω : Ω)
    (habsent : ∀ n < N, E.question i n ω ≠ y) :
    sourceExperimentEmpiricalQuestionResponse E i y N ω = 0 := by
  have hc : sourceExperimentQuestionCount E i y N ω = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact if_neg (habsent n (Finset.mem_range.mp hn))
  simp only [sourceExperimentEmpiricalQuestionResponse, hc, div_zero]

/-- A finite prefix leaves an unasked question on every infinite question space. -/
theorem sourceQuestionResponse_exists_zero_at_prefix
    {Ω Item Y : Type*} [DecidableEq Y] [Infinite Y]
    (E : SourceRandomQuestionExperiment Ω Item Y)
    (i : Item) (N : ℕ) (ω : Ω) :
    ∃ y : Y, sourceExperimentEmpiricalQuestionResponse E i y N ω = 0 := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
    ((Finset.range N).image (fun n => E.question i n ω))
  refine ⟨y, sourceQuestionResponse_eq_zero_of_unasked E i y N ω ?_⟩
  intro n hn heq
  exact hy (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, heq⟩)

/-- A constant positive response has unit error at an unobserved question. -/
theorem sourceQuestionResponse_has_unit_error_on_infinite_questions
    {Ω Item Y : Type*} [DecidableEq Y] [Infinite Y]
    (E : SourceRandomQuestionExperiment Ω Item Y)
    (i : Item) (N : ℕ) (ω : Ω) :
    ∃ y : Y, dist (sourceExperimentEmpiricalQuestionResponse E i y N ω) 1 = 1 := by
  obtain ⟨y, hy⟩ := sourceQuestionResponse_exists_zero_at_prefix E i N ω
  exact ⟨y, by rw [hy]; norm_num⟩

/-- A positive lower bound on target responses prevents the source's iterated
all-question uniform limit on any infinite question set. The obstruction is
independent of the quality mesh and of the representative/rank choice. -/
theorem sourceQuestionResponse_not_iterated_uniform_of_positive_target
    {Ω Y : Type*} [DecidableEq Y] [Infinite Y]
    (E : (L : ℕ) → SourceRandomQuestionExperiment Ω (Fin (L + 1)) Y)
    (representative : (L : ℕ) → ℝ → Fin (L + 1))
    (response : ℝ → Y → ℝ) (c : ℝ) (hc : 0 < c)
    (hresponse : ∀ y, c ≤ response 0 y) (ω : Ω) :
    ¬ (∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ y,
        dist (sourceExperimentEmpiricalQuestionResponse
          (E L) (representative L θ) y N ω) (response θ y) < ε) := by
  intro h
  obtain ⟨L, hL⟩ := (h (c / 2) (by positivity)).exists
  obtain ⟨N, hN⟩ := hL.exists
  obtain ⟨y, hy⟩ := sourceQuestionResponse_exists_zero_at_prefix
    (E L) (representative L 0) N ω
  have he := hN 0 (by norm_num) y
  rw [hy, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (hc.le.trans (hresponse y))] at he
  linarith [hresponse y]

/-- Countably many observed item-match pairs cannot cover an uncountable space. -/
theorem sourceQuestionExperiment_exists_never_asked
    {Ω Item Y : Type*} [Countable Item] [Uncountable Y]
    (E : SourceRandomQuestionExperiment Ω Item Y) (ω : Ω) :
    ∃ y : Y, ∀ i n, E.question i n ω ≠ y := by
  classical
  let q : Item × ℕ → Y := fun p => E.question p.1 p.2 ω
  have hc : (Set.range q).Countable := Set.countable_range q
  have hn : Set.range q ≠ Set.univ := by
    intro h
    exact Set.not_countable_univ (h ▸ hc)
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).mp hn
  exact ⟨y, fun i n heq => hy ⟨(i, n), heq⟩⟩

/-- No realized exact-question stream uniformly learns the constant-one response
on an infinite target, even when responses are constant and hence Lipschitz
in quality with constant zero. -/
theorem sourceQuestionResponse_not_uniform_one
    {Ω Item Y : Type*} [DecidableEq Y] [Infinite Y]
    (E : SourceRandomQuestionExperiment Ω Item Y) (i : Item) (ω : Ω) :
    ¬ TendstoUniformly
      (fun N y => sourceExperimentEmpiricalQuestionResponse E i y N ω)
      (fun _y => (1 : ℝ)) atTop := by
  intro h
  have he := (Metric.tendstoUniformly_iff.mp h) (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := he.exists
  obtain ⟨y, hy⟩ := sourceQuestionResponse_has_unit_error_on_infinite_questions E i N ω
  have hb := hN y
  rw [dist_comm, hy] at hb
  norm_num at hb

/-- Across all meshes, a fixed representative path still sees only countably
many questions. The same question is absent at every sample size and mesh. -/
theorem sourceQuestionResponse_exists_zero_at_every_mesh
    {Ω Y : Type*} [DecidableEq Y] [Uncountable Y]
    (E : (L : ℕ) → SourceRandomQuestionExperiment Ω (Fin (L + 1)) Y)
    (representative : (L : ℕ) → Fin (L + 1)) (ω : Ω) :
    ∃ y : Y, ∀ L N,
      sourceExperimentEmpiricalQuestionResponse (E L) (representative L) y N ω = 0 := by
  let E' : SourceRandomQuestionExperiment Ω ℕ Y :=
    ⟨fun L n ω => (E L).question (representative L) n ω,
      fun L n ω => (E L).positiveResponse (representative L) n ω⟩
  obtain ⟨y, hy⟩ := sourceQuestionExperiment_exists_never_asked E' ω
  refine ⟨y, fun L N => ?_⟩
  exact sourceQuestionResponse_eq_zero_of_unasked (E L) (representative L) y N ω
    (fun n _ => hy L n)

/-- A probability law has only countably many questions of positive mass. -/
theorem sourceQuestionLaw_positive_atoms_countable
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (H : Measure Y) [IsFiniteMeasure H] :
    Set.Countable {y : Y | 0 < H {y}} := by
  simpa only [Set.setOf_eq_eq_singleton] using
    (Measure.countable_meas_level_set_pos (μ := H) (g := id) measurable_id)

/-- Positive probability at every individual question forces a countable space. -/
theorem sourceQuestionLaw_countable_of_positive_mass
    {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (H : Measure Y) [IsFiniteMeasure H] (hpos : ∀ y, 0 < H {y}) :
    Countable Y := by
  have hc := sourceQuestionLaw_positive_atoms_countable H
  have hs : {y : Y | 0 < H {y}} = Set.univ := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact hpos y
  rw [hs] at hc
  exact Set.countable_univ_iff.mp hc

/-- If every exact-question event is null, the estimator is zero forever
almost surely, independently of the binary responses. -/
theorem sourceQuestionResponse_ae_zero_of_null_question
    {Ω Item Y : Type*} [MeasurableSpace Ω] [DecidableEq Y]
    (P : Measure Ω) (E : SourceRandomQuestionExperiment Ω Item Y)
    (i : Item) (y : Y)
    (hnull : ∀ n, P {ω | E.question i n ω = y} = 0) :
    ∀ᵐ ω ∂P, ∀ N,
      sourceExperimentEmpiricalQuestionResponse E i y N ω = 0 := by
  have ha : ∀ᵐ ω ∂P, ∀ n, E.question i n ω ≠ y := by
    rw [ae_all_iff]
    intro n
    apply ae_iff.mpr
    simpa only [not_not] using hnull n
  filter_upwards [ha] with ω hω
  exact fun N => sourceQuestionResponse_eq_zero_of_unasked E i y N ω (fun n _ => hω n)

/-- Atomless draws make a fixed question unobservable, even with infinitely
many opportunities. Independence is not needed for this obstruction. -/
theorem sourceQuestionResponse_ae_zero_of_atomless_law
    {Ω Item Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [DecidableEq Y]
    (P : Measure Ω) (H : Measure Y) [NoAtoms H]
    (E : SourceRandomQuestionExperiment Ω Item Y) (i : Item) (y : Y)
    (hlaw : ∀ n, HasLaw (E.question i n) H P) :
    ∀ᵐ ω ∂P, ∀ N,
      sourceExperimentEmpiricalQuestionResponse E i y N ω = 0 := by
  apply sourceQuestionResponse_ae_zero_of_null_question P E i y
  intro n
  have hmap := congrArg (fun μ : Measure Y => μ {y}) (hlaw n).map_eq
  change (P.map (E.question i n)) {y} = H {y} at hmap
  rw [Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable
    (measurableSet_singleton y)] at hmap
  simpa using hmap

/-- The constant-one source response cannot be recovered at a fixed question
under atomless sampling. -/
theorem sourceQuestionResponse_ae_not_tendsto_one_of_atomless_law
    {Ω Item Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [DecidableEq Y]
    (P : Measure Ω) (H : Measure Y) [NoAtoms H]
    (E : SourceRandomQuestionExperiment Ω Item Y) (i : Item) (y : Y)
    (hlaw : ∀ n, HasLaw (E.question i n) H P) :
    ∀ᵐ ω ∂P, ¬ Tendsto
      (fun N => sourceExperimentEmpiricalQuestionResponse E i y N ω) atTop (nhds 1) := by
  filter_upwards [sourceQuestionResponse_ae_zero_of_atomless_law P H E i y hlaw]
    with ω hω
  intro ht
  have hz : Tendsto
      (fun N => sourceExperimentEmpiricalQuestionResponse E i y N ω) atTop (nhds 0) := by
    simpa only [hω] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hz ht
  norm_num at heq

/-- On an arbitrary measurable question space, the exact source estimator
converges simultaneously at all positive-mass questions. The countability
needed to intersect strong-law events is derived from the sampling law. -/
theorem sourceQuestionResponse_ae_tendsto_on_positive_atoms
    {Ω Item Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [DecidableEq Y] [Countable Item]
    (P : Measure Ω) (H : Measure Y) [IsFiniteMeasure H]
    (E : SourceRandomQuestionExperiment Ω Item Y) (response : Item → Y → ℝ)
    (hasked_integrable : ∀ i y, Integrable (sourceQuestionAskedIndicator E i y 0) P)
    (hasked_indep : ∀ i y,
      Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionAskedIndicator E i y))
    (hasked_ident : ∀ i y n,
      IdentDistrib (sourceQuestionAskedIndicator E i y n)
        (sourceQuestionAskedIndicator E i y 0) P P)
    (hasked_mean : ∀ i y,
      ∫ ω, sourceQuestionAskedIndicator E i y 0 ω ∂P = H.real {y})
    (hpositive_integrable : ∀ i y,
      Integrable (sourceQuestionPositiveIndicator E i y 0) P)
    (hpositive_indep : ∀ i y,
      Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionPositiveIndicator E i y))
    (hpositive_ident : ∀ i y n,
      IdentDistrib (sourceQuestionPositiveIndicator E i y n)
        (sourceQuestionPositiveIndicator E i y 0) P P)
    (hpositive_mean : ∀ i y,
      ∫ ω, sourceQuestionPositiveIndicator E i y 0 ω ∂P =
        H.real {y} * response i y) :
    ∀ᵐ ω ∂P, ∀ i y, 0 < H {y} →
      Tendsto (fun N => sourceExperimentEmpiricalQuestionResponse E i y N ω)
        atTop (nhds (response i y)) := by
  rw [ae_all_iff]
  intro i
  change ∀ᵐ ω ∂P, ∀ y ∈ {y : Y | 0 < H {y}},
    Tendsto (fun N => sourceExperimentEmpiricalQuestionResponse E i y N ω)
      atTop (nhds (response i y))
  rw [ae_ball_iff (sourceQuestionLaw_positive_atoms_countable H)]
  intro y hy
  have hp : H.real {y} ≠ 0 :=
    (ENNReal.toReal_pos hy.ne' (measure_ne_top H {y})).ne'
  filter_upwards
    [strong_law_ae_real (sourceQuestionAskedIndicator E i y)
      (hasked_integrable i y) (hasked_indep i y) (hasked_ident i y),
     strong_law_ae_real (sourceQuestionPositiveIndicator E i y)
      (hpositive_integrable i y) (hpositive_indep i y) (hpositive_ident i y)]
    with ω ha hb
  have ha' : Tendsto
      (fun N => sourceExperimentEmpiricalMean (sourceQuestionAskedIndicator E i y) N ω)
      atTop (nhds (H.real {y})) := by
    simpa only [sourceExperimentEmpiricalMean, hasked_mean i y] using ha
  have hb' : Tendsto
      (fun N => sourceExperimentEmpiricalMean (sourceQuestionPositiveIndicator E i y) N ω)
      atTop (nhds (H.real {y} * response i y)) := by
    simpa only [sourceExperimentEmpiricalMean, hpositive_mean i y] using hb
  simpa [sourceExperimentEmpiricalQuestionResponse_eq_ratio_means, hp] using hb'.div ha' hp

/-- The obstruction is realized by an ordinary iid question experiment with
Bernoulli-one responses, for every given probability law on an infinite
question space. No desired convergence or sample-path premise is supplied. -/
theorem exists_iid_sourceQuestionExperiment_with_unit_uniform_error
    {Y : Type u} [MeasurableSpace Y] [DecidableEq Y] [Infinite Y]
    (H : Measure Y) [IsProbabilityMeasure H] :
    ∃ (Ω : Type u) (_mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (E : SourceRandomQuestionExperiment Ω PUnit Y),
      IsProbabilityMeasure P ∧
      (∀ n, HasLaw (E.question PUnit.unit n) H P) ∧
      iIndepFun (E.question PUnit.unit) P ∧
      (∀ i n ω, E.positiveResponse i n ω = true) ∧
      ∀ ω N, ∃ y,
        dist (sourceExperimentEmpiricalQuestionResponse E PUnit.unit y N ω) 1 = 1 := by
  obtain ⟨Ω, mΩ, P, Q, hm, hlaw, hi, hp⟩ := exists_iid ℕ H
  letI : MeasurableSpace Ω := mΩ
  let E : SourceRandomQuestionExperiment Ω PUnit Y :=
    ⟨fun _ n ω => Q n ω, fun _ _ _ => true⟩
  exact ⟨Ω, mΩ, P, E, hp, hlaw, hi, fun _ _ _ => rfl,
    fun ω N => sourceQuestionResponse_has_unit_error_on_infinite_questions E PUnit.unit N ω⟩

/-- Two response surfaces differing only at a null question. Both have the
same strict quality dependence; the boolean selects the exceptional value. -/
def sourceNullQuestionResponse {Y : Type*} [DecidableEq Y]
    (y0 : Y) (changed : Bool) (θ : ℝ) (y : Y) : ℝ :=
  (1 + θ) / 4 + if changed = true ∧ y = y0 then 1 / 4 else 0

theorem sourceNullQuestionResponse_probability
    {Y : Type*} [DecidableEq Y] (y0 : Y) (changed : Bool)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (y : Y) :
    0 ≤ sourceNullQuestionResponse y0 changed θ y ∧
      sourceNullQuestionResponse y0 changed θ y ≤ 1 := by
  unfold sourceNullQuestionResponse
  split_ifs <;> constructor <;> linarith [hθ.1, hθ.2]

/-- The same quality-Lipschitz constant works for every question and both models. -/
theorem sourceNullQuestionResponse_dist
    {Y : Type*} [DecidableEq Y] (y0 : Y) (changed : Bool)
    (θ θ' : ℝ) (y : Y) :
    dist (sourceNullQuestionResponse y0 changed θ y)
        (sourceNullQuestionResponse y0 changed θ' y) = (1 / 4) * dist θ θ' := by
  let c : ℝ := if changed = true ∧ y = y0 then 1 / 4 else 0
  change dist ((1 + θ) / 4 + c) ((1 + θ') / 4 + c) = _
  rw [Real.dist_eq, Real.dist_eq]
  have hsub : (1 + θ) / 4 + c - ((1 + θ') / 4 + c) = (θ - θ') / 4 := by ring
  rw [hsub, abs_div]
  norm_num
  ring

theorem sourceNullQuestionResponse_strictMono
    {Y : Type*} [DecidableEq Y] (y0 : Y) (changed : Bool) (y : Y) :
    StrictMono (fun θ => sourceNullQuestionResponse y0 changed θ y) := by
  intro θ θ' h
  unfold sourceNullQuestionResponse
  split_ifs <;> linarith

/-- A null-question perturbation cannot be identified from its values at
sampled questions, although the two target values differ by a fixed amount. -/
theorem sourceNullQuestionResponse_ae_eq_and_point_gap
    {Y : Type*} [MeasurableSpace Y] [DecidableEq Y]
    (H : Measure Y) (y0 : Y) (hnull : H {y0} = 0) (θ : ℝ) :
    (sourceNullQuestionResponse y0 true θ =ᵐ[H]
      sourceNullQuestionResponse y0 false θ) ∧
    sourceNullQuestionResponse y0 true θ y0 -
      sourceNullQuestionResponse y0 false θ y0 = 1 / 4 := by
  have ha : ∀ᵐ y ∂H, y ≠ y0 := by
    apply ae_iff.mpr
    simpa only [not_not, Set.setOf_eq_eq_singleton] using hnull
  constructor
  · filter_upwards [ha] with y hy
    simp only [sourceNullQuestionResponse, Bool.false_eq_true, false_and,
      if_false, add_zero, true_and, if_neg hy]
  · norm_num [sourceNullQuestionResponse]

/-- The aggregate score is the same strictly increasing function in both
models, so aggregate-score order identification does not resolve the missing
question response. -/
theorem sourceNullQuestionResponse_integral
    {Y : Type*} [MeasurableSpace Y] [DecidableEq Y]
    (H : Measure Y) [IsProbabilityMeasure H]
    (y0 : Y) (hnull : H {y0} = 0) (θ : ℝ) :
    (∫ y, sourceNullQuestionResponse y0 true θ y ∂H) = (1 + θ) / 4 ∧
      (∫ y, sourceNullQuestionResponse y0 false θ y ∂H) = (1 + θ) / 4 := by
  have hb : (∫ y, sourceNullQuestionResponse y0 false θ y ∂H) = (1 + θ) / 4 := by
    simp [sourceNullQuestionResponse]
  refine ⟨?_, hb⟩
  rw [integral_congr_ae (sourceNullQuestionResponse_ae_eq_and_point_gap H y0 hnull θ).1, hb]

end
end GJ19OptimalBinaryRatingSystems

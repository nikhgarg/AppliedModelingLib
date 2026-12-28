import GJ19OptimalBinaryRatingSystems.PopulationSpearmanBridge
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Actual source score laws and the Appendix B.1 state evolution

Conditional on quality, the score is the sample mean of the source's finite
independent Bernoulli rating law. Appending one fresh rating gives the atomic
transition in `sourceAppendixBTransitionKernel`. Mixing these conditional laws
against the unit continuum of qualities gives the joint population state.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory ProbabilityTheory AppliedModelingLib
open AppliedModelingLib.Probability Set
open scoped BigOperators ENNReal

set_option maxHeartbeats 200000

/-- The empirical score of exactly `n` binary ratings; the empty score is zero. -/
def sourceFiniteRatingMean (n : ℕ) (sample : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹ * finiteIidScoreSum binaryRatingScore sample

/-- The actual conditional score law obtained from the source Bernoulli product. -/
def sourceBernoulliScoreLaw (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF ℝ :=
  (pmfProduct (Fin n) Bool (realBernoulliPMF p hp0 hp1)).map
    (sourceFiniteRatingMean n)

/-- A finite iid sample is its old prefix followed by one independent draw. -/
theorem sourceFiniteIidLaw_append {α : Type*} [Fintype α] [DecidableEq α]
    (law : PMF α) (n : ℕ) :
    pmfProduct (Fin (n + 1)) α law =
      (pmfProduct (Fin n) α law).bind fun past =>
        law.map (fun fresh => @Fin.snoc n (fun _ => α) past fresh) := by
  classical
  have hmap (history target : Fin n → α) (outcome : α) :
      (law.map (fun fresh => @Fin.snoc n (fun _ => α) history fresh))
          (@Fin.snoc n (fun _ => α) target outcome) =
        if target = history then law outcome else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    by_cases htarget : target = history
    · subst target
      rw [Finset.sum_eq_single outcome]
      · simp
      · intro other _ hother
        rw [if_neg]
        intro hequal
        exact hother (Fin.snoc_inj.mp hequal).2.symm
      · simp
    · have hno : ∀ other : α,
          @Fin.snoc n (fun _ => α) history other ≠
            @Fin.snoc n (fun _ => α) target outcome := by
        intro other hequal
        exact htarget (Fin.snoc_inj.mp hequal).1.symm
      rw [if_neg htarget]
      apply Finset.sum_eq_zero
      intro other _
      rw [if_neg]
      exact (hno other).symm
  apply PMF.ext
  intro target
  cases target using Fin.snocCases with
  | snoc past outcome =>
      rw [PMF.bind_apply, tsum_fintype]
      simp_rw [hmap]
      rw [Finset.sum_eq_single past]
      · simp [pmfProduct_apply, Fin.prod_univ_castSucc]
      · intro other _ hother
        simp [hother.symm]
      · simp

/-- Appending a rating obeys the source arithmetic score update, including `n=0`. -/
theorem sourceFiniteRatingMean_snoc (n : ℕ) (past : Fin n → Bool) (fresh : Bool) :
    sourceFiniteRatingMean (n + 1) (@Fin.snoc n (fun _ => Bool) past fresh) =
      sourceScoreAfterRating n (sourceFiniteRatingMean n past) (binaryRatingScore fresh) := by
  by_cases hn : n = 0
  · subst n
    simp [sourceFiniteRatingMean, finiteIidScoreSum, sourceScoreAfterRating]
    rfl
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hs :
        finiteIidScoreSum binaryRatingScore
            (@Fin.snoc n (fun _ => Bool) past fresh) =
          finiteIidScoreSum binaryRatingScore past + binaryRatingScore fresh := by
      simp [finiteIidScoreSum, Fin.sum_univ_castSucc]
    rw [sourceFiniteRatingMean, hs]
    unfold sourceScoreAfterRating sourceFiniteRatingMean
    push_cast
    field_simp [hnR]

/-- One fresh source Bernoulli draw gives the two atomic score branches. -/
theorem sourceBernoulli_append_measure (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (oldScore : ℝ) :
    ((realBernoulliPMF p hp0 hp1).map
      (fun b => sourceScoreAfterRating n oldScore (binaryRatingScore b))).toMeasure =
      sourceAppendixBTransitionKernel n (fun _ => p) 0 oldScore := by
  ext X hX
  classical
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) hX,
    PMF.toMeasure_apply_fintype]
  have htrue : realBernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by
    calc
      _ = ENNReal.ofReal (realBernoulliPMF p hp0 hp1 true).toReal :=
        (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
      _ = _ := congrArg ENNReal.ofReal (realBernoulliPMF_apply_true_toReal p hp0 hp1)
  have hfalse : realBernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by
    calc
      _ = ENNReal.ofReal (realBernoulliPMF p hp0 hp1 false).toReal :=
        (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
      _ = _ := congrArg ENNReal.ofReal (realBernoulliPMF_apply_false_toReal p hp0 hp1)
  simp [sourceAppendixBTransitionKernel, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hX, htrue, hfalse, binaryRatingScore, Set.indicator,
    mul_comm, add_comm]

/-- The true finite-sample law at `n+1` is obtained by appending a fresh Bernoulli. -/
theorem sourceBernoulliScoreLaw_succ (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sourceBernoulliScoreLaw (n + 1) p hp0 hp1 =
      (sourceBernoulliScoreLaw n p hp0 hp1).bind fun oldScore =>
        (realBernoulliPMF p hp0 hp1).map
          (fun fresh => sourceScoreAfterRating n oldScore (binaryRatingScore fresh)) := by
  unfold sourceBernoulliScoreLaw
  rw [sourceFiniteIidLaw_append, PMF.map_bind, PMF.bind_map]
  congr 1
  funext past
  rw [PMF.map_comp]
  congr 1
  funext fresh
  exact sourceFiniteRatingMean_snoc n past fresh

/-- Integrating a score observable is a genuine finite iid expectation. -/
theorem lintegral_sourceBernoulliScoreLaw (n : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(sourceBernoulliScoreLaw n p hp0 hp1).toMeasure =
      ∑ sample : Fin n → Bool,
        pmfProduct (Fin n) Bool (realBernoulliPMF p hp0 hp1) sample *
          f (sourceFiniteRatingMean n sample) := by
  unfold sourceBernoulliScoreLaw
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    lintegral_map hf (measurable_of_countable _), lintegral_fintype]
  apply Finset.sum_congr rfl
  intro sample _
  rw [PMF.toMeasure_apply_singleton _ sample (measurableSet_singleton sample)]
  exact mul_comm _ _

/-- For a fixed old count, the probability of a measurable score set is measurable. -/
theorem sourceAppendixBTransitionMass_measurable_oldScore (n : ℕ) (β : ℝ → ℝ)
    (θ : ℝ) (X : Set ℝ) (hX : MeasurableSet X) :
    Measurable (fun oldScore => sourceAppendixBTransitionMass n β θ oldScore X) := by
  classical
  have hpos : Measurable (fun x => sourceScoreAfterRating n x 1) := by
    unfold sourceScoreAfterRating
    fun_prop
  have hneg : Measurable (fun x => sourceScoreAfterRating n x 0) := by
    unfold sourceScoreAfterRating
    fun_prop
  have hiPos : Measurable (fun x => if sourceScoreAfterRating n x 1 ∈ X
      then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite (hX.preimage hpos) measurable_const
  have hiNeg : Measurable (fun x => if sourceScoreAfterRating n x 0 ∈ X
      then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite (hX.preimage hneg) measurable_const
  simpa [sourceAppendixBTransitionMass, sourceAppendixBTransitionKernel,
    Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hX, smul_eq_mul,
    Set.indicator] using
    ((measurable_const : Measurable (fun _ : ℝ => ENNReal.ofReal (β θ))).mul hiPos).add
      ((measurable_const : Measurable (fun _ : ℝ => ENNReal.ofReal (1 - β θ))).mul hiNeg)

/-- The conditional score laws obey the atomic transition on each measurable set. -/
theorem sourceBernoulliScoreLaw_succ_apply (n : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Set ℝ) (hX : MeasurableSet X) :
    (sourceBernoulliScoreLaw (n + 1) p hp0 hp1).toMeasure X =
      ∫⁻ oldScore, sourceAppendixBTransitionMass n (fun _ => p) 0 oldScore X
        ∂(sourceBernoulliScoreLaw n p hp0 hp1).toMeasure := by
  rw [lintegral_sourceBernoulliScoreLaw n p hp0 hp1 _
    (sourceAppendixBTransitionMass_measurable_oldScore n (fun _ => p) 0 X hX)]
  unfold sourceBernoulliScoreLaw
  rw [sourceFiniteIidLaw_append, PMF.map_bind, PMF.toMeasure_bind_apply _ _ _ hX,
    tsum_fintype]
  apply Finset.sum_congr rfl
  intro past _
  congr 1
  rw [PMF.map_comp]
  have hscore :
      sourceFiniteRatingMean (n + 1) ∘ @Fin.snoc n (fun _ => Bool) past =
        fun fresh => sourceScoreAfterRating n (sourceFiniteRatingMean n past)
          (binaryRatingScore fresh) := by
    funext fresh
    exact sourceFiniteRatingMean_snoc n past fresh
  rw [hscore, sourceBernoulli_append_measure]
  rfl

/-- Source floor match counts can increase only by zero or one per period. -/
theorem sourceMatchingCount_succ_cases (k : ℕ) (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) {θ : ℝ} (hθ : θ ∈ sourceQualityDomain) :
    sourceMatchingCount (k + 1) g θ = sourceMatchingCount k g θ ∨
      sourceMatchingCount (k + 1) g θ = sourceMatchingCount k g θ + 1 := by
  obtain ⟨c, hc, hcg⟩ := hg.2.2
  have hg0 : 0 ≤ g θ := (hc.trans (hcg θ hθ)).le
  have hg1 : g θ ≤ 1 := hg.2.1 θ hθ
  have hnonneg : 0 ≤ (k : ℝ) * g θ := mul_nonneg (Nat.cast_nonneg _) hg0
  have hlo : sourceMatchingCount k g θ ≤ sourceMatchingCount (k + 1) g θ := by
    apply Nat.floor_mono
    push_cast
    nlinarith
  have hhi : sourceMatchingCount (k + 1) g θ ≤ sourceMatchingCount k g θ + 1 := by
    unfold sourceMatchingCount
    have hle : ((k + 1 : ℕ) : ℝ) * g θ ≤ (k : ℝ) * g θ + 1 := by
      push_cast
      nlinarith
    have hfloor := Nat.floor_mono hle
    simpa [Nat.floor_add_one hnonneg] using hfloor
  omega

/-- Each atom of the source Bernoulli law is measurable in its success probability. -/
theorem measurable_realBernoulliPMF_atom (β : ℝ → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) (b : Bool) :
    Measurable (fun θ => realBernoulliPMF (β θ) (hβ0 θ) (hβ1 θ) b) := by
  have hmass : ∀ θ, realBernoulliPMF (β θ) (hβ0 θ) (hβ1 θ) b =
      ENNReal.ofReal (if b then β θ else 1 - β θ) := by
    intro θ
    cases b
    · change realBernoulliPMF (β θ) (hβ0 θ) (hβ1 θ) false = ENNReal.ofReal (1 - β θ)
      calc
        _ = ENNReal.ofReal (realBernoulliPMF (β θ) (hβ0 θ) (hβ1 θ) false).toReal :=
          (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
        _ = _ := congrArg ENNReal.ofReal (realBernoulliPMF_apply_false_toReal _ _ _)
    · change realBernoulliPMF (β θ) (hβ0 θ) (hβ1 θ) true = ENNReal.ofReal (β θ)
      calc
        _ = ENNReal.ofReal (realBernoulliPMF (β θ) (hβ0 θ) (hβ1 θ) true).toReal :=
          (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
        _ = _ := congrArg ENNReal.ofReal (realBernoulliPMF_apply_true_toReal _ _ _)
  simp_rw [hmass]
  cases b
  · exact (measurable_const.sub hβ).ennreal_ofReal
  · exact hβ.ennreal_ofReal

/-- Set probabilities of a fixed finite source sample are measurable in quality. -/
theorem measurable_sourceBernoulliScoreLaw_apply (n : ℕ) (β : ℝ → ℝ)
    (hβ : Measurable β) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (X : Set ℝ) (hX : MeasurableSet X) :
    Measurable (fun θ => (sourceBernoulliScoreLaw n (β θ) (hβ0 θ) (hβ1 θ)).toMeasure X) := by
  classical
  have hsample (sample : Fin n → Bool) :
      Measurable (fun θ => pmfProduct (Fin n) Bool
        (realBernoulliPMF (β θ) (hβ0 θ) (hβ1 θ)) sample) := by
    simp_rw [pmfProduct_apply]
    exact Finset.measurable_fun_prod _ fun i _ =>
      measurable_realBernoulliPMF_atom β hβ hβ0 hβ1 (sample i)
  have hsum : Measurable (fun θ => ∑ sample : Fin n → Bool,
      if sourceFiniteRatingMean n sample ∈ X then
        pmfProduct (Fin n) Bool (realBernoulliPMF (β θ) (hβ0 θ) (hβ1 θ)) sample else 0) := by
    apply Finset.measurable_fun_sum
    intro sample _
    by_cases hx : sourceFiniteRatingMean n sample ∈ X
    · simpa only [if_pos hx] using hsample sample
    · simp only [if_neg hx]
      exact measurable_const
  convert hsum using 1
  funext θ
  rw [sourceBernoulliScoreLaw,
    PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) hX,
    PMF.toMeasure_apply_fintype]
  rfl

/-- The actual empirical-score distribution, as a measurable conditional kernel. -/
def sourceBernoulliScoreKernel (count : ℝ → ℕ) (hcount : Measurable count)
    (β : ℝ → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) : ProbabilityTheory.Kernel ℝ ℝ where
  toFun (θ : ℝ) := (sourceBernoulliScoreLaw (count θ) (β θ) (hβ0 θ) (hβ1 θ)).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe
      (fun θ => (sourceBernoulliScoreLaw (count θ) (β θ) (hβ0 θ) (hβ1 θ)).toMeasure)
      fun X hX => ?_
    have hfamily : Measurable (fun w : ℕ × ℝ =>
        (sourceBernoulliScoreLaw w.1 (β w.2) (hβ0 w.2) (hβ1 w.2)).toMeasure X) := by
      apply measurable_from_prod_countable_right
      intro n
      change Measurable (fun θ =>
        (sourceBernoulliScoreLaw n (β θ) (hβ0 θ) (hβ1 θ)).toMeasure X)
      exact measurable_sourceBernoulliScoreLaw_apply n β hβ hβ0 hβ1 X hX
    simpa only [Function.comp_def] using hfamily.comp (hcount.prodMk measurable_id)

instance sourceBernoulliScoreKernel.isMarkovKernel (count : ℝ → ℕ)
    (hcount : Measurable count) (β : ℝ → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) :
    IsMarkovKernel (sourceBernoulliScoreKernel count hcount β hβ hβ0 hβ1) where
  isProbabilityMeasure θ := by
    change IsProbabilityMeasure
      (sourceBernoulliScoreLaw (count θ) (β θ) (hβ0 θ) (hβ1 θ)).toMeasure
    infer_instance

/-- The actual joint law of uniform source quality and its conditional sample mean. -/
def sourceBernoulliPopulationState (count : ℝ → ℕ) (hcount : Measurable count)
    (β : ℝ → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) : SourceSystemState :=
  populationQualityMeasure ⊗ₘ sourceBernoulliScoreKernel count hcount β hβ hβ0 hβ1

/-- A rectangle of the actual joint law is the mixture of actual conditional score laws. -/
theorem sourceBernoulliPopulationState_rectangle (count : ℝ → ℕ) (hcount : Measurable count)
    (β : ℝ → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (Θ X : Set ℝ) (hΘ : MeasurableSet Θ) (hX : MeasurableSet X) :
    sourceBernoulliPopulationState count hcount β hβ hβ0 hβ1 (Θ ×ˢ X) =
      ∫⁻ θ in Θ,
        (sourceBernoulliScoreLaw (count θ) (β θ) (hβ0 θ) (hβ1 θ)).toMeasure X
          ∂populationQualityMeasure := by
  exact Measure.compProd_apply_prod hΘ hX

/-- The continuum quality law is a probability measure. -/
theorem populationQualityMeasure_probability : IsProbabilityMeasure populationQualityMeasure := by
  constructor
  simp [populationQualityMeasure, sourceQualityDomain]

/-- The constructed state has unit total mass, without assuming a state-evolution equation. -/
theorem sourceBernoulliPopulationState_probability (count : ℝ → ℕ)
    (hcount : Measurable count) (β : ℝ → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) :
    IsProbabilityMeasure (sourceBernoulliPopulationState count hcount β hβ hβ0 hβ1) := by
  letI := populationQualityMeasure_probability
  unfold sourceBernoulliPopulationState
  infer_instance

/-- Source quality is preserved by the conditional sampling construction. -/
theorem sourceBernoulliPopulationState_quality_support (count : ℝ → ℕ)
    (hcount : Measurable count) (β : ℝ → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) :
    ∀ᵐ z ∂sourceBernoulliPopulationState count hcount β hβ hβ0 hβ1,
      z.1 ∈ sourceQualityDomain := by
  exact Measure.ae_compProd_of_ae_fst _ measurableSet_Icc
    (ae_restrict_mem measurableSet_Icc)

/-- The literal finite Bernoulli sample has the source Binomial success-count law. -/
theorem sourceBernoulli_success_count_probability (n j : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfProb (pmfProduct (Fin n) Bool (realBernoulliPMF p hp0 hp1))
        (fun sample => (successIndexSet (fun b : Bool => b = true) sample).card = j) =
      (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
  rw [pmfProduct_prob_successIndexSet_card_eq]
  simp [pmfProb, pmfExp]

/-- Every finite binary empirical mean is a valid source reputation score. -/
theorem sourceFiniteRatingMean_mem_Icc (n : ℕ) (sample : Fin n → Bool) :
    sourceFiniteRatingMean n sample ∈ Icc (0 : ℝ) 1 := by
  have hlo : 0 ≤ finiteIidScoreSum binaryRatingScore sample := by
    apply Finset.sum_nonneg
    intro i _
    cases sample i <;> norm_num
  have hhi : finiteIidScoreSum binaryRatingScore sample ≤ (n : ℝ) := by
    calc
      finiteIidScoreSum binaryRatingScore sample ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        cases sample i <;> norm_num
      _ = (n : ℝ) := by simp
  by_cases hn : n = 0
  · subst n
    simp [sourceFiniteRatingMean, finiteIidScoreSum]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    change 0 ≤ (n : ℝ)⁻¹ * finiteIidScoreSum binaryRatingScore sample ∧
      (n : ℝ)⁻¹ * finiteIidScoreSum binaryRatingScore sample ≤ 1
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hnpos.le) hlo
    · calc
        (n : ℝ)⁻¹ * finiteIidScoreSum binaryRatingScore sample ≤ (n : ℝ)⁻¹ * n :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hnpos.le)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hnpos)

/-- The actual conditional score law is supported on the source score interval. -/
theorem sourceBernoulliScoreLaw_score_support (n : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂(sourceBernoulliScoreLaw n p hp0 hp1).toMeasure,
      x ∈ Icc (0 : ℝ) 1 := by
  unfold sourceBernoulliScoreLaw
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _)]
  exact (ae_map_iff (measurable_of_countable _).aemeasurable measurableSet_Icc).2
    (Filter.Eventually.of_forall fun sample => sourceFiniteRatingMean_mem_Icc n sample)

/-- The actual population state is supported on quality-score pairs in the unit square. -/
theorem sourceBernoulliPopulationState_support (count : ℝ → ℕ)
    (hcount : Measurable count) (β : ℝ → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) :
    ∀ᵐ z ∂sourceBernoulliPopulationState count hcount β hβ hβ0 hβ1,
      z ∈ sourceQualityDomain ×ˢ Icc (0 : ℝ) 1 := by
  have hscore : ∀ᵐ z ∂sourceBernoulliPopulationState count hcount β hβ hβ0 hβ1,
      z.2 ∈ Icc (0 : ℝ) 1 := by
    apply Measure.ae_compProd_of_ae_ae (measurable_snd measurableSet_Icc)
    exact Filter.Eventually.of_forall fun θ =>
      sourceBernoulliScoreLaw_score_support (count θ) (β θ) (hβ0 θ) (hβ1 θ)
  exact (sourceBernoulliPopulationState_quality_support count hcount β hβ hβ0 hβ1).and hscore

/-- Joint measurability of the source atomic transition probability. -/
theorem sourceAppendixBTransitionMass_measurable (count : ℝ → ℕ)
    (hcount : Measurable count) (β : ℝ → ℝ) (hβ : Measurable β)
    (X : Set ℝ) (hX : MeasurableSet X) :
    Measurable (fun z : ℝ × ℝ => sourceAppendixBTransitionMass (count z.1) β z.1 z.2 X) := by
  classical
  have hfixed (n : ℕ) : Measurable (fun z : ℝ × ℝ =>
      sourceAppendixBTransitionMass n β z.1 z.2 X) := by
    have hpos : Measurable (fun z : ℝ × ℝ => sourceScoreAfterRating n z.2 1) := by
      unfold sourceScoreAfterRating
      fun_prop
    have hneg : Measurable (fun z : ℝ × ℝ => sourceScoreAfterRating n z.2 0) := by
      unfold sourceScoreAfterRating
      fun_prop
    have hiPos : Measurable (fun z : ℝ × ℝ =>
        if sourceScoreAfterRating n z.2 1 ∈ X then (1 : ℝ≥0∞) else 0) :=
      measurable_const.ite (hX.preimage hpos) measurable_const
    have hiNeg : Measurable (fun z : ℝ × ℝ =>
        if sourceScoreAfterRating n z.2 0 ∈ X then (1 : ℝ≥0∞) else 0) :=
      measurable_const.ite (hX.preimage hneg) measurable_const
    simpa [sourceAppendixBTransitionMass, sourceAppendixBTransitionKernel,
      Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hX, smul_eq_mul,
      Set.indicator] using
      (((hβ.comp measurable_fst).ennreal_ofReal).mul hiPos).add
        ((((measurable_const : Measurable (fun _ : ℝ × ℝ => (1 : ℝ))).sub
          (hβ.comp measurable_fst)).ennreal_ofReal).mul hiNeg)
  have hfamily : Measurable (fun w : ℕ × (ℝ × ℝ) =>
      sourceAppendixBTransitionMass w.1 β w.2.1 w.2.2 X) := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun z : ℝ × ℝ => sourceAppendixBTransitionMass n β z.1 z.2 X)
    exact hfixed n
  simpa only [Function.comp_def] using
    hfamily.comp ((hcount.comp measurable_fst).prodMk measurable_id)

/-- A zero-or-one increase in the actual sample count gives the population rectangle law. -/
theorem sourceBernoulliPopulationState_step
    (count nextCount : ℝ → ℕ) (hcount : Measurable count) (hnext : Measurable nextCount)
    (β : ℝ → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hstep : ∀ θ ∈ sourceQualityDomain,
      nextCount θ = count θ ∨ nextCount θ = count θ + 1)
    (Θ X : Set ℝ) (hΘ : MeasurableSet Θ) (hX : MeasurableSet X) :
    let active := {θ | nextCount θ = count θ + 1}
    sourceBernoulliPopulationState nextCount hnext β hβ hβ0 hβ1 (Θ ×ˢ X) =
      ∫⁻ z in ((Θ ∩ active) ×ˢ univ),
        sourceAppendixBTransitionMass (count z.1) β z.1 z.2 X
          ∂sourceBernoulliPopulationState count hcount β hβ hβ0 hβ1 +
        sourceBernoulliPopulationState count hcount β hβ hβ0 hβ1 ((Θ \ active) ×ˢ X) := by
  classical
  dsimp only
  let active := {θ | nextCount θ = count θ + 1}
  have hactive : MeasurableSet active :=
    measurableSet_eq_fun hnext (hcount.add_const 1)
  rw [sourceBernoulliPopulationState_rectangle _ _ _ _ _ _ _ _ hΘ hX]
  rw [sourceBernoulliPopulationState,
    Measure.setLIntegral_compProd
      (sourceAppendixBTransitionMass_measurable count hcount β hβ X hX)
      (hΘ.inter hactive) MeasurableSet.univ]
  rw [Measure.compProd_apply_prod (hΘ.diff hactive) hX]
  simp only [Measure.restrict_univ]
  rw [← lintegral_inter_add_diff
    (fun θ => (sourceBernoulliScoreLaw (nextCount θ) (β θ) (hβ0 θ) (hβ1 θ)).toMeasure X)
    Θ hactive]
  apply congrArg₂ (· + ·)
  · apply setLIntegral_congr_fun (hΘ.inter hactive)
    intro θ hθ
    change (sourceBernoulliScoreLaw (nextCount θ) (β θ) (hβ0 θ) (hβ1 θ)).toMeasure X = _
    rw [show nextCount θ = count θ + 1 from hθ.2]
    exact sourceBernoulliScoreLaw_succ_apply (count θ) (β θ) (hβ0 θ) (hβ1 θ) X hX
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hΘ.diff hactive),
      ae_restrict_of_ae (ae_restrict_mem (μ := volume) measurableSet_Icc)] with θ hθ hquality
    have hsame : nextCount θ = count θ := by
      rcases hstep θ hquality with h | h
      · exact h
      · exact False.elim (hθ.2 h)
    simp only [hsame]
    rfl

/-- The source empirical-score definition agrees with the finite-sample statistic. -/
theorem sourceFiniteRatingMean_eq_empirical_score (rating : ℕ → Bool) (n : ℕ) :
    sourceFiniteRatingMean n (fun i => rating i.val) =
      sourceEmpiricalReputationScore rating n := by
  exact (sourceEmpiricalReputationScore_eq_binary_sample_average rating n).symm

/-- The matching function is extended by zero only outside the realized source qualities. -/
def sourceStateMatchingExtension (g : ℝ → ℝ) : ℝ → ℝ :=
  populationSourceExtension (fun θ : sourceQualityDomain => g θ.val)

theorem sourceStateMatchingExtension_eq (g : ℝ → ℝ) {θ : ℝ}
    (hθ : θ ∈ sourceQualityDomain) : sourceStateMatchingExtension g θ = g θ := by
  simp [sourceStateMatchingExtension, populationSourceExtension, hθ]

/-- Source monotonicity gives measurability on the source domain and of its zero extension. -/
theorem sourceStateMatchingExtension_measurable (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) : Measurable (sourceStateMatchingExtension g) := by
  have hmono : Monotone (fun θ : sourceQualityDomain => g θ.val) := by
    intro a b hab
    exact hg.1 a.property b.property hab
  exact populationSourceExtension_measurable _ hmono.measurable

theorem sourceStateMatchingExtension_matching (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) : SourceMatchingFunction (sourceStateMatchingExtension g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [sourceStateMatchingExtension_eq g ha, sourceStateMatchingExtension_eq g hb]
    exact hg.1 ha hb hab
  · intro θ hθ
    rw [sourceStateMatchingExtension_eq g hθ]
    exact hg.2.1 θ hθ
  · obtain ⟨c, hc, hcg⟩ := hg.2.2
    refine ⟨c, hc, ?_⟩
    intro θ hθ
    rw [sourceStateMatchingExtension_eq g hθ]
    exact hcg θ hθ

theorem sourceStateMatchingCount_measurable (k : ℕ) (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) :
    Measurable (sourceMatchingCount k (sourceStateMatchingExtension g)) := by
  exact (measurable_const.mul (sourceStateMatchingExtension_measurable g hg)).nat_floor

/-- The actual source population state at time `k`, with no conditions outside `[0,1]`. -/
def sourceActualSystemState (k : ℕ) (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (β : sourceQualityDomain → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) : SourceSystemState :=
  sourceBernoulliPopulationState
    (sourceMatchingCount k (sourceStateMatchingExtension g))
    (sourceStateMatchingCount_measurable k g hg)
    (populationSourceExtension β) (populationSourceExtension_measurable β hβ)
    (populationSourceExtension_nonneg β hβ0) (populationSourceExtension_le_one β hβ1)

/-- The actual source population law is a probability measure. -/
theorem sourceActualSystemState_probability (k : ℕ) (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) (β : sourceQualityDomain → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) :
    IsProbabilityMeasure (sourceActualSystemState k g hg β hβ hβ0 hβ1) := by
  exact sourceBernoulliPopulationState_probability _ _ _ _ _ _

/-- The actual source joint law has quality and reputation in their stated domains. -/
theorem sourceActualSystemState_support (k : ℕ) (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) (β : sourceQualityDomain → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1) :
    ∀ᵐ z ∂sourceActualSystemState k g hg β hβ hβ0 hβ1,
      z ∈ sourceQualityDomain ×ˢ Icc (0 : ℝ) 1 := by
  exact sourceBernoulliPopulationState_support _ _ _ _ _ _

/-- Outside-support choices of matching function do not affect the state update. -/
theorem sourceAppendixBStateUpdateMass_congr_matching_on_quality
    (k : ℕ) (g g' β : ℝ → ℝ) (state : SourceSystemState)
    (hstate : ∀ᵐ z ∂state, z.1 ∈ sourceQualityDomain)
    (hgg : ∀ θ ∈ sourceQualityDomain, g θ = g' θ) (Θ X : Set ℝ) :
    sourceAppendixBStateUpdateMass k g β state Θ X =
      sourceAppendixBStateUpdateMass k g' β state Θ X := by
  have hactive : ∀ θ ∈ sourceQualityDomain,
      (θ ∈ sourceAppendixBActiveSet k g ↔ θ ∈ sourceAppendixBActiveSet k g') := by
    intro θ hθ
    simp only [sourceAppendixBActiveSet, Set.mem_setOf_eq, sourceMatchingCount, hgg θ hθ]
  have hset : ((Θ ∩ sourceAppendixBActiveSet k g) ×ˢ univ) =ᵐ[state]
      ((Θ ∩ sourceAppendixBActiveSet k g') ×ˢ univ) := by
    filter_upwards [hstate] with z hz
    apply propext
    change (z ∈ (Θ ∩ sourceAppendixBActiveSet k g) ×ˢ univ) ↔
      (z ∈ (Θ ∩ sourceAppendixBActiveSet k g') ×ˢ univ)
    simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, and_true, hactive z.1 hz]
  have hinactive : ((Θ \ sourceAppendixBActiveSet k g) ×ˢ X) =ᵐ[state]
      ((Θ \ sourceAppendixBActiveSet k g') ×ˢ X) := by
    filter_upwards [hstate] with z hz
    apply propext
    change (z ∈ (Θ \ sourceAppendixBActiveSet k g) ×ˢ X) ↔
      (z ∈ (Θ \ sourceAppendixBActiveSet k g') ×ˢ X)
    simp only [Set.mem_prod, Set.mem_diff, hactive z.1 hz]
  unfold sourceAppendixBStateUpdateMass
  apply congrArg₂ (· + ·)
  · rw [Measure.restrict_congr_set hset]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hstate] with z hz
    simp only [sourceMatchingCount, hgg z.1 hz]
  · exact measure_congr hinactive

/--
Appendix B.1's forward rectangle law for the actual Bernoulli population.
The active set and transition come from the literal source floor counts;
the update identity is derived from independent sample append, not assumed.
Only the probability function on the realized quality domain is required to
be measurable. Monotone source rating functions provide that measurability.
-/
theorem sourceActualSystemState_evolution (k : ℕ) (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) (β : sourceQualityDomain → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (Θ X : Set ℝ) (hΘ : MeasurableSet Θ) (hX : MeasurableSet X) :
    sourceActualSystemState (k + 1) g hg β hβ hβ0 hβ1 (Θ ×ˢ X) =
      sourceAppendixBStateUpdateMass k g (populationSourceExtension β)
        (sourceActualSystemState k g hg β hβ hβ0 hβ1) Θ X := by
  have hext :
      sourceActualSystemState (k + 1) g hg β hβ hβ0 hβ1 (Θ ×ˢ X) =
        sourceAppendixBStateUpdateMass k (sourceStateMatchingExtension g)
          (populationSourceExtension β)
          (sourceActualSystemState k g hg β hβ hβ0 hβ1) Θ X := by
    exact sourceBernoulliPopulationState_step
      (sourceMatchingCount k (sourceStateMatchingExtension g))
      (sourceMatchingCount (k + 1) (sourceStateMatchingExtension g))
      (sourceStateMatchingCount_measurable k g hg)
      (sourceStateMatchingCount_measurable (k + 1) g hg)
      (populationSourceExtension β) (populationSourceExtension_measurable β hβ)
      (populationSourceExtension_nonneg β hβ0) (populationSourceExtension_le_one β hβ1)
      (fun θ hθ => sourceMatchingCount_succ_cases k (sourceStateMatchingExtension g)
        (sourceStateMatchingExtension_matching g hg) hθ) Θ X hΘ hX
  refine hext.trans ?_
  apply sourceAppendixBStateUpdateMass_congr_matching_on_quality
  · filter_upwards [sourceActualSystemState_support k g hg β hβ hβ0 hβ1] with z hz
    exact hz.1
  · intro θ hθ
    exact sourceStateMatchingExtension_eq g hθ

/-- The empty source sample has the stipulated zero reputation. -/
theorem sourceBernoulliScoreLaw_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sourceBernoulliScoreLaw 0 p hp0 hp1 = PMF.pure 0 := by
  unfold sourceBernoulliScoreLaw
  have hmean : sourceFiniteRatingMean 0 = fun _ : Fin 0 → Bool => (0 : ℝ) := by
    funext sample
    simp [sourceFiniteRatingMean, finiteIidScoreSum]
  rw [hmean]
  exact PMF.map_const _ _

/-- The population construction retains the source's uniform continuum quality marginal. -/
theorem sourceActualSystemState_quality_marginal (k : ℕ) (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) (β : sourceQualityDomain → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (Θ : Set ℝ) (hΘ : MeasurableSet Θ) :
    sourceActualSystemState k g hg β hβ hβ0 hβ1 (Θ ×ˢ univ) =
      populationQualityMeasure Θ := by
  unfold sourceActualSystemState
  rw [sourceBernoulliPopulationState_rectangle _ _ _ _ _ _ _ _ hΘ MeasurableSet.univ]
  simp

/-- At source time zero, every item has zero score and uniform quality. -/
theorem sourceActualSystemState_initial (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (β : sourceQualityDomain → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (Θ X : Set ℝ) (hΘ : MeasurableSet Θ) (hX : MeasurableSet X) :
    sourceActualSystemState 0 g hg β hβ hβ0 hβ1 (Θ ×ˢ X) =
      populationQualityMeasure Θ * Measure.dirac (0 : ℝ) X := by
  unfold sourceActualSystemState
  rw [sourceBernoulliPopulationState_rectangle _ _ _ _ _ _ _ _ hΘ hX]
  simp [sourceMatchingCount, sourceBernoulliScoreLaw_zero, PMF.toMeasure_pure, mul_comm]

end
end GJ19OptimalBinaryRatingSystems

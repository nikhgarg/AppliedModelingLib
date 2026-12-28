import GJ19OptimalBinaryRatingSystems.ContinuumTheorems
import GJ19OptimalBinaryRatingSystems.SourceDefinitions
import GJ19OptimalBinaryRatingSystems.PopulationSpearmanBridge
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Pseudo.Basic

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Filter Topology AppliedModelingLib.Probability

/-- An infinite bounded set of probabilities contains infinitely many values
inside an arbitrarily small metric ball. -/
private theorem infinite_probability_values_in_small_ball
    {S : Set ℝ} (hS : S.Infinite) (hbound : S ⊆ Set.Icc 0 1)
    {radius : ℝ} (hradius : 0 < radius) :
    ∃ center : ℝ, (S ∩ Metric.ball center radius).Infinite := by
  obtain ⟨centers, hcenters, hcover⟩ :=
    Metric.totallyBounded_iff.mp
      ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).totallyBounded.subset hbound)
      radius hradius
  by_contra hnone
  have hfinite : ∀ center ∈ centers, (S ∩ Metric.ball center radius).Finite := by
    intro center _
    by_contra hnotfinite
    exact hnone ⟨center, hnotfinite⟩
  have hfinite_union := hcenters.biUnion hfinite
  apply hS
  apply hfinite_union.subset
  intro x hx
  obtain ⟨center, hcenter, hball⟩ := Set.mem_iUnion₂.mp (hcover hx)
  exact Set.mem_iUnion₂.mpr ⟨center, hcenter, hx, hball⟩

/-- A nonfinite monotone source rating curve contains two separated quality
intervals with unequal probabilities and arbitrarily small probability span.
The four bounding probabilities are strictly interior, even when the infinite
set of levels accumulates at probability zero or one. -/
theorem lemmaC4_nonfinite_monotone_exists_small_probability_rectangle
    (successProb : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hnotfinite : ¬ lemmaC4FiniteRangeOnIoo successProb 0 1)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ a b c d : ℝ,
      a ∈ Set.Ioo (0 : ℝ) 1 ∧ b ∈ Set.Ioo (0 : ℝ) 1 ∧
      c ∈ Set.Ioo (0 : ℝ) 1 ∧ d ∈ Set.Ioo (0 : ℝ) 1 ∧
      a < b ∧ b < c ∧ c < d ∧
      0 < successProb a ∧ successProb d < 1 ∧
      successProb b < successProb c ∧ successProb d - successProb a < eta := by
  classical
  let S := (successProb '' Set.Ioo (0 : ℝ) 1) \ ({0, 1} : Set ℝ)
  have hInfinite : (successProb '' Set.Ioo (0 : ℝ) 1).Infinite := hnotfinite
  have hS : S.Infinite := hInfinite.diff ((Set.finite_singleton (1 : ℝ)).insert 0)
  have hbound : S ⊆ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨θ, hθ, rfl⟩ := hp.1
    exact hprob θ ⟨hθ.1.le, hθ.2.le⟩
  obtain ⟨center, hcenter⟩ := infinite_probability_values_in_small_ball hS hbound
    (by linarith : 0 < eta / 2)
  obtain ⟨values, hvalues, hcard⟩ := hcenter.exists_subset_card_eq 4
  let p : Fin 4 ↪o ℝ := values.orderEmbOfFin hcard
  have hpoint : ∀ i : Fin 4,
      ∃ θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧ successProb θ = p i ∧
        0 < p i ∧ p i < 1 ∧ dist (p i) center < eta / 2 := by
    intro i
    have hpi := hvalues (values.orderEmbOfFin_mem hcard i)
    change p i ∈ S ∩ Metric.ball center (eta / 2) at hpi
    obtain ⟨θ, hθ, hθp⟩ := hpi.1.1
    have hprobθ := hprob θ ⟨hθ.1.le, hθ.2.le⟩
    have hp0 : p i ≠ 0 := by
      intro heq
      exact hpi.1.2 (by simp [heq])
    have hp1 : p i ≠ 1 := by
      intro heq
      exact hpi.1.2 (by simp [heq])
    refine ⟨θ, hθ, hθp, ?_, ?_, hpi.2⟩
    · rw [hθp] at hprobθ
      exact lt_of_le_of_ne hprobθ.1 hp0.symm
    · rw [hθp] at hprobθ
      exact lt_of_le_of_ne hprobθ.2 hp1
  choose theta htheta htheta_prob hp0 hp1 hpdist using hpoint
  have htheta_strict : StrictMono theta := by
    intro i j hij
    by_contra hnot
    have hji : theta j ≤ theta i := le_of_not_gt hnot
    have hprobji := hmono
      ⟨(htheta j).1.le, (htheta j).2.le⟩
      ⟨(htheta i).1.le, (htheta i).2.le⟩ hji
    rw [htheta_prob j, htheta_prob i] at hprobji
    exact (not_le_of_gt (p.strictMono hij)) hprobji
  refine ⟨theta 0, theta 1, theta 2, theta 3,
    htheta 0, htheta 1, htheta 2, htheta 3,
    htheta_strict (by decide : (0 : Fin 4) < 1),
    htheta_strict (by decide : (1 : Fin 4) < 2),
    htheta_strict (by decide : (2 : Fin 4) < 3), ?_, ?_, ?_, ?_⟩
  · rw [htheta_prob 0]
    exact hp0 0
  · rw [htheta_prob 3]
    exact hp1 3
  · rw [htheta_prob 1, htheta_prob 2]
    exact p.strictMono (by decide : (1 : Fin 4) < 2)
  · rw [htheta_prob 3, htheta_prob 0]
    have hzero := abs_lt.mp (by simpa only [Real.dist_eq] using hpdist 0)
    have hthree := abs_lt.mp (by simpa only [Real.dist_eq] using hpdist 3)
    linarith

/-- Monotonicity on the source interval, rather than on all real qualities,
is sufficient to equate the finite-step and finite-range predicates. -/
theorem lemmaC4FiniteStepOnIoo_iff_finiteRange_of_monotoneOn
    (successProb : ℝ → ℝ) (hmono : MonotoneOn successProb (Set.Ioo (0 : ℝ) 1)) :
    lemmaC4FiniteStepOnIoo successProb 0 1 ↔ lemmaC4FiniteRangeOnIoo successProb 0 1 := by
  constructor
  · exact And.left
  · intro hfinite
    refine ⟨hfinite, ?_⟩
    intro x hx y hy z hz hxy hyz hxz
    have hlow := hmono hx hy hxy
    have hhigh := hmono hy hz hyz
    rw [← hxz] at hhigh
    exact le_antisymm hhigh hlow

/-- A positive integrable source weight has a positive-measure subregion
where it is bounded below by a positive constant. Continuity of the weight
and positivity on the diagonal are unnecessary. -/
theorem lemmaC4_exists_positive_weight_subregion
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (weight : Ω → ℝ) (hweight : Integrable weight μ)
    {region : Set Ω} (hregion : MeasurableSet region) (hregion_pos : μ region ≠ 0)
    (hweight_pos : ∀ x ∈ region, 0 < weight x) :
    ∃ subset : Set Ω, MeasurableSet subset ∧ subset ⊆ region ∧ μ subset ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ.restrict subset, c ≤ weight x := by
  let w := hweight.aestronglyMeasurable.mk weight
  have hwmeas : Measurable w := hweight.aestronglyMeasurable.measurable_mk
  have hweq : weight =ᵐ[μ] w := hweight.aestronglyMeasurable.ae_eq_mk
  let subsets : ℕ → Set Ω := fun n => region ∩ {x | 1 / ((n : ℝ) + 1) ≤ w x}
  have hsubmeas : ∀ n, MeasurableSet (subsets n) := by
    intro n
    exact hregion.inter (measurableSet_le measurable_const hwmeas)
  have hcover : ∀ᵐ x ∂μ, x ∈ region → x ∈ ⋃ n : ℕ, subsets n := by
    filter_upwards [hweq] with x hx
    intro hxregion
    have hwpos : 0 < w x := by rw [← hx]; exact hweight_pos x hxregion
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hwpos
    exact Set.mem_iUnion.mpr ⟨n, hxregion, hn.le⟩
  have hexists : ∃ n : ℕ, μ (subsets n) ≠ 0 := by
    by_contra hnone
    have hzero : ∀ n : ℕ, μ (subsets n) = 0 := by
      intro n
      by_contra hn
      exact hnone ⟨n, hn⟩
    have hUnion := measure_iUnion_null hzero
    have hle : μ region ≤ μ (⋃ n : ℕ, subsets n) := measure_mono_ae hcover
    exact hregion_pos (le_antisymm (hUnion ▸ hle) (zero_le _))
  obtain ⟨n, hn⟩ := hexists
  refine ⟨subsets n, hsubmeas n, Set.inter_subset_left, hn,
    1 / ((n : ℝ) + 1), (by positivity), ?_⟩
  filter_upwards [ae_restrict_of_ae hweq, ae_restrict_mem (hsubmeas n)] with x hx hxsub
  rw [hx]
  exact hxsub.2

/-- Source-bounded matching rates and a probability width at most one half
give a pairwise error exponent at most twice that width. -/
theorem lemmaC4_source_pairwise_rate_le_twice_width
    {gHi gLo pHi pLo : ℝ}
    (hgHi : 0 < gHi) (hgLo : 0 < gLo) (hgHi_le : gHi ≤ 1) (hgLo_le : gLo ≤ 1)
    (hpHi0 : 0 < pHi) (hpHi1 : pHi < 1) (hpLo0 : 0 < pLo) (hpLo1 : pLo < 1)
    (horder : pLo ≤ pHi) (hwidth : pHi - pLo ≤ 1 / 2) :
    weightedBernoulliClosedThresholdRate gHi gLo pHi pLo ≤ 2 * (pHi - pLo) := by
  have hx0 : 0 ≤ pHi - pLo := sub_nonneg.mpr horder
  have hx1 : pHi - pLo < 1 := by linarith
  have hunit := weightedBernoulliClosedThresholdRate_le_of_weights_le
    hgHi hgLo (by norm_num) (by norm_num) hgHi_le hgLo_le hpHi0 hpHi1 hpLo0 hpLo1
  have hlog : weightedBernoulliClosedThresholdRate 1 1 pHi pLo ≤
      -Real.log (1 - (pHi - pLo)) := by
    simpa only [add_sub_cancel] using
      weightedBernoulliClosedThresholdRate_one_one_le_neg_log_one_sub_width
        hpLo0.le hx0 (by linarith : pLo + (pHi - pLo) ≤ 1) hx1
  have hden : 0 < 1 - (pHi - pLo) := by linarith
  have hdiv : (pHi - pLo) / (1 - (pHi - pLo)) ≤ 2 * (pHi - pLo) := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * (pHi - pLo))]
  exact hunit.trans (hlog.trans
    ((AppliedModelingLib.Math.neg_log_one_sub_le_div_self hx0 hx1).trans hdiv))

/-- Extend a source curve constantly outside the unit quality domain. The
extension is used only to instantiate the global Bernoulli model. -/
def lemmaC4QualityExtension (f : ℝ → ℝ) : ℝ → ℝ :=
  fun θ => f (max 0 (min 1 θ))

private theorem quality_clamp_mem (θ : ℝ) : max 0 (min 1 θ) ∈ sourceQualityDomain := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The extension agrees with the source curve on all realized qualities. -/
theorem lemmaC4QualityExtension_eq (f : ℝ → ℝ) {θ : ℝ}
    (hθ : θ ∈ sourceQualityDomain) : lemmaC4QualityExtension f θ = f θ := by
  simp only [lemmaC4QualityExtension, min_eq_right hθ.2, max_eq_right hθ.1]

/-- Source monotonicity gives a measurable global extension without assuming
continuity at any quality. -/
theorem lemmaC4QualityExtension_monotone (f : ℝ → ℝ)
    (hf : MonotoneOn f sourceQualityDomain) : Monotone (lemmaC4QualityExtension f) := by
  intro x y hxy
  exact hf (quality_clamp_mem x) (quality_clamp_mem y)
    (max_le_max le_rfl (min_le_min le_rfl hxy))

/-- Source probability bounds hold globally for the extension. -/
theorem lemmaC4QualityExtension_probability_bounds
    (successProb : ℝ → ℝ)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (θ : ℝ) :
    0 ≤ lemmaC4QualityExtension successProb θ ∧ lemmaC4QualityExtension successProb θ ≤ 1 :=
  hprob _ (quality_clamp_mem θ)

/-- The source population law on strictly ordered quality pairs. -/
def lemmaC4SourceOrderedPairMeasure : Measure (ℝ × ℝ) :=
  (populationQualityMeasure.prod populationQualityMeasure).restrict
    AppliedModelingLib.strictUpperPairSet

instance : IsFiniteMeasure lemmaC4SourceOrderedPairMeasure := by
  unfold lemmaC4SourceOrderedPairMeasure
  infer_instance

/-- The source cross-level error vanishes on pairs assigned equal rating
probabilities. On realized unequal-probability pairs it is the literal
floor-count `1 - P_k` kernel. -/
def lemmaC4SourceCrossErrorKernel (successProb sampleRate : ℝ → ℝ)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1) :
    ℕ → ℝ × ℝ → ℝ :=
  fun k q =>
    if lemmaC4QualityExtension successProb q.1 = lemmaC4QualityExtension successProb q.2 then 0
    else twoSampleFloorPkComplementErrorProb
      (binaryRatingModel (lemmaC4QualityExtension successProb)
        (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
        (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2))
      (lemmaC4QualityExtension sampleRate) q.1 q.2 k

/-- The source cross-level kernel is measurable without matching continuity. -/
theorem lemmaC4SourceCrossErrorKernel_measurable
    (successProb sampleRate : ℝ → ℝ)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hsample_mono : MonotoneOn sampleRate sourceQualityDomain) (k : ℕ) :
    Measurable (lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k) := by
  have hβ := (lemmaC4QualityExtension_monotone successProb hmono).measurable
  have hg := (lemmaC4QualityExtension_monotone sampleRate hsample_mono).measurable
  have hraw := realBinaryRatingLDPModel_twoSampleFloorPkComplementErrorProb_measurable
    (lemmaC4QualityExtension successProb) (lemmaC4QualityExtension sampleRate)
    (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
    (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2) hβ hg k
  exact measurable_const.ite
    (measurableSet_eq_fun (hβ.comp measurable_fst) (hβ.comp measurable_snd)) hraw

/-- The cross-level source error is a nonnegative bounded kernel. -/
theorem lemmaC4SourceCrossErrorKernel_bounds
    (successProb sampleRate : ℝ → ℝ)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (k : ℕ) (q : ℝ × ℝ) :
    0 ≤ lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q ∧
      lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q ≤ 2 := by
  unfold lemmaC4SourceCrossErrorKernel
  split_ifs
  · constructor <;> norm_num
  · exact ⟨twoSampleFloorPkComplementErrorProb_nonneg _ _ _ _ _,
      twoSampleFloorPkComplementErrorProb_le_two _ _ _ _ _⟩

private theorem source_ordered_pair_mem :
    ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain ∧ q.2 < q.1 := by
  have hquality :
      ∀ᵐ q ∂(populationQualityMeasure.prod populationQualityMeasure),
        q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain := by
    change ∀ᵐ q ∂((volume.restrict sourceQualityDomain).prod
      (volume.restrict sourceQualityDomain)), q ∈ sourceQualityDomain ×ˢ sourceQualityDomain
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [ae_restrict_of_ae hquality,
    ae_restrict_mem AppliedModelingLib.isOpen_strictUpperPairSet.measurableSet] with q hq hstrict
  exact ⟨hq.1, hq.2, hstrict⟩

/-- Every strict quality rectangle inside the source domain has positive
measure under the actual finite source population law. -/
theorem lemmaC4_source_rectangle_measure_ne_zero
    {a b c d : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hd : d ∈ Set.Ioo (0 : ℝ) 1)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    lemmaC4SourceOrderedPairMeasure (Set.Ioo c d ×ˢ Set.Ioo a b) ≠ 0 := by
  have hc : c ∈ sourceQualityDomain := ⟨by linarith [ha.1], by linarith [hd.2]⟩
  have hb : b ∈ sourceQualityDomain := ⟨by linarith [ha.1], by linarith [hd.2]⟩
  have hHi : Set.Ioo c d ⊆ sourceQualityDomain := by
    intro θ hθ
    exact ⟨hc.1.trans hθ.1.le, hθ.2.le.trans hd.2.le⟩
  have hLo : Set.Ioo a b ⊆ sourceQualityDomain := by
    intro θ hθ
    exact ⟨ha.1.le.trans hθ.1.le, hθ.2.le.trans hb.2⟩
  have hstrict : Set.Ioo c d ×ˢ Set.Ioo a b ⊆ AppliedModelingLib.strictUpperPairSet := by
    intro q hq
    exact hq.2.2.trans (hbc.trans hq.1.1)
  unfold lemmaC4SourceOrderedPairMeasure
  rw [Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_left.mpr hstrict, Measure.prod_prod]
  unfold populationQualityMeasure
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hHi,
    Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hLo]
  rw [Real.volume_Ioo, Real.volume_Ioo]
  exact mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)))
    (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)))

/-- A realized unequal-probability pair has the literal pairwise Bernoulli
rate; erasing equal-probability pairs does not alter this certificate. -/
theorem lemmaC4SourceCrossErrorKernel_pointwise_rate
    (successProb sampleRate : ℝ → ℝ)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (q : ℝ × ℝ) (hqHi : q.1 ∈ sourceQualityDomain) (hqLo : q.2 ∈ sourceQualityDomain)
    (hgHi : 0 < sampleRate q.1) (hgLo : 0 < sampleRate q.2)
    (hpHi0 : 0 < successProb q.1) (hpHi1 : successProb q.1 < 1)
    (hpLo0 : 0 < successProb q.2) (hpLo1 : successProb q.2 < 1)
    (horder : successProb q.2 < successProb q.1) :
    ExponentialRateCertificate
      (fun k => lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q)
      (weightedBernoulliClosedThresholdRate
        (sampleRate q.1) (sampleRate q.2) (successProb q.1) (successProb q.2)) := by
  have hβHi := lemmaC4QualityExtension_eq successProb hqHi
  have hβLo := lemmaC4QualityExtension_eq successProb hqLo
  have hgHi_eq := lemmaC4QualityExtension_eq sampleRate hqHi
  have hgLo_eq := lemmaC4QualityExtension_eq sampleRate hqLo
  have hcert := binaryRatingModel_floorPkComplementError_exponentialRateCertificate_of_weighted_common_threshold_pair
    (lemmaC4QualityExtension successProb)
    (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
    (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2)
    (lemmaC4QualityExtension sampleRate) q.1 q.2
    (by simpa only [hgHi_eq] using hgHi) (by simpa only [hgLo_eq] using hgLo)
    (by simpa only [hβHi] using hpHi0) (by simpa only [hβHi] using hpHi1)
    (by simpa only [hβLo] using hpLo0) (by simpa only [hβLo] using hpLo1)
    (by simpa only [hβHi, hβLo] using horder.le)
  have heq : ∀ᶠ k : ℕ in atTop,
      lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q =
        twoSampleFloorPkComplementErrorProb
          (binaryRatingModel (lemmaC4QualityExtension successProb)
            (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
            (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2))
          (lemmaC4QualityExtension sampleRate) q.1 q.2 k := by
    filter_upwards with k
    simp only [lemmaC4SourceCrossErrorKernel, hβHi, hβLo, ne_of_gt horder, if_false]
  exact ExponentialRateCertificate.congr heq
    (by simpa only [hβHi, hβLo, hgHi_eq, hgLo_eq] using hcert)

/-- Integrability of every weighted source error follows from integrability
of the weight and the bounded measurable floor-count kernel. -/
theorem lemmaC4SourceCrossErrorKernel_weighted_integrable
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample_mono : MonotoneOn sampleRate sourceQualityDomain)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (k : ℕ) :
    Integrable (fun q => weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q)
      lemmaC4SourceOrderedPairMeasure := by
  have hmeas := lemmaC4SourceCrossErrorKernel_measurable successProb sampleRate hprob hmono hsample_mono k
  refine (hweight.norm.mul_const 2).mono'
    (hweight.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) ?_
  filter_upwards with q
  have hbound := lemmaC4SourceCrossErrorKernel_bounds successProb sampleRate hprob k q
  rw [norm_mul, Real.norm_eq_abs (lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q),
    abs_of_nonneg hbound.1]
  exact mul_le_mul_of_nonneg_left hbound.2 (norm_nonneg (weight q))

/-- The nonfinite source rating curve has zero cross-level error exponent.
All local rate and positive-weight witnesses are derived from the source
primitives; matching continuity and positive diagonal weight are not needed. -/
theorem lemmaC4_nonfinite_sourceCrossError_has_zero_rate
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    (hnotfinite : ¬ lemmaC4FiniteRangeOnIoo successProb 0 1) :
    HasExponentialRate
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) 0 := by
  let kernel := lemmaC4SourceCrossErrorKernel successProb sampleRate hprob
  let rate : ℝ × ℝ → ℝ := fun q => weightedBernoulliClosedThresholdRate
    (sampleRate q.1) (sampleRate q.2) (successProb q.1) (successProb q.2)
  have hmeas : ∀ k, Measurable (kernel k) :=
    lemmaC4SourceCrossErrorKernel_measurable successProb sampleRate hprob hmono hsample.1
  have hbound : ∀ k q, 0 ≤ kernel k q ∧ kernel k q ≤ 2 :=
    lemmaC4SourceCrossErrorKernel_bounds successProb sampleRate hprob
  have hweight_nonneg : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure, 0 ≤ weight q := by
    filter_upwards [source_ordered_pair_mem] with q hq
    exact (hweight_pos q hq.1 hq.2.1 hq.2.2).le
  have hint : ∀ k, Integrable (fun q => weight q * kernel k q) lemmaC4SourceOrderedPairMeasure := by
    exact lemmaC4SourceCrossErrorKernel_weighted_integrable successProb sampleRate hmono hprob hsample.1 weight hweight
  apply weightedKernelIntegral_hasExponentialRate_zero_of_boundedKernel_pointwiseExponentialRateCertificate_nearRate_sets
    (μ := lemmaC4SourceOrderedPairMeasure) (weight := weight) (kernel := kernel)
    (rate := rate) (K := 2) (by norm_num) hweight hweight_nonneg hint
    (fun k => Filter.Eventually.of_forall (hbound k)) hmeas
  intro target htarget
  let eta := min (1 / 2 : ℝ) (target / 4)
  have heta : 0 < eta := lt_min (by norm_num) (by positivity)
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd, hpa, hpd, hpbc, hspan⟩ :=
    lemmaC4_nonfinite_monotone_exists_small_probability_rectangle successProb hmono hprob hnotfinite heta
  let rectangle := Set.Ioo c d ×ˢ Set.Ioo a b
  have hrectangle : MeasurableSet rectangle := measurableSet_Ioo.prod measurableSet_Ioo
  have hrectangle_pos : lemmaC4SourceOrderedPairMeasure rectangle ≠ 0 :=
    lemmaC4_source_rectangle_measure_ne_zero ha hd hab hbc hcd
  have hpairs : ∀ q : ℝ × ℝ, q ∈ rectangle →
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain ∧ q.2 < q.1 ∧
      0 < successProb q.2 ∧ successProb q.1 < 1 ∧
      successProb q.2 < successProb q.1 ∧
      successProb q.1 - successProb q.2 ≤ successProb d - successProb a := by
    intro q hq
    have hqHi : q.1 ∈ sourceQualityDomain := ⟨hc.1.le.trans hq.1.1.le, hq.1.2.le.trans hd.2.le⟩
    have hqLo : q.2 ∈ sourceQualityDomain := ⟨ha.1.le.trans hq.2.1.le, hq.2.2.le.trans hb.2.le⟩
    have hlo := hmono ⟨ha.1.le, ha.2.le⟩ hqLo hq.2.1.le
    have hhi := hmono hqHi ⟨hd.1.le, hd.2.le⟩ hq.1.2.le
    have hlo_b := hmono hqLo ⟨hb.1.le, hb.2.le⟩ hq.2.2.le
    have hc_hi := hmono ⟨hc.1.le, hc.2.le⟩ hqHi hq.1.1.le
    refine ⟨hqHi, hqLo, hq.2.2.trans (hbc.trans hq.1.1),
      hpa.trans_le hlo, hhi.trans_lt hpd, ?_, ?_⟩ <;> linarith
  obtain ⟨subset, hsubset_meas, hsubset, hsubset_pos, wlower, hwlower_pos, hwlower⟩ :=
    lemmaC4_exists_positive_weight_subregion lemmaC4SourceOrderedPairMeasure weight hweight
      hrectangle hrectangle_pos (fun q hq => by
        have hpair := hpairs q hq
        exact hweight_pos q hpair.1 hpair.2.1 hpair.2.2.1)
  refine ⟨subset, wlower, target / 2, hsubset_meas, ?_, hwlower_pos,
    (by positivity), (fun k => (hint k).restrict), hwlower, ?_, ?_⟩
  · exact ENNReal.toReal_pos hsubset_pos (measure_ne_top _ _)
  · intro q hq
    have hpair := hpairs q (hsubset hq)
    obtain ⟨sampleLower, hsampleLower, hsample_bound⟩ := hsample.2.2
    have hgHi : 0 < sampleRate q.1 := hsampleLower.trans (hsample_bound q.1 hpair.1)
    have hgLo : 0 < sampleRate q.2 := hsampleLower.trans (hsample_bound q.2 hpair.2.1)
    have hpHi0 : 0 < successProb q.1 := hpair.2.2.2.1.trans hpair.2.2.2.2.2.1
    have hpLo1 : successProb q.2 < 1 := hpair.2.2.2.2.2.1.trans hpair.2.2.2.2.1
    have hwidth : successProb q.1 - successProb q.2 ≤ 1 / 2 :=
      hpair.2.2.2.2.2.2.trans (hspan.le.trans (min_le_left _ _))
    have hrate := lemmaC4_source_pairwise_rate_le_twice_width hgHi hgLo
      (hsample.2.1 q.1 hpair.1) (hsample.2.1 q.2 hpair.2.1)
      hpHi0 hpair.2.2.2.2.1 hpair.2.2.2.1 hpLo1 hpair.2.2.2.2.2.1.le hwidth
    have hgap := hpair.2.2.2.2.2.2
    have heta_target : eta ≤ target / 4 := min_le_right _ _
    change weightedBernoulliClosedThresholdRate
      (sampleRate q.1) (sampleRate q.2) (successProb q.1) (successProb q.2) + target / 2 ≤ target
    linarith
  · intro q hq
    have hpair := hpairs q (hsubset hq)
    obtain ⟨sampleLower, hsampleLower, hsample_bound⟩ := hsample.2.2
    exact lemmaC4SourceCrossErrorKernel_pointwise_rate successProb sampleRate hprob q
      hpair.1 hpair.2.1
      (hsampleLower.trans (hsample_bound q.1 hpair.1))
      (hsampleLower.trans (hsample_bound q.2 hpair.2.1))
      (hpair.2.2.2.1.trans hpair.2.2.2.2.2.1) hpair.2.2.2.2.1
      hpair.2.2.2.1 (hpair.2.2.2.2.2.1.trans hpair.2.2.2.2.1) hpair.2.2.2.2.2.1

/-- The same source zero-rate result is expressed in the finite-step
predicate: source monotonicity proves its equivalence to finite range. -/
theorem lemmaC4_nonfiniteStep_sourceCrossError_has_zero_rate
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    (hnotfinite : ¬ lemmaC4FiniteStepOnIoo successProb 0 1) :
    HasExponentialRate
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) 0 := by
  apply lemmaC4_nonfinite_sourceCrossError_has_zero_rate successProb sampleRate hmono hprob
    hsample weight hweight hweight_pos
  intro hfinite
  apply hnotfinite
  apply (lemmaC4FiniteStepOnIoo_iff_finiteRange_of_monotoneOn successProb
    (hmono.mono (fun _ h => ⟨h.1.le, h.2.le⟩))).2
  exact hfinite

/-- A nonfinite source curve has a strictly positive cross-level error at
every finite observation time. Thus its zero exponent is not the totalized
real logarithm of an eventually zero error. -/
theorem lemmaC4_nonfinite_sourceCrossError_integral_pos
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    (hnotfinite : ¬ lemmaC4FiniteRangeOnIoo successProb 0 1) (k : ℕ) :
    0 < ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
      ∂lemmaC4SourceOrderedPairMeasure := by
  have hint := lemmaC4SourceCrossErrorKernel_weighted_integrable successProb sampleRate hmono hprob
    hsample.1 weight hweight k
  have hnonneg : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      0 ≤ weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q := by
    filter_upwards [source_ordered_pair_mem] with q hq
    exact mul_nonneg (hweight_pos q hq.1 hq.2.1 hq.2.2).le
      (lemmaC4SourceCrossErrorKernel_bounds successProb sampleRate hprob k q).1
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd, _hpa, hpd, hpbc, _hspan⟩ :=
    lemmaC4_nonfinite_monotone_exists_small_probability_rectangle successProb hmono hprob hnotfinite
      (by norm_num : (0 : ℝ) < 1)
  have hrectangle_ne := lemmaC4_source_rectangle_measure_ne_zero ha hd hab hbc hcd
  have hrectangle_pos : 0 < lemmaC4SourceOrderedPairMeasure (Set.Ioo c d ×ˢ Set.Ioo a b) :=
    lt_of_le_of_ne (zero_le _) hrectangle_ne.symm
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hint).2
  refine hrectangle_pos.trans_le (measure_mono ?_)
  intro q hq
  have hqHi : q.1 ∈ sourceQualityDomain := ⟨hc.1.le.trans hq.1.1.le, hq.1.2.le.trans hd.2.le⟩
  have hqLo : q.2 ∈ sourceQualityDomain := ⟨ha.1.le.trans hq.2.1.le, hq.2.2.le.trans hb.2.le⟩
  have horder := hq.2.2.trans (hbc.trans hq.1.1)
  have hβLo_b := hmono hqLo ⟨hb.1.le, hb.2.le⟩ hq.2.2.le
  have hβc_Hi := hmono ⟨hc.1.le, hc.2.le⟩ hqHi hq.1.1.le
  have hβorder : successProb q.2 < successProb q.1 := by linarith
  have hβHi1 : successProb q.1 < 1 :=
    (hmono hqHi ⟨hd.1.le, hd.2.le⟩ hq.1.2.le).trans_lt hpd
  have hβLo1 : successProb q.2 < 1 := hβorder.trans hβHi1
  have hβHi := lemmaC4QualityExtension_eq successProb hqHi
  have hβLo := lemmaC4QualityExtension_eq successProb hqLo
  have hne : lemmaC4QualityExtension successProb q.1 ≠ lemmaC4QualityExtension successProb q.2 := by
    rw [hβHi, hβLo]
    exact ne_of_gt hβorder
  have hkernel_pos : 0 < lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q := by
    simpa only [lemmaC4SourceCrossErrorKernel, if_neg hne, binaryRatingModel] using
      realBinaryRatingLDPModel_floorPkComplementErrorProb_pos_of_lt_one
        (lemmaC4QualityExtension successProb)
        (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
        (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2)
        (lemmaC4QualityExtension sampleRate) q.1 q.2 k
        (by simpa only [hβHi] using hβHi1) (by simpa only [hβLo] using hβLo1)
  exact ne_of_gt (mul_pos (hweight_pos q hqHi hqLo horder) hkernel_pos)

/-- The actual nonfinite source error carries a zero-rate certificate,
including strict positivity at finite observation times. -/
theorem lemmaC4_nonfinite_sourceCrossError_zero_rate_certificate
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    (hnotfinite : ¬ lemmaC4FiniteRangeOnIoo successProb 0 1) :
    ExponentialRateCertificate
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) 0 where
  eventually_pos := Filter.Eventually.of_forall
    (lemmaC4_nonfinite_sourceCrossError_integral_pos successProb sampleRate hmono hprob hsample
      weight hweight hweight_pos hnotfinite)
  has_rate := lemmaC4_nonfinite_sourceCrossError_has_zero_rate successProb sampleRate hmono hprob
    hsample weight hweight hweight_pos hnotfinite

/-- Positive finite exponential source error rate implies that the same
source rating curve is a finite step function. This is the reverse direction,
not an assertion of the still-separate finite-source forward implication. -/
theorem lemmaC4_positive_sourceCrossError_rate_implies_finiteStep
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    {rate : ℝ} (hrate : 0 < rate)
    (hcert : ExponentialRateCertificate
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) rate) :
    lemmaC4FiniteStepOnIoo successProb 0 1 := by
  by_contra hnotfinite
  have hzero := lemmaC4_nonfiniteStep_sourceCrossError_has_zero_rate successProb sampleRate hmono hprob
    hsample weight hweight hweight_pos hnotfinite
  have heq := HasExponentialRate.unique hcert.has_rate hzero
  linarith

end

end GJ19OptimalBinaryRatingSystems

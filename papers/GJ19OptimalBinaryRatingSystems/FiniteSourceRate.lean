import GJ19OptimalBinaryRatingSystems.NonfiniteSourceRate
import AppliedModelingLib.Foundations.Probability.FinitePinsker

/-!
# The finite-level source error: a uniform exponential upper bound

This file uses the same source population, matching function, probability
extension, and tie-erased `1 - P_k` kernel as `NonfiniteSourceRate`. A finite
probability range gives a positive gap between distinct levels. Hoeffding's
finite-PMF moment bound and the literal two-sample Chernoff inequality then
give a uniform bound without matching continuity or constancy within bins.

An exponential upper bound is not an exact finite-rate certificate. In
particular, a constant curve and a perfect two-level curve can have eventually
zero cross-level error; these extended-rate cases are not assigned a finite
positive rate here.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Filter Topology AppliedModelingLib.Probability

/-- Hoeffding's finite moment bound, with the Bernoulli mean restored. The
bound remains valid at probabilities zero and one. -/
theorem lemmaC4_bernoulli_mgf_le_exp
    (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    finiteMGF (realBernoulliPMF p hp0 hp1) binaryRatingScore t ≤
      Real.exp (t * p + t ^ 2 / 2) := by
  have hmean : AppliedModelingLib.pmfExp
      (realBernoulliPMF p hp0 hp1) binaryRatingScore = p := by
    simp [AppliedModelingLib.pmfExp, binaryRatingScore,
      realBernoulliPMF_apply_true_toReal]
  have hcenter := AppliedModelingLib.finiteMGF_centered_le_exp_half_sq
    (realBernoulliPMF p hp0 hp1) binaryRatingScore
    (by intro b; cases b <;> norm_num [binaryRatingScore])
    (by intro b; cases b <;> norm_num [binaryRatingScore]) t
  rw [hmean] at hcenter
  have hfactor :
      finiteMGF (realBernoulliPMF p hp0 hp1) binaryRatingScore t =
        Real.exp (t * p) *
          finiteMGF (realBernoulliPMF p hp0 hp1)
            (fun b => binaryRatingScore b - p) t := by
    unfold finiteMGF
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← mul_assoc, mul_comm (Real.exp (t * p)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfactor, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hcenter (Real.exp_pos _).le

/-- A finite-count two-sample Chernoff estimate for the actual difference of
empirical means. This estimate allows different sample counts and includes
degenerate Bernoulli endpoints. -/
theorem lemmaC4_bernoulli_average_gap_chernoff
    {Seller : Type*} (successProb : Seller → ℝ)
    (hprob0 : ∀ θ, 0 ≤ successProb θ) (hprob1 : ∀ θ, successProb θ ≤ 1)
    (hi lo : Seller) (nHi nLo : ℕ) (hnHi : 0 < nHi) (hnLo : 0 < nLo)
    {z : ℝ} (hz : z ≤ 0) :
    twoSampleScoreGapLeftTailProb (binaryRatingModel successProb hprob0 hprob1)
        hi lo nHi nLo ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) ≤
      Real.exp (z * (successProb hi - successProb lo) +
        z ^ 2 / 2 * ((nHi : ℝ)⁻¹ + (nLo : ℝ)⁻¹)) := by
  have hhi := lemmaC4_bernoulli_mgf_le_exp (successProb hi)
    (z * (nHi : ℝ)⁻¹) (hprob0 hi) (hprob1 hi)
  have hlo := lemmaC4_bernoulli_mgf_le_exp (successProb lo)
    (-(z * (nLo : ℝ)⁻¹)) (hprob0 lo) (hprob1 lo)
  have hpowhi := pow_le_pow_left₀
    (finiteMGF_pos _ _ _).le hhi nHi
  have hpowlo := pow_le_pow_left₀
    (finiteMGF_pos _ _ _).le hlo nLo
  have hproduct := mul_le_mul hpowhi hpowlo
    (pow_nonneg (finiteMGF_pos _ _ _).le _) (by positivity)
  have hchernoff := twoSampleScoreGapLeftTailProb_le_mgf_product_of_nonpos
    (binaryRatingModel successProb hprob0 hprob1) hi lo nHi nLo
    ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) hz
  change _ ≤ (finiteMGF _ _ _) ^ nHi * (finiteMGF _ _ _) ^ nLo at hchernoff
  refine hchernoff.trans (hproduct.trans_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  have hnHiR : (nHi : ℝ) ≠ 0 := by exact_mod_cast hnHi.ne'
  have hnLoR : (nLo : ℝ) ≠ 0 := by exact_mod_cast hnLo.ne'
  field_simp
  ring

/-- Positive lower bounds on both literal counts turn the preceding
Chernoff estimate into a uniform bound using only a lower probability gap.
The constant is deliberately unoptimized: `exp (-N * gap² / 4)`. -/
theorem lemmaC4_bernoulli_average_gap_uniform_bound
    {Seller : Type*} (successProb : Seller → ℝ)
    (hprob0 : ∀ θ, 0 ≤ successProb θ) (hprob1 : ∀ θ, successProb θ ≤ 1)
    (hi lo : Seller) (nHi nLo : ℕ) {N gap : ℝ}
    (hN : 0 < N) (hgap : 0 < gap)
    (hHi : N ≤ (nHi : ℝ)) (hLo : N ≤ (nLo : ℝ))
    (hprob_gap : gap ≤ successProb hi - successProb lo) :
    twoSampleScoreGapLeftTailProb (binaryRatingModel successProb hprob0 hprob1)
        hi lo nHi nLo ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) ≤
      Real.exp (-(N * gap ^ 2 / 4)) := by
  have hnHiR : 0 < (nHi : ℝ) := hN.trans_le hHi
  have hnLoR : 0 < (nLo : ℝ) := hN.trans_le hLo
  have hnHi : 0 < nHi := by exact_mod_cast hnHiR
  have hnLo : 0 < nLo := by exact_mod_cast hnLoR
  let z : ℝ := -(gap * N / 2)
  have hz : z ≤ 0 := by dsimp [z]; exact neg_nonpos.mpr (by positivity)
  have hchernoff := lemmaC4_bernoulli_average_gap_chernoff
    successProb hprob0 hprob1 hi lo nHi nLo hnHi hnLo hz
  refine hchernoff.trans (Real.exp_le_exp.mpr ?_)
  have hInvHi : (nHi : ℝ)⁻¹ ≤ N⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hN hHi
  have hInvLo : (nLo : ℝ)⁻¹ ≤ N⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hN hLo
  have hlinear := mul_le_mul_of_nonpos_left hprob_gap hz
  have hquadratic := mul_le_mul_of_nonneg_left (add_le_add hInvHi hInvLo)
    (by positivity : 0 ≤ z ^ 2 / 2)
  have heq : z * gap + z ^ 2 / 2 * (N⁻¹ + N⁻¹) = -(N * gap ^ 2 / 4) := by
    dsimp [z]
    field_simp
    ring
  rw [← heq]
  exact add_le_add hlinear hquadratic

/-- A finite set has a positive lower bound on all of its positive values.
Empty positive parts are harmless and do not require an artificial minimum. -/
private theorem finite_positive_values_bounded_below
    {S : Set ℝ} (hS : S.Finite) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ x ∈ S, 0 < x → gap ≤ x := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert x S hx hS ih =>
    obtain ⟨gap, hgap, hlower⟩ := ih
    by_cases hpos : 0 < x
    · refine ⟨min gap x, lt_min hgap hpos, ?_⟩
      intro y hy hypos
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hlower y hy hypos)
    · refine ⟨gap, hgap, ?_⟩
      intro y hy hypos
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact (hpos hypos).elim
      · exact hlower y hy hypos

/-- The source finite-range predicate on the open quality interval also
gives a finite range on its closure: only two endpoint values are added. -/
theorem lemmaC4_finiteRange_on_sourceDomain
    (successProb : ℝ → ℝ)
    (hfinite : lemmaC4FiniteRangeOnIoo successProb 0 1) :
    (successProb '' sourceQualityDomain).Finite := by
  have hclosed : successProb '' sourceQualityDomain ⊆
      (successProb '' Set.Ioo (0 : ℝ) 1) ∪ {successProb 0, successProb 1} := by
    rintro p ⟨θ, hθ, rfl⟩
    by_cases hzero : θ = 0
    · simp [hzero]
    by_cases hone : θ = 1
    · simp [hone]
    exact Or.inl ⟨θ,
      ⟨lt_of_le_of_ne hθ.1 (Ne.symm hzero), lt_of_le_of_ne hθ.2 hone⟩, rfl⟩
  exact (hfinite.union ((Set.finite_singleton (successProb 1)).insert (successProb 0))).subset hclosed

/-- Distinct ordered values in a finite source probability range have one
common strictly positive gap. No regularity beyond finiteness is used. -/
theorem lemmaC4_finiteRange_exists_positive_probability_gap
    (successProb : ℝ → ℝ)
    (hfinite : lemmaC4FiniteRangeOnIoo successProb 0 1) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ hi ∈ sourceQualityDomain, ∀ lo ∈ sourceQualityDomain,
        successProb lo < successProb hi → gap ≤ successProb hi - successProb lo := by
  let values := successProb '' sourceQualityDomain
  have hvalues : values.Finite := lemmaC4_finiteRange_on_sourceDomain successProb hfinite
  have hdifferences : ((fun q : ℝ × ℝ => q.1 - q.2) '' (values ×ˢ values)).Finite :=
    (hvalues.prod hvalues).image _
  obtain ⟨gap, hgap, hlower⟩ := finite_positive_values_bounded_below hdifferences
  refine ⟨gap, hgap, ?_⟩
  intro hi hhi lo hlo hprob_gap
  exact hlower _ ⟨(successProb hi, successProb lo),
    ⟨⟨hi, hhi, rfl⟩, ⟨lo, hlo, rfl⟩⟩, rfl⟩ (sub_pos.mpr hprob_gap)

/-- A positive uniform source matching lower bound yields a uniform linear
lower bound on the actual floor counts after one common burn-in. -/
theorem lemmaC4_eventually_uniform_floor_count_lower
    (sampleRate : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ θ ∈ sourceQualityDomain, c ≤ sampleRate θ) :
    ∀ᶠ k : ℕ in atTop,
      0 < c * (k : ℝ) / 2 ∧
      ∀ θ ∈ sourceQualityDomain,
        c * (k : ℝ) / 2 ≤ (floorSampleCount (lemmaC4QualityExtension sampleRate) θ k : ℝ) := by
  let K : ℕ := Nat.floor (2 / c) + 1
  have hK : 2 / c < (K : ℝ) := by
    simpa [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 / c)
  refine (eventually_ge_atTop K).mono ?_
  intro k hk
  have hkR : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hck : 2 < c * (k : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right (hK.trans_le hkR) hc
    rw [div_mul_cancel₀ _ hc.ne'] at hmul
    simpa only [mul_comm] using hmul
  refine ⟨by linarith, ?_⟩
  intro θ hθ
  have hfloor := Nat.sub_one_lt_floor ((k : ℝ) * sampleRate θ)
  have hmatch := mul_le_mul_of_nonneg_left (hlower θ hθ) (Nat.cast_nonneg k)
  simp only [floorSampleCount, lemmaC4QualityExtension_eq sampleRate hθ]
  nlinarith

/-- A finite source rating range gives an eventual exponential bound
uniform over every realized ordered pair, for the same tie-erased source
kernel used in the nonfinite zero-rate theorem. Equal levels are erased;
unequal levels use the actual two-sample floor-count comparison law. -/
theorem lemmaC4_finiteRange_sourceCrossError_uniform_bound
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (hfinite : lemmaC4FiniteRangeOnIoo successProb 0 1) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ᶠ k : ℕ in atTop,
      ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain → q.2 < q.1 →
        lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q ≤
          2 * Real.exp (-(k : ℝ) * rate) := by
  obtain ⟨gap, hgap, hgap_lower⟩ :=
    lemmaC4_finiteRange_exists_positive_probability_gap successProb hfinite
  obtain ⟨c, hc, hmatch⟩ := hsample.2.2
  let rate : ℝ := c * gap ^ 2 / 8
  refine ⟨rate, by dsimp [rate]; positivity, ?_⟩
  filter_upwards [lemmaC4_eventually_uniform_floor_count_lower sampleRate hc
    (fun θ hθ => (hmatch θ hθ).le)] with k hk
  intro q hhi hlo horder
  have hβhi := lemmaC4QualityExtension_eq successProb hhi
  have hβlo := lemmaC4QualityExtension_eq successProb hlo
  by_cases heq : lemmaC4QualityExtension successProb q.1 = lemmaC4QualityExtension successProb q.2
  · simp only [lemmaC4SourceCrossErrorKernel, if_pos heq]
    positivity
  have hprob_order : successProb q.2 < successProb q.1 :=
    lt_of_le_of_ne (hmono hlo hhi horder.le) (by
      intro hEq
      exact heq (by rw [hβhi, hβlo]; exact hEq.symm))
  have hprob_gap : gap ≤ lemmaC4QualityExtension successProb q.1 -
      lemmaC4QualityExtension successProb q.2 := by
    rw [hβhi, hβlo]
    exact hgap_lower _ hhi _ hlo hprob_order
  have htail := lemmaC4_bernoulli_average_gap_uniform_bound
    (lemmaC4QualityExtension successProb)
    (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
    (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2)
    q.1 q.2
    (floorSampleCount (lemmaC4QualityExtension sampleRate) q.1 k)
    (floorSampleCount (lemmaC4QualityExtension sampleRate) q.2 k)
    hk.1 hgap (hk.2 _ hhi) (hk.2 _ hlo) hprob_gap
  have hraw := (twoSampleFloorPkComplementErrorProb_sandwich_leftTail
    (binaryRatingModel (lemmaC4QualityExtension successProb)
      (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
      (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2))
    (lemmaC4QualityExtension sampleRate) q.1 q.2 k).2
  unfold twoSampleFloorScoreGapLeftTailProb at hraw
  have heqexp : -(c * (k : ℝ) / 2 * gap ^ 2 / 4) = -(k : ℝ) * rate := by
    dsimp [rate]
    ring
  simp only [lemmaC4SourceCrossErrorKernel, if_neg heq]
  exact hraw.trans (by simpa only [heqexp] using mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2))

private theorem finite_source_ordered_pair_mem :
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

/-- A uniform pointwise bound integrates against any nonnegative integrable
source weight. The weight need not be bounded or continuous. This is an
upper-bound theorem only, so positive mass of the error is not presupposed. -/
theorem lemmaC4_finiteRange_sourceCrossError_has_positive_exp_upper_bound_of_ae_nonneg
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_nonneg : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure, 0 ≤ weight q)
    (hfinite : lemmaC4FiniteRangeOnIoo successProb 0 1) :
    ∃ rate : ℝ, 0 < rate ∧ HasExpUpperBoundWithConst
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) rate := by
  obtain ⟨rate, hrate, hbound⟩ :=
    lemmaC4_finiteRange_sourceCrossError_uniform_bound successProb sampleRate hmono hprob hsample hfinite
  have hweight_integral_nonneg : 0 ≤ ∫ q, weight q ∂lemmaC4SourceOrderedPairMeasure :=
    integral_nonneg_of_ae hweight_nonneg
  refine ⟨rate, hrate,
    2 * (∫ q, weight q ∂lemmaC4SourceOrderedPairMeasure) + 1, by linarith, ?_⟩
  filter_upwards [hbound] with k hk
  have hkernel_integrable := lemmaC4SourceCrossErrorKernel_weighted_integrable
    successProb sampleRate hmono hprob hsample.1 weight hweight k
  have hnonneg : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      0 ≤ weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q := by
    filter_upwards [hweight_nonneg] with q hq
    exact mul_nonneg hq (lemmaC4SourceCrossErrorKernel_bounds successProb sampleRate hprob k q).1
  refine ⟨integral_nonneg_of_ae hnonneg, ?_⟩
  have hintegral_bound :
      (∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) ≤
      (∫ q, weight q * (2 * Real.exp (-(k : ℝ) * rate)) ∂lemmaC4SourceOrderedPairMeasure) := by
    apply integral_mono_ae hkernel_integrable (hweight.mul_const _)
    filter_upwards [hweight_nonneg, finite_source_ordered_pair_mem] with q hw hq
    exact mul_le_mul_of_nonneg_left (hk q hq.1 hq.2.1 hq.2.2) hw
  refine hintegral_bound.trans ?_
  rw [integral_mul_const]
  nlinarith [Real.exp_pos (-(k : ℝ) * rate)]

/-- The source's strictly positive off-diagonal weight satisfies the preceding
integrability bridge. The conclusion deliberately asks for a positive
exponential upper bound rather than an unproved exact finite error rate. -/
theorem lemmaC4_finiteRange_sourceCrossError_has_positive_exp_upper_bound
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    (hfinite : lemmaC4FiniteRangeOnIoo successProb 0 1) :
    ∃ rate : ℝ, 0 < rate ∧ HasExpUpperBoundWithConst
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) rate := by
  apply lemmaC4_finiteRange_sourceCrossError_has_positive_exp_upper_bound_of_ae_nonneg
    successProb sampleRate hmono hprob hsample weight hweight _ hfinite
  filter_upwards [finite_source_ordered_pair_mem] with q hq
  exact (hweight_pos q hq.1 hq.2.1 hq.2.2).le

/-- A strictly positive upper-bound exponent also forces a finite step
curve: the previously proved nonfinite error is strictly positive and has
exact rate zero, so its upper-bound exponent cannot be positive. -/
theorem lemmaC4_positive_sourceCrossError_upper_bound_implies_finiteStep
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    {rate : ℝ} (hrate : 0 < rate)
    (hupper : HasExpUpperBoundWithConst
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) rate) :
    lemmaC4FiniteStepOnIoo successProb 0 1 := by
  by_contra hnotstep
  have hnotfinite : ¬ lemmaC4FiniteRangeOnIoo successProb 0 1 := by
    intro hfinite
    exact hnotstep ((lemmaC4FiniteStepOnIoo_iff_finiteRange_of_monotoneOn successProb
      (hmono.mono (by intro θ hθ; exact ⟨hθ.1.le, hθ.2.le⟩))).mpr hfinite)
  have hzero := lemmaC4_nonfinite_sourceCrossError_zero_rate_certificate
    successProb sampleRate hmono hprob hsample weight hweight hweight_pos hnotfinite
  have hle := hzero.rate_ge_of_expUpperBoundWithConst hupper
  linarith

/-- Finite steps are exactly the source curves with some positive
exponential upper-bound exponent. This statement includes eventually zero
errors and is intentionally distinct from existence of an exact finite rate. -/
theorem lemmaC4_source_finiteStep_iff_positive_exp_upper_bound
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q) :
    lemmaC4FiniteStepOnIoo successProb 0 1 ↔
      ∃ rate : ℝ, 0 < rate ∧ HasExpUpperBoundWithConst
        (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
          ∂lemmaC4SourceOrderedPairMeasure) rate := by
  constructor
  · intro hstep
    exact lemmaC4_finiteRange_sourceCrossError_has_positive_exp_upper_bound
      successProb sampleRate hmono hprob hsample weight hweight hweight_pos hstep.1
  · rintro ⟨rate, hrate, hupper⟩
    exact lemmaC4_positive_sourceCrossError_upper_bound_implies_finiteStep
      successProb sampleRate hmono hprob hsample weight hweight hweight_pos hrate hupper

/-- A constant source probability curve has identically zero tie-erased
cross-level error, even though its raw un-erased within-level `1 - P_k` does
not vanish. This separates the source convention from raw comparison error. -/
theorem lemmaC4_constant_sourceCrossError_eq_zero
    (successProb sampleRate : ℝ → ℝ)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (weight : ℝ × ℝ → ℝ) {p : ℝ}
    (hconstant : ∀ θ ∈ sourceQualityDomain, successProb θ = p) (k : ℕ) :
    (∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
      ∂lemmaC4SourceOrderedPairMeasure) = 0 := by
  have heq : (fun q => weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q)
      =ᵐ[lemmaC4SourceOrderedPairMeasure] (fun _ => (0 : ℝ)) := by
    filter_upwards [finite_source_ordered_pair_mem] with q hq
    have hequal : lemmaC4QualityExtension successProb q.1 = lemmaC4QualityExtension successProb q.2 := by
      rw [lemmaC4QualityExtension_eq successProb hq.1,
        lemmaC4QualityExtension_eq successProb hq.2.1,
        hconstant q.1 hq.1, hconstant q.2 hq.2.1]
    simp only [lemmaC4SourceCrossErrorKernel, if_pos hequal, mul_zero]
  rw [integral_congr_ae heq, integral_zero]

/-- Source curves using only perfectly separated endpoint probabilities
also have eventually zero cross-level error. Matching positivity makes all
actual counts positive after one common burn-in, so every unequal-level
comparison then has `P_k = 1`. -/
theorem lemmaC4_endpoint_sourceCrossError_eventually_zero
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ)
    (hendpoints : ∀ θ ∈ sourceQualityDomain, successProb θ = 0 ∨ successProb θ = 1) :
    ∀ᶠ k : ℕ in atTop,
      (∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) = 0 := by
  obtain ⟨c, hc, hmatch⟩ := hsample.2.2
  have hcounts := eventually_floorSampleCount_pos_of_uniform_lower
    (lemmaC4QualityExtension sampleRate) hc
    (fun θ hθ => by rw [lemmaC4QualityExtension_eq sampleRate hθ]; exact (hmatch θ hθ).le)
  filter_upwards [hcounts] with k hk
  have heq : (fun q => weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q)
      =ᵐ[lemmaC4SourceOrderedPairMeasure] (fun _ => (0 : ℝ)) := by
    filter_upwards [finite_source_ordered_pair_mem] with q hq
    have hβhi := lemmaC4QualityExtension_eq successProb hq.1
    have hβlo := lemmaC4QualityExtension_eq successProb hq.2.1
    by_cases hequal : lemmaC4QualityExtension successProb q.1 = lemmaC4QualityExtension successProb q.2
    · simp only [lemmaC4SourceCrossErrorKernel, if_pos hequal, mul_zero]
    have horder : successProb q.2 ≤ successProb q.1 := hmono hq.2.1 hq.1 hq.2.2.le
    have hne : successProb q.1 ≠ successProb q.2 := by simpa only [hβhi, hβlo] using hequal
    have hhi1 : successProb q.1 = 1 := by
      rcases hendpoints q.1 hq.1 with h | h
      · rcases hendpoints q.2 hq.2.1 with hl | hl
        · exact (hne (h.trans hl.symm)).elim
        · rw [h, hl] at horder; norm_num at horder
      · exact h
    have hlo0 : successProb q.2 = 0 := by
      rcases hendpoints q.2 hq.2.1 with h | h
      · exact h
      · exact (hne (hhi1.trans h.symm)).elim
    have hPk := realBinaryRatingLDPModel_twoSamplePkObjectiveProb_eq_one_of_one_zero
      (lemmaC4QualityExtension successProb)
      (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
      (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2)
      q.1 q.2 (by simpa only [hβhi] using hhi1) (by simpa only [hβlo] using hlo0)
      (floorSampleCount (lemmaC4QualityExtension sampleRate) q.1 k)
      (floorSampleCount (lemmaC4QualityExtension sampleRate) q.2 k)
      (hk q.1 hq.1) (hk q.2 hq.2.1)
    simp only [lemmaC4SourceCrossErrorKernel, if_neg hequal,
      twoSampleFloorPkComplementErrorProb, twoSamplePkComplementErrorProb_eq_one_sub_pkObjectiveProb,
      binaryRatingModel, hPk, sub_self, mul_zero]
  rw [integral_congr_ae heq, integral_zero]

/-- The actual all-failure two-sample atom is a tie, regardless of the
sample counts (including zero counts). Its mass therefore lower-bounds the
literal left-tail probability and hence the `1 - P_k` comparison error. -/
theorem lemmaC4_binary_floor_error_ge_all_failure_atom
    {Seller : Type*} (successProb : Seller → ℝ)
    (hprob0 : ∀ θ, 0 ≤ successProb θ) (hprob1 : ∀ θ, successProb θ ≤ 1)
    (sampleRate : Seller → ℝ) (hi lo : Seller) (k : ℕ) :
    (1 - successProb hi) ^ floorSampleCount sampleRate hi k *
        (1 - successProb lo) ^ floorSampleCount sampleRate lo k ≤
      twoSampleFloorPkComplementErrorProb
        (binaryRatingModel successProb hprob0 hprob1) sampleRate hi lo k := by
  classical
  let M := binaryRatingModel successProb hprob0 hprob1
  let nHi := floorSampleCount sampleRate hi k
  let nLo := floorSampleCount sampleRate lo k
  let failureSample : (Fin nHi → Bool) × (Fin nLo → Bool) :=
    ((fun _ => false), (fun _ => false))
  have hmass : (twoSampleRatingLaw M hi lo nHi nLo failureSample).toReal =
      (1 - successProb hi) ^ nHi * (1 - successProb lo) ^ nLo := by
    simp [twoSampleRatingLaw, M,
      realBinaryRatingLDPModel, failureSample, realBernoulliPMF_apply_false_toReal]
  have hatom := AppliedModelingLib.pmfProb_le_of_imp
    (twoSampleRatingLaw M hi lo nHi nLo)
    (fun sample => sample = failureSample)
    (fun sample => twoSampleScoreGapSum M ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) sample ≤ 0)
    (by
      intro sample hsample
      rw [hsample]
      simp [twoSampleScoreGapSum, finiteIidScoreSum, failureSample, M,
        realBinaryRatingLDPModel])
  rw [AppliedModelingLib.pmfProb_singleton, hmass] at hatom
  exact hatom.trans
    (twoSampleFloorPkComplementErrorProb_sandwich_leftTail M sampleRate hi lo k).1

/-- With both source matching rates at most one and both probabilities at
most `p < 1`, the all-failure atom has a common finite exponential lower
bound. No limiting probability or large-deviation certificate is assumed. -/
theorem lemmaC4_binary_floor_error_ge_failure_exp
    {Seller : Type*} (successProb : Seller → ℝ)
    (hprob0 : ∀ θ, 0 ≤ successProb θ) (hprob1 : ∀ θ, successProb θ ≤ 1)
    (sampleRate : Seller → ℝ) (hi lo : Seller) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hpHi : successProb hi ≤ p) (hpLo : successProb lo ≤ p)
    (hgHi : sampleRate hi ≤ 1) (hgLo : sampleRate lo ≤ 1) (k : ℕ) :
    Real.exp (-(k : ℝ) * (-2 * Real.log (1 - p))) ≤
      twoSampleFloorPkComplementErrorProb
        (binaryRatingModel successProb hprob0 hprob1) sampleRate hi lo k := by
  have hbase : 0 < 1 - p := sub_pos.mpr hp1
  have hbase1 : 1 - p ≤ 1 := by linarith
  have hHiCount : floorSampleCount sampleRate hi k ≤ k := by
    unfold floorSampleCount
    calc
      Nat.floor ((k : ℝ) * sampleRate hi) ≤ Nat.floor (k : ℝ) :=
        Nat.floor_mono (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hgHi (Nat.cast_nonneg k : (0 : ℝ) ≤ k))
      _ = k := Nat.floor_natCast k
  have hLoCount : floorSampleCount sampleRate lo k ≤ k := by
    unfold floorSampleCount
    calc
      Nat.floor ((k : ℝ) * sampleRate lo) ≤ Nat.floor (k : ℝ) :=
        Nat.floor_mono (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hgLo (Nat.cast_nonneg k : (0 : ℝ) ≤ k))
      _ = k := Nat.floor_natCast k
  have hHi : (1 - p) ^ k ≤ (1 - successProb hi) ^ floorSampleCount sampleRate hi k :=
    (pow_le_pow_of_le_one hbase.le hbase1 hHiCount).trans
      (pow_le_pow_left₀ hbase.le (by linarith) _)
  have hLo : (1 - p) ^ k ≤ (1 - successProb lo) ^ floorSampleCount sampleRate lo k :=
    (pow_le_pow_of_le_one hbase.le hbase1 hLoCount).trans
      (pow_le_pow_left₀ hbase.le (by linarith) _)
  have hexp : Real.exp (-(k : ℝ) * (-2 * Real.log (1 - p))) =
      (1 - p) ^ k * (1 - p) ^ k := by
    rw [show -(k : ℝ) * (-2 * Real.log (1 - p)) =
      (k : ℝ) * Real.log (1 - p) + (k : ℝ) * Real.log (1 - p) by ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log hbase]
  rw [hexp]
  exact (mul_le_mul hHi hLo (pow_nonneg hbase.le _)
    (pow_nonneg (sub_nonneg.mpr (hprob1 hi)) _)).trans
    (lemmaC4_binary_floor_error_ge_all_failure_atom successProb hprob0 hprob1 sampleRate hi lo k)

/-- A positive-width ordered quality rectangle, with a nonperfect high
level, carries the explicit all-failure lower envelope for the same source
cross-level kernel. The four distinct quality bounds are essential data:
an isolated intermediate probability value is not a positive-volume bin. -/
theorem lemmaC4_source_rectangle_failure_exp_lower
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    {a b c d : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hd : d ∈ Set.Ioo (0 : ℝ) 1)
    (_hab : a < b) (_hbc : b < c) (_hcd : c < d)
    (hpbc : successProb b < successProb c) (hpd : successProb d < 1)
    (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ Set.Ioo c d ×ˢ Set.Ioo a b) :
    Real.exp (-(k : ℝ) * (-2 * Real.log (1 - successProb d))) ≤
      lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q := by
  have hqHi : q.1 ∈ sourceQualityDomain :=
    ⟨hc.1.le.trans hq.1.1.le, hq.1.2.le.trans hd.2.le⟩
  have hqLo : q.2 ∈ sourceQualityDomain :=
    ⟨ha.1.le.trans hq.2.1.le, hq.2.2.le.trans hb.2.le⟩
  have hβLo_b := hmono hqLo ⟨hb.1.le, hb.2.le⟩ hq.2.2.le
  have hβc_Hi := hmono ⟨hc.1.le, hc.2.le⟩ hqHi hq.1.1.le
  have hβorder : successProb q.2 < successProb q.1 := by linarith
  have hβhi := lemmaC4QualityExtension_eq successProb hqHi
  have hβlo := lemmaC4QualityExtension_eq successProb hqLo
  have hne : lemmaC4QualityExtension successProb q.1 ≠ lemmaC4QualityExtension successProb q.2 := by
    rw [hβhi, hβlo]
    exact ne_of_gt hβorder
  have hβHi_d : successProb q.1 ≤ successProb d :=
    hmono hqHi ⟨hd.1.le, hd.2.le⟩ hq.1.2.le
  have hβLo_d : successProb q.2 ≤ successProb d := hβorder.le.trans hβHi_d
  have hghi := lemmaC4QualityExtension_eq sampleRate hqHi
  have hglo := lemmaC4QualityExtension_eq sampleRate hqLo
  have hraw := lemmaC4_binary_floor_error_ge_failure_exp
    (lemmaC4QualityExtension successProb)
    (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
    (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2)
    (lemmaC4QualityExtension sampleRate) q.1 q.2
    (hprob d ⟨hd.1.le, hd.2.le⟩).1 hpd
    (by simpa only [hβhi] using hβHi_d) (by simpa only [hβlo] using hβLo_d)
    (by simpa only [hghi] using hsample.2.1 q.1 hqHi)
    (by simpa only [hglo] using hsample.2.1 q.2 hqLo) k
  simpa only [lemmaC4SourceCrossErrorKernel, if_neg hne] using hraw

/-- The all-failure rectangle envelope survives integration against a
strictly positive integrable source weight. Its strictly positive prefactor
and finite exponent are constructed from source primitives, not supplied as
a lower certificate. The inequality holds at every observation horizon. -/
theorem lemmaC4_source_rectangle_integral_failure_exp_lower
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    {a b c d : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hd : d ∈ Set.Ioo (0 : ℝ) 1)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpbc : successProb b < successProb c) (hpd : successProb d < 1) :
    0 < -2 * Real.log (1 - successProb d) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        C * Real.exp (-(k : ℝ) * (-2 * Real.log (1 - successProb d))) ≤
          (∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
            ∂lemmaC4SourceOrderedPairMeasure) := by
  have hβb0 := (hprob b ⟨hb.1.le, hb.2.le⟩).1
  have hβcd := hmono ⟨hc.1.le, hc.2.le⟩ ⟨hd.1.le, hd.2.le⟩ hcd.le
  have hβd0 : 0 < successProb d := by linarith
  have hrate : 0 < -2 * Real.log (1 - successProb d) := by
    have hlog := Real.log_neg (sub_pos.mpr hpd) (by linarith : 1 - successProb d < 1)
    linarith
  have hrectangle := lemmaC4_source_rectangle_measure_ne_zero ha hd hab hbc hcd
  obtain ⟨T, hTmeas, hTsub, hTnonzero, wLower, hwLower, hwT⟩ :=
    lemmaC4_exists_positive_weight_subregion lemmaC4SourceOrderedPairMeasure weight hweight
      (measurableSet_Ioo.prod measurableSet_Ioo) hrectangle (by
        intro q hq
        have hqHi : q.1 ∈ sourceQualityDomain :=
          ⟨hc.1.le.trans hq.1.1.le, hq.1.2.le.trans hd.2.le⟩
        have hqLo : q.2 ∈ sourceQualityDomain :=
          ⟨ha.1.le.trans hq.2.1.le, hq.2.2.le.trans hb.2.le⟩
        exact hweight_pos q hqHi hqLo (hq.2.2.trans (hbc.trans hq.1.1)))
  have hTreal : 0 < lemmaC4SourceOrderedPairMeasure.real T :=
    ENNReal.toReal_pos hTnonzero (measure_ne_top _ _)
  refine ⟨hrate, lemmaC4SourceOrderedPairMeasure.real T * wLower,
    mul_pos hTreal hwLower, ?_⟩
  intro k
  have hFint := lemmaC4SourceCrossErrorKernel_weighted_integrable
    successProb sampleRate hmono hprob hsample.1 weight hweight k
  have hnonneg : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      0 ≤ weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q := by
    filter_upwards [finite_source_ordered_pair_mem] with q hq
    exact mul_nonneg (hweight_pos q hq.1 hq.2.1 hq.2.2).le
      (lemmaC4SourceCrossErrorKernel_bounds successProb sampleRate hprob k q).1
  have hlocal :
      (∫ q in T, wLower * Real.exp (-(k : ℝ) * (-2 * Real.log (1 - successProb d)))
        ∂lemmaC4SourceOrderedPairMeasure) ≤
      (∫ q in T, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) := by
    apply integral_mono_ae (integrable_const _) hFint.integrableOn
    filter_upwards [hwT, ae_restrict_mem hTmeas] with q hw hq
    have hkernel := lemmaC4_source_rectangle_failure_exp_lower
      successProb sampleRate hmono hprob hsample ha hb hc hd hab hbc hcd hpbc hpd k q (hTsub hq)
    exact mul_le_mul hw hkernel (Real.exp_pos _).le (hwLower.le.trans hw)
  rw [setIntegral_const, smul_eq_mul] at hlocal
  have hglobal := setIntegral_le_integral hFint hnonneg (s := T)
  calc
    (lemmaC4SourceOrderedPairMeasure.real T * wLower) *
        Real.exp (-(k : ℝ) * (-2 * Real.log (1 - successProb d))) =
      lemmaC4SourceOrderedPairMeasure.real T *
        (wLower * Real.exp (-(k : ℝ) * (-2 * Real.log (1 - successProb d)))) := by ring
    _ ≤ _ := hlocal.trans hglobal

/-- The rectangle's concrete finite lower envelope makes the integrated
source error positive at every finite horizon and excludes the source's
eventually-zero (`⊤`) convention. This does not assert convergence of its
normalized logarithm. -/
theorem lemmaC4_source_rectangle_integral_finite_lower_bound
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    {a b c d : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hd : d ∈ Set.Ioo (0 : ℝ) 1)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpbc : successProb b < successProb c) (hpd : successProb d < 1) :
    0 < -2 * Real.log (1 - successProb d) ∧
      HasExpLowerBoundWithConst
        (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
          ∂lemmaC4SourceOrderedPairMeasure) (-2 * Real.log (1 - successProb d)) ∧
      (∀ k : ℕ, 0 < ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
          ∂lemmaC4SourceOrderedPairMeasure) ∧
      ¬ HasExtendedExponentialRate
        (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
          ∂lemmaC4SourceOrderedPairMeasure) ⊤ := by
  obtain ⟨hrate, C, hC, hlower⟩ := lemmaC4_source_rectangle_integral_failure_exp_lower
    successProb sampleRate hmono hprob hsample weight hweight hweight_pos
    ha hb hc hd hab hbc hcd hpbc hpd
  have hpos : ∀ k : ℕ, 0 < ∫ q,
      weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure := by
    intro k
    exact (mul_pos hC (Real.exp_pos _)).trans_le (hlower k)
  refine ⟨hrate, ⟨C, hC, Eventually.of_forall hlower⟩, hpos, ?_⟩
  intro hinfinite
  cases hinfinite with
  | infinite hzero =>
    obtain ⟨k, hk⟩ := hzero.exists
    exact (ne_of_gt (hpos k)) hk

/-- A finite source rating range with an actual nonperfect, positive-width
cross-level rectangle has both positive exponential upper and finite
exponential lower bounds. These two-sided envelopes establish positivity
and rule out eventual-zero error, but leave exact-rate existence and its
essential-infimum identification as separate mathematical obligations. -/
theorem lemmaC4_finite_source_rectangle_two_sided_exp_bounds
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hweight : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    (hfinite : lemmaC4FiniteRangeOnIoo successProb 0 1)
    {a b c d : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hd : d ∈ Set.Ioo (0 : ℝ) 1)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpbc : successProb b < successProb c) (hpd : successProb d < 1) :
    (∃ rate : ℝ, 0 < rate ∧ HasExpUpperBoundWithConst
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) rate) ∧
    0 < -2 * Real.log (1 - successProb d) ∧
    HasExpLowerBoundWithConst
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) (-2 * Real.log (1 - successProb d)) ∧
    (∀ k : ℕ, 0 < ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) ∧
    ¬ HasExtendedExponentialRate
      (fun k => ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure) ⊤ :=
  ⟨lemmaC4_finiteRange_sourceCrossError_has_positive_exp_upper_bound
    successProb sampleRate hmono hprob hsample weight hweight hweight_pos hfinite,
    lemmaC4_source_rectangle_integral_finite_lower_bound
      successProb sampleRate hmono hprob hsample weight hweight hweight_pos
      ha hb hc hd hab hbc hcd hpbc hpd⟩

end

end GJ19OptimalBinaryRatingSystems

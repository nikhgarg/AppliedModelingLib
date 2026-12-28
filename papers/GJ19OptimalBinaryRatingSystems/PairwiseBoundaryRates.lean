import GJ19OptimalBinaryRatingSystems.SourceRateRecovery

open scoped BigOperators

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability Filter

/-- Reflecting the score about its threshold reflects the Legendre dual. -/
theorem pairwise_finiteRateFunctionTop_reflect_at_threshold
    {Rating : Type*} [Fintype Rating] [DecidableEq Rating]
    (μ : PMF Rating) (score : Rating → ℝ) (c : ℝ) :
    finiteRateFunctionTop μ score c =
      finiteRateFunctionTop μ (fun r => c - score r) 0 := by
  have hleg : ∀ z : ℝ,
      finiteLegendreValue μ score c z =
        finiteLegendreValue μ (fun r => c - score r) 0 (-z) := by
    intro z
    unfold finiteLegendreValue
    rw [finiteLogMGF_const_sub]
    simp only [neg_neg]
    ring
  unfold finiteRateFunctionTop
  congr 1
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨-z, congrArg (fun r : ℝ => (r : WithTop ℝ)) (hleg z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨-z, ?_⟩
    simpa only [neg_neg] using
      congrArg (fun r : ℝ => (r : WithTop ℝ)) (hleg (-z))

/-- A positive atom at the upper support endpoint has its negative-logarithm rate. -/
theorem pairwise_finiteRateFunctionTop_eq_neg_log_upper_atom
    {Rating : Type*} [Fintype Rating] [DecidableEq Rating]
    (μ : PMF Rating) (score : Rating → ℝ) (c : ℝ)
    (hupper : ∀ r, 0 < (μ r).toReal → score r ≤ c)
    {pTop : ℝ} (hprob : pmfProb μ (fun r => score r = c) = pTop)
    (hpTop : 0 < pTop) :
    finiteRateFunctionTop μ score c = ((-Real.log pTop : ℝ) : WithTop ℝ) := by
  rw [pairwise_finiteRateFunctionTop_reflect_at_threshold]
  apply finiteRateFunctionTop_eq_neg_log_pmfProb_score_eq_zero_of_support_nonneg
  · intro r hr
    exact sub_nonneg.mpr (hupper r hr)
  · simpa only [sub_eq_zero, eq_comm] using hprob
  · exact hpTop

/-- A concentrated high law forces the common threshold to its upper score. -/
theorem pairwiseThresholdRateTop_eq_upper_boundary
    {Seller Rating : Type*} [Fintype Rating] [DecidableEq Rating]
    (M : FiniteRatingLDPModel Seller Rating) (g : Seller → ℝ)
    (hi lo : Seller) (c : ℝ) (hgHi : 0 < g hi) (hgLo : 0 < g lo)
    (hscore_upper : ∀ r, M.score r ≤ c)
    (hhi_const : ∀ r, 0 < (M.typeLaw hi r).toReal → M.score r = c)
    {pTop : ℝ} (hlo_top : pmfProb (M.typeLaw lo) (fun r => M.score r = c) = pTop)
    (hpTop : 0 < pTop) :
    pairwiseSellerThresholdRateTop M g hi lo =
      ((g lo * (-Real.log pTop) : ℝ) : WithTop ℝ) := by
  have hhi_rate : M.rateFunctionTop hi c = 0 :=
    finiteRateFunctionTop_eq_zero_of_support_score_eq_const
      (M.typeLaw hi) M.score c hhi_const
  have hlo_rate : M.rateFunctionTop lo c = ((-Real.log pTop : ℝ) : WithTop ℝ) :=
    pairwise_finiteRateFunctionTop_eq_neg_log_upper_atom
      (M.typeLaw lo) M.score c (fun r _hr => hscore_upper r) hlo_top hpTop
  have hoff : ∀ a : ℝ, a ≠ c → M.rateFunctionTop hi a = ⊤ := by
    intro a ha
    exact finiteRateFunctionTop_eq_top_of_support_score_eq_const_of_ne
      (M.typeLaw hi) M.score c a hhi_const ha
  have hobj : pairwiseRateObjectiveTop M g hi lo c =
      ((g lo * (-Real.log pTop) : ℝ) : WithTop ℝ) := by
    unfold pairwiseRateObjectiveTop FiniteRatingLDPModel.pairwiseRateObjectiveTop
    rw [hhi_rate, hlo_rate]
    have hscale :
        withTopRealScale (g lo) ((-Real.log pTop : ℝ) : WithTop ℝ) =
          ((g lo * (-Real.log pTop) : ℝ) : WithTop ℝ) := rfl
    rw [hscale]
    simp [withTopRealScale]
  have hmin : ∀ a : ℝ,
      pairwiseRateObjectiveTop M g hi lo c ≤ pairwiseRateObjectiveTop M g hi lo a := by
    intro a
    by_cases ha : a = c
    · subst a
      exact le_rfl
    · unfold pairwiseRateObjectiveTop FiniteRatingLDPModel.pairwiseRateObjectiveTop
      rw [hoff a ha]
      simp [withTopRealScale]
  exact
    (pairwiseSellerThresholdRateTop_eq_of_pairwiseRateObjectiveTop_minimizer
      M g hi lo c hgHi.le hgLo.le hmin).symm.trans hobj

private theorem binary_floor_rate_of_low_zero
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller)
    (hgHi : 0 < g hi) (hgLo : 0 < g lo)
    (hlo : β lo = 0) (hhi : β hi < 1) :
    HasExtendedExponentialRate
      (twoSampleFloorScoreGapLeftTailProb (binaryRatingModel β hβ0 hβ1) g hi lo)
      (pairwiseSellerThresholdRateTop (binaryRatingModel β hβ0 hβ1) g hi lo) := by
  let M := binaryRatingModel β hβ0 hβ1
  have hlabels : ∀ r : Bool, r = false ∨ r = true := by
    intro r
    cases r <;> simp
  have hscore : M.score false < M.score true := by
    norm_num [M, binaryRatingModel, realBinaryRatingLDPModel, binaryRatingScore]
  have hbottom : 0 < (M.typeLaw hi false).toReal := by
    simpa [M, binaryRatingModel, realBinaryRatingLDPModel] using sub_pos.mpr hhi
  have htop_zero : (M.typeLaw lo true).toReal = 0 := by
    simp [M, realBinaryRatingLDPModel, hlo]
  have C := twoSampleFloorScoreGapLeftTail_exponentialRateCertificate_of_binary_bottom_top_boundary
    M g hi lo false true hgHi hgLo hlabels hscore hbottom htop_zero
  have hrate := pairwiseSellerThresholdRateTop_eq_binary_bottom_top_boundary
    M g hi lo false true hgHi hgLo hlabels hscore hbottom htop_zero
  change HasExtendedExponentialRate (twoSampleFloorScoreGapLeftTailProb M g hi lo)
    (pairwiseSellerThresholdRateTop M g hi lo)
  rw [hrate]
  exact HasExtendedExponentialRate.finite C.has_rate

private theorem binary_floor_rate_of_high_one
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller)
    (hgHi : 0 < g hi) (hgLo : 0 < g lo)
    (hhi : β hi = 1) (hlo : 0 < β lo) :
    HasExtendedExponentialRate
      (twoSampleFloorScoreGapLeftTailProb (binaryRatingModel β hβ0 hβ1) g hi lo)
      (pairwiseSellerThresholdRateTop (binaryRatingModel β hβ0 hβ1) g hi lo) := by
  let M := binaryRatingModel β hβ0 hβ1
  have hscore : ∀ r : Bool, M.score r ≤ 1 := by
    intro r
    cases r <;> norm_num [M, binaryRatingModel, realBinaryRatingLDPModel, binaryRatingScore]
  have hhi_const : ∀ r, 0 < (M.typeLaw hi r).toReal → M.score r = 1 := by
    intro r hr
    cases r
    · simp [M, realBinaryRatingLDPModel, hhi] at hr
    · rfl
  have hlo_top : pmfProb (M.typeLaw lo) (fun r => M.score r = 1) = β lo := by
    exact realBernoulliPMF_binaryRatingScore_one_prob (β lo) (hβ0 lo) (hβ1 lo)
  have hlo_comp : pmfProb (M.typeLaw lo) (fun r => 1 - M.score r = 0) = β lo := by
    refine Eq.trans ?_ hlo_top
    apply pmfProb_congr
    intro r
    constructor <;> intro hr <;> linarith
  have hhi_comp : pmfProb (M.typeLaw hi) (fun r => 1 - M.score r = 0) = 1 := by
    simpa only [M, binaryRatingModel, realBinaryRatingLDPModel, hhi] using
      realBernoulliPMF_one_sub_binaryRatingScore_zero_prob (β hi) (hβ0 hi) (hβ1 hi)
  have C := twoSampleFloorScoreGapLeftTail_exponentialRateCertificate_of_hi_scores_one
    M g hi lo hgHi hgLo hscore hlo_comp hlo hhi_comp
  have hrate := pairwiseThresholdRateTop_eq_upper_boundary
    M g hi lo 1 hgHi hgLo hscore hhi_const hlo_top hlo
  change HasExtendedExponentialRate (twoSampleFloorScoreGapLeftTailProb M g hi lo)
    (pairwiseSellerThresholdRateTop M g hi lo)
  rw [hrate]
  exact HasExtendedExponentialRate.finite C.has_rate

private theorem binary_floor_rate_of_perfect_separation
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller)
    (hgHi : 0 < g hi) (hgLo : 0 < g lo)
    (hhi : β hi = 1) (hlo : β lo = 0) :
    HasExtendedExponentialRate
      (twoSampleFloorScoreGapLeftTailProb (binaryRatingModel β hβ0 hβ1) g hi lo)
      (pairwiseSellerThresholdRateTop (binaryRatingModel β hβ0 hβ1) g hi lo) := by
  let M := binaryRatingModel β hβ0 hβ1
  have hhi_const : ∀ r, 0 < (M.typeLaw hi r).toReal → M.score r = 1 := by
    intro r hr
    cases r
    · simp [M, realBinaryRatingLDPModel, hhi] at hr
    · rfl
  have hlo_const : ∀ r, 0 < (M.typeLaw lo r).toReal → M.score r = 0 := by
    intro r hr
    cases r
    · rfl
    · simp [M, realBinaryRatingLDPModel, hlo] at hr
  have hobj : ∀ a : ℝ, pairwiseRateObjectiveTop M g hi lo a = ⊤ := by
    intro a
    by_cases ha : a = 1
    · subst a
      have hr : M.rateFunctionTop lo 1 = ⊤ :=
        finiteRateFunctionTop_eq_top_of_support_score_eq_const_of_ne
          (M.typeLaw lo) M.score 0 1 hlo_const (by norm_num)
      unfold pairwiseRateObjectiveTop FiniteRatingLDPModel.pairwiseRateObjectiveTop
      rw [hr]
      simp [withTopRealScale]
    · have hr : M.rateFunctionTop hi a = ⊤ :=
        finiteRateFunctionTop_eq_top_of_support_score_eq_const_of_ne
          (M.typeLaw hi) M.score 1 a hhi_const ha
      unfold pairwiseRateObjectiveTop FiniteRatingLDPModel.pairwiseRateObjectiveTop
      rw [hr]
      simp [withTopRealScale]
  have hrate : pairwiseSellerThresholdRateTop M g hi lo = ⊤ := by
    change sInf (Set.range fun a : ℝ => pairwiseRateObjectiveTop M g hi lo a) = ⊤
    simp_rw [hobj]
    simp only [Set.range_const, csInf_singleton]
  have hnHi : ∀ᶠ k : ℕ in atTop, 0 < floorSampleCount g hi k := by
    exact (AppliedModelingLib.Math.tendsto_nat_floor_mul_const_atTop hgHi).eventually
      (eventually_gt_atTop 0)
  have hnLo : ∀ᶠ k : ℕ in atTop, 0 < floorSampleCount g lo k := by
    exact (AppliedModelingLib.Math.tendsto_nat_floor_mul_const_atTop hgLo).eventually
      (eventually_gt_atTop 0)
  have hzero : ∀ᶠ k : ℕ in atTop, twoSampleFloorScoreGapLeftTailProb M g hi lo k = 0 := by
    filter_upwards [hnHi, hnLo] with k hkHi hkLo
    have hPk : twoSampleFloorPkObjectiveProb M g hi lo k = 1 := by
      exact realBinaryRatingLDPModel_twoSamplePkObjectiveProb_eq_one_of_one_zero
        β hβ0 hβ1 hi lo hhi hlo _ _ hkHi hkLo
    have herror : twoSampleFloorPkComplementErrorProb M g hi lo k = 0 := by
      rw [twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb, hPk]
      norm_num
    exact le_antisymm
      ((twoSampleFloorPkComplementErrorProb_sandwich_leftTail M g hi lo k).1.trans_eq herror)
      (twoSampleFloorScoreGapLeftTailProb_nonneg M g hi lo k)
  change HasExtendedExponentialRate (twoSampleFloorScoreGapLeftTailProb M g hi lo)
    (pairwiseSellerThresholdRateTop M g hi lo)
  rw [hrate]
  exact HasExtendedExponentialRate.infinite hzero

/-- Interior comparisons depend only on the two selected laws, not on unrelated seller probabilities. -/
theorem lemmaC1_selected_interior_floor_comparison_extended_rate
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller)
    (hgHi : 0 < g hi) (hgLo : 0 < g lo)
    (hhi0 : 0 < β hi) (hhi1 : β hi < 1)
    (hlo0 : 0 < β lo) (hlo1 : β lo < 1) (horder : β lo ≤ β hi) :
    HasExtendedExponentialRate
      (twoSampleFloorScoreGapLeftTailProb (binaryRatingModel β hβ0 hβ1) g hi lo)
      (pairwiseSellerThresholdRateTop (binaryRatingModel β hβ0 hβ1) g hi lo) := by
  let select : Bool → Seller := fun b => if b then hi else lo
  let p : Bool → ℝ := fun b => β (select b)
  let rate : Bool → ℝ := fun b => g (select b)
  have hp : ∀ b, 0 < p b ∧ p b < 1 := by
    intro b
    cases b
    · exact ⟨hlo0, hlo1⟩
    · exact ⟨hhi0, hhi1⟩
  have H := lemmaC1_source_interior_floor_comparison_extended_rate
    p hp rate (fun _ : Unit => true) (fun _ : Unit => false)
    (fun _ => hgHi) (fun _ => hgLo) (fun _ => horder) ()
  have hprob :
      twoSampleFloorScoreGapLeftTailProb
          (binaryRatingModel p (fun b => (hp b).1.le) (fun b => (hp b).2.le))
          rate true false =
        twoSampleFloorScoreGapLeftTailProb (binaryRatingModel β hβ0 hβ1) g hi lo := by
    funext k
    rfl
  have hthreshold :
      pairwiseSellerThresholdRateTop
          (binaryRatingModel p (fun b => (hp b).1.le) (fun b => (hp b).2.le))
          rate true false =
        pairwiseSellerThresholdRateTop (binaryRatingModel β hβ0 hβ1) g hi lo := by
    rfl
  rw [hprob, hthreshold] at H
  exact H

/-- C.1 for every ordered Bernoulli pair, including degenerate and perfectly separated endpoint laws. -/
theorem lemmaC1_ordered_binary_floor_comparison_extended_rate
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller)
    (hgHi : 0 < g hi) (hgLo : 0 < g lo) (horder : β lo ≤ β hi) :
    HasExtendedExponentialRate
      (twoSampleFloorScoreGapLeftTailProb (binaryRatingModel β hβ0 hβ1) g hi lo)
      (pairwiseSellerThresholdRateTop (binaryRatingModel β hβ0 hβ1) g hi lo) := by
  by_cases hlo : β lo = 0
  · by_cases hhi : β hi = 1
    · exact binary_floor_rate_of_perfect_separation β hβ0 hβ1 g hi lo hgHi hgLo hhi hlo
    · exact binary_floor_rate_of_low_zero β hβ0 hβ1 g hi lo hgHi hgLo hlo
        (lt_of_le_of_ne (hβ1 hi) hhi)
  · have hlo0 : 0 < β lo := lt_of_le_of_ne (hβ0 lo) (Ne.symm hlo)
    by_cases hhi : β hi = 1
    · exact binary_floor_rate_of_high_one β hβ0 hβ1 g hi lo hgHi hgLo hhi hlo0
    · have hhi1 : β hi < 1 := lt_of_le_of_ne (hβ1 hi) hhi
      exact lemmaC1_selected_interior_floor_comparison_extended_rate
        β hβ0 hβ1 g hi lo hgHi hgLo (hlo0.trans_le horder) hhi1
        hlo0 (horder.trans_lt hhi1) horder

/-- The source matching assumptions supply positive selected rates on the normalized quality domain. -/
theorem lemmaC1_source_quality_pair_floor_comparison_extended_rate
    (β : sourceQualityDomain → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (hi lo : sourceQualityDomain) (horder : β lo ≤ β hi) :
    HasExtendedExponentialRate
      (twoSampleFloorScoreGapLeftTailProb (binaryRatingModel β hβ0 hβ1)
        (fun θ => g θ.val) hi lo)
      (pairwiseSellerThresholdRateTop (binaryRatingModel β hβ0 hβ1)
        (fun θ => g θ.val) hi lo) := by
  rcases hg.2.2 with ⟨c, hc, hbound⟩
  exact lemmaC1_ordered_binary_floor_comparison_extended_rate β hβ0 hβ1
    (fun θ => g θ.val) hi lo (hc.trans (hbound hi.val hi.property))
    (hc.trans (hbound lo.val lo.property)) horder

end

end GJ19OptimalBinaryRatingSystems

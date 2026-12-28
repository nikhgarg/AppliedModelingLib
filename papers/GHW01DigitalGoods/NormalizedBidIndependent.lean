import GHW01DigitalGoods.BidIndependentBoundary

/-!
# Normalized deterministic bad-input witnesses

The binary adversarial input contains both a bid of one and a bid of `H`.
A low-to-high erased-profile transition gives the usual `1/H` bound. If all
relevant offers remain at most one, keeping one low bidder gives `2/H`.
-/

namespace GHW01DigitalGoods

open AppliedModelingLib
open AppliedModelingLib.Auction
open GHW01DigitalGoods.Theorem93

/-- Both positive blocks make one the actual minimum and `H` the actual maximum. -/
theorem twoValueBidProfile_normalized_extrema
    {H highCount lowCount : ℕ} (hH : 1 ≤ (H : ℝ))
    (hhigh : 0 < highCount) (hlow : 0 < lowCount) :
    IsLeast (Set.range (twoValueBidProfile H highCount lowCount)) 1 ∧
      IsGreatest (Set.range (twoValueBidProfile H highCount lowCount)) (H : ℝ) := by
  constructor
  · refine ⟨⟨Sum.inr ⟨0, hlow⟩, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    cases i <;> simp [twoValueBidProfile, hH]
  · refine ⟨⟨Sum.inl ⟨0, hhigh⟩, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    cases i <;> simp [twoValueBidProfile, hH]

/-- Arbitrary anonymous threshold prices admit a normalized binary witness
with a uniform constant two, independently of the benchmark scale. -/
theorem twoValueBidIndependentPrice_exists_normalized_witness
    (price : ℕ → ℕ → ℝ) {H alpha : ℕ}
    (hH_ge_two : 2 ≤ H) (halpha_pos : 0 < alpha) :
    ∃ highCount lowCount : ℕ,
      0 < highCount ∧ 0 < lowCount ∧
      (H : ℝ) * twoValueBidIndependentPriceRevenue price H highCount lowCount ≤
        2 * twoValueFixedPriceBenchmark H highCount lowCount ∧
      (H : ℝ) * (alpha : ℝ) ≤
        twoValueFixedPriceBenchmark H highCount lowCount := by
  classical
  let m : ℕ := H * H * alpha
  have halpha_one : 1 ≤ alpha := halpha_pos
  have hm_four : 4 ≤ m := by
    exact Nat.mul_le_mul (Nat.mul_le_mul hH_ge_two hH_ge_two) halpha_one
  have hm_pos : 0 < m := by omega
  have hm_one : 1 ≤ m := by omega
  have hH_one : 1 ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hH_nonneg : 0 ≤ (H : ℝ) := by positivity
  have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
  have halpha_real_one : 1 ≤ (alpha : ℝ) := by exact_mod_cast halpha_one
  have hm_real : (m : ℝ) = (H : ℝ) * H * alpha := by simp [m]
  have hsquare : (H : ℝ) * H ≤ (m : ℝ) := by
    rw [hm_real]
    nlinarith [mul_le_mul_of_nonneg_left halpha_real_one (mul_nonneg hH_nonneg hH_nonneg)]
  have hscale_m : (H : ℝ) * alpha ≤ (m : ℝ) := by
    rw [hm_real]
    have hbase : (H : ℝ) ≤ (H : ℝ) * H := by nlinarith
    exact mul_le_mul_of_nonneg_right hbase (by positivity)
  have scale_of_total (high low : ℕ) (hhigh : 0 < high)
      (htotal : high + low = m + 1) :
      (H : ℝ) * (alpha : ℝ) ≤ twoValueFixedPriceBenchmark H high low := by
    haveI : Nonempty (TwoValueAgent high low) := ⟨Sum.inl ⟨0, hhigh⟩⟩
    have hb := finiteCandidateFixedPriceBenchmark_twoValue_one_price_ge_total
      (H := H) (highCount := high) (lowCount := low) hH_one
    have heq : (high : ℝ) + low = (m : ℝ) + 1 := by exact_mod_cast htotal
    linarith
  by_cases hstart : 1 < price 1 (m - 1)
  · refine ⟨1, m, by decide, hm_pos, ?_, scale_of_total 1 m (by decide) (by omega)⟩
    haveI : Nonempty (TwoValueAgent 1 m) := ⟨Sum.inl ⟨0, by decide⟩⟩
    have hrev : twoValueBidIndependentPriceRevenue price H 1 m ≤ (H : ℝ) := by
      simpa using twoValueBidIndependentPriceRevenue_start_high_bound price H 1 m hH_one hstart
    have hb := finiteCandidateFixedPriceBenchmark_twoValue_one_price_ge_total
      (H := H) (highCount := 1) (lowCount := m) hH_one
    have hmul := mul_le_mul_of_nonneg_left hrev hH_nonneg
    nlinarith
  · by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ 1 < price k (m - k)
    · obtain ⟨last, hlast_one, hlast_m, hlast⟩ := hex
      have hlast_gt : 1 < last := by
        by_contra hnot
        have heq : last = 1 := by omega
        subst last
        exact hstart hlast
      let highOffer : ℕ → Bool := fun k => decide (1 < price k (m - k))
      have hfirst : highOffer 1 = false := by simp [highOffer, hstart]
      have hlast_true : highOffer last = true := by simp [highOffer, hlast]
      obtain ⟨k, hk_gt, hk_last, hkprev, hkcurr⟩ :=
        FiniteSum.exists_bool_transition highOffer hlast_gt hfirst hlast_true
      have hk_pos : 0 < k := by omega
      have hk_m : k ≤ m := le_trans hk_last hlast_m
      have heq : m - (k - 1) = m - k + 1 :=
        FiniteSum.nat_sub_pred_eq_sub_add_one_of_pos_le hk_pos hk_m
      have hprev : price (k - 1) (m - k + 1) ≤ 1 := by
        have hnot : ¬ 1 < price (k - 1) (m - (k - 1)) := by
          intro hgt
          simp [highOffer, hgt] at hkprev
        simpa [heq] using le_of_not_gt hnot
      have hcurr : 1 < price k ((m - k + 1) - 1) := by
        have hgt : 1 < price k (m - k) := by
          by_contra hnot
          simp [highOffer, hnot] at hkcurr
        simpa using hgt
      have hlow_pos : 0 < m - k + 1 := by omega
      refine ⟨k, m - k + 1, hk_pos, hlow_pos, ?_,
        scale_of_total k (m - k + 1) hk_pos (by omega)⟩
      haveI : Nonempty (TwoValueAgent k (m - k + 1)) := ⟨Sum.inl ⟨0, hk_pos⟩⟩
      have hrev := twoValueBidIndependentPriceRevenue_transition_bound
        price H k (m - k + 1) hH_one hprev hcurr
      have hb := finiteCandidateFixedPriceBenchmark_twoValue_high_price_ge
        (H := H) (highCount := k) (lowCount := m - k + 1) hH_ge_two hk_pos
      have hmul := mul_le_mul_of_nonneg_left hrev hH_nonneg
      have hk_nonneg : 0 ≤ (k : ℝ) := by positivity
      nlinarith [mul_nonneg hH_nonneg hk_nonneg]
    · have hall (k : ℕ) (hk_one : 1 ≤ k) (hk_m : k ≤ m) :
          price k (m - k) ≤ 1 := by
        exact le_of_not_gt (fun hgt => hex ⟨k, hk_one, hk_m, hgt⟩)
      have hprev : price (m - 1) 1 ≤ 1 := by
        have hsub : m - (m - 1) = 1 := by omega
        simpa [hsub] using hall (m - 1) (by omega) (by omega)
      have hlast : price m 0 ≤ 1 := by simpa using hall m hm_one (le_refl m)
      refine ⟨m, 1, hm_pos, by decide, ?_, scale_of_total m 1 hm_pos rfl⟩
      haveI : Nonempty (TwoValueAgent m 1) := ⟨Sum.inl ⟨0, hm_pos⟩⟩
      have hrev : twoValueBidIndependentPriceRevenue price H m 1 ≤ (m : ℝ) + 1 := by
        have hh : price (m - 1) 1 ≤ (H : ℝ) := le_trans hprev hH_one
        simp only [twoValueBidIndependentPriceRevenue, hh, hlast, if_pos, Nat.cast_one,
          Nat.sub_self, one_mul]
        have hmul := mul_le_mul_of_nonneg_left hprev hm_nonneg
        linarith
      have hb := finiteCandidateFixedPriceBenchmark_twoValue_high_price_ge
        (H := H) (highCount := m) (lowCount := 1) hH_ge_two hm_pos
      calc
        (H : ℝ) * twoValueBidIndependentPriceRevenue price H m 1
            ≤ (H : ℝ) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hrev hH_nonneg
        _ ≤ 2 * ((H : ℝ) * m) := by
          have hm_real_one : 1 ≤ (m : ℝ) := by exact_mod_cast hm_one
          nlinarith [mul_le_mul_of_nonneg_left hm_real_one hH_nonneg]
        _ ≤ 2 * twoValueFixedPriceBenchmark H m 1 := by linarith

/-- Threshold domination preserves a normalized witness and the uniform `2/H`
ratio. The scale parameter may be any positive real number. -/
theorem twoValueRevenue_exists_normalized_ratio_witness
    (auctionRevenue : ℕ → ℕ → ℝ) (price : ℕ → ℕ → ℝ)
    {H : ℕ} {alpha : ℝ}
    (hupper : ∀ high low,
      auctionRevenue high low ≤ twoValueBidIndependentPriceRevenue price H high low)
    (hH_ge_two : 2 ≤ H) (halpha_pos : 0 < alpha) :
    ∃ highCount lowCount : ℕ,
      0 < highCount ∧ 0 < lowCount ∧
      auctionRevenue highCount lowCount /
        twoValueFixedPriceBenchmark H highCount lowCount ≤ 2 / (H : ℝ) ∧
      (H : ℝ) * alpha ≤ twoValueFixedPriceBenchmark H highCount lowCount := by
  let alphaNat : ℕ := Nat.ceil alpha
  have halphaNat_pos : 0 < alphaNat := by
    simpa [alphaNat] using Nat.ceil_pos.mpr halpha_pos
  obtain ⟨high, low, hhigh, hlow, hbound, hscale⟩ :=
    twoValueBidIndependentPrice_exists_normalized_witness price hH_ge_two halphaNat_pos
  have hH_pos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have halpha_le : alpha ≤ (alphaNat : ℝ) := by simpa [alphaNat] using Nat.le_ceil alpha
  have hscale_real : (H : ℝ) * alpha ≤ twoValueFixedPriceBenchmark H high low :=
    le_trans (mul_le_mul_of_nonneg_left halpha_le (le_of_lt hH_pos)) hscale
  have hF_pos : 0 < twoValueFixedPriceBenchmark H high low :=
    lt_of_lt_of_le (mul_pos hH_pos halpha_pos) hscale_real
  refine ⟨high, low, hhigh, hlow, ?_, hscale_real⟩
  apply PositiveDenominator.div_le_div_of_cross_mul_le hF_pos hH_pos
  have hmul := mul_le_mul_of_nonneg_left (hupper high low) (le_of_lt hH_pos)
  nlinarith

/-- The source's strict-or-weak bid-independent convention admits a bad input
whose actual minimum is one and actual maximum is `H`. -/
theorem paper_theorem9_1_normalized_ratio_witness
    (rule : PaperBidIndependentBoundaryRule) {H : ℕ} {alpha : ℝ}
    (hH_ge_two : 2 ≤ H) (halpha_pos : 0 < alpha) :
    ∃ highCount lowCount : ℕ,
      0 < highCount ∧ 0 < lowCount ∧
      twoValueBidIndependentBoundaryRevenue rule H highCount lowCount /
        twoValueFixedPriceBenchmark H highCount lowCount ≤ 2 / (H : ℝ) ∧
      (H : ℝ) * alpha ≤ twoValueFixedPriceBenchmark H highCount lowCount := by
  exact twoValueRevenue_exists_normalized_ratio_witness
    (twoValueBidIndependentBoundaryRevenue rule H)
    (twoValueListBidIndependentThresholdPrice
      (fun others => rule.price (Multiset.ofList others)) H)
    (twoValueBidIndependentBoundaryRevenue_le_weak rule H) hH_ge_two halpha_pos

/-- Primitive deterministic source data supply the same normalized witness.
Truthfulness and the focused-outcome convention construct critical-price
slices internally; no revenue bound is added to the source model. -/
theorem paper_theorem9_3_normalized_ratio_witness
    {H : ℕ} {alpha : ℝ}
    (sourceModel : PaperTheorem93PrimitiveSetOfBidsDeterministicSourceModel H)
    (hH_ge_two : 2 ≤ H) (halpha_pos : 0 < alpha) :
    ∃ highCount lowCount : ℕ,
      0 < highCount ∧ 0 < lowCount ∧
      (sourceModel.auctionFamily highCount lowCount).revenue
        (twoValueBidProfile H highCount lowCount) /
        twoValueFixedPriceBenchmark H highCount lowCount ≤ 2 / (H : ℝ) ∧
      (H : ℝ) * alpha ≤ twoValueFixedPriceBenchmark H highCount lowCount := by
  have hH_ne_one : (H : ℝ) ≠ 1 := by
    have hgt : (1 : ℝ) < (H : ℝ) := by exact_mod_cast (show 1 < H by omega)
    exact ne_of_gt hgt
  let source :=
    paper_theorem9_3_anonymous_truthful_deterministic_source_model_of_relabeling_source_model
      (paper_theorem9_3_anonymous_truthful_relabeling_source_model_of_primitive_set_of_bids_source_model
        sourceModel)
  let model := paper_theorem9_3_anonymous_truthful_deterministic_model_of_source_model source hH_ne_one
  have hloser : ∀ high low, (model.auctionFamily high low).LosersPayZero := by
    intro high low
    exact DigitalGoodsAuction.losersPayZero_of_individuallyRational_noPositiveTransfers _
      (model.individuallyRational high low) (model.noPositiveTransfers high low)
  have hpay :=
    paper_theorem9_3_binary_anonymous_bid_independent_payment_upper_bound_of_slice_upper_bound
      model.auctionFamily model.priceRule H model.binary hloser
      (paper_theorem9_3_binary_anonymous_slice_upper_bound_of_truthful_deterministic_model model)
  have hupper :=
    paper_theorem9_3_binary_anonymous_bid_independent_revenue_upper_bound_of_payment_upper_bound
      model.auctionFamily model.priceRule H hpay
  exact twoValueRevenue_exists_normalized_ratio_witness
    (fun high low => (model.auctionFamily high low).revenue (twoValueBidProfile H high low))
    (twoValueListBidIndependentThresholdPrice model.priceRule H) hupper hH_ge_two halpha_pos

end GHW01DigitalGoods

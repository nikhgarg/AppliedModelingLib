import GJ19OptimalBinaryRatingSystems.PairwiseBoundaryRates

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability Filter Topology

/-- A factor-two sandwich changes the normalized logarithm by at most `log 2 / n`.
The zero case is separate: the sandwich forces both sequences to vanish together. -/
theorem logDecay_bounds_of_factor_two_sandwich
    {p q : ℕ → ℝ} {n : ℕ} (hq : 0 ≤ q n)
    (hsandwich : q n ≤ p n ∧ p n ≤ 2 * q n) :
    logDecay q n - Real.log 2 / (n : ℝ) ≤ logDecay p n ∧
      logDecay p n ≤ logDecay q n := by
  by_cases hzero : q n = 0
  · have hpzero : p n = 0 :=
      le_antisymm (by simpa [hzero] using hsandwich.2)
        (by simpa [hzero] using hsandwich.1)
    have hnonneg : 0 ≤ Real.log 2 / (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg n)
    simpa [logDecay, hzero, hpzero] using hnonneg
  · have hqpos : 0 < q n := lt_of_le_of_ne hq (Ne.symm hzero)
    have hppos : 0 < p n := hqpos.trans_le hsandwich.1
    have hloglo : Real.log (q n) ≤ Real.log (p n) :=
      Real.log_le_log hqpos hsandwich.1
    have hloghi : Real.log (p n) ≤ Real.log 2 + Real.log (q n) := by
      have H := Real.log_le_log hppos hsandwich.2
      rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hzero] at H
    have hcoef : -((n : ℝ)⁻¹) ≤ 0 :=
      neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n))
    constructor
    · calc
        logDecay q n - Real.log 2 / (n : ℝ) =
            -((n : ℝ)⁻¹) * (Real.log 2 + Real.log (q n)) := by
              unfold logDecay
              rw [div_eq_mul_inv]
              ring
        _ ≤ logDecay p n := mul_le_mul_of_nonpos_left hloghi hcoef
    · exact mul_le_mul_of_nonpos_left hloglo hcoef

/-- Fixed factor-two probability bounds preserve finite exponential rates,
even when some terms vanish. No positivity premise is needed at rate zero. -/
theorem hasExponentialRate_of_eventually_factor_two_sandwich
    {p q : ℕ → ℝ} {rate : ℝ}
    (h : HasExponentialRate q rate)
    (hq : ∀ᶠ n in atTop, 0 ≤ q n)
    (hsandwich : ∀ᶠ n in atTop, q n ≤ p n ∧ p n ≤ 2 * q n) :
    HasExponentialRate p rate := by
  have hlower : Tendsto (fun n => logDecay q n - Real.log 2 / (n : ℝ))
      atTop (𝓝 rate) := by
    simpa only [sub_zero] using
      h.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  have hbounds : ∀ᶠ n in atTop,
      logDecay q n - Real.log 2 / (n : ℝ) ≤ logDecay p n ∧
        logDecay p n ≤ logDecay q n := by
    filter_upwards [hq, hsandwich] with n hqn hn
    exact logDecay_bounds_of_factor_two_sandwich hqn hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower h
    (hbounds.mono fun _ hn => hn.1) (hbounds.mono fun _ hn => hn.2)

/-- The same factor-two transfer includes infinite rates: an eventually zero
left tail forces the comparison error to be eventually zero as well. -/
theorem hasExtendedExponentialRate_of_eventually_factor_two_sandwich
    {p q : ℕ → ℝ} {rate : WithTop ℝ}
    (h : HasExtendedExponentialRate q rate)
    (hq : ∀ᶠ n in atTop, 0 ≤ q n)
    (hsandwich : ∀ᶠ n in atTop, q n ≤ p n ∧ p n ≤ 2 * q n) :
    HasExtendedExponentialRate p rate := by
  cases h with
  | finite hfinite =>
      exact .finite
        (hasExponentialRate_of_eventually_factor_two_sandwich hfinite hq hsandwich)
  | infinite hzero =>
      apply HasExtendedExponentialRate.infinite
      filter_upwards [hzero, hsandwich] with n hn hbound
      exact le_antisymm (by simpa [hn] using hbound.2)
        (by simpa [hn] using hbound.1)

/-- C.2 for the actual floor-count comparison error `1 - P_k`, including
degenerate Bernoulli laws and perfect separation. Strict inversions count
twice and ties once, so this error lies between one and two left-tail masses. -/
theorem lemmaC2_ordered_binary_floor_complement_extended_rate
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller)
    (hgHi : 0 < g hi) (hgLo : 0 < g lo) (horder : β lo ≤ β hi) :
    HasExtendedExponentialRate
      (twoSampleFloorPkComplementErrorProb (binaryRatingModel β hβ0 hβ1) g hi lo)
      (pairwiseSellerThresholdRateTop (binaryRatingModel β hβ0 hβ1) g hi lo) := by
  apply hasExtendedExponentialRate_of_eventually_factor_two_sandwich
    (lemmaC1_ordered_binary_floor_comparison_extended_rate
      β hβ0 hβ1 g hi lo hgHi hgLo horder)
  · exact Eventually.of_forall fun k =>
      twoSampleFloorScoreGapLeftTailProb_nonneg (binaryRatingModel β hβ0 hβ1) g hi lo k
  · exact Eventually.of_forall fun k =>
      twoSampleFloorPkComplementErrorProb_sandwich_leftTail
        (binaryRatingModel β hβ0 hβ1) g hi lo k

/-- The source matching assumptions supply the positive selected sampling rates
needed for C.2 on the normalized quality domain. -/
theorem lemmaC2_source_quality_pair_floor_complement_extended_rate
    (β : sourceQualityDomain → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (hi lo : sourceQualityDomain) (horder : β lo ≤ β hi) :
    HasExtendedExponentialRate
      (twoSampleFloorPkComplementErrorProb (binaryRatingModel β hβ0 hβ1)
        (fun θ => g θ.val) hi lo)
      (pairwiseSellerThresholdRateTop (binaryRatingModel β hβ0 hβ1)
        (fun θ => g θ.val) hi lo) := by
  rcases hg.2.2 with ⟨c, hc, hbound⟩
  exact lemmaC2_ordered_binary_floor_complement_extended_rate β hβ0 hβ1
    (fun θ => g θ.val) hi lo (hc.trans (hbound hi.val hi.property))
    (hc.trans (hbound lo.val lo.property)) horder

end

end GJ19OptimalBinaryRatingSystems

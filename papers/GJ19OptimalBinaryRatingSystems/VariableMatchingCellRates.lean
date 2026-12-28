import GJ19OptimalBinaryRatingSystems.CompactSamplingRates
import GJ19OptimalBinaryRatingSystems.MatchingEssentialInfimum
import GJ19OptimalBinaryRatingSystems.NonfiniteSourceRate
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual cell error rates for variable monotone matching

The source matching function can jump inside a rating cell.  The actual
floor-sampling law is uniformly controlled through its pair of sampling
rates, while Lebesgue mass selects the essential matching rate of each cell.
Only the sampled qualities enter the Bernoulli laws; clamping outside the
source domain imposes no additional assumption on either source curve.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set Filter AppliedModelingLib.Probability
open scoped ENNReal Topology

/-- The actual source complement error, with harmless extensions outside realized qualities. -/
def variableMatchingSourceComplementKernel (β g : ℝ → ℝ)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  twoSampleFloorPkComplementErrorProb
    (binaryRatingModel (lemmaC4QualityExtension β)
      (fun θ => (lemmaC4QualityExtension_probability_bounds β hβ θ).1)
      (fun θ => (lemmaC4QualityExtension_probability_bounds β hβ θ).2))
    (lemmaC4QualityExtension g) q.1 q.2 n

/-- Matching-rate extension does not alter any floor count or error on the source domain. -/
theorem variableMatchingSourceComplementKernel_eq_raw_matching
    (β g : ℝ → ℝ)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (n : ℕ) (q : ℝ × ℝ) (hhi : q.1 ∈ sourceQualityDomain) (hlo : q.2 ∈ sourceQualityDomain) :
    variableMatchingSourceComplementKernel β g hβ n q =
      twoSampleFloorPkComplementErrorProb
        (binaryRatingModel (lemmaC4QualityExtension β)
          (fun θ => (lemmaC4QualityExtension_probability_bounds β hβ θ).1)
          (fun θ => (lemmaC4QualityExtension_probability_bounds β hβ θ).2))
        g q.1 q.2 n := by
  unfold variableMatchingSourceComplementKernel
  rw [← compactSamplingComplementError_eq_selected_source_pair,
    ← compactSamplingComplementError_eq_selected_source_pair]
  rw [lemmaC4QualityExtension_eq g hhi, lemmaC4QualityExtension_eq g hlo]

/-- Uniform kernel envelopes assemble through the native integral-rate owner,
without a boundedness assumption on the integrable weight. -/
private theorem variableMatchingCell_integral_rate_of_uniform
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : Set α} {w : α → ℝ} {F : ℕ → α → ℝ} {φ : α → ℝ} {r : ℝ}
    (hmem : ∀ᵐ x ∂μ, x ∈ s) (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hFmeas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hFbound : ∀ n, ∀ᵐ x ∂μ, 0 ≤ F n x ∧ F n x ≤ 2)
    (hess : HasAEEssentialInfimum μ φ r)
    (hnear : HasPositiveWeightNearAEEssentialInfimum μ w φ r)
    (C : UniformNormalizedLogRateCertificateOn F φ s) :
    HasExponentialRate (fun n => ∫ x, w x * F n x ∂μ) r := by
  let D := C.toUniformExponentialRateCertificateOn
  have hInt := integrable_weight_mul_kernel_of_integrable_weight_of_ae_kernel_between_zero_const
    μ hw hFmeas hFbound
  have hnonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ w x * F n x := by
    intro n
    filter_upwards [hw0, hFbound n] with x hx hFx
    exact mul_nonneg hx hFx.1
  apply integral_hasExponentialRate_of_expUpperBounds_and_setLowerBounds
    μ hInt hnonneg
  · intro target htarget
    let ε := (r - target) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hwi : 0 ≤ ∫ x, w x ∂μ := integral_nonneg_of_ae hw0
    let K := D.upperConst * ((∫ x, w x ∂μ) + 1)
    have hK : 0 < K := mul_pos D.upperConst_pos (by linarith)
    apply HasExpUpperBoundWithConst.of_eventually_le hK
    filter_upwards [D.upper ε hε] with n hn
    have hupper : ∀ᵐ x ∂μ,
        w x * F n x ≤ w x * (D.upperConst * Real.exp (-(n : ℝ) * target)) := by
      filter_upwards [hmem, hw0, hess.1] with x hxs hx hφ
      apply mul_le_mul_of_nonneg_left _ hx
      apply (hn x hxs).trans
      apply mul_le_mul_of_nonneg_left _ D.upperConst_pos.le
      apply Real.exp_le_exp.mpr
      have hrate : target ≤ φ x - ε := by dsimp [ε] at *; linarith
      exact mul_le_mul_of_nonpos_left hrate (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hint := integral_mono_ae (hInt n)
      (hw.mul_const (D.upperConst * Real.exp (-(n : ℝ) * target))) hupper
    rw [integral_mul_const] at hint
    refine ⟨integral_nonneg_of_ae (hnonneg n), hint.trans ?_⟩
    dsimp [K]
    nlinarith [Real.exp_pos (-(n : ℝ) * target), D.upperConst_pos]
  · intro target htarget
    let ε := (target - r) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨t, c, ht, hc, hnear_t⟩ := hnear ε hε
    refine ⟨t, c * D.lowerConst, ht, mul_pos hc D.lowerConst_pos,
      fun n => (hInt n).integrableOn, ?_⟩
    filter_upwards [D.lower ε hε] with n hn
    filter_upwards [ae_restrict_of_ae hmem, hnear_t] with x hxs hx
    have hrate : φ x + ε ≤ target := by dsimp [ε] at *; linarith [hx.2]
    have hFx : D.lowerConst * Real.exp (-(n : ℝ) * target) ≤ F n x := by
      apply le_trans _ (hn x hxs)
      apply mul_le_mul_of_nonneg_left _ D.lowerConst_pos.le
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hrate (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hmul := mul_le_mul hx.1 hFx
      (mul_nonneg D.lowerConst_pos.le (Real.exp_pos _).le) (hc.le.trans hx.1)
    simpa only [mul_assoc] using hmul

/-- Selecting sellers in constant-probability cells gives the compact actual sampling kernel. -/
theorem variableMatchingSourceComplementKernel_eq_compact_on_cell
    {β g : ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = pLo) (hβHi : ∀ θ ∈ Ioo c d, β θ = pHi)
    (hpLo : 0 ≤ pLo) (hpHi : pHi ≤ 1) (horder : pLo < pHi)
    (n : ℕ) (q : ℝ × ℝ) (hq : q ∈ Ioo a b ×ˢ Ioo c d) :
    variableMatchingSourceComplementKernel β g hβ n q.swap =
      compactSamplingComplementError pHi pLo (hpLo.trans horder.le) hpHi
        hpLo (horder.le.trans hpHi) n (g q.2, g q.1) := by
  have hlo := hcellLo ⟨hq.1.1.le, hq.1.2.le⟩
  have hhi := hcellHi ⟨hq.2.1.le, hq.2.2.le⟩
  unfold variableMatchingSourceComplementKernel
  rw [← compactSamplingComplementError_eq_selected_source_pair]
  simp only [Prod.fst_swap, Prod.snd_swap, lemmaC4QualityExtension_eq β hhi,
    lemmaC4QualityExtension_eq β hlo, lemmaC4QualityExtension_eq g hhi,
    lemmaC4QualityExtension_eq g hlo, hβHi q.2 hq.2, hβLo q.1 hq.1]

/-- Compact sampling-rate uniformity pulls back to arbitrary source-monotone matching cells. -/
def variableMatchingSourceCell_uniform
    {β g : ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = pLo) (hβHi : ∀ θ ∈ Ioo c d, β θ = pHi)
    (hpLo : 0 ≤ pLo) (hpHi : pHi ≤ 1) (horder : pLo < pHi)
    (hfinite : pHi < 1 ∨ 0 < pLo) :
    UniformNormalizedLogRateCertificateOn
      (fun n q => variableMatchingSourceComplementKernel β g hβ n q.swap)
      (fun q => weightedBernoulliClosedThresholdRate (g q.2) (g q.1) pHi pLo)
      (Ioo a b ×ˢ Ioo c d) := by
  obtain ⟨r, hr, hrlower⟩ := hg.2.2
  let C := compactSamplingComplement_ordered_nonperfect_uniform hpLo hpHi horder hfinite hr
  have hrate : ∀ q ∈ Ioo a b ×ˢ Ioo c d, (g q.2, g q.1) ∈ compactSamplingRateBox r := by
    intro q hq
    have hlo := hcellLo ⟨hq.1.1.le, hq.1.2.le⟩
    have hhi := hcellHi ⟨hq.2.1.le, hq.2.2.le⟩
    exact ⟨⟨(hrlower q.2 hhi).le, hg.2.1 q.2 hhi⟩,
      ⟨(hrlower q.1 hlo).le, hg.2.1 q.1 hlo⟩⟩
  have heq := variableMatchingSourceComplementKernel_eq_compact_on_cell
    (g := g) hβ hcellLo hcellHi hβLo hβHi hpLo hpHi horder
  refine ⟨?_, ?_⟩
  · filter_upwards [C.eventually_pos] with n hn q hq
    rw [heq n q hq]
    exact hn _ (hrate q hq)
  · intro ε hε
    filter_upwards [C.uniform ε hε] with n hn q hq
    simpa only [normalizedLogKernelRate, heq n q hq] using hn _ (hrate q hq)

/-- The cell kernel is measurable even if the source rating curve is arbitrary away from these cells. -/
theorem variableMatchingSourceCell_kernel_aestronglyMeasurable
    {β g : ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hsep : b ≤ c)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = pLo) (hβHi : ∀ θ ∈ Ioo c d, β θ = pHi)
    (hpLo : 0 ≤ pLo) (hpHi : pHi ≤ 1) (horder : pLo < pHi) (n : ℕ) :
    AEStronglyMeasurable
      (fun q => variableMatchingSourceComplementKernel β g hβ n q.swap)
      ((volume.prod volume).restrict (Ioo a b ×ˢ Ioo c d)) := by
  let β' : ℝ → ℝ := fun θ => if θ < b then pLo else pHi
  have hβ'0 : ∀ θ, 0 ≤ β' θ := by
    intro θ
    dsimp [β']
    split_ifs
    · exact hpLo
    · exact hpLo.trans horder.le
  have hβ'1 : ∀ θ, β' θ ≤ 1 := by
    intro θ
    dsimp [β']
    split_ifs
    · exact horder.le.trans hpHi
    · exact hpHi
  have hβ'meas : Measurable β' := by
    exact measurable_const.piecewise measurableSet_Iio measurable_const
  have hgmeas := (lemmaC4QualityExtension_monotone g hg.1).measurable
  have hmeas := (realBinaryRatingLDPModel_twoSampleFloorPkComplementErrorProb_measurable
    β' (lemmaC4QualityExtension g) hβ'0 hβ'1 hβ'meas hgmeas n).comp measurable_swap
  apply hmeas.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
  have hhi := hcellHi ⟨hq.2.1.le, hq.2.2.le⟩
  have hlo := hcellLo ⟨hq.1.1.le, hq.1.2.le⟩
  have hhi_cut : ¬ q.2 < b := not_lt.mpr (hsep.trans hq.2.1.le)
  have hnative :
      twoSampleFloorPkComplementErrorProb (binaryRatingModel β' hβ'0 hβ'1)
        (lemmaC4QualityExtension g) q.2 q.1 n =
        compactSamplingComplementError pHi pLo (hpLo.trans horder.le) hpHi
          hpLo (horder.le.trans hpHi) n (g q.2, g q.1) := by
    rw [← compactSamplingComplementError_eq_selected_source_pair]
    simp only [β', if_neg hhi_cut, if_pos hq.1.2,
      lemmaC4QualityExtension_eq g hhi, lemmaC4QualityExtension_eq g hlo]
  exact hnative.trans (variableMatchingSourceComplementKernel_eq_compact_on_cell
    hβ hcellLo hcellHi hβLo hβHi hpLo hpHi horder n q hq).symm

private theorem variableMatchingCell_closedRate_regular
    {g : ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g) (hab : a < b) (hcd : c < d)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hpLo : 0 ≤ pLo) (hpHi : pHi ≤ 1) (horder : pLo < pHi)
    (hfinite : pHi < 1 ∨ 0 < pLo) :
    ContinuousAt (fun r : ℝ × ℝ => weightedBernoulliClosedThresholdRate r.2 r.1 pHi pLo)
      (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d) ∧
      MonotoneOn (fun r : ℝ × ℝ => weightedBernoulliClosedThresholdRate r.2 r.1 pHi pLo)
        (Ici (matchingCellEssentialRate g a b) ×ˢ Ici (matchingCellEssentialRate g c d)) := by
  obtain ⟨rLo, hrLo, hrLoR, _⟩ := sourceMatchingCell_essential_rate_bounds hg hab hcellLo
  obtain ⟨rHi, hrHi, hrHiR, _⟩ := sourceMatchingCell_essential_rate_bounds hg hcd hcellHi
  have hRlo : 0 < matchingCellEssentialRate g a b := hrLo.trans hrLoR
  have hRhi : 0 < matchingCellEssentialRate g c d := hrHi.trans hrHiR
  have hlocal : ∀ᶠ r : ℝ × ℝ in
      𝓝 (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d),
      0 < r.1 ∧ 0 < r.2 :=
    ((continuous_fst.continuousAt).tendsto.eventually (eventually_gt_nhds hRlo)).and
      ((continuous_snd.continuousAt).tendsto.eventually (eventually_gt_nhds hRhi))
  by_cases hlo : pLo = 0
  · subst pLo
    have hhi : pHi < 1 := hfinite.resolve_right (lt_irrefl 0)
    have hcoef : 0 ≤ -Real.log (1 - pHi) :=
      neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hhi).le (by linarith))
    refine ⟨?_, ?_⟩
    · change Tendsto (fun r : ℝ × ℝ => weightedBernoulliClosedThresholdRate r.2 r.1 pHi 0)
        _ (𝓝 (weightedBernoulliClosedThresholdRate
          (matchingCellEssentialRate g c d) (matchingCellEssentialRate g a b) pHi 0))
      rw [weightedBernoulliClosedThresholdRate_low_zero hRhi hRlo hhi]
      have hcont : ContinuousAt (fun r : ℝ × ℝ => r.2 * (-Real.log (1 - pHi)))
          (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d) := by fun_prop
      apply hcont.tendsto.congr'
      filter_upwards [hlocal] with r hr
      exact (weightedBernoulliClosedThresholdRate_low_zero hr.2 hr.1 hhi).symm
    · intro x hx y hy hxy
      change weightedBernoulliClosedThresholdRate x.2 x.1 pHi 0 ≤
        weightedBernoulliClosedThresholdRate y.2 y.1 pHi 0
      rw [weightedBernoulliClosedThresholdRate_low_zero (hRhi.trans_le hx.2)
        (hRlo.trans_le hx.1) hhi,
        weightedBernoulliClosedThresholdRate_low_zero (hRhi.trans_le hy.2)
        (hRlo.trans_le hy.1) hhi]
      exact mul_le_mul_of_nonneg_right hxy.2 hcoef
  · have hloPos : 0 < pLo := lt_of_le_of_ne hpLo (Ne.symm hlo)
    by_cases hhi : pHi = 1
    · subst pHi
      have hcoef : 0 ≤ -Real.log pLo := neg_nonneg.mpr (Real.log_nonpos hloPos.le horder.le)
      refine ⟨?_, ?_⟩
      · change Tendsto (fun r : ℝ × ℝ => weightedBernoulliClosedThresholdRate r.2 r.1 1 pLo)
          _ (𝓝 (weightedBernoulliClosedThresholdRate
            (matchingCellEssentialRate g c d) (matchingCellEssentialRate g a b) 1 pLo))
        rw [weightedBernoulliClosedThresholdRate_high_one hRhi hRlo hloPos]
        have hcont : ContinuousAt (fun r : ℝ × ℝ => r.1 * (-Real.log pLo))
            (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d) := by fun_prop
        apply hcont.tendsto.congr'
        filter_upwards [hlocal] with r hr
        exact (weightedBernoulliClosedThresholdRate_high_one hr.2 hr.1 hloPos).symm
      · intro x hx y hy hxy
        change weightedBernoulliClosedThresholdRate x.2 x.1 1 pLo ≤
          weightedBernoulliClosedThresholdRate y.2 y.1 1 pLo
        rw [weightedBernoulliClosedThresholdRate_high_one (hRhi.trans_le hx.2)
          (hRlo.trans_le hx.1) hloPos,
          weightedBernoulliClosedThresholdRate_high_one (hRhi.trans_le hy.2)
          (hRlo.trans_le hy.1) hloPos]
        exact mul_le_mul_of_nonneg_right hxy.1 hcoef
    · have hhiLt : pHi < 1 := lt_of_le_of_ne hpHi hhi
      refine ⟨?_, ?_⟩
      · exact weightedBernoulliClosedThresholdRate_continuousAt hRhi hRlo
          (hloPos.trans horder) hhiLt hloPos (horder.trans_le hpHi)
          continuous_snd.continuousAt continuous_fst.continuousAt
          continuousAt_const continuousAt_const
      · intro x hx y hy hxy
        exact weightedBernoulliClosedThresholdRate_le_of_weights_le
          (hRhi.trans_le hx.2) (hRlo.trans_le hx.1)
          (hRhi.trans_le hy.2) (hRlo.trans_le hy.1) hxy.2 hxy.1
          (hloPos.trans horder) hhiLt hloPos (horder.trans_le hpHi)

/-- Actual cell-integrated source errors have the essential matching-rate exponent.
The low-quality coordinate is listed first in this product-measure adapter. -/
theorem variableMatchingSourceCellComplementIntegral_rate_low_high
    {β g : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = pLo) (hβHi : ∀ θ ∈ Ioo c d, β θ = pHi)
    (hpLo : 0 ≤ pLo) (hpHi : pHi ≤ 1) (horder : pLo < pHi)
    (hfinite : pHi < 1 ∨ 0 < pLo)
    (hw : IntegrableOn w (Ioo a b ×ˢ Ioo c d) (volume.prod volume))
    (hpositive : ∀ q ∈ Ioo a b ×ˢ Ioo c d, q.1 < q.2 → 0 < w q) :
    HasExponentialRate
      (fun n => ∫ q in Ioo a b ×ˢ Ioo c d,
        w q * variableMatchingSourceComplementKernel β g hβ n q.swap ∂(volume.prod volume))
      (weightedBernoulliClosedThresholdRate
        (matchingCellEssentialRate g c d) (matchingCellEssentialRate g a b) pHi pLo) := by
  let μ := (volume.prod volume).restrict (Ioo a b ×ˢ Ioo c d)
  letI : IsFiniteMeasure μ := by
    dsimp [μ]
    rw [← Measure.prod_restrict]
    infer_instance
  have hmonoLo := hg.1.mono (Ico_subset_Icc_self.trans hcellLo)
  have hmonoHi := hg.1.mono (Ico_subset_Icc_self.trans hcellHi)
  have hregular := variableMatchingCell_closedRate_regular hg hab hcd hcellLo hcellHi
    hpLo hpHi horder hfinite
  have hess := matchingCell_pair_hasAEEssentialInfimum hab hcd hsep
    hmonoLo hmonoHi hregular.1 hregular.2
  have hnear := matchingCell_pair_positive_weight_near hab hcd hsep
    hmonoLo hmonoHi hregular.1 hw hpositive
  have hw0 : ∀ᵐ q ∂μ, 0 ≤ w q := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    exact (hpositive q hq ((hq.1.2.trans_le hsep).trans hq.2.1)).le
  apply variableMatchingCell_integral_rate_of_uniform μ
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)) hw hw0
    (fun n => variableMatchingSourceCell_kernel_aestronglyMeasurable hg hβ hsep
      hcellLo hcellHi hβLo hβHi hpLo hpHi horder n) ?_ hess hnear
    (variableMatchingSourceCell_uniform hg hβ hcellLo hcellHi hβLo hβHi hpLo hpHi horder hfinite)
  intro n
  filter_upwards with q
  exact ⟨twoSampleFloorPkComplementErrorProb_nonneg _ _ _ _ _,
    twoSampleFloorPkComplementErrorProb_le_two _ _ _ _ _⟩

/-- On the printed high-quality/low-quality rectangle, the actual floor-error integral
has the closed Bernoulli rate evaluated at the two essential cell matching rates. -/
theorem variableMatchingSourceCellComplementIntegral_rate
    {β g : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = pLo) (hβHi : ∀ θ ∈ Ioo c d, β θ = pHi)
    (hpLo : 0 ≤ pLo) (hpHi : pHi ≤ 1) (horder : pLo < pHi)
    (hfinite : pHi < 1 ∨ 0 < pLo)
    (hw : IntegrableOn w (Ioo c d ×ˢ Ioo a b) (volume.prod volume))
    (hpositive : ∀ q ∈ Ioo c d ×ˢ Ioo a b, q.2 < q.1 → 0 < w q) :
    HasExponentialRate
      (fun n => ∫ q in Ioo c d ×ˢ Ioo a b,
        w q * variableMatchingSourceComplementKernel β g hβ n q ∂(volume.prod volume))
      (weightedBernoulliClosedThresholdRate
        (matchingCellEssentialRate g c d) (matchingCellEssentialRate g a b) pHi pLo) := by
  have hwSwap : IntegrableOn (fun q : ℝ × ℝ => w q.swap)
      (Ioo a b ×ˢ Ioo c d) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hw ⊢
    exact hw.swap
  have hpositiveSwap : ∀ q ∈ Ioo a b ×ˢ Ioo c d, q.1 < q.2 → 0 < w q.swap := by
    intro q hq hlt
    exact hpositive q.swap ⟨hq.2, hq.1⟩ hlt
  have hrate := variableMatchingSourceCellComplementIntegral_rate_low_high
    hg hβ hab hcd hsep hcellLo hcellHi hβLo hβHi hpLo hpHi horder hfinite hwSwap hpositiveSwap
  apply HasExponentialRate.congr_of_forall ?_ hrate
  intro n
  exact setIntegral_prod_swap (Ioo c d) (Ioo a b)
    (fun q => w q * variableMatchingSourceComplementKernel β g hβ n q)

/-- The nonperfect actual source cell integral is eventually strictly positive. -/
theorem variableMatchingSourceCellComplementIntegral_eventually_pos_low_high
    {β g : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = pLo) (hβHi : ∀ θ ∈ Ioo c d, β θ = pHi)
    (hpLo : 0 ≤ pLo) (hpHi : pHi ≤ 1) (horder : pLo < pHi)
    (hfinite : pHi < 1 ∨ 0 < pLo)
    (hw : IntegrableOn w (Ioo a b ×ˢ Ioo c d) (volume.prod volume))
    (hpositive : ∀ q ∈ Ioo a b ×ˢ Ioo c d, q.1 < q.2 → 0 < w q) :
    ∀ᶠ n in atTop, 0 < ∫ q in Ioo a b ×ˢ Ioo c d,
      w q * variableMatchingSourceComplementKernel β g hβ n q.swap ∂(volume.prod volume) := by
  let μ := (volume.prod volume).restrict (Ioo a b ×ˢ Ioo c d)
  have hμpos : 0 < μ univ := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr hab),
      ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)⟩
  have hInt := integrable_weight_mul_kernel_of_integrable_weight_of_ae_kernel_between_zero_const μ
    hw (fun n => variableMatchingSourceCell_kernel_aestronglyMeasurable hg hβ hsep
      hcellLo hcellHi hβLo hβHi hpLo hpHi horder n)
    (fun n => Eventually.of_forall fun q =>
      And.intro (twoSampleFloorPkComplementErrorProb_nonneg _ _ _ _ _)
        (twoSampleFloorPkComplementErrorProb_le_two _ _ _ _ _))
  let C := variableMatchingSourceCell_uniform hg hβ hcellLo hcellHi hβLo hβHi hpLo hpHi horder hfinite
  filter_upwards [C.eventually_pos] with n hn
  have hpos : ∀ᵐ q ∂μ, 0 < w q * variableMatchingSourceComplementKernel β g hβ n q.swap := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    exact mul_pos (hpositive q hq ((hq.1.2.trans_le hsep).trans hq.2.1)) (hn q hq)
  apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) (hInt n)).mpr
  have hsupport : Function.support
      (fun q => w q * variableMatchingSourceComplementKernel β g hβ n q.swap) =ᵐ[μ] univ := by
    filter_upwards [hpos] with q hq
    exact propext ⟨fun _ => mem_univ q, fun _ => hq.ne'⟩
  rw [measure_congr hsupport]
  exact hμpos

/-- An actual source-cell certificate, derived from primitive source assumptions,
is available for finite-pair aggregation. -/
def variableMatchingSourceCellComplementIntegral_exponentialRateCertificate
    {β g : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = pLo) (hβHi : ∀ θ ∈ Ioo c d, β θ = pHi)
    (hpLo : 0 ≤ pLo) (hpHi : pHi ≤ 1) (horder : pLo < pHi)
    (hfinite : pHi < 1 ∨ 0 < pLo)
    (hw : IntegrableOn w (Ioo c d ×ˢ Ioo a b) (volume.prod volume))
    (hpositive : ∀ q ∈ Ioo c d ×ˢ Ioo a b, q.2 < q.1 → 0 < w q) :
    ExponentialRateCertificate
      (fun n => ∫ q in Ioo c d ×ˢ Ioo a b,
        w q * variableMatchingSourceComplementKernel β g hβ n q ∂(volume.prod volume))
      (weightedBernoulliClosedThresholdRate
        (matchingCellEssentialRate g c d) (matchingCellEssentialRate g a b) pHi pLo) := by
  have hwSwap : IntegrableOn (fun q : ℝ × ℝ => w q.swap)
      (Ioo a b ×ˢ Ioo c d) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hw ⊢
    exact hw.swap
  have hpositiveSwap : ∀ q ∈ Ioo a b ×ˢ Ioo c d, q.1 < q.2 → 0 < w q.swap :=
    fun q hq hlt => hpositive q.swap ⟨hq.2, hq.1⟩ hlt
  refine ⟨?_, variableMatchingSourceCellComplementIntegral_rate hg hβ hab hcd hsep
    hcellLo hcellHi hβLo hβHi hpLo hpHi horder hfinite hw hpositive⟩
  filter_upwards [variableMatchingSourceCellComplementIntegral_eventually_pos_low_high
    hg hβ hab hcd hsep hcellLo hcellHi hβLo hβHi hpLo hpHi horder hfinite hwSwap hpositiveSwap]
    with n hn
  have heq := setIntegral_prod_swap (μ := volume) (ν := volume) (Ioo c d) (Ioo a b)
    (fun q => w q * variableMatchingSourceComplementKernel β g hβ n q)
  rw [heq] at hn
  exact hn

/-- The same actual certificate holds on the printed half-open source cells;
their cutpoint lines are Lebesgue null even when matching or rating jumps there. -/
def variableMatchingSourceCellComplementIntegral_exponentialRateCertificate_Ico
    {β g : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = pLo) (hβHi : ∀ θ ∈ Ioo c d, β θ = pHi)
    (hpLo : 0 ≤ pLo) (hpHi : pHi ≤ 1) (horder : pLo < pHi)
    (hfinite : pHi < 1 ∨ 0 < pLo)
    (hw : IntegrableOn w (Ico c d ×ˢ Ico a b) (volume.prod volume))
    (hpositive : ∀ q ∈ Ico c d ×ˢ Ico a b, q.2 < q.1 → 0 < w q) :
    ExponentialRateCertificate
      (fun n => ∫ q in Ico c d ×ˢ Ico a b,
        w q * variableMatchingSourceComplementKernel β g hβ n q ∂(volume.prod volume))
      (weightedBernoulliClosedThresholdRate
        (matchingCellEssentialRate g c d) (matchingCellEssentialRate g a b) pHi pLo) := by
  have hsubset : Ioo c d ×ˢ Ioo a b ⊆ Ico c d ×ˢ Ico a b :=
    prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self
  have C := variableMatchingSourceCellComplementIntegral_exponentialRateCertificate
    hg hβ hab hcd hsep hcellLo hcellHi hβLo hβHi hpLo hpHi horder hfinite
    (hw.mono_set hsubset) (fun q hq hlt => hpositive q (hsubset hq) hlt)
  apply ExponentialRateCertificate.congr ?_ C
  filter_upwards with n
  rw [← matchingCell_pair_restrict_open_eq_half_open]

/-- Perfectly separated source cells have uniformly zero actual errors after a common horizon. -/
theorem variableMatchingSourceCell_perfect_eventually_zero
    {β g : ℝ → ℝ} {a b c d : ℝ}
    (hg : SourceMatchingFunction g)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = 0) (hβHi : ∀ θ ∈ Ioo c d, β θ = 1) :
    ∀ᶠ n in atTop, ∀ q ∈ Ioo c d ×ˢ Ioo a b,
      variableMatchingSourceComplementKernel β g hβ n q = 0 := by
  obtain ⟨r, hr, hrlower⟩ := hg.2.2
  filter_upwards [compactSampling_perfect_eventually_zero hr] with n hn q hq
  have hlo := hcellLo ⟨hq.2.1.le, hq.2.2.le⟩
  have hhi := hcellHi ⟨hq.1.1.le, hq.1.2.le⟩
  have hrate : (g q.1, g q.2) ∈ compactSamplingRateBox r :=
    ⟨⟨(hrlower q.1 hhi).le, hg.2.1 q.1 hhi⟩,
      ⟨(hrlower q.2 hlo).le, hg.2.1 q.2 hlo⟩⟩
  have heq := variableMatchingSourceComplementKernel_eq_compact_on_cell
    (g := g) hβ hcellLo hcellHi hβLo hβHi (by norm_num) (by norm_num) (by norm_num) n q.swap
    (show q.swap ∈ Ioo a b ×ˢ Ioo c d from ⟨hq.2, hq.1⟩)
  simpa only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap] using heq.trans (hn _ hrate).2

/-- The perfect-cell weighted integral has infinite extended rate, since it is eventually zero. -/
theorem variableMatchingSourceCellComplementIntegral_perfect_infinite_rate
    {β g : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hg : SourceMatchingFunction g)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hβLo : ∀ θ ∈ Ioo a b, β θ = 0) (hβHi : ∀ θ ∈ Ioo c d, β θ = 1) :
    HasExtendedExponentialRate
      (fun n => ∫ q in Ioo c d ×ˢ Ioo a b,
        w q * variableMatchingSourceComplementKernel β g hβ n q ∂(volume.prod volume)) ⊤ := by
  apply HasExtendedExponentialRate.infinite
  filter_upwards [variableMatchingSourceCell_perfect_eventually_zero hg hβ hcellLo hcellHi hβLo hβHi]
    with n hn
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
  rw [hn q hq, mul_zero]
  rfl

end
end GJ19OptimalBinaryRatingSystems

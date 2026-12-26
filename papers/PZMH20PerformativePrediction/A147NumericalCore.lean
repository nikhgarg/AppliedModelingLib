import Mathlib

/-! # Numerical Core -/

namespace PZMH20PerformativePrediction.A147NumericalCore

open Filter

/-- An exponent strictly above one admits the small positive margin used by
the all-dimensional sampling bounds. -/
theorem exists_positive_unit_margin {alpha : ℝ} (halpha : 1 < alpha) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧ 1 + eta < alpha := by
  refine ⟨min 1 ((alpha - 1) / 2), lt_min (by norm_num) (by linarith),
    min_le_left _ _, ?_⟩
  have hbound : min (1 : ℝ) ((alpha - 1) / 2) ≤ (alpha - 1) / 2 := min_le_right _ _
  linarith

/-- A real coefficient divided by `16^n` can be made smaller than
any positive tolerance. -/
theorem exists_geometric_tail_cutoff
    (coefficient tolerance : ℝ) (htolerance : 0 < tolerance) :
    ∃ cutoff : ℕ, coefficient / (16 : ℝ) ^ cutoff ≤ tolerance := by
  have hdecay : Tendsto (fun cutoff : ℕ => coefficient * ((1 / 16 : ℝ) ^ cutoff))
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 16 : ℝ))
      (by norm_num : (1 / 16 : ℝ) < 1)).const_mul coefficient
  obtain ⟨cutoff, hcutoff⟩ := (hdecay.eventually (Iio_mem_nhds htolerance)).exists
  refine ⟨cutoff, ?_⟩
  rw [show coefficient / (16 : ℝ) ^ cutoff = coefficient * ((1 / 16 : ℝ) ^ cutoff) by
    rw [div_eq_mul_inv, ← inv_pow]
    norm_num]
  exact hcutoff.le

/-- A strict contraction margin constructs positive transport tolerances and a
finite geometric-tail cutoff fitting the displayed empirical-transport bound. -/
theorem exists_transport_package
    (dimension : ℕ) (hdimension : 0 < dimension)
    (factor stepSize smoothness tailBound radius : ℝ)
    (hfactor_lt_one : factor < 1)
    (hstepSize : 0 < stepSize) (hsmoothness : 0 < smoothness)
    (hradius : 0 < radius) :
    ∃ (cutoff : ℕ) (deviation headTolerance budget : ℝ),
      0 < deviation ∧ 0 < headTolerance ∧ 0 < budget ∧
        stepSize * smoothness * budget ≤ ((1 - factor) / 2) * radius ∧
        Real.sqrt dimension * deviation + (2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) + headTolerance ≤ budget := by
  let budget := (1 - factor) * radius / (8 * (stepSize * smoothness))
  have hstep_smooth : 0 < stepSize * smoothness := mul_pos hstepSize hsmoothness
  have hmargin : 0 < (1 - factor) * radius :=
    mul_pos (sub_pos.mpr hfactor_lt_one) hradius
  have hbudget : 0 < budget := by
    dsimp [budget]
    exact div_pos hmargin (mul_pos (by norm_num) hstep_smooth)
  have hsqrt : 0 < Real.sqrt (dimension : ℝ) := by
    exact Real.sqrt_pos.2 (Nat.cast_pos.mpr hdimension)
  let deviation := budget / (4 * Real.sqrt dimension)
  let headTolerance := budget / 4
  have hdeviation : 0 < deviation := by
    dsimp [deviation]
    exact div_pos hbudget (mul_pos (by norm_num) hsqrt)
  have hheadTolerance : 0 < headTolerance := by
    dsimp [headTolerance]
    positivity
  let coefficient : ℝ := (2 * Real.sqrt dimension) * ((32 / 15 : ℝ) * tailBound)
  obtain ⟨cutoff, hcutoff⟩ :=
    exists_geometric_tail_cutoff coefficient (budget / 4) (by positivity)
  refine ⟨cutoff, deviation, headTolerance, budget, hdeviation, hheadTolerance, hbudget, ?_, ?_⟩
  · have hbudget_eq : stepSize * smoothness * budget = ((1 - factor) * radius) / 8 := by
      dsimp [budget]
      field_simp [hstep_smooth.ne']
    rw [hbudget_eq]
    nlinarith [hmargin.le]
  · have hdeviation_eq : Real.sqrt dimension * deviation = budget / 4 := by
      dsimp [deviation]
      field_simp [hsqrt.ne']
    have hhead_eq : headTolerance = budget / 4 := rfl
    have htail_eq : (2 * Real.sqrt dimension) *
        ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) =
        coefficient / (16 : ℝ) ^ cutoff := by
      dsimp [coefficient]
      ring
    rw [hdeviation_eq, hhead_eq, htail_eq]
    nlinarith

/-- The transport package can choose a scaled deviation admissible for the
all-dimensional concentration schedule; the `min 1` cap only lowers error. -/
theorem exists_transport_package_with_scaled_deviation
    (dimension : ℕ) (hdimension : 0 < dimension) (eta : ℝ) (heta : 0 ≤ eta)
    (factor stepSize smoothness tailBound radius : ℝ)
    (hfactor_lt_one : factor < 1)
    (hstepSize : 0 < stepSize) (hsmoothness : 0 < smoothness)
    (hradius : 0 < radius) :
    ∃ (cutoff : ℕ) (deviation scaledDeviation headTolerance budget : ℝ),
      0 < deviation ∧ deviation ≤ 1 ∧
        scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) ∧
        0 < scaledDeviation ∧ scaledDeviation ≤ 1 ∧
        0 < headTolerance ∧ 0 < budget ∧
        stepSize * smoothness * budget ≤ ((1 - factor) / 2) * radius ∧
        Real.sqrt dimension * deviation + (2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) + headTolerance ≤ budget := by
  obtain ⟨cutoff, rawDeviation, headTolerance, budget, hrawDeviation, hheadTolerance,
    hbudget, herror, htransport⟩ :=
    exists_transport_package dimension hdimension factor stepSize smoothness tailBound radius
      hfactor_lt_one hstepSize hsmoothness hradius
  let deviation := min 1 rawDeviation
  let scaledDeviation := deviation * Real.rpow 2 (-(1 + eta))
  have hdeviation : 0 < deviation := by
    dsimp [deviation]
    exact lt_min (by norm_num) hrawDeviation
  have hdeviation_le_one : deviation ≤ 1 := by
    dsimp [deviation]
    exact min_le_left _ _
  have hrpow_pos : 0 < Real.rpow 2 (-(1 + eta)) := Real.rpow_pos_of_pos (by norm_num) _
  have hscaledDeviation : 0 < scaledDeviation := by
    dsimp [scaledDeviation]
    exact mul_pos hdeviation hrpow_pos
  have hrpow_le_one : Real.rpow 2 (-(1 + eta)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hscaledDeviation_le_one : scaledDeviation ≤ 1 := by
    dsimp [scaledDeviation]
    calc
      deviation * Real.rpow 2 (-(1 + eta)) ≤ 1 * 1 :=
        mul_le_mul hdeviation_le_one hrpow_le_one (le_of_lt hrpow_pos) (by norm_num)
      _ = 1 := by norm_num
  have hsqrt_nonneg : 0 ≤ Real.sqrt (dimension : ℝ) := Real.sqrt_nonneg _
  have hdeviation_le_raw : deviation ≤ rawDeviation := by
    dsimp [deviation]
    exact min_le_right _ _
  have hfirst_term : Real.sqrt dimension * deviation ≤ Real.sqrt dimension * rawDeviation :=
    mul_le_mul_of_nonneg_left hdeviation_le_raw hsqrt_nonneg
  refine ⟨cutoff, deviation, scaledDeviation, headTolerance, budget, hdeviation,
    hdeviation_le_one, rfl, hscaledDeviation, hscaledDeviation_le_one, hheadTolerance,
    hbudget, herror, ?_⟩
  linarith

end PZMH20PerformativePrediction.A147NumericalCore

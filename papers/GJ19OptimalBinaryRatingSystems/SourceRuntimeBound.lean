import GJ19OptimalBinaryRatingSystems.Theorem32Appendix
import GJ19OptimalBinaryRatingSystems.SourceDefinitions
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open AppliedModelingLib.Probability

/-- The logarithmic depth budget of the weighted source-grid construction. -/
def theorem32WeightedRuntimeLog {m : ℕ}
    (sampleRate : Fin (m + 2) → ℝ) (eps : ℝ) : ℝ :=
  let grid := theorem32WeightedSourceGrid sampleRate eps
  let lastLower : ℝ := 1 - 1 / ((m + 1 : ℕ) : ℝ)
  let sourceDepthBudget : ℝ := max (((1 - grid) - lastLower) / 2) 1
  Real.logb 2 (max 1 (sourceDepthBudget / grid)) + 2

/-- The concrete source grid has a quadratic reciprocal dependence on the
number of adjacent intervals, before accounting for the error tolerance. -/
theorem theorem32WeightedSourceGrid_eq_min_reciprocal
    {m : ℕ} (hm : 1 < m) (sampleRate : Fin (m + 2) → ℝ) (eps : ℝ) :
    theorem32WeightedSourceGrid sampleRate eps =
      let n : ℝ := ((m + 1 : ℕ) : ℝ)
      let gLast := sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1)))
      min (1 / (8 * gLast * n ^ 2))
        (eps / (gLast * ((1 - 1 / n)⁻¹ + 4 * n ^ 2))) := by
  have hn : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  unfold theorem32WeightedSourceGrid
  dsimp
  congr 1
  · field_simp
    ring
  · congr 1
    congr 1
    field_simp
    ring

/-- Positivity of the explicit grid needs only positive terminal matching rate. -/
theorem theorem32WeightedSourceGrid_pos_of_terminal_pos
    {m : ℕ} (hm : 1 < m) (sampleRate : Fin (m + 2) → ℝ)
    {eps : ℝ} (heps : 0 < eps)
    (hgLast : 0 < sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1)))) :
    0 < theorem32WeightedSourceGrid sampleRate eps := by
  rw [theorem32WeightedSourceGrid_eq_min_reciprocal hm]
  dsimp
  have hn : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hinv : 1 / ((m + 1 : ℕ) : ℝ) < 1 :=
    (div_lt_one hn_pos).2 (by linarith)
  apply lt_min
  · positivity
  · exact div_pos heps (mul_pos hgLast (add_pos (inv_pos.mpr (by linarith)) (by positivity)))

/-- A bound on normalized matching rates gives a uniform polynomial grid
lower bound; no property of an unknown optimizer enters this inequality. -/
theorem theorem32WeightedSourceGrid_ge_eps_div
    {m : ℕ} (hm : 1 < m) (sampleRate : Fin (m + 2) → ℝ)
    {eps G : ℝ} (heps : 0 < eps) (heps_le : eps ≤ 1) (hG : 1 ≤ G)
    (hgLast : 0 < sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))))
    (hgLast_le : sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))) ≤ G) :
    eps / (8 * G * (((m + 1 : ℕ) : ℝ)) ^ 2) ≤
      theorem32WeightedSourceGrid sampleRate eps := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let gLast := sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1)))
  have hn : 3 ≤ n := by dsimp [n]; exact_mod_cast (by omega : 3 ≤ m + 1)
  have hn_pos : 0 < n := by linarith
  have hG_pos : 0 < G := by linarith
  have hg_pos : 0 < gLast := hgLast
  have hg_le : gLast ≤ G := hgLast_le
  have hinv_le : 1 / n ≤ (1 / 2 : ℝ) := (div_le_iff₀ hn_pos).2 (by linarith)
  have hlast_pos : 0 < 1 - 1 / n := by linarith
  have hlast_inv : (1 - 1 / n)⁻¹ ≤ 2 := by
    simpa only [one_div] using
      ((div_le_iff₀ hlast_pos).2 (by linarith) : 1 / (1 - 1 / n) ≤ 2)
  have hcoef : (1 - 1 / n)⁻¹ + 4 * n ^ 2 ≤ 8 * n ^ 2 := by
    nlinarith [sq_nonneg (n - 1)]
  have hcoef_pos : 0 < (1 - 1 / n)⁻¹ + 4 * n ^ 2 := by positivity
  rw [theorem32WeightedSourceGrid_eq_min_reciprocal hm]
  change eps / (8 * G * n ^ 2) ≤
    min (1 / (8 * gLast * n ^ 2))
      (eps / (gLast * ((1 - 1 / n)⁻¹ + 4 * n ^ 2)))
  apply le_min
  · calc
      eps / (8 * G * n ^ 2) ≤ 1 / (8 * G * n ^ 2) :=
        div_le_div_of_nonneg_right heps_le (by positivity)
      _ ≤ 1 / (8 * gLast * n ^ 2) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hg_le (by norm_num)) (sq_nonneg n))
  · have hden : gLast * ((1 - 1 / n)⁻¹ + 4 * n ^ 2) ≤ 8 * G * n ^ 2 := by
      calc
        gLast * ((1 - 1 / n)⁻¹ + 4 * n ^ 2) ≤ gLast * (8 * n ^ 2) :=
          mul_le_mul_of_nonneg_left hcoef hg_pos.le
        _ ≤ G * (8 * n ^ 2) := mul_le_mul_of_nonneg_right hg_le (by positivity)
        _ = 8 * G * n ^ 2 := by ring
    exact div_le_div_of_nonneg_left heps.le (mul_pos hg_pos hcoef_pos) hden

/-- The outer interval contributes no factor greater than one to the depth
budget, since its width is less than the unit quality interval. -/
theorem theorem32WeightedRuntimeLog_eq
    {m : ℕ} (hm : 1 < m) (sampleRate : Fin (m + 2) → ℝ)
    {eps : ℝ} (heps : 0 < eps)
    (hgLast : 0 < sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1)))) :
    theorem32WeightedRuntimeLog sampleRate eps =
      Real.logb 2 (max 1 (1 / theorem32WeightedSourceGrid sampleRate eps)) + 2 := by
  have hgrid := theorem32WeightedSourceGrid_pos_of_terminal_pos hm sampleRate heps hgLast
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hinv : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hn_pos).2 (by exact_mod_cast (by omega : 1 ≤ m + 1))
  have hbudget :
      ((1 - theorem32WeightedSourceGrid sampleRate eps) -
        (1 - 1 / ((m + 1 : ℕ) : ℝ))) / 2 ≤ 1 := by linarith
  simp only [theorem32WeightedRuntimeLog, max_eq_right hbudget]

/-- The explicit runtime logarithm is controlled by the source logarithm when
the normalized matching function has a fixed upper bound. -/
theorem theorem32WeightedRuntimeLog_le
    {m : ℕ} (hm : 1 < m) (sampleRate : Fin (m + 2) → ℝ)
    {eps G : ℝ} (heps : 0 < eps) (heps_le : eps ≤ 1) (hG : 1 ≤ G)
    (hgLast : 0 < sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))))
    (hgLast_le : sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))) ≤ G) :
    theorem32WeightedRuntimeLog sampleRate eps ≤
      (7 + Real.logb 2 G) * Real.logb 2 (((m + 2 : ℕ) : ℝ) / eps) := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let M : ℝ := ((m + 2 : ℕ) : ℝ)
  let grid := theorem32WeightedSourceGrid sampleRate eps
  have hn : 3 ≤ n := by dsimp [n]; exact_mod_cast (by omega : 3 ≤ m + 1)
  have hn_pos : 0 < n := by linarith
  have hM : n ≤ M := by dsimp [n, M]; exact_mod_cast (by omega : m + 1 ≤ m + 2)
  have hM_pos : 0 < M := hn_pos.trans_le hM
  have hG_pos : 0 < G := by linarith
  have hgrid_pos : 0 < grid := theorem32WeightedSourceGrid_pos_of_terminal_pos hm sampleRate heps hgLast
  have hgrid_lower : eps / (8 * G * n ^ 2) ≤ grid :=
    theorem32WeightedSourceGrid_ge_eps_div hm sampleRate heps heps_le hG hgLast hgLast_le
  have hinv_grid : 1 / grid ≤ 8 * G * n ^ 2 / eps := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < eps / (8 * G * n ^ 2)) hgrid_lower
    simpa only [one_div_div] using h
  have hB_one : 1 ≤ 8 * G * n ^ 2 / eps := by
    apply (le_div_iff₀ heps).2
    have hn_sq : 1 ≤ n ^ 2 := by nlinarith
    have hGn : n ^ 2 ≤ G * n ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hG) (sq_nonneg n)]
    nlinarith
  have hlog_bound :
      Real.logb 2 (max 1 (1 / grid)) ≤ Real.logb 2 (8 * G * n ^ 2 / eps) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (max_le hB_one hinv_grid)
  have hlog8 : Real.logb 2 8 = 3 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.logb_pow]
    norm_num
  have hlog_expand :
      Real.logb 2 (8 * G * n ^ 2 / eps) =
        3 + Real.logb 2 G + 2 * Real.logb 2 n - Real.logb 2 eps := by
    rw [Real.logb_div (by positivity) heps.ne',
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) hG_pos.ne', Real.logb_pow, hlog8]
    norm_num
  have hlogeps : Real.logb 2 eps ≤ 0 :=
    (Real.logb_nonpos_iff (by norm_num) heps).2 heps_le
  have hlogG : 0 ≤ Real.logb 2 G := Real.logb_nonneg (by norm_num) hG
  have hlogn : Real.logb 2 n ≤ Real.logb 2 M :=
    Real.logb_le_logb_of_le (by norm_num) hn_pos hM
  have hlogMeps : Real.logb 2 (M / eps) = Real.logb 2 M - Real.logb 2 eps :=
    Real.logb_div hM_pos.ne' heps.ne'
  have hMeps_two : 2 ≤ M / eps := by
    apply (le_div_iff₀ heps).2
    linarith
  have hlogMeps_one : 1 ≤ Real.logb 2 (M / eps) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hMeps_two
    simpa using h
  rw [theorem32WeightedRuntimeLog_eq hm sampleRate heps hgLast]
  change Real.logb 2 (max 1 (1 / grid)) + 2 ≤
    (7 + Real.logb 2 G) * Real.logb 2 (M / eps)
  have hlinear :
      Real.logb 2 (max 1 (1 / grid)) + 2 ≤
        5 + Real.logb 2 G + 2 * Real.logb 2 (M / eps) := by
    rw [hlog_expand] at hlog_bound
    rw [hlogMeps]
    linarith
  have hconstant :
      5 + Real.logb 2 G ≤ (5 + Real.logb 2 G) * Real.logb 2 (M / eps) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 5 + Real.logb 2 G)
      (sub_nonneg.mpr hlogMeps_one)]
  nlinarith

/-- The explicit source grid makes every returned level vector feasible,
independently of the chosen finite bisection depths. -/
theorem theorem32WeightedNestedBisectionOutput_sourceGrid_isEndpointLevelVector
    {m : ℕ} (hm : 1 < m) (optimal sampleRate : Fin (m + 2) → ℝ)
    {eps : ℝ} (heps : 0 < eps)
    (hoptimalLevels : BinaryEndpointLevelVector optimal)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize optimal sampleRate)
    (hsample_pos : ∀ idx : Fin (m + 2), 0 < sampleRate idx)
    (hsample_mono : ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b)
    (hfirst_sample : sampleRate (adjacentHighIndex (firstAdjacentIndex : Fin (m + 1))) = 1)
    (outerSteps innerSteps : ℕ) :
    BinaryEndpointLevelVector
      (theorem32WeightedNestedBisectionOutput m outerSteps innerSteps sampleRate
        (theorem32WeightedSourceGrid sampleRate eps)) := by
  have hgrid := theorem32WeightedSourceGrid_spec hm optimal sampleRate eps
    hoptimalLevels heq hsample_pos hsample_mono hfirst_sample heps
  have hgap_pos := theorem32WeightedSourceGapMin_pos optimal hoptimalLevels
  have hgrid_gap : theorem32WeightedSourceGrid sampleRate eps ≤ theorem32WeightedSourceGapMin optimal := by
    linarith [hgrid.2.1]
  have hgap : ∀ i : Fin (m + 1), theorem32WeightedSourceGapMin optimal ≤
      optimal (adjacentHighIndex i) - optimal (adjacentLowIndex i) := by
    intro i
    exact AppliedModelingLib.finiteMin_le _ i
  apply theorem32WeightedNestedBisectionOutput_isEndpointLevelVector hm optimal sampleRate
    hoptimalLevels heq hsample_pos hsample_mono
    (theorem32WeightedSourceGrid sampleRate eps) hgrid.1
  · have hlast := hgap (lastAdjacentIndex : Fin (m + 1))
    have hone : optimal (adjacentHighIndex (lastAdjacentIndex : Fin (m + 1))) = 1 := by
      simpa [lastAdjacentIndex, adjacentHighIndex, lastLevelIndex] using hoptimalLevels.2.1
    rw [hone] at hlast
    linarith
  · intro i _ _
    linarith [hgap i]

/-- The recovered finite operation bound has the printed logarithmic rate
whenever normalized matching rates are bounded by a fixed model constant. -/
theorem theorem32WeightedNestedBisectionOutput_exists_source_log_depth
    {m : ℕ} (hm : 1 < m) (optimal sampleRate : Fin (m + 2) → ℝ)
    {eps G : ℝ} (heps : 0 < eps) (heps_le : eps ≤ 1) (hG : 1 ≤ G)
    (hoptimalLevels : BinaryEndpointLevelVector optimal)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize optimal sampleRate)
    (hsample_pos : ∀ idx : Fin (m + 2), 0 < sampleRate idx)
    (hsample_mono : ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b)
    (hfirst_sample : sampleRate (adjacentHighIndex (firstAdjacentIndex : Fin (m + 1))) = 1)
    (hterminal_bound : sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))) ≤ G) :
    ∃ L : ℕ,
      BinaryEndpointLevelVector
        (theorem32WeightedNestedBisectionOutput m (L + 1) L sampleRate
          (theorem32WeightedSourceGrid sampleRate eps)) ∧
      binaryEndpointAwareAdjacentRateObjective optimal sampleRate -
        binaryEndpointAwareAdjacentRateObjective
          (theorem32WeightedNestedBisectionOutput m (L + 1) L sampleRate
            (theorem32WeightedSourceGrid sampleRate eps)) sampleRate ≤ eps ∧
      ((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
        ((m + 2 : ℕ) : ℝ) * (7 + Real.logb 2 G) ^ 2 *
          (Real.logb 2 (((m + 2 : ℕ) : ℝ) / eps)) ^ 2 := by
  obtain ⟨hgrid, L, hL, hloss, hcount, hruntime⟩ :=
    theorem32WeightedNestedBisectionOutput_exists_source_depth_of_eps_pos hm
      optimal sampleRate eps hoptimalLevels heq hsample_pos hsample_mono hfirst_sample heps
  refine ⟨L, theorem32WeightedNestedBisectionOutput_sourceGrid_isEndpointLevelVector
    hm optimal sampleRate heps hoptimalLevels heq hsample_pos hsample_mono hfirst_sample
    (L + 1) L, hloss, ?_⟩
  have hlog := theorem32WeightedRuntimeLog_le hm sampleRate heps heps_le hG
    (hsample_pos _) hterminal_bound
  have hlog_nonneg : 0 ≤ theorem32WeightedRuntimeLog sampleRate eps := by
    rw [theorem32WeightedRuntimeLog_eq hm sampleRate heps (hsample_pos _)]
    have h := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (le_max_left 1 (1 / theorem32WeightedSourceGrid sampleRate eps))
    linarith
  have hsquare := mul_self_le_mul_self hlog_nonneg hlog
  have hstep :
      ((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
        ((m + 2 : ℕ) : ℝ) * theorem32WeightedRuntimeLog sampleRate eps ^ 2 := hruntime
  have hmul := mul_le_mul_of_nonneg_left hsquare
    (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
  calc
    _ ≤ ((m + 2 : ℕ) : ℝ) * theorem32WeightedRuntimeLog sampleRate eps ^ 2 := hstep
    _ ≤ ((m + 2 : ℕ) : ℝ) *
        ((7 + Real.logb 2 G) * Real.logb 2 (((m + 2 : ℕ) : ℝ) / eps)) ^ 2 := by
      simpa only [pow_two] using hmul
    _ = _ := by ring

/-- Common positive scaling of the sampling weights scales the weighted
Bernoulli exponent, leaving its minimizing normalized weights unchanged. -/
theorem weightedBernoulliClosedThresholdRate_mul_weights
    {c : ℝ} (hc : 0 < c) (gHi gLo pHi pLo : ℝ) :
    weightedBernoulliClosedThresholdRate (c * gHi) (c * gLo) pHi pLo =
      c * weightedBernoulliClosedThresholdRate gHi gLo pHi pLo := by
  have hden : c * gHi + c * gLo = c * (gHi + gLo) := by ring
  have hratioLo : (c * gLo) / (c * gHi + c * gLo) = gLo / (gHi + gLo) := by
    rw [hden]
    exact mul_div_mul_left _ _ hc.ne'
  have hratioHi : (c * gHi) / (c * gHi + c * gLo) = gHi / (gHi + gLo) := by
    rw [hden]
    exact mul_div_mul_left _ _ hc.ne'
  simp only [weightedBernoulliClosedThresholdRate, weightedBernoulliClosedRateBase,
    weightedBernoulliFailureBase, weightedBernoulliSuccessBase, hratioLo, hratioHi]
  ring

/-- All adjacent endpoint-aware exponents are homogeneous in the matching
rates, including the first and last Bernoulli endpoint cases. -/
theorem binaryEndpointAwareAdjacentRate_mul_sampleRate
    {m : ℕ} {c : ℝ} (hc : 0 < c)
    (levels sampleRate : Fin (m + 2) → ℝ) (i : Fin (m + 1)) :
    binaryEndpointAwareAdjacentRate levels (fun idx => c * sampleRate idx) i =
      c * binaryEndpointAwareAdjacentRate levels sampleRate i := by
  unfold binaryEndpointAwareAdjacentRate
  split_ifs
  · ring
  · ring
  · exact weightedBernoulliClosedThresholdRate_mul_weights hc _ _ _ _

/-- Taking the minimum adjacent exponent preserves common positive matching
rate scaling. -/
theorem binaryEndpointAwareAdjacentRateObjective_mul_sampleRate
    {m : ℕ} {c : ℝ} (hc : 0 < c) (levels sampleRate : Fin (m + 2) → ℝ) :
    binaryEndpointAwareAdjacentRateObjective levels (fun idx => c * sampleRate idx) =
      c * binaryEndpointAwareAdjacentRateObjective levels sampleRate := by
  unfold binaryEndpointAwareAdjacentRateObjective
  obtain ⟨i, hi⟩ := AppliedModelingLib.exists_finiteMin_eq
    (binaryEndpointAwareAdjacentRate levels sampleRate)
  apply le_antisymm
  · calc
      _ ≤ binaryEndpointAwareAdjacentRate levels (fun idx => c * sampleRate idx) i :=
        AppliedModelingLib.finiteMin_le _ i
      _ = c * binaryEndpointAwareAdjacentRate levels sampleRate i :=
        binaryEndpointAwareAdjacentRate_mul_sampleRate hc levels sampleRate i
      _ = _ := by rw [hi]
  · apply AppliedModelingLib.le_finiteMin
    intro j
    rw [binaryEndpointAwareAdjacentRate_mul_sampleRate hc]
    exact mul_le_mul_of_nonneg_left (AppliedModelingLib.finiteMin_le _ j) hc.le

/-- Equalization is unaffected by changing the common unit of matching time. -/
theorem BinaryEndpointAwareAdjacentRatesEqualize_div_sampleRate
    {m : ℕ} {c : ℝ} (hc : 0 < c) {levels sampleRate : Fin (m + 2) → ℝ}
    (heq : BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate) :
    BinaryEndpointAwareAdjacentRatesEqualize levels (fun idx => sampleRate idx / c) := by
  intro i j
  have hscaled := binaryEndpointAwareAdjacentRate_mul_sampleRate (inv_pos.mpr hc)
    levels sampleRate
  simp_rw [div_eq_mul_inv, mul_comm _ c⁻¹]
  rw [hscaled i, hscaled j, heq i j]

/-- The literal inner branch test does not depend on the common unit in which
matching rates and the target exponent are expressed. -/
theorem theorem32InnerSourceWeightedRateAbove_mul_weights
    {c : ℝ} (hc : 0 < c) (gHi gLo pHi target : ℝ) :
    theorem32InnerSourceWeightedRateAbove (c * gHi) (c * gLo) pHi (c * target) =
      theorem32InnerSourceWeightedRateAbove gHi gLo pHi target := by
  funext x
  simp only [theorem32InnerSourceWeightedRateAbove,
    weightedBernoulliClosedThresholdRate_mul_weights hc, mul_le_mul_iff_right₀ hc]

/-- The outer branch compares exponents with the same positive scale. -/
theorem theorem32OuterSourceWeightedRateAbove_mul_sampleRate
    {m : ℕ} {c : ℝ} (hc : 0 < c) (levels sampleRate : Fin (m + 2) → ℝ) :
    theorem32OuterSourceWeightedRateAbove levels (fun idx => c * sampleRate idx) =
      theorem32OuterSourceWeightedRateAbove levels sampleRate := by
  simp only [theorem32OuterSourceWeightedRateAbove,
    binaryEndpointAwareAdjacentRate_mul_sampleRate hc, mul_le_mul_iff_right₀ hc]

/-- Every literal inner bisection returns the same levels under common
positive matching-rate scaling and the corresponding target scaling. -/
theorem theorem32WeightedBackwardGridRateBisectionFromTop_mul_sampleRate
    {c : ℝ} (hc : 0 < c) (m innerSteps : ℕ)
    (sampleRate : Fin (m + 2) → ℝ) (grid target lastLow : ℝ) (d : ℕ) :
    theorem32WeightedBackwardGridRateBisectionFromTop m innerSteps
        (fun idx => c * sampleRate idx) grid (c * target) lastLow d =
      theorem32WeightedBackwardGridRateBisectionFromTop m innerSteps
        sampleRate grid target lastLow d := by
  induction d using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more d ih0 ih1 =>
      simp only [theorem32WeightedBackwardGridRateBisectionFromTop, ih1,
        theorem32InnerSourceWeightedRateAbove_mul_weights hc]

/-- The endpoint vector produced by the literal inner recursion is invariant
under common matching-rate and target scaling. -/
theorem theorem32WeightedBackwardGridRateBisectionLevels_mul_sampleRate
    {c : ℝ} (hc : 0 < c) (m innerSteps : ℕ)
    (sampleRate : Fin (m + 2) → ℝ) (grid target lastLow : ℝ) :
    theorem32WeightedBackwardGridRateBisectionLevels m innerSteps
        (fun idx => c * sampleRate idx) grid (c * target) lastLow =
      theorem32WeightedBackwardGridRateBisectionLevels m innerSteps
        sampleRate grid target lastLow := by
  funext idx
  simp only [theorem32WeightedBackwardGridRateBisectionLevels,
    theorem32WeightedBackwardGridRateBisectionFromTop_mul_sampleRate hc]

/-- Normalizing matching time changes neither a branch nor the output of the
literal weighted NestedBisection procedure at any fixed grid and depths. -/
theorem theorem32WeightedNestedBisectionOutput_mul_sampleRate
    {c : ℝ} (hc : 0 < c) (m outerSteps innerSteps : ℕ)
    (sampleRate : Fin (m + 2) → ℝ) (grid : ℝ) :
    theorem32WeightedNestedBisectionOutput m outerSteps innerSteps
        (fun idx => c * sampleRate idx) grid =
      theorem32WeightedNestedBisectionOutput m outerSteps innerSteps sampleRate grid := by
  simp only [theorem32WeightedNestedBisectionOutput, mul_assoc,
    theorem32WeightedBackwardGridRateBisectionLevels_mul_sampleRate hc,
    theorem32OuterSourceWeightedRateAbove_mul_sampleRate hc]

/-- Source-domain matching rates give the printed finite logarithmic runtime
for the literal unnormalized run. Normalization is used only to derive its
grid and to invoke the already checked equalized-rate approximation bound. -/
theorem theorem32SourceMatchingRates_exists_log_depth_of_equalized
    {m : ℕ} (hm : 1 < m) (optimal sampleRate : Fin (m + 2) → ℝ)
    {eps c : ℝ} (heps : 0 < eps) (heps_le : eps ≤ 1) (hc : 0 < c)
    (hsample_lower : ∀ idx : Fin (m + 2), c ≤ sampleRate idx)
    (hsample_upper : ∀ idx : Fin (m + 2), sampleRate idx ≤ 1)
    (hsample_mono : ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b)
    (hoptimalLevels : BinaryEndpointLevelVector optimal)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize optimal sampleRate) :
    ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
      BinaryEndpointLevelVector
        (theorem32WeightedNestedBisectionOutput m (L + 1) L sampleRate grid) ∧
      binaryEndpointAwareAdjacentRateObjective optimal sampleRate -
        binaryEndpointAwareAdjacentRateObjective
          (theorem32WeightedNestedBisectionOutput m (L + 1) L sampleRate grid) sampleRate ≤ eps ∧
      ((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
        ((m + 2 : ℕ) : ℝ) * (7 + Real.logb 2 (1 / c)) ^ 2 *
          (Real.logb 2 (((m + 2 : ℕ) : ℝ) / eps)) ^ 2 := by
  let first : Fin (m + 2) := adjacentHighIndex (firstAdjacentIndex : Fin (m + 1))
  let s : ℝ := sampleRate first
  let normalized : Fin (m + 2) → ℝ := fun idx => sampleRate idx / s
  have hs : 0 < s := hc.trans_le (hsample_lower first)
  have hs_le : s ≤ 1 := hsample_upper first
  have hc_le : c ≤ 1 := (hsample_lower first).trans hs_le
  have hG : 1 ≤ 1 / c := (le_div_iff₀ hc).2 (by simpa using hc_le)
  have hnorm_pos : ∀ idx, 0 < normalized idx := fun idx =>
    div_pos (hc.trans_le (hsample_lower idx)) hs
  have hnorm_mono : ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → normalized a ≤ normalized b := by
    intro a b hab
    exact div_le_div_of_nonneg_right (hsample_mono hab) hs.le
  have hnorm_first : normalized first = 1 := by dsimp [normalized, s]; exact div_self hs.ne'
  have hnorm_bound :
      normalized (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))) ≤ 1 / c := by
    calc
      _ ≤ 1 / s := div_le_div_of_nonneg_right (hsample_upper _) hs.le
      _ ≤ 1 / c := one_div_le_one_div_of_le hc (hsample_lower first)
  have hnorm_eq : BinaryEndpointAwareAdjacentRatesEqualize optimal normalized :=
    BinaryEndpointAwareAdjacentRatesEqualize_div_sampleRate hs heq
  obtain ⟨L, hreturned, hloss, hruntime⟩ :=
    theorem32WeightedNestedBisectionOutput_exists_source_log_depth hm optimal normalized
      heps heps_le hG hoptimalLevels hnorm_eq hnorm_pos hnorm_mono hnorm_first hnorm_bound
  let grid := theorem32WeightedSourceGrid normalized eps
  have hgrid : 0 < grid := theorem32WeightedSourceGrid_pos_of_terminal_pos hm normalized heps (hnorm_pos _)
  have hscale : (fun idx => s * normalized idx) = sampleRate := by
    funext idx
    dsimp [normalized]
    field_simp
  have houtput :
      theorem32WeightedNestedBisectionOutput m (L + 1) L sampleRate grid =
        theorem32WeightedNestedBisectionOutput m (L + 1) L normalized grid := by
    have h := theorem32WeightedNestedBisectionOutput_mul_sampleRate hs m (L + 1) L normalized grid
    rw [hscale] at h
    exact h
  have hobjective : ∀ levels : Fin (m + 2) → ℝ,
      binaryEndpointAwareAdjacentRateObjective levels sampleRate =
        s * binaryEndpointAwareAdjacentRateObjective levels normalized := by
    intro levels
    have h := binaryEndpointAwareAdjacentRateObjective_mul_sampleRate hs levels normalized
    rw [hscale] at h
    exact h
  refine ⟨grid, hgrid, L, (by rw [houtput]; exact hreturned), ?_, hruntime⟩
  rw [houtput, hobjective optimal, hobjective]
  calc
    _ = s * (binaryEndpointAwareAdjacentRateObjective optimal normalized -
        binaryEndpointAwareAdjacentRateObjective
          (theorem32WeightedNestedBisectionOutput m (L + 1) L normalized grid) normalized) := by ring
    _ ≤ s * eps := mul_le_mul_of_nonneg_left hloss hs.le
    _ ≤ eps := by nlinarith

/-- The literal unnormalized nested bisection approximates the optimum over
every feasible endpoint vector, under the source matching-rate bounds. -/
theorem theorem32SourceMatchingRates_exists_log_depth
    {m : ℕ} (hm : 1 < m) (sampleRate : Fin (m + 2) → ℝ)
    {eps c : ℝ} (heps : 0 < eps) (heps_le : eps ≤ 1) (hc : 0 < c)
    (hsample_lower : ∀ idx : Fin (m + 2), c ≤ sampleRate idx)
    (hsample_upper : ∀ idx : Fin (m + 2), sampleRate idx ≤ 1)
    (hsample_mono : ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b) :
    ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
      BinaryEndpointLevelVector
        (theorem32WeightedNestedBisectionOutput m (L + 1) L sampleRate grid) ∧
      (∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
        binaryEndpointAwareAdjacentRateObjective levels sampleRate -
          binaryEndpointAwareAdjacentRateObjective
            (theorem32WeightedNestedBisectionOutput m (L + 1) L sampleRate grid) sampleRate ≤ eps) ∧
      ((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
        ((m + 2 : ℕ) : ℝ) * (7 + Real.logb 2 (1 / c)) ^ 2 *
          (Real.logb 2 (((m + 2 : ℕ) : ℝ) / eps)) ^ 2 := by
  have hsample_pos : ∀ idx : Fin (m + 2), 0 < sampleRate idx :=
    fun idx => hc.trans_le (hsample_lower idx)
  have hnat_pos : ∀ k : ℕ, k < m + 2 → 0 < binaryEndpointSampleRateNat sampleRate k := by
    intro k hk
    rw [binaryEndpointSampleRateNat_of_lt sampleRate hk]
    exact hsample_pos ⟨k, hk⟩
  obtain ⟨optimal, ⟨hlevels, heq⟩, hunique⟩ :=
    binaryEndpointAwareAdjacentRatesEqualize_existsUnique_of_forward_clipped hm sampleRate hnat_pos
  obtain ⟨grid, hgrid, L, hreturned, hloss, hruntime⟩ :=
    theorem32SourceMatchingRates_exists_log_depth_of_equalized hm optimal sampleRate
      heps heps_le hc hsample_lower hsample_upper hsample_mono hlevels heq
  have hmax := binaryEndpointAwareAdjacentRateObjective_isMaximizerOn_of_pairwise_equalized
    (Nat.zero_lt_of_lt hm) sampleRate optimal hlevels
    (fun i => hsample_pos (adjacentHighIndex i))
    (fun i => hsample_pos (adjacentLowIndex i)) heq
  refine ⟨grid, hgrid, L, hreturned, ?_, hruntime⟩
  intro levels hlevels'
  have hle := hmax.2 levels hlevels'
  linarith

/-- The source's upper bound and positive lower bound survive normalization:
the normalized matching rates are bounded by a constant depending only on the
fixed matching function, not on the number of levels or the error tolerance. -/
theorem SourceMatchingFunction_exists_normalized_bound
    {g : ℝ → ℝ} (hg : SourceMatchingFunction g) {θFirst : ℝ}
    (hθFirst : θFirst ∈ sourceQualityDomain) :
    ∃ G : ℝ, 1 ≤ G ∧
      ∀ θ ∈ sourceQualityDomain, 0 < g θ / g θFirst ∧ g θ / g θFirst ≤ G := by
  obtain ⟨c, hc, hclower⟩ := hg.2.2
  have hgFirst : 0 < g θFirst := hc.trans (hclower θFirst hθFirst)
  have hc_le_one : c ≤ 1 := (hclower θFirst hθFirst).le.trans (hg.2.1 θFirst hθFirst)
  refine ⟨1 / c, (le_div_iff₀ hc).2 (by simpa using hc_le_one), ?_⟩
  intro θ hθ
  refine ⟨div_pos (hc.trans (hclower θ hθ)) hgFirst, ?_⟩
  calc
    g θ / g θFirst ≤ 1 / g θFirst :=
      div_le_div_of_nonneg_right (hg.2.1 θ hθ) hgFirst.le
    _ ≤ 1 / c := one_div_le_one_div_of_le hc (hclower θFirst hθFirst).le

/-- For each fixed source matching function there is one runtime constant
valid for every ordered quality discretization, level count above three, and
positive tolerance at most one. The returned literal NestedBisection vector
is feasible and epsilon-optimal over the whole endpoint-vector domain. -/
theorem SourceMatchingFunction_nestedBisection_uniform_log_bound
    {g : ℝ → ℝ} (hg : SourceMatchingFunction g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (_hm : 1 < m) (cut : ℕ → ℝ),
        Monotone cut →
        (∀ i : ℕ, i ≤ m + 2 → cut i ∈ sourceQualityDomain) →
        ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
          ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
            BinaryEndpointLevelVector
              (theorem32WeightedNestedBisectionOutput m (L + 1) L
                (sourceCellMatchingRate cut g) grid) ∧
            (∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
              binaryEndpointAwareAdjacentRateObjective levels (sourceCellMatchingRate cut g) -
                binaryEndpointAwareAdjacentRateObjective
                  (theorem32WeightedNestedBisectionOutput m (L + 1) L
                    (sourceCellMatchingRate cut g) grid) (sourceCellMatchingRate cut g) ≤ eps) ∧
            ((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
              ((m + 2 : ℕ) : ℝ) * C *
                (Real.logb 2 (((m + 2 : ℕ) : ℝ) / eps)) ^ 2 := by
  obtain ⟨c, hc, hclower⟩ := hg.2.2
  have hzero : (0 : ℝ) ∈ sourceQualityDomain := by constructor <;> norm_num
  have hc_le_one : c ≤ 1 := (hclower 0 hzero).le.trans (hg.2.1 0 hzero)
  have hG : 1 ≤ 1 / c := (le_div_iff₀ hc).2 (by simpa using hc_le_one)
  have hlog : 0 ≤ Real.logb 2 (1 / c) := Real.logb_nonneg (by norm_num) hG
  refine ⟨(7 + Real.logb 2 (1 / c)) ^ 2, sq_pos_of_pos (by linarith), ?_⟩
  intro m hm cut hcut hcut_mem eps heps heps_le
  have hcell : ∀ i : Fin (m + 2),
      Set.Icc (cut i.val) (cut (i.val + 1)) ⊆ sourceQualityDomain := by
    intro i θ hθ
    have hlo := hcut_mem i.val (by omega)
    have hhi := hcut_mem (i.val + 1) (by omega)
    exact ⟨hlo.1.trans hθ.1, hθ.2.trans hhi.2⟩
  have heq : ∀ i : Fin (m + 2), sourceCellMatchingRate cut g i = g (cut i.val) := by
    intro i
    exact sourceCellMatchingRate_eq_lower_cutpoint cut g i
      (hcut (Nat.le_succ i.val)) (hg.1.mono (hcell i))
  apply theorem32SourceMatchingRates_exists_log_depth hm (sourceCellMatchingRate cut g)
    heps heps_le hc
  · intro i
    rw [heq i]
    exact (hclower (cut i.val) (hcut_mem i.val (by omega))).le
  · intro i
    rw [heq i]
    exact hg.2.1 (cut i.val) (hcut_mem i.val (by omega))
  · intro i j hij
    rw [heq i, heq j]
    exact hg.1 (hcut_mem i.val (by omega)) (hcut_mem j.val (by omega)) (hcut hij)

/-- A one-interior-level source search has the degenerate outer bracket at
one half. Its output is the exact equalized three-level optimum. -/
theorem theorem32WeightedNestedBisectionOutput_three_levels
    (sampleRate : Fin (1 + 2) → ℝ) :
    theorem32WeightedNestedBisectionOutput 1 1 0 sampleRate (1 / 2) =
      binaryEndpointOneInteriorHalfLevel := by
  have hrun : ∀ above : ℝ → Bool,
      AppliedModelingLib.Optimization.realBisectionRun above 1 (1 / 2) (1 / 2) =
        ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    intro above
    norm_num [AppliedModelingLib.Optimization.realBisectionRun,
      AppliedModelingLib.Optimization.realBisectionStepFn,
      AppliedModelingLib.Optimization.realBisectionStep,
      AppliedModelingLib.Optimization.realBisectionMidpoint]
  funext idx
  fin_cases idx <;>
    norm_num [theorem32WeightedNestedBisectionOutput,
      theorem32WeightedBackwardGridRateBisectionLevels,
      theorem32WeightedBackwardGridRateBisectionFromTop,
      binaryEndpointOneInteriorHalfLevel, hrun]

/-- Three levels require no approximation of the optimizer: the literal
source output is feasible and dominates every feasible endpoint vector. -/
theorem theorem32WeightedNestedBisectionOutput_three_levels_isMaximizerOn
    (sampleRate : Fin (1 + 2) → ℝ)
    (hsample : ∀ idx : Fin (1 + 2), 0 < sampleRate idx) :
    AppliedModelingLib.Optimization.IsMaximizerOn BinaryEndpointLevelVector
      (fun levels => binaryEndpointAwareAdjacentRateObjective levels sampleRate)
      (theorem32WeightedNestedBisectionOutput 1 1 0 sampleRate (1 / 2)) := by
  rw [theorem32WeightedNestedBisectionOutput_three_levels]
  exact binaryEndpointAwareAdjacentRateObjective_isMaximizerOn_of_pairwise_equalized
    (by norm_num) sampleRate binaryEndpointOneInteriorHalfLevel
    binaryEndpointOneInteriorHalfLevel_isEndpointLevelVector
    (fun i => hsample (adjacentHighIndex i))
    (fun i => hsample (adjacentLowIndex i))
    (binaryEndpointOneInteriorHalfLevel_equalizes sampleRate)

/-- The logarithmic source runtime bound also includes the exact three-level
case. One constant works for every real-valued source level problem with at
least one interior level. -/
theorem SourceMatchingFunction_nestedBisection_uniform_log_bound_three_or_more_levels
    {g : ℝ → ℝ} (hg : SourceMatchingFunction g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (_hm : 0 < m) (cut : ℕ → ℝ),
        Monotone cut →
        (∀ i : ℕ, i ≤ m + 2 → cut i ∈ sourceQualityDomain) →
        ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
          ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
            BinaryEndpointLevelVector
              (theorem32WeightedNestedBisectionOutput m (L + 1) L
                (sourceCellMatchingRate cut g) grid) ∧
            (∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
              binaryEndpointAwareAdjacentRateObjective levels (sourceCellMatchingRate cut g) -
                binaryEndpointAwareAdjacentRateObjective
                  (theorem32WeightedNestedBisectionOutput m (L + 1) L
                    (sourceCellMatchingRate cut g) grid) (sourceCellMatchingRate cut g) ≤ eps) ∧
            ((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
              ((m + 2 : ℕ) : ℝ) * C *
                (Real.logb 2 (((m + 2 : ℕ) : ℝ) / eps)) ^ 2 := by
  obtain ⟨C₀, hC₀, hbound⟩ := SourceMatchingFunction_nestedBisection_uniform_log_bound hg
  let C := max C₀ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hC₀_le : C₀ ≤ C := le_max_left _ _
  refine ⟨C, (by linarith), ?_⟩
  intro m hm cut hcut hcut_mem eps heps heps_le
  by_cases hm_large : 1 < m
  · obtain ⟨grid, hgrid, L, hreturned, hloss, hruntime⟩ :=
      hbound m hm_large cut hcut hcut_mem eps heps heps_le
    refine ⟨grid, hgrid, L, hreturned, hloss, hruntime.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC₀_le (by positivity)) (sq_nonneg _)
  · have hm_one : m = 1 := by omega
    subst m
    have hsample_pos : ∀ idx : Fin (1 + 2), 0 < sourceCellMatchingRate cut g idx := by
      intro idx
      apply sourceCellMatchingRate_pos cut g idx hg
        (hcut (Nat.le_succ idx.val)) (hcut_mem idx.val (by omega))
      intro θ hθ
      have hlo := hcut_mem idx.val (by omega)
      have hhi := hcut_mem (idx.val + 1) (by omega)
      exact ⟨hlo.1.trans hθ.1, hθ.2.trans hhi.2⟩
    have hmax := theorem32WeightedNestedBisectionOutput_three_levels_isMaximizerOn
      (sourceCellMatchingRate cut g) hsample_pos
    refine ⟨1 / 2, (by norm_num), 0, hmax.1, ?_, ?_⟩
    · intro levels hlevels
      have hle := hmax.2 levels hlevels
      linarith
    · have hratio : (2 : ℝ) ≤ 3 / eps := (le_div_iff₀ heps).2 (by linarith)
      have hlog : 1 ≤ Real.logb 2 (3 / eps) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (by norm_num : (0 : ℝ) < 2) hratio
        simpa using h
      have hsquare : 1 ≤ Real.logb 2 (3 / eps) ^ 2 := by nlinarith
      have hprod : Real.logb 2 (3 / eps) ^ 2 ≤ C * Real.logb 2 (3 / eps) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg (Real.logb 2 (3 / eps)))]
      norm_num [nestedBisectionOperationCount]
      nlinarith

/-- Epsilon-optimality holds for every positive tolerance and every source
level count at least three. Capping the working tolerance at one supplies a
single finite bound also for larger tolerances; on the small-error domain its
logarithm is exactly `log₂(M / eps)`. -/
theorem SourceMatchingFunction_nestedBisection_uniform_log_bound_all_eps
    {g : ℝ → ℝ} (hg : SourceMatchingFunction g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (_hm : 0 < m) (cut : ℕ → ℝ),
        Monotone cut →
        (∀ i : ℕ, i ≤ m + 2 → cut i ∈ sourceQualityDomain) →
        ∀ eps : ℝ, 0 < eps →
          ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
            BinaryEndpointLevelVector
              (theorem32WeightedNestedBisectionOutput m (L + 1) L
                (sourceCellMatchingRate cut g) grid) ∧
            (∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
              binaryEndpointAwareAdjacentRateObjective levels (sourceCellMatchingRate cut g) -
                binaryEndpointAwareAdjacentRateObjective
                  (theorem32WeightedNestedBisectionOutput m (L + 1) L
                    (sourceCellMatchingRate cut g) grid) (sourceCellMatchingRate cut g) ≤ eps) ∧
            ((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
              ((m + 2 : ℕ) : ℝ) * C *
                (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    SourceMatchingFunction_nestedBisection_uniform_log_bound_three_or_more_levels hg
  refine ⟨C, hC, ?_⟩
  intro m hm cut hcut hcut_mem eps heps
  obtain ⟨grid, hgrid, L, hreturned, hloss, hruntime⟩ :=
    hbound m hm cut hcut hcut_mem (min eps 1)
      (lt_min heps (by norm_num)) (min_le_right _ _)
  refine ⟨grid, hgrid, L, hreturned, ?_, hruntime⟩
  intro levels hlevels
  exact (hloss levels hlevels).trans (min_le_left _ _)

end

end GJ19OptimalBinaryRatingSystems

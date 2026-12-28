import GJ19OptimalBinaryRatingSystems.SourceIntervalQuantile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The unshifted Kendall--Spearman uniform subsequence

Under uniform matching the optimal endpoint levels are equally spaced in
Bernoulli square-root angle, not in probability. Their explicit formula is
`sin (pi * i / (2 * (M - 1))) ^ 2`. The first and last endpoint rates agree
with the interior Hellinger rate at these angles. Finite uniqueness therefore
identifies the existing canonical/source optimizer with this vector.

At equispaced quality cuts its floor selector differs from the continuous
angle coordinate by at most `1 / (M - 1)`. This proves convergence of the
actual canonical equispaced family, hence its exact unshifted `2^N`
subsequence. No shifted-to-unshifted tracking premise is supplied, and no
claim about arbitrary primary-optimal source partitions is made here.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set Filter AppliedModelingLib AppliedModelingLib.Probability
open scoped Topology

/-- The proposed continuous limit on the source quality interval. -/
def sourceUniformSineLimit (θ : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * θ) ^ 2

/-- Angular spacing of the endpoint chain with `M=m+2` levels. -/
def sourceUniformAngleStep (m : ℕ) : ℝ :=
  (Real.pi / 2) / ((m + 1 : ℕ) : ℝ)

/-- Explicit endpoint levels for positive uniform matching. -/
def sourceUniformSineLevels (m : ℕ) (i : Fin (m + 2)) : ℝ :=
  Real.sin (sourceUniformAngleStep m * (i.val : ℝ)) ^ 2

theorem sourceUniformAngleStep_pos (m : ℕ) : 0 < sourceUniformAngleStep m := by
  exact div_pos (half_pos Real.pi_pos) (by positivity)

theorem sourceUniformAngleStep_mul (m : ℕ) :
    sourceUniformAngleStep m * ((m + 1 : ℕ) : ℝ) = Real.pi / 2 := by
  unfold sourceUniformAngleStep
  exact div_mul_cancel₀ _ (by positivity)

theorem sourceUniformSineLevels_angle_mem (m : ℕ) (i : Fin (m + 2)) :
    sourceUniformAngleStep m * (i.val : ℝ) ∈ Icc (0 : ℝ) (Real.pi / 2) := by
  refine ⟨mul_nonneg (sourceUniformAngleStep_pos m).le (Nat.cast_nonneg _), ?_⟩
  calc
    _ ≤ sourceUniformAngleStep m * ((m + 1 : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (sourceUniformAngleStep_pos m).le
      exact_mod_cast (show i.val ≤ m + 1 by omega)
    _ = _ := sourceUniformAngleStep_mul m

private theorem source_sin_sq_bounds (a : ℝ) :
    0 ≤ Real.sin a ^ 2 ∧ Real.sin a ^ 2 ≤ 1 := by
  constructor
  · positivity
  · nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a)]

/-- Square-root Bernoulli affinity is the cosine of the angle difference. -/
theorem sourceBernoulliHellingerBase_sine_sq {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (Real.pi / 2))
    (hb : b ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    bernoulliHellingerBase (Real.sin a ^ 2) (Real.sin b ^ 2) = Real.cos (b - a) := by
  have hsa : 0 ≤ Real.sin a :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2, Real.pi_pos])
  have hsb : 0 ≤ Real.sin b :=
    Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2, Real.pi_pos])
  have hca : 0 ≤ Real.cos a :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  have hcb : 0 ≤ Real.cos b :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩
  have hcompa : 1 - Real.sin a ^ 2 = Real.cos a ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq a]
  have hcompb : 1 - Real.sin b ^ 2 = Real.cos b ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq b]
  unfold bernoulliHellingerBase
  rw [hcompa, hcompb, Real.sqrt_mul (sq_nonneg (Real.cos a)),
    Real.sqrt_mul (sq_nonneg (Real.sin a))]
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg hca, abs_of_nonneg hcb,
    abs_of_nonneg hsa, abs_of_nonneg hsb]
  rw [Real.cos_sub]
  ring

/-- The sine-square vector has the exact source endpoints and strict level order. -/
theorem sourceUniformSineLevels_feasible (m : ℕ) :
    BinaryEndpointLevelVector (sourceUniformSineLevels m) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sourceUniformSineLevels]
  · change Real.sin (sourceUniformAngleStep m * ((m + 1 : ℕ) : ℝ)) ^ 2 = 1
    rw [sourceUniformAngleStep_mul, Real.sin_pi_div_two]
    norm_num
  · intro i
    let a := sourceUniformAngleStep m * ((adjacentLowIndex i).val : ℝ)
    let b := sourceUniformAngleStep m * ((adjacentHighIndex i).val : ℝ)
    have ha := sourceUniformSineLevels_angle_mem m (adjacentLowIndex i)
    have hb := sourceUniformSineLevels_angle_mem m (adjacentHighIndex i)
    have hab : a < b := by
      dsimp [a, b, adjacentLowIndex, adjacentHighIndex]
      apply mul_lt_mul_of_pos_left _ (sourceUniformAngleStep_pos m)
      exact_mod_cast (Nat.lt_succ_self i.val)
    have hsin : Real.sin a < Real.sin b :=
      Real.strictMonoOn_sin
        ⟨by change -(Real.pi / 2) ≤ a; linarith [ha.1, Real.pi_pos], ha.2⟩
        ⟨by change -(Real.pi / 2) ≤ b; linarith [hb.1, Real.pi_pos], hb.2⟩ hab
    have hsa : 0 ≤ Real.sin a :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2, Real.pi_pos])
    change Real.sin a ^ 2 < Real.sin b ^ 2
    nlinarith

/-- The separate endpoint formulas and every interior comparison have one rate. -/
theorem sourceUniformSineLevels_adjacent_rate (m : ℕ) (i : Fin (m + 1)) :
    binaryEndpointAwareAdjacentRate (sourceUniformSineLevels m) (fun _ => 1) i =
      -2 * Real.log (Real.cos (sourceUniformAngleStep m)) := by
  have hcomp : 1 - Real.sin (sourceUniformAngleStep m) ^ 2 =
      Real.cos (sourceUniformAngleStep m) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (sourceUniformAngleStep m)]
  unfold binaryEndpointAwareAdjacentRate
  split_ifs with hfirst hlast
  · have hhigh : sourceUniformSineLevels m (adjacentHighIndex i) =
        Real.sin (sourceUniformAngleStep m) ^ 2 := by
      simp [sourceUniformSineLevels, adjacentHighIndex, hfirst]
    rw [hhigh, hcomp, Real.log_pow]
    ring
  · have hlast_angle : sourceUniformAngleStep m * (i.val : ℝ) =
        Real.pi / 2 - sourceUniformAngleStep m := by
      have h := sourceUniformAngleStep_mul m
      rw [hlast]
      push_cast at h
      nlinarith
    have hlow : sourceUniformSineLevels m (adjacentLowIndex i) =
        Real.cos (sourceUniformAngleStep m) ^ 2 := by
      simp only [sourceUniformSineLevels, adjacentLowIndex, Fin.val_castSucc]
      rw [hlast_angle, Real.sin_pi_div_two_sub]
    rw [hlow, Real.log_pow]
    ring
  · have hlo := source_sin_sq_bounds
      (sourceUniformAngleStep m * ((adjacentLowIndex i).val : ℝ))
    have hhi := source_sin_sq_bounds
      (sourceUniformAngleStep m * ((adjacentHighIndex i).val : ℝ))
    have hbase := sourceBernoulliHellingerBase_sine_sq
      (sourceUniformSineLevels_angle_mem m (adjacentLowIndex i))
      (sourceUniformSineLevels_angle_mem m (adjacentHighIndex i))
    have hdiff :
        sourceUniformAngleStep m * ((adjacentHighIndex i).val : ℝ) -
          sourceUniformAngleStep m * ((adjacentLowIndex i).val : ℝ) =
            sourceUniformAngleStep m := by
      simp [adjacentLowIndex, adjacentHighIndex]
      ring
    unfold weightedBernoulliClosedThresholdRate
    dsimp only [sourceUniformSineLevels]
    rw [weightedBernoulliClosedRateBase_one_one_eq_bernoulliHellingerBase
      hhi.1 hhi.2 hlo.1 hlo.2]
    change -(1 + 1 : ℝ) * Real.log
      (bernoulliHellingerBase
        (Real.sin (sourceUniformAngleStep m * ((adjacentLowIndex i).val : ℝ)) ^ 2)
        (Real.sin (sourceUniformAngleStep m * ((adjacentHighIndex i).val : ℝ)) ^ 2)) = _
    rw [hbase, hdiff]
    ring

theorem sourceUniformSineLevels_equalized (m : ℕ) :
    BinaryEndpointAwareAdjacentRatesEqualize (sourceUniformSineLevels m) (fun _ => 1) := by
  intro i j
  rw [sourceUniformSineLevels_adjacent_rate, sourceUniformSineLevels_adjacent_rate]

/-- Uniqueness identifies the existing chosen uniform vector, without a new selection. -/
theorem canonicalUniformEqualizedEndpointLevels_eq_sine (m : ℕ) :
    canonicalUniformEqualizedEndpointLevels m = sourceUniformSineLevels m := by
  by_cases hm : 0 < m
  · exact binaryEndpointAwareAdjacentRatesEqualize_unique hm (fun _ => 1)
      (canonicalUniformEqualizedEndpointLevels m) (sourceUniformSineLevels m)
      (canonicalUniformEqualizedEndpointLevels_levelVector m)
      (sourceUniformSineLevels_feasible m) (fun _ => by norm_num) (fun _ => by norm_num)
      (canonicalUniformEqualizedEndpointLevels_equalizes_uniform m)
      (sourceUniformSineLevels_equalized m)
  · have hm0 : m = 0 := by omega
    subst m
    funext i
    fin_cases i <;>
      norm_num [canonicalUniformEqualizedEndpointLevels, canonicalTinyEndpointLevels,
        sourceUniformSineLevels, sourceUniformAngleStep]

/-- A global elementary Lipschitz bound for the proposed source limit. -/
theorem sourceUniformSineLimit_dist_le (x y : ℝ) :
    dist (sourceUniformSineLimit x) (sourceUniformSineLimit y) ≤ Real.pi * dist x y := by
  let a := (Real.pi / 2) * x
  let b := (Real.pi / 2) * y
  have hsum : |Real.sin a + Real.sin b| ≤ 2 := by
    have h := abs_add_le (Real.sin a) (Real.sin b)
    linarith [Real.abs_sin_le_one a, Real.abs_sin_le_one b]
  simp only [Real.dist_eq, sourceUniformSineLimit]
  change |Real.sin a ^ 2 - Real.sin b ^ 2| ≤ Real.pi * |x - y|
  calc
    _ = |Real.sin a - Real.sin b| * |Real.sin a + Real.sin b| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |Real.sin a - Real.sin b| * 2 :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ ≤ |a - b| * 2 :=
      mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le a b) (by norm_num)
    _ = _ := by
      have hab : a - b = (Real.pi / 2) * (x - y) := by dsimp [a, b]; ring
      rw [hab, abs_mul, abs_of_nonneg (half_pos Real.pi_pos).le]
      ring

/-- The source floor selector at equispaced cuts tracks the angle coordinate. -/
theorem clampedFloorLevelIndex_normalized_dist_le (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    dist (((clampedFloorLevelIndex m θ).val : ℝ) / ((m + 1 : ℕ) : ℝ)) θ ≤
      1 / ((m + 1 : ℕ) : ℝ) := by
  let i := (clampedFloorLevelIndex m θ).val
  let x := ((m + 2 : ℕ) : ℝ) * θ
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hθ.1
  have hi_floor : i ≤ Nat.floor x := Nat.min_le_left _ _
  have hi_cast : (i : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hi_floor
  have hi : (i : ℝ) ≤ x := hi_cast.trans (Nat.floor_le hx)
  have hxi : x ≤ (i : ℝ) + 1 := by
    by_cases hf : Nat.floor x ≤ m + 1
    · have hieq : i = Nat.floor x := Nat.min_eq_left hf
      rw [hieq]
      exact (Nat.lt_floor_add_one x).le
    · have hieq : i = m + 1 := by
        change min (Nat.floor x) (m + 1) = m + 1
        exact Nat.min_eq_right (by omega)
      rw [hieq]
      dsimp [x]
      push_cast
      have h := mul_le_mul_of_nonneg_left hθ.2
        (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
      push_cast at h
      nlinarith
  have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, abs_le]
  constructor
  · have hlow : θ - 1 / ((m + 1 : ℕ) : ℝ) ≤
        (i : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      apply (le_div_iff₀ hden).2
      have hcancel : (1 / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) = 1 :=
        one_div_mul_cancel (ne_of_gt hden)
      rw [sub_mul, hcancel]
      dsimp [x] at hxi
      push_cast at hxi ⊢
      nlinarith
    change -(1 / ((m + 1 : ℕ) : ℝ)) ≤
      (i : ℝ) / ((m + 1 : ℕ) : ℝ) - θ
    linarith
  · have hhigh : (i : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        θ + 1 / ((m + 1 : ℕ) : ℝ) := by
      apply (div_le_iff₀ hden).2
      have hcancel : (1 / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) = 1 :=
        one_div_mul_cancel (ne_of_gt hden)
      rw [add_mul, hcancel]
      dsimp [x] at hi
      push_cast at hi ⊢
      nlinarith [hθ.2]
    change (i : ℝ) / ((m + 1 : ℕ) : ℝ) - θ ≤ 1 / ((m + 1 : ℕ) : ℝ)
    linarith

/-- A direct uniform error bound for the actual canonical equispaced family. -/
theorem canonicalUniformEqualizedClampedFloorBetaSeq_dist_sine_le (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    dist (canonicalUniformEqualizedClampedFloorBetaSeq (m + 2) θ)
      (sourceUniformSineLimit θ) ≤ Real.pi / ((m + 1 : ℕ) : ℝ) := by
  rw [canonicalUniformEqualizedClampedFloorBetaSeq_repr,
    canonicalUniformEqualizedEndpointLevels_eq_sine]
  have hrepr : sourceUniformSineLevels m (clampedFloorLevelIndex m θ) =
      sourceUniformSineLimit
        (((clampedFloorLevelIndex m θ).val : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    unfold sourceUniformSineLevels sourceUniformSineLimit sourceUniformAngleStep
    congr 2
    ring
  rw [hrepr]
  calc
    _ ≤ Real.pi * dist
        (((clampedFloorLevelIndex m θ).val : ℝ) / ((m + 1 : ℕ) : ℝ)) θ :=
      sourceUniformSineLimit_dist_le _ _
    _ ≤ Real.pi * (1 / ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (clampedFloorLevelIndex_normalized_dist_le m hθ) Real.pi_pos.le
    _ = _ := by ring

/-- Full convergence for this explicit equispaced uniform family; no arbitrary-cut claim. -/
theorem canonicalUniformEqualizedClampedFloorBetaSeq_tendstoUniformlyOn_sine :
    TendstoUniformlyOn canonicalUniformEqualizedClampedFloorBetaSeq sourceUniformSineLimit
      atTop (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.pi / ε + 3)
  filter_upwards [eventually_ge_atTop (max K 2)] with M hM
  intro θ hθ
  have hM2 : 2 ≤ M := (le_max_right _ _).trans hM
  let m := M - 2
  have hrepr : m + 2 = M := Nat.sub_add_cancel hM2
  have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hrepr
    push_cast at h ⊢
    linarith
  have hKM : (K : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast ((le_max_left K 2).trans hM)
  have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hεbound : Real.pi / ((m + 1 : ℕ) : ℝ) < ε := by
    apply (div_lt_iff₀ hden).2
    have hratio : Real.pi / ε < ((m + 1 : ℕ) : ℝ) := by linarith
    have h := (div_lt_iff₀ hε).1 hratio
    nlinarith
  have h := (canonicalUniformEqualizedClampedFloorBetaSeq_dist_sine_le m hθ).trans_lt hεbound
  simpa only [hrepr, dist_comm] using h

/-- The exact unshifted geometric subsequence printed in Corollary C.4. -/
theorem canonicalUniformEqualizedClampedFloorBetaSeq_unshifted_dyadic_convergence :
    TendstoUniformlyOn
      (fun N : ℕ => canonicalUniformEqualizedClampedFloorBetaSeq (2 ^ N))
      sourceUniformSineLimit atTop (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have h := Metric.tendstoUniformlyOn_iff.mp
    canonicalUniformEqualizedClampedFloorBetaSeq_tendstoUniformlyOn_sine ε hε
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))).eventually h

/-- The actual right-cell source index at equispaced cuts is the clamped floor. -/
theorem sourceRatingCellIndex_uniform_eq_clampedFloor (m : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    sourceRatingCellIndex (by omega : 0 < m + 2)
      (sourceUniformPartitionCut (m + 2)) θ = clampedFloorLevelIndex m θ := by
  have hN : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  apply le_antisymm
  · change (sourceRatingCellIndex (by omega : 0 < m + 2)
      (sourceUniformPartitionCut (m + 2)) θ).val ≤
        min (Nat.floor (((m + 2 : ℕ) : ℝ) * θ)) (m + 1)
    apply le_min
    · apply Nat.le_floor
      rcases sourceRatingCellIndex_mem (by omega : 0 < m + 2)
          (sourceUniformPartitionCut (m + 2)) θ with hz | hle
      · rw [hz]
        simpa using mul_nonneg hN.le hθ
      · simpa only [mul_comm] using (div_le_iff₀ hN).1 hle
    · have h := (sourceRatingCellIndex (by omega : 0 < m + 2)
        (sourceUniformPartitionCut (m + 2)) θ).isLt
      omega
  · apply sourceRatingCellIndex_ge_of_lower_cut_le
    change ((clampedFloorLevelIndex m θ).val : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ θ
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ (Nat.floor (((m + 2 : ℕ) : ℝ) * θ) : ℝ) := by
        exact_mod_cast (Nat.min_le_left
          (Nat.floor (((m + 2 : ℕ) : ℝ) * θ)) (m + 1))
      _ ≤ _ := by simpa only [mul_comm] using Nat.floor_le (mul_nonneg hN.le hθ)

/-- The source-chosen uniform optimum at these actual cuts is the same family. -/
theorem sourceOptimalRatingCurve_uniform_equispaced_eq_canonical
    {m : ℕ} (hm : 0 < m) {θ : ℝ} (hθ : 0 ≤ θ) :
    sourceOptimalRatingCurve hm (sourceUniformPartitionCut (m + 2))
      (sourceUniformPartitionCut_strict (by omega))
      (by simp [sourceUniformPartitionCut])
      (by
        change ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1
        exact div_self (by positivity))
      (fun _ => 1) (SourceMatchingFunction_const (by norm_num) (by norm_num)) θ =
        canonicalUniformEqualizedClampedFloorBetaSeq (m + 2) θ := by
  unfold sourceOptimalRatingCurve
  rw [sourceOptimalEndpointLevels_uniform_eq_canonical hm
    (sourceUniformPartitionCut (m + 2)) (sourceUniformPartitionCut_strict (by omega))
    (by simp [sourceUniformPartitionCut])
    (by
        change ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1
        exact div_self (by positivity))
    1 (by norm_num) (by norm_num)]
  rw [canonicalUniformEqualizedClampedFloorBetaSeq_repr]
  change canonicalUniformEqualizedEndpointLevels m
    (sourceRatingCellIndex (by omega : 0 < m + 2)
      (sourceUniformPartitionCut (m + 2)) θ) = _
  rw [sourceRatingCellIndex_uniform_eq_clampedFloor m hθ]

/-- The actual equispaced right-cell source family, with canonical optimal levels. -/
theorem sourceUniformIntervalRatingSeq_equispaced_eq_canonical
    (m : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    sourceUniformIntervalRatingSeq (fun k => sourceUniformPartitionCut (k + 2)) (m + 2) θ =
      canonicalUniformEqualizedClampedFloorBetaSeq (m + 2) θ := by
  rw [canonicalUniformEqualizedClampedFloorBetaSeq_repr]
  change canonicalUniformEqualizedEndpointLevels m
    (sourceRatingCellIndex (by omega : 0 < m + 2)
      (sourceUniformPartitionCut (m + 2)) θ) = _
  rw [sourceRatingCellIndex_uniform_eq_clampedFloor m hθ]

/-- Corollary C.4's exact unshifted subsequence for the actual source curve family. -/
theorem sourceUniformIntervalRatingSeq_equispaced_unshifted_dyadic_convergence :
    TendstoUniformlyOn
      (fun N : ℕ => sourceUniformIntervalRatingSeq
        (fun k => sourceUniformPartitionCut (k + 2)) (2 ^ N))
      sourceUniformSineLimit atTop (Icc (0 : ℝ) 1) := by
  apply canonicalUniformEqualizedClampedFloorBetaSeq_unshifted_dyadic_convergence.congr
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))
  filter_upwards [hp.eventually (eventually_ge_atTop 2)] with N hN θ hθ
  obtain ⟨m, hrepr⟩ : ∃ m : ℕ, 2 ^ N = m + 2 := by
    exact ⟨2 ^ N - 2, (Nat.sub_add_cancel hN).symm⟩
  rw [hrepr]
  exact (sourceUniformIntervalRatingSeq_equispaced_eq_canonical m hθ.1).symm

end
end GJ19OptimalBinaryRatingSystems

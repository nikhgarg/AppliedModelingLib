import GJ19OptimalBinaryRatingSystems.SourceDefinitions
import AppliedModelingLib.Foundations.Probability.IntegralLargeDeviations
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Matching-rate infima at a discontinuous cell boundary

A nondecreasing matching function may take its lower value at a cutpoint
and jump immediately to its right.  The ordinary infimum on the source's
lower-closed cell then differs from the Lebesgue essential infimum.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set AppliedModelingLib.Probability
open scoped ENNReal

/-- A positive bounded matching function with a right jump at `1/3`. -/
def matchingInfimumJump (θ : ℝ) : ℝ :=
  if θ ≤ 1 / 3 then 1 / 4 else 3 / 4

theorem matchingInfimumJump_monotone : Monotone matchingInfimumJump := by
  intro x y hxy
  unfold matchingInfimumJump
  by_cases hx : x ≤ 1 / 3
  · by_cases hy : y ≤ 1 / 3 <;> norm_num [hx, hy]
  · have hy : ¬ y ≤ 1 / 3 := fun hy => hx (hxy.trans hy)
    simp only [if_neg hx, if_neg hy, le_refl]

/-- The jump satisfies every primitive matching-function condition. -/
theorem matchingInfimumJump_sourceMatchingFunction :
    SourceMatchingFunction matchingInfimumJump := by
  refine ⟨matchingInfimumJump_monotone.monotoneOn _, ?_,
    ⟨1 / 8, by norm_num, ?_⟩⟩
  · intro θ hθ
    unfold matchingInfimumJump
    split_ifs <;> norm_num
  · intro θ hθ
    unfold matchingInfimumJump
    split_ifs <;> norm_num

/-- The closed middle cell retains the exceptional lower endpoint. -/
theorem matchingInfimumJump_closed_cell_infimum :
    sInf (matchingInfimumJump '' Icc (1 / 3 : ℝ) (2 / 3)) = 1 / 4 := by
  rw [(matchingInfimumJump_monotone.monotoneOn _).sInf_image_Icc (by norm_num)]
  norm_num [matchingInfimumJump]

/-- The source's lower-closed, upper-open middle cell has the same point infimum. -/
theorem matchingInfimumJump_half_open_cell_infimum :
    sInf (matchingInfimumJump '' Ico (1 / 3 : ℝ) (2 / 3)) = 1 / 4 := by
  have hb : BddBelow (matchingInfimumJump '' Ico (1 / 3 : ℝ) (2 / 3)) := by
    refine ⟨1 / 4, ?_⟩
    rintro y ⟨θ, hθ, rfl⟩
    unfold matchingInfimumJump
    split_ifs <;> norm_num
  have hmem : (1 / 4 : ℝ) ∈ matchingInfimumJump '' Ico (1 / 3 : ℝ) (2 / 3) := by
    exact ⟨1 / 3, by norm_num, by norm_num [matchingInfimumJump]⟩
  apply le_antisymm (csInf_le hb hmem)
  apply le_csInf ⟨1 / 4, hmem⟩
  rintro y ⟨θ, hθ, rfl⟩
  unfold matchingInfimumJump
  split_ifs <;> norm_num

/-- Removing the null lower endpoint changes the ordinary infimum. -/
theorem matchingInfimumJump_open_cell_infimum :
    sInf (matchingInfimumJump '' Ioo (1 / 3 : ℝ) (2 / 3)) = 3 / 4 := by
  have himage : matchingInfimumJump '' Ioo (1 / 3 : ℝ) (2 / 3) = {3 / 4} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact if_neg (not_le.mpr hθ.1)
    · rintro rfl
      exact ⟨1 / 2, by norm_num, by norm_num [matchingInfimumJump]⟩
  rw [himage]
  simp

/-- Lebesgue integration over the source middle cell sees only `3/4`. -/
theorem matchingInfimumJump_ae_middle_cell :
    matchingInfimumJump =ᵐ[volume.restrict (Ico (1 / 3 : ℝ) (2 / 3))]
      fun _ => (3 / 4 : ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ico,
    ae_restrict_of_ae (volume.ae_ne (1 / 3 : ℝ))] with θ hθ hne
  unfold matchingInfimumJump
  exact if_neg (not_le.mpr (lt_of_le_of_ne hθ.1 (Ne.symm hne)))

/-- The true middle-cell essential infimum is strictly above its point infimum. -/
theorem matchingInfimumJump_middle_cell_essential_infimum :
    HasAEEssentialInfimum
      (volume.restrict (Ico (1 / 3 : ℝ) (2 / 3)))
      matchingInfimumJump (3 / 4) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [matchingInfimumJump_ae_middle_cell] with θ hθ
    rw [hθ]
  · intro ε hε
    refine ⟨Ioo (1 / 3 : ℝ) (2 / 3), measurableSet_Ioo, ?_, ?_⟩
    · rw [Measure.real, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ico_self]
      norm_num
    · intro θ hθ
      rw [matchingInfimumJump, if_neg (not_le.mpr hθ.1)]
      linarith

/-- An integral of any matching-rate transform ignores the exceptional cutpoint. -/
theorem matchingInfimumJump_middle_cell_integral (f : ℝ → ℝ) :
    (∫ θ in Ico (1 / 3 : ℝ) (2 / 3), f (matchingInfimumJump θ)) =
      (1 / 3 : ℝ) * f (3 / 4) := by
  calc
    (∫ θ in Ico (1 / 3 : ℝ) (2 / 3), f (matchingInfimumJump θ)) =
        ∫ _θ in Ico (1 / 3 : ℝ) (2 / 3), f (3 / 4) := by
          apply integral_congr_ae
          exact matchingInfimumJump_ae_middle_cell.fun_comp f
    _ = (1 / 3 : ℝ) * f (3 / 4) := by
      rw [setIntegral_const, smul_eq_mul]
      norm_num [Measure.real]

/-- Three strictly ordered probability levels on the equal source cells. -/
def matchingInfimumThreeLevelProbability (θ : ℝ) : ℝ :=
  if θ < 1 / 3 then 0 else if θ < 2 / 3 then 1 / 2 else 1

theorem matchingInfimumThreeLevelProbability_nonneg (θ : ℝ) :
    0 ≤ matchingInfimumThreeLevelProbability θ := by
  unfold matchingInfimumThreeLevelProbability
  split_ifs <;> norm_num

theorem matchingInfimumThreeLevelProbability_le_one (θ : ℝ) :
    matchingInfimumThreeLevelProbability θ ≤ 1 := by
  unfold matchingInfimumThreeLevelProbability
  split_ifs <;> norm_num

/-- The actual Bernoulli law, not a finite cell-infimum approximation. -/
def matchingInfimumThreeLevelModel : FiniteRatingLDPModel ℝ Bool :=
  realBinaryRatingLDPModel matchingInfimumThreeLevelProbability
    matchingInfimumThreeLevelProbability_nonneg
    matchingInfimumThreeLevelProbability_le_one

/-- Source floor-count complement error at the two actual qualities. -/
def matchingInfimumThreeLevelError (k : ℕ) (q : ℝ × ℝ) : ℝ :=
  twoSampleFloorPkComplementErrorProb matchingInfimumThreeLevelModel
    matchingInfimumJump q.2 q.1 k

/-- Pair laws depend only on the two probabilities and the two matching rates. -/
theorem matchingInfimumThreeLevelError_congr (k : ℕ) (q r : ℝ × ℝ)
    (hprobLo : matchingInfimumThreeLevelProbability q.1 =
      matchingInfimumThreeLevelProbability r.1)
    (hprobHi : matchingInfimumThreeLevelProbability q.2 =
      matchingInfimumThreeLevelProbability r.2)
    (hrateLo : matchingInfimumJump q.1 = matchingInfimumJump r.1)
    (hrateHi : matchingInfimumJump q.2 = matchingInfimumJump r.2) :
    matchingInfimumThreeLevelError k q = matchingInfimumThreeLevelError k r := by
  unfold matchingInfimumThreeLevelError twoSampleFloorPkComplementErrorProb
  simp only [floorSampleCount]
  simp_rw [hrateLo, hrateHi]
  simp only [twoSamplePkComplementErrorProb,
    twoSampleScoreGapStrictLeftProb, twoSampleScoreGapTieProb,
    twoSampleRatingLaw, matchingInfimumThreeLevelModel, realBinaryRatingLDPModel,
    twoSampleScoreGapSum, hprobLo, hprobHi]
  rfl

private theorem matchingInfimumThreeLevelError_on_first_middle
    (k : ℕ) (q : ℝ × ℝ)
    (hq : q ∈ Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3)) :
    matchingInfimumThreeLevelError k q =
      matchingInfimumThreeLevelError k (1 / 6, 1 / 2) := by
  apply matchingInfimumThreeLevelError_congr
  · norm_num [matchingInfimumThreeLevelProbability, hq.1.2]
  · norm_num [matchingInfimumThreeLevelProbability, not_lt.mpr hq.2.1.le, hq.2.2]
  · norm_num [matchingInfimumJump, hq.1.2.le]
  · norm_num [matchingInfimumJump, not_le.mpr hq.2.1]

private theorem matchingInfimumThreeLevelError_on_first_last
    (k : ℕ) (q : ℝ × ℝ)
    (hq : q ∈ Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1) :
    matchingInfimumThreeLevelError k q =
      matchingInfimumThreeLevelError k (1 / 6, 5 / 6) := by
  have hhi : (1 / 3 : ℝ) < q.2 := by linarith [hq.2.1]
  apply matchingInfimumThreeLevelError_congr
  · norm_num [matchingInfimumThreeLevelProbability, hq.1.2]
  · norm_num [matchingInfimumThreeLevelProbability, not_lt.mpr hhi.le,
      not_lt.mpr hq.2.1.le]
  · norm_num [matchingInfimumJump, hq.1.2.le]
  · norm_num [matchingInfimumJump, not_le.mpr hhi]

private theorem matchingInfimumThreeLevelError_on_middle_last
    (k : ℕ) (q : ℝ × ℝ)
    (hq : q ∈ Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1) :
    matchingInfimumThreeLevelError k q =
      matchingInfimumThreeLevelError k (1 / 2, 5 / 6) := by
  have hhi : (1 / 3 : ℝ) < q.2 := by linarith [hq.2.1]
  apply matchingInfimumThreeLevelError_congr
  · norm_num [matchingInfimumThreeLevelProbability, not_lt.mpr hq.1.1.le, hq.1.2]
  · norm_num [matchingInfimumThreeLevelProbability, not_lt.mpr hhi.le,
      not_lt.mpr hq.2.1.le]
  · norm_num [matchingInfimumJump, not_le.mpr hq.1.1]
  · norm_num [matchingInfimumJump, not_le.mpr hhi]

/-- The three cross-bin rectangles, with the normalized constant weight `2`.
Their boundary lines are Lebesgue null. The integrand uses the actual
quality-dependent matching count and Bernoulli law on each rectangle. -/
def matchingInfimumCrossBinRawError (k : ℕ) : ℝ :=
  (∫ q in Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3),
    2 * matchingInfimumThreeLevelError k q ∂(volume.prod volume)) +
  (∫ q in Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1,
    2 * matchingInfimumThreeLevelError k q ∂(volume.prod volume)) +
  (∫ q in Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1,
    2 * matchingInfimumThreeLevelError k q ∂(volume.prod volume))

theorem matchingInfimumCrossBinRawError_eq_pair_sum (k : ℕ) :
    matchingInfimumCrossBinRawError k =
      (2 / 9 : ℝ) * matchingInfimumThreeLevelError k (1 / 6, 1 / 2) +
      (2 / 9 : ℝ) * matchingInfimumThreeLevelError k (1 / 6, 5 / 6) +
      (2 / 9 : ℝ) * matchingInfimumThreeLevelError k (1 / 2, 5 / 6) := by
  have hfirst :
      (∫ q in Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3),
        2 * matchingInfimumThreeLevelError k q ∂(volume.prod volume)) =
        (2 / 9 : ℝ) * matchingInfimumThreeLevelError k (1 / 6, 1 / 2) := by
    calc
      _ = ∫ _q in Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3),
          2 * matchingInfimumThreeLevelError k (1 / 6, 1 / 2)
            ∂(volume.prod volume) := by
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        intro q hq
        exact congrArg (2 * ·) (matchingInfimumThreeLevelError_on_first_middle k q hq)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        norm_num [measureReal_prod_prod]
        ring
  have houter :
      (∫ q in Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1,
        2 * matchingInfimumThreeLevelError k q ∂(volume.prod volume)) =
        (2 / 9 : ℝ) * matchingInfimumThreeLevelError k (1 / 6, 5 / 6) := by
    calc
      _ = ∫ _q in Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1,
          2 * matchingInfimumThreeLevelError k (1 / 6, 5 / 6)
            ∂(volume.prod volume) := by
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        intro q hq
        exact congrArg (2 * ·) (matchingInfimumThreeLevelError_on_first_last k q hq)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        norm_num [measureReal_prod_prod]
        ring
  have hlast :
      (∫ q in Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1,
        2 * matchingInfimumThreeLevelError k q ∂(volume.prod volume)) =
        (2 / 9 : ℝ) * matchingInfimumThreeLevelError k (1 / 2, 5 / 6) := by
    calc
      _ = ∫ _q in Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1,
          2 * matchingInfimumThreeLevelError k (1 / 2, 5 / 6)
            ∂(volume.prod volume) := by
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        intro q hq
        exact congrArg (2 * ·) (matchingInfimumThreeLevelError_on_middle_last k q hq)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        norm_num [measureReal_prod_prod]
        ring
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hfirst houter) hlast

private theorem matchingInfimum_half_log :
    -Real.log (1 / 2 : ℝ) = Real.log 2 := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

/-- The first-middle actual-quality error has the essential matching rate. -/
theorem matchingInfimumThreeLevelError_first_middle_rate :
    ExponentialRateCertificate
      (fun k => matchingInfimumThreeLevelError k (1 / 6, 1 / 2))
      ((3 / 4 : ℝ) * Real.log 2) := by
  have C := binaryRatingModel_floorScoreGapLeftTail_exponentialRateCertificate_of_low_success_zero
    matchingInfimumThreeLevelProbability matchingInfimumThreeLevelProbability_nonneg
    matchingInfimumThreeLevelProbability_le_one matchingInfimumJump
    (1 / 2 : ℝ) (1 / 6 : ℝ)
    (by norm_num [matchingInfimumJump])
    (by norm_num [matchingInfimumThreeLevelProbability])
    (by norm_num [matchingInfimumThreeLevelProbability])
    (by norm_num [matchingInfimumThreeLevelProbability])
  have heq : matchingInfimumJump (1 / 2) *
      (-Real.log (1 - matchingInfimumThreeLevelProbability (1 / 2))) =
        (3 / 4 : ℝ) * Real.log 2 := by
    norm_num [matchingInfimumJump, matchingInfimumThreeLevelProbability]
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      linarith [matchingInfimum_half_log]
    rw [hlog]
    ring
  rw [heq] at C
  simpa only [matchingInfimumThreeLevelError, matchingInfimumThreeLevelModel,
    binaryRatingModel] using
      twoSampleFloorPkComplementError_exponentialRateCertificate_of_leftTail
        _ matchingInfimumJump (1 / 2 : ℝ) (1 / 6 : ℝ) C

/-- The middle-last actual-quality error has the same essential matching rate. -/
theorem matchingInfimumThreeLevelError_middle_last_rate :
    ExponentialRateCertificate
      (fun k => matchingInfimumThreeLevelError k (1 / 2, 5 / 6))
      ((3 / 4 : ℝ) * Real.log 2) := by
  have C := binaryRatingModel_floorScoreGapLeftTail_exponentialRateCertificate_of_high_success_one
    matchingInfimumThreeLevelProbability matchingInfimumThreeLevelProbability_nonneg
    matchingInfimumThreeLevelProbability_le_one matchingInfimumJump
    (5 / 6 : ℝ) (1 / 2 : ℝ)
    (by norm_num [matchingInfimumJump]) (by norm_num [matchingInfimumJump])
    (by norm_num [matchingInfimumThreeLevelProbability])
    (by norm_num [matchingInfimumThreeLevelProbability])
    (by norm_num [matchingInfimumThreeLevelProbability])
  have heq : matchingInfimumJump (1 / 2) *
      (-Real.log (matchingInfimumThreeLevelProbability (1 / 2))) =
        (3 / 4 : ℝ) * Real.log 2 := by
    norm_num [matchingInfimumJump, matchingInfimumThreeLevelProbability]
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      linarith [matchingInfimum_half_log]
    rw [hlog]
    ring
  rw [heq] at C
  simpa only [matchingInfimumThreeLevelError, matchingInfimumThreeLevelModel,
    binaryRatingModel] using
      twoSampleFloorPkComplementError_exponentialRateCertificate_of_leftTail
        _ matchingInfimumJump (5 / 6 : ℝ) (1 / 2 : ℝ) C

/-- After four periods, deterministic endpoint populations make no cross-bin error. -/
theorem matchingInfimumThreeLevelError_first_last_zero (k : ℕ) (hk : 4 ≤ k) :
    matchingInfimumThreeLevelError k (1 / 6, 5 / 6) = 0 := by
  have hkreal : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hnHi : 0 < floorSampleCount matchingInfimumJump (5 / 6 : ℝ) k := by
    apply Nat.floor_pos.mpr
    norm_num [matchingInfimumJump]
    nlinarith
  have hnLo : 0 < floorSampleCount matchingInfimumJump (1 / 6 : ℝ) k := by
    apply Nat.floor_pos.mpr
    norm_num [matchingInfimumJump]
    nlinarith
  have h := realBinaryRatingLDPModel_twoSamplePkObjectiveProb_eq_one_of_one_zero
    matchingInfimumThreeLevelProbability matchingInfimumThreeLevelProbability_nonneg
    matchingInfimumThreeLevelProbability_le_one
    (5 / 6 : ℝ) (1 / 6 : ℝ)
    (by norm_num [matchingInfimumThreeLevelProbability])
    (by norm_num [matchingInfimumThreeLevelProbability])
    (floorSampleCount matchingInfimumJump (5 / 6 : ℝ) k)
    (floorSampleCount matchingInfimumJump (1 / 6 : ℝ) k) hnHi hnLo
  unfold matchingInfimumThreeLevelError
  rw [twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb]
  change 1 - twoSamplePkObjectiveProb
    (realBinaryRatingLDPModel matchingInfimumThreeLevelProbability
      matchingInfimumThreeLevelProbability_nonneg matchingInfimumThreeLevelProbability_le_one)
    (5 / 6 : ℝ) (1 / 6 : ℝ)
    (floorSampleCount matchingInfimumJump (5 / 6 : ℝ) k)
    (floorSampleCount matchingInfimumJump (1 / 6 : ℝ) k) _ _ = 0
  rw [h]
  norm_num

/-- The three source cross-bin rectangle integrals have exact rate `3/4 log 2`. -/
theorem matchingInfimumCrossBinRawError_rate :
    HasExponentialRate matchingInfimumCrossBinRawError ((3 / 4 : ℝ) * Real.log 2) := by
  let p : Fin 3 → ℕ → ℝ := fun i k =>
    if i = 0 then matchingInfimumThreeLevelError k (1 / 6, 1 / 2)
    else if i = 1 then matchingInfimumThreeLevelError k (1 / 6, 5 / 6)
    else matchingInfimumThreeLevelError k (1 / 2, 5 / 6)
  have hcase : ∀ i : Fin 3,
      (∃ r : ℝ, (3 / 4 : ℝ) * Real.log 2 ≤ r ∧ ExponentialRateCertificate (p i) r) ∨
      (∀ᶠ k : ℕ in Filter.atTop, p i k = 0) := by
    intro i
    fin_cases i
    · exact Or.inl ⟨_, le_rfl, by simpa [p] using matchingInfimumThreeLevelError_first_middle_rate⟩
    · right
      filter_upwards [Filter.eventually_ge_atTop 4] with k hk
      simpa [p] using matchingInfimumThreeLevelError_first_last_zero k hk
    · exact Or.inl ⟨_, le_rfl, by simpa [p] using matchingInfimumThreeLevelError_middle_last_rate⟩
  have hrate := finite_weighted_sum_hasExponentialRate_of_min_component_cert_or_eventually_zero
    (p := p) (weight := fun _ => (2 / 9 : ℝ)) (by intro i; norm_num)
    (0 : Fin 3) (by norm_num)
    (by simpa [p] using matchingInfimumThreeLevelError_first_middle_rate) hcase
  apply HasExponentialRate.congr_of_forall ?_ hrate
  intro k
  rw [matchingInfimumCrossBinRawError_eq_pair_sum]
  simp [p, Fin.sum_univ_succ, add_assoc]

/-- The three displayed endpoint-normalized levels. -/
def matchingInfimumThreeLevels : Fin (1 + 2) → ℝ :=
  fun i => (i.val : ℝ) / 2

/-- Ordinary source-cell infima, including each lower cutpoint. -/
def matchingInfimumThreeCellRates : Fin (1 + 2) → ℝ :=
  fun i => matchingInfimumJump ((i.val : ℝ) / 3)

theorem matchingInfimumThreeLevels_endpoint_vector :
    BinaryEndpointLevelVector matchingInfimumThreeLevels := by
  refine ⟨by norm_num [matchingInfimumThreeLevels, firstLevelIndex],
    by norm_num [matchingInfimumThreeLevels, lastLevelIndex], ?_⟩
  intro i
  fin_cases i <;> norm_num [matchingInfimumThreeLevels, adjacentLowIndex, adjacentHighIndex]

/-- These rates really are the infima used by the source finite-vector adapter. -/
theorem matchingInfimumThreeCellRates_eq_sourceCellMatchingRate :
    matchingInfimumThreeCellRates =
      sourceCellMatchingRate (fun n : ℕ => (n : ℝ) / 3) matchingInfimumJump := by
  funext i
  symm
  rw [sourceCellMatchingRate_eq_lower_cutpoint]
  · rfl
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) (by norm_num)
  · exact matchingInfimumJump_monotone.monotoneOn _

/-- The ordinary-infimum adjacent formula predicts `1/4 log 2`. -/
theorem matchingInfimumThreeCellRates_adjacent_formula :
    binaryEndpointAwareAdjacentRateObjective matchingInfimumThreeLevels
      matchingInfimumThreeCellRates = (1 / 4 : ℝ) * Real.log 2 := by
  unfold binaryEndpointAwareAdjacentRateObjective
  apply AppliedModelingLib.finiteMin_eq_of_forall
  intro i
  fin_cases i <;>
    norm_num [binaryEndpointAwareAdjacentRate, matchingInfimumThreeLevels,
      matchingInfimumThreeCellRates, matchingInfimumJump, adjacentHighIndex,
      adjacentLowIndex]
  all_goals
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      linarith [matchingInfimum_half_log]
    rw [hlog]
    ring

/-- The actual-quality cross-bin rectangle rate cannot equal the ordinary-cell formula. -/
theorem matchingInfimumCrossBinRawError_not_ordinary_cell_rate :
    ¬ HasExponentialRate matchingInfimumCrossBinRawError
      (binaryEndpointAwareAdjacentRateObjective matchingInfimumThreeLevels
        matchingInfimumThreeCellRates) := by
  rw [matchingInfimumThreeCellRates_adjacent_formula]
  intro h
  have heq := matchingInfimumCrossBinRawError_rate.unique h
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  nlinarith

private def matchingInfimumBoundaryFree : Set ℝ :=
  {θ | θ ≠ 0 ∧ θ ≠ 1 / 3 ∧ θ ≠ 2 / 3 ∧ θ ≠ 1}

private theorem measurableSet_matchingInfimumBoundaryFree :
    MeasurableSet matchingInfimumBoundaryFree := by
  exact (measurableSet_singleton (0 : ℝ)).compl.inter
    ((measurableSet_singleton (1 / 3 : ℝ)).compl.inter
      ((measurableSet_singleton (2 / 3 : ℝ)).compl.inter
        (measurableSet_singleton (1 : ℝ)).compl))

private theorem matchingInfimumBoundaryFree_ae :
    ∀ᵐ θ ∂volume, θ ∈ matchingInfimumBoundaryFree := by
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 / 3 : ℝ),
    volume.ae_ne (2 / 3 : ℝ), volume.ae_ne (1 : ℝ)] with θ h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-- All ordered quality pairs assigned different bins, including source endpoints. -/
def matchingInfimumCrossBinDomain : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 < q.2 ∧
    matchingInfimumThreeLevelProbability q.1 ≠ matchingInfimumThreeLevelProbability q.2}

private theorem matchingInfimumCrossBinDomain_iff_open_rectangles (q : ℝ × ℝ)
    (hq : q ∈ matchingInfimumBoundaryFree ×ˢ matchingInfimumBoundaryFree) :
    q ∈ matchingInfimumCrossBinDomain ↔
      q ∈ (Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3)) ∪
        (Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1) ∪
        (Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1) := by
  rcases hq with ⟨⟨hl0, hl1, hl2, hl3⟩, ⟨hh0, hh1, hh2, hh3⟩⟩
  constructor
  · rintro ⟨hlo, hhi, hord, hneq⟩
    have hlo0 : 0 < q.1 := lt_of_le_of_ne hlo.1 (Ne.symm hl0)
    have hhi1 : q.2 < 1 := lt_of_le_of_ne hhi.2 hh3
    by_cases hlo_first : q.1 < 1 / 3
    · by_cases hhi_first : q.2 < 1 / 3
      · exact False.elim (hneq (by simp only [matchingInfimumThreeLevelProbability,
          if_pos hlo_first, if_pos hhi_first]))
      · have hhi_gt : (1 / 3 : ℝ) < q.2 :=
          lt_of_le_of_ne (not_lt.mp hhi_first) (Ne.symm hh1)
        by_cases hhi_middle : q.2 < 2 / 3
        · exact Or.inl (Or.inl ⟨⟨hlo0, hlo_first⟩, ⟨hhi_gt, hhi_middle⟩⟩)
        · have hhi_top : (2 / 3 : ℝ) < q.2 :=
            lt_of_le_of_ne (not_lt.mp hhi_middle) (Ne.symm hh2)
          exact Or.inl (Or.inr ⟨⟨hlo0, hlo_first⟩, ⟨hhi_top, hhi1⟩⟩)
    · have hlo_gt : (1 / 3 : ℝ) < q.1 :=
        lt_of_le_of_ne (not_lt.mp hlo_first) (Ne.symm hl1)
      have hhi_first : ¬ q.2 < 1 / 3 := not_lt.mpr (hlo_gt.le.trans hord.le)
      by_cases hlo_middle : q.1 < 2 / 3
      · by_cases hhi_middle : q.2 < 2 / 3
        · exact False.elim (hneq (by simp only [matchingInfimumThreeLevelProbability,
            if_neg hlo_first, if_neg hhi_first, if_pos hlo_middle, if_pos hhi_middle]))
        · have hhi_top : (2 / 3 : ℝ) < q.2 :=
            lt_of_le_of_ne (not_lt.mp hhi_middle) (Ne.symm hh2)
          exact Or.inr ⟨⟨hlo_gt, hlo_middle⟩, ⟨hhi_top, hhi1⟩⟩
      · have hhi_middle : ¬ q.2 < 2 / 3 := not_lt.mpr ((not_lt.mp hlo_middle).trans hord.le)
        exact False.elim (hneq (by simp only [matchingInfimumThreeLevelProbability,
          if_neg hlo_first, if_neg hhi_first, if_neg hlo_middle, if_neg hhi_middle]))
  · rintro ((h | h) | h)
    · have hlo2 : q.1 < (2 / 3 : ℝ) := by linarith [h.1.2]
      have hhi0 : 0 < q.2 := by linarith [h.2.1]
      have hhi1 : q.2 < (1 : ℝ) := by linarith [h.2.2]
      refine ⟨⟨h.1.1.le, by linarith [hlo2]⟩, ⟨hhi0.le, hhi1.le⟩,
        h.1.2.trans h.2.1, ?_⟩
      norm_num [matchingInfimumThreeLevelProbability, h.1.2, not_lt.mpr h.2.1.le, h.2.2]
    · have hhi_first : ¬ q.2 < (1 / 3 : ℝ) := by linarith [h.2.1]
      refine ⟨⟨h.1.1.le, by linarith [h.1.2]⟩,
        ⟨by linarith [h.2.1], h.2.2.le⟩, by linarith [h.1.2, h.2.1], ?_⟩
      norm_num [matchingInfimumThreeLevelProbability, h.1.2, hhi_first, not_lt.mpr h.2.1.le]
    · have hhi_first : ¬ q.2 < (1 / 3 : ℝ) := by linarith [h.2.1]
      refine ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
        ⟨by linarith [h.2.1], h.2.2.le⟩, h.1.2.trans h.2.1, ?_⟩
      norm_num [matchingInfimumThreeLevelProbability, not_lt.mpr h.1.1.le,
        h.1.2, hhi_first, not_lt.mpr h.2.1.le]

private theorem matchingInfimumCrossBinDomain_ae_open_rectangles :
    matchingInfimumCrossBinDomain =ᵐ[volume.prod volume]
      ((Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3)) ∪
        (Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1) ∪
        (Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1) : Set (ℝ × ℝ)) := by
  have hprod : ∀ᵐ q ∂volume.prod volume,
      q ∈ matchingInfimumBoundaryFree ×ˢ matchingInfimumBoundaryFree := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_matchingInfimumBoundaryFree.prod
        measurableSet_matchingInfimumBoundaryFree)).mpr
    filter_upwards [matchingInfimumBoundaryFree_ae] with x hx
    filter_upwards [matchingInfimumBoundaryFree_ae] with y hy
    exact ⟨hx, hy⟩
  filter_upwards [hprod] with q hq
  exact propext (matchingInfimumCrossBinDomain_iff_open_rectangles q hq)

/-- The literal clarified cross-bin error, over the full source-quality domain. -/
def matchingInfimumSourceCrossBinError (k : ℕ) : ℝ :=
  ∫ q in matchingInfimumCrossBinDomain,
    2 * matchingInfimumThreeLevelError k q ∂(volume.prod volume)

/-- Null cutpoint lines have no effect on the actual cross-bin integral. -/
theorem matchingInfimumSourceCrossBinError_eq_rectangles (k : ℕ) :
    matchingInfimumSourceCrossBinError k = matchingInfimumCrossBinRawError k := by
  let A := Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3)
  let B := Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1
  let C := Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Ioo (2 / 3 : ℝ) 1
  let f : ℝ × ℝ → ℝ := fun q => 2 * matchingInfimumThreeLevelError k q
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hC : MeasurableSet C := measurableSet_Ioo.prod measurableSet_Ioo
  have hiA : IntegrableOn f A (volume.prod volume) := by
    have hi : IntegrableOn (fun _q => 2 * matchingInfimumThreeLevelError k (1 / 6, 1 / 2))
        A (volume.prod volume) :=
      integrableOn_const (by dsimp [A]; rw [Measure.prod_prod]; norm_num; finiteness)
    apply hi.congr
    exact ae_restrict_of_forall_mem hA fun q hq =>
      (congrArg (2 * ·) (matchingInfimumThreeLevelError_on_first_middle k q hq)).symm
  have hiB : IntegrableOn f B (volume.prod volume) := by
    have hi : IntegrableOn (fun _q => 2 * matchingInfimumThreeLevelError k (1 / 6, 5 / 6))
        B (volume.prod volume) :=
      integrableOn_const (by dsimp [B]; rw [Measure.prod_prod]; norm_num; finiteness)
    apply hi.congr
    exact ae_restrict_of_forall_mem hB fun q hq =>
      (congrArg (2 * ·) (matchingInfimumThreeLevelError_on_first_last k q hq)).symm
  have hiC : IntegrableOn f C (volume.prod volume) := by
    have hi : IntegrableOn (fun _q => 2 * matchingInfimumThreeLevelError k (1 / 2, 5 / 6))
        C (volume.prod volume) :=
      integrableOn_const (by dsimp [C]; rw [Measure.prod_prod]; norm_num; finiteness)
    apply hi.congr
    exact ae_restrict_of_forall_mem hC fun q hq =>
      (congrArg (2 * ·) (matchingInfimumThreeLevelError_on_middle_last k q hq)).symm
  have hAB : Disjoint A B := disjoint_left.mpr fun q ha hb => lt_asymm ha.2.2 hb.2.1
  have hAC : Disjoint A C := disjoint_left.mpr fun q ha hc => lt_asymm ha.1.2 hc.1.1
  have hBC : Disjoint B C := disjoint_left.mpr fun q hb hc => lt_asymm hb.1.2 hc.1.1
  unfold matchingInfimumSourceCrossBinError
  rw [setIntegral_congr_set matchingInfimumCrossBinDomain_ae_open_rectangles]
  change (∫ q in (A ∪ B) ∪ C, f q ∂(volume.prod volume)) = _
  rw [setIntegral_union (hAC.union_left hBC) hC (hiA.union hiB) hiC,
    setIntegral_union hAB hB hiA hiB]
  rfl

theorem matchingInfimumSourceCrossBinError_rate :
    HasExponentialRate matchingInfimumSourceCrossBinError ((3 / 4 : ℝ) * Real.log 2) :=
  HasExponentialRate.congr_of_forall
    (fun k => (matchingInfimumSourceCrossBinError_eq_rectangles k).symm)
    matchingInfimumCrossBinRawError_rate

theorem matchingInfimumSourceCrossBinError_not_ordinary_cell_rate :
    ¬ HasExponentialRate matchingInfimumSourceCrossBinError
      (binaryEndpointAwareAdjacentRateObjective matchingInfimumThreeLevels
        matchingInfimumThreeCellRates) := by
  intro h
  apply matchingInfimumCrossBinRawError_not_ordinary_cell_rate
  exact HasExponentialRate.congr_of_forall matchingInfimumSourceCrossBinError_eq_rectangles h

theorem matchingInfimumThreeLevelProbability_measurable :
    Measurable matchingInfimumThreeLevelProbability := by
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem matchingInfimumCrossBinDomain_measure_ne_top :
    (volume.prod volume) matchingInfimumCrossBinDomain ≠ ∞ := by
  apply measure_ne_top_of_subset
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  · intro q hq
    exact ⟨hq.1, hq.2.1⟩
  · rw [Measure.prod_prod]
    norm_num

private theorem matchingInfimumSourceCrossBinError_integrable (k : ℕ) :
    IntegrableOn (fun q => 2 * matchingInfimumThreeLevelError k q)
      matchingInfimumCrossBinDomain (volume.prod volume) := by
  apply integrable_weight_mul_kernel_of_integrable_weight_of_ae_kernel_between_zero_const
    ((volume.prod volume).restrict matchingInfimumCrossBinDomain)
    (weight := fun _ => (2 : ℝ)) (kernel := matchingInfimumThreeLevelError)
    (K := 2)
  · exact integrableOn_const matchingInfimumCrossBinDomain_measure_ne_top
  · intro n
    have hm := realBinaryRatingLDPModel_twoSampleFloorPkComplementErrorProb_measurable
      matchingInfimumThreeLevelProbability matchingInfimumJump
      matchingInfimumThreeLevelProbability_nonneg matchingInfimumThreeLevelProbability_le_one
      matchingInfimumThreeLevelProbability_measurable matchingInfimumJump_monotone.measurable n
    exact (hm.comp measurable_swap).aestronglyMeasurable
  · intro n
    filter_upwards with q
    exact ⟨twoSampleFloorPkComplementErrorProb_nonneg _ _ _ _ _,
      twoSampleFloorPkComplementErrorProb_le_two _ _ _ _ _⟩

/-- Fixed primitive rating/sampling law in the finite clarified source objective. -/
def matchingInfimumSourceCrossBinFiniteValue (k : ℕ) : ℝ :=
  ∫ q in matchingInfimumCrossBinDomain,
    2 * twoSampleFloorPkObjectiveProb matchingInfimumThreeLevelModel
      matchingInfimumJump q.2 q.1 k ∂(volume.prod volume)

/-- Population value on the same cross-bin comparison domain. -/
def matchingInfimumSourceCrossBinLimitingValue : ℝ :=
  ∫ _q in matchingInfimumCrossBinDomain, (2 : ℝ) ∂(volume.prod volume)

/-- The finite/limiting source gap is the actual-quality error integral. -/
theorem matchingInfimumSourceCrossBin_gap_eq_error (k : ℕ) :
    matchingInfimumSourceCrossBinLimitingValue - matchingInfimumSourceCrossBinFiniteValue k =
      matchingInfimumSourceCrossBinError k := by
  have hc : IntegrableOn (fun _q : ℝ × ℝ => (2 : ℝ))
      matchingInfimumCrossBinDomain (volume.prod volume) :=
    integrableOn_const matchingInfimumCrossBinDomain_measure_ne_top
  have he := matchingInfimumSourceCrossBinError_integrable k
  have hp : IntegrableOn
      (fun q => 2 * twoSampleFloorPkObjectiveProb matchingInfimumThreeLevelModel
        matchingInfimumJump q.2 q.1 k)
      matchingInfimumCrossBinDomain (volume.prod volume) := by
    apply (hc.sub he).congr
    filter_upwards with q
    dsimp
    rw [matchingInfimumThreeLevelError,
      twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb]
    ring
  unfold matchingInfimumSourceCrossBinLimitingValue matchingInfimumSourceCrossBinFiniteValue
    matchingInfimumSourceCrossBinError
  rw [← integral_sub hc hp]
  apply integral_congr_ae
  filter_upwards with q
  rw [matchingInfimumThreeLevelError,
    twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb]
  ring

/-- The complete fixed-model source cross-bin gap has the essential-cell rate. -/
theorem matchingInfimumSourceCrossBin_gap_rate :
    HasExponentialRate
      (fun k => matchingInfimumSourceCrossBinLimitingValue - matchingInfimumSourceCrossBinFiniteValue k)
      ((3 / 4 : ℝ) * Real.log 2) :=
  HasExponentialRate.congr_of_forall
    (fun k => (matchingInfimumSourceCrossBin_gap_eq_error k).symm)
    matchingInfimumSourceCrossBinError_rate

theorem matchingInfimumSourceCrossBin_gap_not_ordinary_cell_rate :
    ¬ HasExponentialRate
      (fun k => matchingInfimumSourceCrossBinLimitingValue - matchingInfimumSourceCrossBinFiniteValue k)
      (binaryEndpointAwareAdjacentRateObjective matchingInfimumThreeLevels
        matchingInfimumThreeCellRates) := by
  intro h
  apply matchingInfimumSourceCrossBinError_not_ordinary_cell_rate
  exact HasExponentialRate.congr_of_forall matchingInfimumSourceCrossBin_gap_eq_error h

/-- The full unit-square ordered quality domain in the source normalization. -/
def matchingInfimumOrderedQualityDomain : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 < q.2}

/-- Constant weight `2` obeys the paper's normalization on all strict quality pairs. -/
theorem matchingInfimumSourceWeight_normalized :
    (∫ _q in matchingInfimumOrderedQualityDomain, (2 : ℝ) ∂(volume.prod volume)) = 1 := by
  have hpairU : ∀ᵐ q ∂volume.prod volume,
      q ∈ (univ : Set ℝ) ×ˢ matchingInfimumBoundaryFree := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      ((MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod
        measurableSet_matchingInfimumBoundaryFree)).mpr
    filter_upwards with x
    filter_upwards [matchingInfimumBoundaryFree_ae] with y hy
    exact ⟨mem_univ _, hy⟩
  have heq : matchingInfimumOrderedQualityDomain =ᵐ[volume.prod volume]
      regionBetween (fun x : ℝ => x) (fun _ => (1 : ℝ)) (Icc (0 : ℝ) 1) := by
    filter_upwards [hpairU] with q hq
    apply propext
    constructor
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨hx, hxy, lt_of_le_of_ne hy.2 hq.2.2.2.2⟩
    · rintro ⟨hx, hxy, hy⟩
      exact ⟨hx, ⟨hx.1.trans hxy.le, hy.le⟩, hxy⟩
  have hvol := volume_regionBetween_eq_integral
    (μ := volume) (f := fun x : ℝ => x) (g := fun _ => (1 : ℝ))
    (s := Icc (0 : ℝ) 1)
    (continuous_id.integrableOn_Icc) (integrableOn_const (by norm_num))
    measurableSet_Icc (fun x hx => hx.2)
  have harea : (∫ x in Icc (0 : ℝ) 1, (1 - x)) = (1 / 2 : ℝ) := by
    have hc : IntegrableOn (fun _x : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) volume :=
      integrableOn_const (by norm_num)
    have hid : IntegrableOn (fun x : ℝ => x) (Icc (0 : ℝ) 1) volume :=
      continuous_id.integrableOn_Icc
    rw [integral_sub hc hid]
    rw [setIntegral_const, smul_eq_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
    norm_num [Measure.real]
  rw [setIntegral_const, smul_eq_mul, Measure.real, measure_congr heq, hvol]
  change (ENNReal.ofReal (∫ x in Icc (0 : ℝ) 1, 1 - x)).toReal * 2 = 1
  rw [harea]
  norm_num

/-- Positivity is inherited from the first-middle Bernoulli comparison. -/
theorem matchingInfimumSourceCrossBinError_certificate :
    ExponentialRateCertificate matchingInfimumSourceCrossBinError
      ((3 / 4 : ℝ) * Real.log 2) := by
  refine ⟨?_, matchingInfimumSourceCrossBinError_rate⟩
  filter_upwards [matchingInfimumThreeLevelError_first_middle_rate.eventually_pos] with k hk
  rw [matchingInfimumSourceCrossBinError_eq_rectangles,
    matchingInfimumCrossBinRawError_eq_pair_sum]
  have houter : 0 ≤ matchingInfimumThreeLevelError k (1 / 6, 5 / 6) :=
    twoSampleFloorPkComplementErrorProb_nonneg _ _ _ _ _
  have hlast : 0 ≤ matchingInfimumThreeLevelError k (1 / 2, 5 / 6) :=
    twoSampleFloorPkComplementErrorProb_nonneg _ _ _ _ _
  nlinarith

/-- The population value is genuinely the limit of the fixed-law finite objective. -/
theorem matchingInfimumSourceCrossBinFiniteValue_tendsto :
    Filter.Tendsto matchingInfimumSourceCrossBinFiniteValue Filter.atTop
      (nhds matchingInfimumSourceCrossBinLimitingValue) := by
  have hpos : 0 < (3 / 4 : ℝ) * Real.log 2 :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hzero := matchingInfimumSourceCrossBinError_certificate.tendsto_zero_of_pos_rate hpos
  have h := (tendsto_const_nhds (x := matchingInfimumSourceCrossBinLimitingValue)).sub hzero
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards with k
  have heq := matchingInfimumSourceCrossBin_gap_eq_error k
  linarith

/-- Every finite cross-bin objective is below its population limit. -/
theorem matchingInfimumSourceCrossBinFiniteValue_le (k : ℕ) :
    matchingInfimumSourceCrossBinFiniteValue k ≤ matchingInfimumSourceCrossBinLimitingValue := by
  have hnonneg : 0 ≤ matchingInfimumSourceCrossBinError k := by
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards with q
    exact mul_nonneg (by norm_num) (twoSampleFloorPkComplementErrorProb_nonneg _ _ _ _ _)
  have heq := matchingInfimumSourceCrossBin_gap_eq_error k
  linarith

end
end GJ19OptimalBinaryRatingSystems

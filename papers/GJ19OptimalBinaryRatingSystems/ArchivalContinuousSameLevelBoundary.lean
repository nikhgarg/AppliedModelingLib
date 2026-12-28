import GJ19OptimalBinaryRatingSystems.ArchivalSameLevelBoundary

/-!
# A continuous-matching finite same-level boundary

Clipping the affine function `3 theta - 1/2` to `[1/2,1]` gives a continuous
nondecreasing source matching function. At horizon two its floor sample counts
agree with the fixed unequal-count example except at quality `1/2`. The two
null coordinate lines do not change either the archival all-pairs or cross-bin
population integral. The finite discrepancy therefore survives continuity of
matching and does not rely on an ordinary-versus-essential infimum issue.

The rating curve, quality cuts and normalized weight are unchanged. This
module makes no asymptotic-rate or all-pairs convergence claim.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set AppliedModelingLib.Probability

/-- Continuous clipped-affine matching on the actual source qualities. -/
def archivalContinuousSameLevelMatching (θ : ℝ) : ℝ :=
  max (1 / 2) (min 1 (3 * θ - 1 / 2))

theorem archivalContinuousSameLevelMatching_bounds (θ : ℝ) :
    1 / 2 ≤ archivalContinuousSameLevelMatching θ ∧ archivalContinuousSameLevelMatching θ ≤ 1 := by
  refine ⟨le_max_left _ _, ?_⟩
  exact max_le (by norm_num) (min_le_left _ _)

theorem archivalContinuousSameLevelMatching_monotone : Monotone archivalContinuousSameLevelMatching := by
  have haffine : Monotone (fun θ : ℝ => 3 * θ - 1 / 2) := by
    intro x y hxy
    linarith
  exact monotone_const.max (monotone_const.min haffine)

theorem archivalContinuousSameLevelMatching_continuous : Continuous archivalContinuousSameLevelMatching := by
  unfold archivalContinuousSameLevelMatching
  fun_prop

theorem archivalContinuousSameLevelMatching_source : SourceMatchingFunction archivalContinuousSameLevelMatching := by
  refine ⟨archivalContinuousSameLevelMatching_monotone.monotoneOn sourceQualityDomain,
    fun θ _ => (archivalContinuousSameLevelMatching_bounds θ).2, 1 / 4, by norm_num, ?_⟩
  intro θ _
  have h := (archivalContinuousSameLevelMatching_bounds θ).1
  linarith

/-- Ordinary closed-cell and essential matching infima agree for this
continuous source matching function, so the finite-law discrepancy is not
an exceptional-cutpoint coefficient phenomenon. -/
theorem archivalContinuousSameLevelMatching_closed_infimum_eq_essential
    {a b : ℝ} (hab : a < b) :
    sInf (archivalContinuousSameLevelMatching '' Icc a b) =
      matchingCellEssentialRate archivalContinuousSameLevelMatching a b := by
  rw [matchingCell_ordinary_infimum_Icc hab
    (archivalContinuousSameLevelMatching_monotone.monotoneOn (Icc a b))]
  exact ((matchingCellEssentialRate_eq_left_iff_right_continuous hab
    (archivalContinuousSameLevelMatching_monotone.monotoneOn (Ico a b))).mpr
    archivalContinuousSameLevelMatching_continuous.continuousAt.continuousWithinAt).symm

theorem archivalContinuousSameLevelMatching_lt_one_of_lt_half {θ : ℝ} (hθ : θ < 1 / 2) :
    archivalContinuousSameLevelMatching θ < 1 := by
  apply max_lt_iff.mpr
  refine ⟨by norm_num, ?_⟩
  exact (min_le_right (1 : ℝ) (3 * θ - 1 / 2)).trans_lt (by linarith)

theorem archivalContinuousSameLevelMatching_eq_one_of_half_le {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    archivalContinuousSameLevelMatching θ = 1 := by
  rw [archivalContinuousSameLevelMatching, min_eq_left (by linarith : 1 ≤ 3 * θ - 1 / 2),
    max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]

/-- Below the halfway quality the actual floor count is one, even while the
matching function changes continuously inside the middle rating bin. -/
theorem archivalContinuousSameLevelMatching_floor_count_below_half {θ : ℝ} (hθ : θ < 1 / 2) :
    floorSampleCount archivalContinuousSameLevelMatching θ 2 = 1 := by
  have hlo := (archivalContinuousSameLevelMatching_bounds θ).1
  have hhi := archivalContinuousSameLevelMatching_lt_one_of_lt_half hθ
  change Nat.floor (2 * archivalContinuousSameLevelMatching θ) = 1
  apply (Nat.floor_eq_iff' (by decide : (1 : ℕ) ≠ 0)).mpr
  constructor <;> norm_num <;> linarith

/-- The old and continuous matching functions have the same actual horizon-two
counts at every quality except the single halfway point. -/
theorem archivalContinuousSameLevelMatching_floor_count_eq_step {θ : ℝ} (hne : θ ≠ 1 / 2) :
    floorSampleCount archivalContinuousSameLevelMatching θ 2 =
      floorSampleCount archivalSameLevelMatching θ 2 := by
  rcases lt_or_gt_of_ne hne with hθ | hθ
  · rw [archivalContinuousSameLevelMatching_floor_count_below_half hθ]
    have hg : archivalSameLevelMatching θ = 1 / 2 := by
      rw [archivalSameLevelMatching, if_pos hθ.le]
    norm_num [floorSampleCount, hg]
  · have hg := archivalContinuousSameLevelMatching_eq_one_of_half_le hθ.le
    have hstep : archivalSameLevelMatching θ = 1 := by
      rw [archivalSameLevelMatching, if_neg (not_le.mpr hθ)]
    norm_num [floorSampleCount, hg, hstep]

/-- Native sampled accuracy in the fixed low-first source coordinates. -/
def archivalContinuousSameLevelAccuracy (k : ℕ) (q : ℝ × ℝ) : ℝ :=
  twoSampleFloorPkObjectiveProb archivalSameLevelModel archivalContinuousSameLevelMatching q.2 q.1 k

/-- Equal floor counts identify the actual independent sample law and score
coefficients, not an assumed probability identity or a resampled proxy. -/
theorem archivalContinuousSameLevelAccuracy_eq_step_at_two (q : ℝ × ℝ)
    (hlo : q.1 ≠ 1 / 2) (hhi : q.2 ≠ 1 / 2) :
    archivalContinuousSameLevelAccuracy 2 q = archivalSameLevelAccuracy 2 q := by
  unfold archivalContinuousSameLevelAccuracy archivalSameLevelAccuracy twoSampleFloorPkObjectiveProb
  rw [archivalContinuousSameLevelMatching_floor_count_eq_step hlo,
    archivalContinuousSameLevelMatching_floor_count_eq_step hhi]

/-- The exceptional low/high coordinate lines are null for the actual product quality measure. -/
theorem archivalContinuousSameLevelAccuracy_ae_step_at_two :
    archivalContinuousSameLevelAccuracy 2 =ᵐ[volume.prod volume] archivalSameLevelAccuracy 2 := by
  have hm : MeasurableSet {θ : ℝ | θ ≠ 1 / 2} :=
    (measurableSet_singleton (1 / 2 : ℝ)).compl
  have hp : ∀ᵐ q ∂volume.prod volume,
      q ∈ ({θ : ℝ | θ ≠ 1 / 2} ×ˢ {θ : ℝ | θ ≠ 1 / 2}) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hm.prod hm)).mpr
    filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with a ha
    filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with b hb
    exact ⟨ha, hb⟩
  filter_upwards [hp] with q hq
  exact archivalContinuousSameLevelAccuracy_eq_step_at_two q hq.1 hq.2

/-- Fixed continuous-matching archival all-pairs objective. -/
def archivalContinuousSameLevelFiniteValue (k : ℕ) : ℝ :=
  ∫ q in matchingInfimumOrderedQualityDomain, 2 * archivalContinuousSameLevelAccuracy k q
    ∂(volume.prod volume)

/-- The same fixed sampled law restricted to the actual cross-bin quality domain. -/
def archivalContinuousSameLevelCrossFiniteValue (k : ℕ) : ℝ :=
  ∫ q in archivalSameLevelCrossDomain, 2 * archivalContinuousSameLevelAccuracy k q
    ∂(volume.prod volume)

theorem archivalContinuousSameLevelFiniteValue_eq_step_at_two :
    archivalContinuousSameLevelFiniteValue 2 = archivalSameLevelFiniteValue 2 := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae archivalContinuousSameLevelAccuracy_ae_step_at_two] with q hq
  exact congrArg (fun x : ℝ => 2 * x) hq

theorem archivalContinuousSameLevelCrossFiniteValue_eq_step_at_two :
    archivalContinuousSameLevelCrossFiniteValue 2 = archivalSameLevelCrossFiniteValue 2 := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae archivalContinuousSameLevelAccuracy_ae_step_at_two] with q hq
  exact congrArg (fun x : ℝ => 2 * x) hq

/-- Continuous source matching still gives the exact positive finite
all-pairs-minus-cross-bin discrepancy at horizon two. -/
theorem archivalContinuousSameLevelFiniteValue_sub_cross_at_two :
    archivalContinuousSameLevelFiniteValue 2 - archivalContinuousSameLevelCrossFiniteValue 2 =
      (1 / 243 : ℝ) := by
  rw [archivalContinuousSameLevelFiniteValue_eq_step_at_two,
    archivalContinuousSameLevelCrossFiniteValue_eq_step_at_two]
  exact archivalSameLevelFiniteValue_sub_cross_at_two

theorem archivalContinuousSameLevelFiniteValue_ne_cross_at_two :
    archivalContinuousSameLevelFiniteValue 2 ≠ archivalContinuousSameLevelCrossFiniteValue 2 := by
  have h := archivalContinuousSameLevelFiniteValue_sub_cross_at_two
  intro heq
  rw [heq, sub_self] at h
  norm_num at h

theorem archivalContinuousSameLevelRectangle_integral :
    (∫ q in archivalSameLevelRectangle, 2 * archivalContinuousSameLevelAccuracy 2 q
      ∂(volume.prod volume)) = (1 / 243 : ℝ) := by
  calc
    _ = ∫ q in archivalSameLevelRectangle, 2 * archivalSameLevelAccuracy 2 q
        ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae archivalContinuousSameLevelAccuracy_ae_step_at_two] with q hq
      exact congrArg (fun x : ℝ => 2 * x) hq
    _ = _ := archivalSameLevelRectangle_integral

end

end GJ19OptimalBinaryRatingSystems

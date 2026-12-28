import Mathlib

namespace GKGMM19IterativeLocalVoting

/-- The one-dimensional utility used for the bounded projected Theorem 3 witness. -/
def theorem3BoundedProjectionUtility (a x : ℝ) : ℝ :=
  -(x - a) ^ 2 * (1 + 5 * x)

/-- Its ordinary derivative, written in factored form. -/
def theorem3BoundedProjectionGradient (a x : ℝ) : ℝ :=
  -(x - a) * (2 + 15 * x - 5 * a)

theorem theorem3BoundedProjectionUtility_hasDerivAt (a x : ℝ) :
    HasDerivAt (theorem3BoundedProjectionUtility a)
      (theorem3BoundedProjectionGradient a x) x := by
  have hleft : HasDerivAt (fun y : ℝ => -(y - a) ^ 2) (-(2 * (x - a))) x := by
    convert (((hasDerivAt_id x).sub_const a).pow 2).neg using 1
    all_goals simp
  have hright : HasDerivAt (fun y : ℝ => 1 + 5 * y) 5 x := by
    convert (hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul 5) using 1
    all_goals ring
  convert hleft.mul hright using 1
  simp [theorem3BoundedProjectionGradient]
  ring

/-- On the feasible interval, the utility has the declared ideal as its unique maximizer. -/
theorem theorem3BoundedProjectionUtility_le_at_ideal
    {a x : ℝ} (hx : 0 ≤ x) :
    theorem3BoundedProjectionUtility a x ≤ theorem3BoundedProjectionUtility a a := by
  have hfactor : 0 ≤ 1 + 5 * x := by linarith
  have hproduct : 0 ≤ (x - a) ^ 2 * (1 + 5 * x) :=
    mul_nonneg (sq_nonneg (x - a)) hfactor
  simp only [theorem3BoundedProjectionUtility]
  nlinarith

theorem theorem3BoundedProjectionUtility_eq_at_ideal (a : ℝ) :
    theorem3BoundedProjectionUtility a a = 0 := by
  simp [theorem3BoundedProjectionUtility]

theorem theorem3BoundedProjectionUtility_eq_at_ideal_iff
    {a x : ℝ} (hx : 0 ≤ x) :
    theorem3BoundedProjectionUtility a x = theorem3BoundedProjectionUtility a a ↔ x = a := by
  constructor
  · intro h
    rw [theorem3BoundedProjectionUtility_eq_at_ideal] at h
    have hproduct : (x - a) ^ 2 * (1 + 5 * x) = 0 := by
      unfold theorem3BoundedProjectionUtility at h
      linarith
    have hfactor : 1 + 5 * x ≠ 0 := by linarith
    have hsquare : (x - a) ^ 2 = 0 := (mul_eq_zero.mp hproduct).resolve_right hfactor
    nlinarith [sq_nonneg (x - a)]
  · intro h
    subst x
    rfl

/-- At zero, the displayed derivative is a source-style subgradient on `[0,1]`. -/
theorem theorem3BoundedProjection_sourceSubgradientAt_zero
    {a y : ℝ} (ha : 3 / 5 ≤ a) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    theorem3BoundedProjectionUtility a y - theorem3BoundedProjectionUtility a 0 ≥
      theorem3BoundedProjectionGradient a 0 * (y - 0) := by
  have hfactor : 0 ≤ 10 * a - 1 - 5 * y := by linarith
  have hnonneg : 0 ≤ y ^ 2 * (10 * a - 1 - 5 * y) :=
    mul_nonneg (sq_nonneg y) hfactor
  have hdomain_slack : 0 ≤ y * (1 - y) :=
    mul_nonneg hy0 (by linarith)
  unfold theorem3BoundedProjectionUtility theorem3BoundedProjectionGradient
  nlinarith [hdomain_slack]

theorem theorem3BoundedProjectionGradient_zero_neg
    {a : ℝ} (ha : 3 / 5 ≤ a) :
    theorem3BoundedProjectionGradient a 0 < 0 := by
  have ha_pos : 0 < a := by linarith
  have hfactor : 2 - 5 * a < 0 := by linarith
  have hgradient : theorem3BoundedProjectionGradient a 0 = a * (2 - 5 * a) := by
    unfold theorem3BoundedProjectionGradient
    ring
  rw [hgradient]
  exact mul_neg_of_pos_of_neg ha_pos hfactor

/-- The zero-safe normalized scalar direction used by Model B. -/
noncomputable def theorem3BoundedProjectionUnitDirection (g : ℝ) : ℝ :=
  if g = 0 then 0 else g / |g|

theorem theorem3BoundedProjectionUnitDirection_eq_neg_one {g : ℝ} (hg : g < 0) :
    theorem3BoundedProjectionUnitDirection g = -1 := by
  unfold theorem3BoundedProjectionUnitDirection
  rw [if_neg (ne_of_lt hg), abs_of_neg hg]
  rw [div_neg, div_self (ne_of_lt hg)]

/-- Euclidean projection onto the one-dimensional source feasible set `[0,1]`. -/
def theorem3BoundedProjectionToUnitInterval (x : ℝ) : ℝ :=
  max 0 (min x 1)

theorem theorem3BoundedProjectionToUnitInterval_neg_of_nonneg
    {r : ℝ} (hr : 0 ≤ r) :
    theorem3BoundedProjectionToUnitInterval (-r) = 0 := by
  unfold theorem3BoundedProjectionToUnitInterval
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]

/-- Every positive-radius Model B update from zero is projected back to zero. -/
theorem theorem3BoundedProjection_projectedModelBStep_zero
    {a r : ℝ} (ha : 3 / 5 ≤ a) (hr : 0 ≤ r) :
    theorem3BoundedProjectionToUnitInterval
      (0 + r * theorem3BoundedProjectionUnitDirection
        (theorem3BoundedProjectionGradient a 0)) = 0 := by
  have hgradient : theorem3BoundedProjectionGradient a 0 < 0 :=
    theorem3BoundedProjectionGradient_zero_neg ha
  rw [theorem3BoundedProjectionUnitDirection_eq_neg_one hgradient]
  simpa using theorem3BoundedProjectionToUnitInterval_neg_of_nonneg hr

end GKGMM19IterativeLocalVoting

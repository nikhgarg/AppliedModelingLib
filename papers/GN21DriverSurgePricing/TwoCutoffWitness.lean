import GN21DriverSurgePricing.DomainBridge
import GN21DriverSurgePricing.Theorem2BothCutoffModel
import GN21DriverSurgePricing.Theorem2ContinuousInstance
import GN21DriverSurgePricing.PositiveTripLawBridge

/-! Continuous two-state witness: exact optimal cutoffs and a calendar bridge. -/
open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open scoped ENNReal BigOperators

namespace GN21DriverSurgePricing.TwoCutoffWitness
theorem witness_time_integrable :
    Integrable (fun x : TripLength => x) theorem2BothStatesContinuousMix := by
  unfold theorem2BothStatesContinuousMix
  exact (integrable_id_theorem2BothStatesContinuousShortUniform.smul_measure
      (by norm_num)).add_measure
    (integrable_id_theorem2BothStatesContinuousLongUniform.smul_measure (by norm_num))

theorem witness_switch_integrable :
    Integrable theorem2BothStatesContinuousSwitch theorem2BothStatesContinuousMix := by
  unfold theorem2BothStatesContinuousMix
  exact (integrable_theorem2BothStatesContinuousSwitch_shortUniform.smul_measure
      (by norm_num)).add_measure
    (integrable_theorem2BothStatesContinuousSwitch_longUniform.smul_measure (by norm_num))





open AppliedModelingLib
open GN21DriverSurgePricing
open scoped BigOperators


/-- Lower q bound at the left edge of the short interval. -/
theorem short_left_switch_gt :
    (39 : ℝ) / 200 < theorem2BothStatesContinuousSwitch ((99 : ℝ) / 100) := by
  have hs := Real.sum_le_exp_of_nonneg (x := (99 : ℝ) / 200) (by norm_num) 5
  have hsum : (100 : ℝ) / 61 <
      ∑ i ∈ Finset.range 5, (((99 : ℝ) / 200) ^ i) / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (100 : ℝ) / 61 < Real.exp ((99 : ℝ) / 200) :=
    lt_of_lt_of_le hsum hs
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 100 / 61) hexp
  have hneg : Real.exp (-(99 : ℝ) / 200) < (61 : ℝ) / 100 := by
    have heq : -(99 : ℝ) / 200 = -((99 : ℝ) / 200) := by ring
    rw [heq, Real.exp_neg]
    norm_num at hinv ⊢
    exact hinv
  rw [theorem2BothStatesContinuousSwitch, paper_lemma2_switch_probability_formula]
  norm_num at hneg ⊢
  linarith

/-- A rational exponential lower bound obtained by 64 copies of 1+x≤exp x. -/
theorem short_right_exp_lower :
    (301 : ℝ) / 500 < Real.exp (-(101 : ℝ) / 200) := by
  have hb : (12699 : ℝ) / 12800 ≤ Real.exp (-(101 : ℝ) / 12800) := by
    have h := Real.add_one_le_exp (-(101 : ℝ) / 12800)
    norm_num at h ⊢
    exact h
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12699 / 12800) hb 64
  have he : Real.exp (-(101 : ℝ) / 200) =
      (Real.exp (-(101 : ℝ) / 12800)) ^ 64 := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> norm_num
  rw [← he] at hp
  have hn : (301 : ℝ) / 500 < ((12699 : ℝ) / 12800) ^ 64 := by norm_num
  exact lt_of_lt_of_le hn hp

theorem short_right_switch_lt :
    theorem2BothStatesContinuousSwitch ((101 : ℝ) / 100) < (199 : ℝ) / 1000 := by
  have hneg := short_right_exp_lower
  rw [theorem2BothStatesContinuousSwitch, paper_lemma2_switch_probability_formula]
  norm_num at hneg ⊢
  linarith

/-- Lower q bound at the left edge of the long interval. -/
theorem long_left_switch_gt :
    (237 : ℝ) / 500 < theorem2BothStatesContinuousSwitch ((599 : ℝ) / 100) := by
  have hs := Real.sum_le_exp_of_nonneg (x := (599 : ℝ) / 200) (by norm_num) 7
  have hsum : (250 : ℝ) / 13 <
      ∑ i ∈ Finset.range 7, (((599 : ℝ) / 200) ^ i) / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (250 : ℝ) / 13 < Real.exp ((599 : ℝ) / 200) :=
    lt_of_lt_of_le hsum hs
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 250 / 13) hexp
  have hneg : Real.exp (-(599 : ℝ) / 200) < (13 : ℝ) / 250 := by
    have heq : -(599 : ℝ) / 200 = -((599 : ℝ) / 200) := by ring
    rw [heq, Real.exp_neg]
    norm_num at hinv ⊢
    exact hinv
  rw [theorem2BothStatesContinuousSwitch, paper_lemma2_switch_probability_formula]
  norm_num at hneg ⊢
  linarith

theorem long_right_exp_lower :
    (23 : ℝ) / 500 < Real.exp (-(601 : ℝ) / 200) := by
  have hb : (12199 : ℝ) / 12800 ≤ Real.exp (-(601 : ℝ) / 12800) := by
    have h := Real.add_one_le_exp (-(601 : ℝ) / 12800)
    norm_num at h ⊢
    exact h
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12199 / 12800) hb 64
  have he : Real.exp (-(601 : ℝ) / 200) =
      (Real.exp (-(601 : ℝ) / 12800)) ^ 64 := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> norm_num
  rw [← he] at hp
  have hn : (23 : ℝ) / 500 < ((12199 : ℝ) / 12800) ^ 64 := by norm_num
  exact lt_of_lt_of_le hn hp

theorem long_right_switch_lt :
    theorem2BothStatesContinuousSwitch ((601 : ℝ) / 100) < (477 : ℝ) / 1000 := by
  have hneg := long_right_exp_lower
  rw [theorem2BothStatesContinuousSwitch, paper_lemma2_switch_probability_formula]
  norm_num at hneg ⊢
  linarith

theorem short_interval_switch_bounds (x : ℝ)
    (hxlo : (99 : ℝ) / 100 ≤ x) (hxhi : x ≤ (101 : ℝ) / 100) :
    (195 : ℝ) / 1000 ≤ theorem2BothStatesContinuousSwitch x ∧
      theorem2BothStatesContinuousSwitch x ≤ (199 : ℝ) / 1000 := by
  constructor
  · have h := theorem2BothStatesContinuousSwitch_mono hxlo
    linarith [short_left_switch_gt]
  · have h := theorem2BothStatesContinuousSwitch_mono hxhi
    linarith [short_right_switch_lt]

theorem long_interval_switch_bounds (x : ℝ)
    (hxlo : (599 : ℝ) / 100 ≤ x) (hxhi : x ≤ (601 : ℝ) / 100) :
    (474 : ℝ) / 1000 ≤ theorem2BothStatesContinuousSwitch x ∧
      theorem2BothStatesContinuousSwitch x ≤ (477 : ℝ) / 1000 := by
  constructor
  · have h := theorem2BothStatesContinuousSwitch_mono hxlo
    linarith [long_left_switch_gt]
  · have h := theorem2BothStatesContinuousSwitch_mono hxhi
    linarith [long_right_switch_lt]

/-- The candidate-relative cross-multiplied reward gap is bounded below by a
strictly positive weighted sum of the four normalized policy deviations. -/
theorem four_deviation_certificate
    (u v w z : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hw0 : 0 ≤ w) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (14 : ℝ) / 100 * u + (1396 : ℝ) / 100 * v +
        (85 : ℝ) / 100 * w + (309 : ℝ) / 100 * z -
        (53 : ℝ) / 100 * u * w - (257 : ℝ) / 100 * u * z +
        (589 : ℝ) / 100 * v * w - (702 : ℝ) / 100 * v * z ≥
      (14 : ℝ) / 100 * u + (694 : ℝ) / 100 * v +
        (32 : ℝ) / 100 * w + (52 : ℝ) / 100 * z := by
  have h1 : 0 ≤ v * (1 - z) := mul_nonneg hv0 (by linarith)
  have h2 : 0 ≤ v * w := mul_nonneg hv0 hw0
  have h3 : 0 ≤ w * (1 - u) := mul_nonneg hw0 (by linarith)
  have h4 : 0 ≤ z * (1 - u) := mul_nonneg hz0 (by linarith)
  nlinarith [h1, h2, h3, h4]

/-- If a candidate-relative gap bounded by the scalar polynomial is nonpositive,
all four nonnegative deviation masses must vanish. -/
theorem four_deviations_zero_of_nonpositive_gap
    (u v w z gap : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hw0 : 0 ≤ w) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hfloor : (14 : ℝ) / 100 * u + (1396 : ℝ) / 100 * v +
        (85 : ℝ) / 100 * w + (309 : ℝ) / 100 * z -
        (53 : ℝ) / 100 * u * w - (257 : ℝ) / 100 * u * z +
        (589 : ℝ) / 100 * v * w - (702 : ℝ) / 100 * v * z ≤ gap)
    (hgap : gap ≤ 0) : u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0 := by
  have h := four_deviation_certificate u v w z hu0 hu1 hv0 hw0 hz0 hz1
  have hsum : (14 : ℝ) / 100 * u + (694 : ℝ) / 100 * v +
      (32 : ℝ) / 100 * w + (52 : ℝ) / 100 * z ≤ 0 := by linarith
  have hu : u = 0 := by nlinarith
  have hv : v = 0 := by nlinarith
  have hw : w = 0 := by nlinarith
  have hz : z = 0 := by nlinarith
  exact ⟨hu, hv, hw, hz⟩





/-- Monotonicity for a product of three nonnegative real numbers. -/
theorem product3_nonneg_le
    (a b c A B C : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (haA : a ≤ A) (hbB : b ≤ B) (hcC : c ≤ C) :
    a * b * c ≤ A * B * C := by
  have hA : 0 ≤ A := le_trans ha haA
  have hB : 0 ≤ B := le_trans hb hbB
  have hab : a * b ≤ A * B :=
    (mul_le_mul_of_nonneg_right haA hb).trans
      (mul_le_mul_of_nonneg_left hbB hA)
  exact (mul_le_mul_of_nonneg_right hab hc).trans
    (mul_le_mul_of_nonneg_left hcC (mul_nonneg hA hB))

/-- Bounds for a unit of short-bin deviation: scaled time and switch weight. -/
def ShortMomentBounds (x y : ℝ) : Prop :=
  (99 : ℝ) / 50 ≤ x ∧ x ≤ (101 : ℝ) / 50 ∧
    (39 : ℝ) / 100 ≤ y ∧ y ≤ (199 : ℝ) / 500

/-- Bounds for a unit of long-bin deviation: scaled time and switch weight. -/
def LongMomentBounds (x y : ℝ) : Prop :=
  (599 : ℝ) / 50 ≤ x ∧ x ≤ (601 : ℝ) / 50 ∧
    (237 : ℝ) / 250 ≤ y ∧ y ≤ (477 : ℝ) / 500

set_option maxHeartbeats 1000000 in
/-- Eight coefficient floors for the exact candidate-relative bilinear gap. -/
theorem eight_coefficient_floors
    (r A B xs0 ys0 xl0 yl0 xs1 ys1 xl1 yl1 : ℝ)
    (hrlo : (277 : ℝ) / 100 ≤ r) (hrhi : r ≤ (14 : ℝ) / 5)
    (hAlo : (16 : ℝ) / 25 ≤ A) (hAhi : A ≤ (81 : ℝ) / 125)
    (hBlo : (599 : ℝ) / 500 ≤ B) (hBhi : B ≤ (301 : ℝ) / 250)
    (hs0 : ShortMomentBounds xs0 ys0) (hl0 : LongMomentBounds xl0 yl0)
    (hs1 : ShortMomentBounds xs1 ys1) (hl1 : LongMomentBounds xl1 yl1) :
    ((7 : ℝ) / 50) ≤ (48 - 13 * r) * ys0 * 1 - B * (r - 1) * xs0 ∧
    ((349 : ℝ) / 25) ≤ B * (r - 1) * xl0 - (48 - 13 * r) * yl0 * 1 ∧
    ((17 : ℝ) / 20) ≤ (3 * r - 2) * ys1 * 1 - A * (4 - r) * xs1 ∧
    ((309 : ℝ) / 100) ≤ A * (4 - r) * xl1 - (3 * r - 2) * yl1 * 1 ∧
    - ((53 : ℝ) / 100) ≤ (4 - r) * ys0 * xs1 - (r - 1) * xs0 * ys1 ∧
    - ((257 : ℝ) / 100) ≤ (r - 1) * xs0 * yl1 - (4 - r) * ys0 * xl1 ∧
    ((589 : ℝ) / 100) ≤ (r - 1) * xl0 * ys1 - (4 - r) * yl0 * xs1 ∧
    - ((351 : ℝ) / 50) ≤ (4 - r) * yl0 * xl1 - (r - 1) * xl0 * yl1 := by
  rcases hs0 with ⟨hxs0lo, hxs0hi, hys0lo, hys0hi⟩
  rcases hl0 with ⟨hxl0lo, hxl0hi, hyl0lo, hyl0hi⟩
  rcases hs1 with ⟨hxs1lo, hxs1hi, hys1lo, hys1hi⟩
  rcases hl1 with ⟨hxl1lo, hxl1hi, hyl1lo, hyl1hi⟩
  have linear_low_short_pos : ((58 : ℝ) / 5) * ((39 : ℝ) / 100) * ((1 : ℝ) / 1) ≤ (48 - 13 * r) * ys0 * 1 := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have linear_low_short_neg : B * (r - 1) * xs0 ≤ ((301 : ℝ) / 250) * ((9 : ℝ) / 5) * ((101 : ℝ) / 50) := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have linear_low_short : ((7 : ℝ) / 50) ≤ (48 - 13 * r) * ys0 * 1 - B * (r - 1) * xs0 := by
    linarith only [linear_low_short_pos, linear_low_short_neg]
  have linear_low_long_pos : ((599 : ℝ) / 500) * ((177 : ℝ) / 100) * ((599 : ℝ) / 50) ≤ B * (r - 1) * xl0 := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have linear_low_long_neg : (48 - 13 * r) * yl0 * 1 ≤ ((1199 : ℝ) / 100) * ((477 : ℝ) / 500) * ((1 : ℝ) / 1) := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have linear_low_long : ((349 : ℝ) / 25) ≤ B * (r - 1) * xl0 - (48 - 13 * r) * yl0 * 1 := by
    linarith only [linear_low_long_pos, linear_low_long_neg]
  have linear_high_short_pos : ((631 : ℝ) / 100) * ((39 : ℝ) / 100) * ((1 : ℝ) / 1) ≤ (3 * r - 2) * ys1 * 1 := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have linear_high_short_neg : A * (4 - r) * xs1 ≤ ((81 : ℝ) / 125) * ((123 : ℝ) / 100) * ((101 : ℝ) / 50) := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have linear_high_short : ((17 : ℝ) / 20) ≤ (3 * r - 2) * ys1 * 1 - A * (4 - r) * xs1 := by
    linarith only [linear_high_short_pos, linear_high_short_neg]
  have linear_high_long_pos : ((16 : ℝ) / 25) * ((6 : ℝ) / 5) * ((599 : ℝ) / 50) ≤ A * (4 - r) * xl1 := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have linear_high_long_neg : (3 * r - 2) * yl1 * 1 ≤ ((32 : ℝ) / 5) * ((477 : ℝ) / 500) * ((1 : ℝ) / 1) := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have linear_high_long : ((309 : ℝ) / 100) ≤ A * (4 - r) * xl1 - (3 * r - 2) * yl1 * 1 := by
    linarith only [linear_high_long_pos, linear_high_long_neg]
  have cross_short_short_pos : ((6 : ℝ) / 5) * ((39 : ℝ) / 100) * ((99 : ℝ) / 50) ≤ (4 - r) * ys0 * xs1 := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have cross_short_short_neg : (r - 1) * xs0 * ys1 ≤ ((9 : ℝ) / 5) * ((101 : ℝ) / 50) * ((199 : ℝ) / 500) := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have cross_short_short : - ((53 : ℝ) / 100) ≤ (4 - r) * ys0 * xs1 - (r - 1) * xs0 * ys1 := by
    linarith only [cross_short_short_pos, cross_short_short_neg]
  have cross_short_long_pos : ((177 : ℝ) / 100) * ((99 : ℝ) / 50) * ((237 : ℝ) / 250) ≤ (r - 1) * xs0 * yl1 := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have cross_short_long_neg : (4 - r) * ys0 * xl1 ≤ ((123 : ℝ) / 100) * ((199 : ℝ) / 500) * ((601 : ℝ) / 50) := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have cross_short_long : - ((257 : ℝ) / 100) ≤ (r - 1) * xs0 * yl1 - (4 - r) * ys0 * xl1 := by
    linarith only [cross_short_long_pos, cross_short_long_neg]
  have cross_long_short_pos : ((177 : ℝ) / 100) * ((599 : ℝ) / 50) * ((39 : ℝ) / 100) ≤ (r - 1) * xl0 * ys1 := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have cross_long_short_neg : (4 - r) * yl0 * xs1 ≤ ((123 : ℝ) / 100) * ((477 : ℝ) / 500) * ((101 : ℝ) / 50) := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have cross_long_short : ((589 : ℝ) / 100) ≤ (r - 1) * xl0 * ys1 - (4 - r) * yl0 * xs1 := by
    linarith only [cross_long_short_pos, cross_long_short_neg]
  have cross_long_long_pos : ((6 : ℝ) / 5) * ((237 : ℝ) / 250) * ((599 : ℝ) / 50) ≤ (4 - r) * yl0 * xl1 := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have cross_long_long_neg : (r - 1) * xl0 * yl1 ≤ ((9 : ℝ) / 5) * ((601 : ℝ) / 50) * ((477 : ℝ) / 500) := by
    apply product3_nonneg_le <;> linarith only [hrlo, hrhi, hAlo, hAhi, hBlo, hBhi,
      hxs0lo, hxs0hi, hys0lo, hys0hi, hxl0lo, hxl0hi, hyl0lo, hyl0hi,
      hxs1lo, hxs1hi, hys1lo, hys1hi, hxl1lo, hxl1hi, hyl1lo, hyl1hi]
  have cross_long_long : - ((351 : ℝ) / 50) ≤ (4 - r) * yl0 * xl1 - (r - 1) * xl0 * yl1 := by
    linarith only [cross_long_long_pos, cross_long_long_neg]
  exact ⟨linear_low_short, linear_low_long, linear_high_short, linear_high_long, cross_short_short, cross_short_long, cross_long_short, cross_long_long⟩





noncomputable def candidateLowExit (s : ℝ) : ℝ := (1 : ℝ) / 4 + 2 * s
noncomputable def candidateHighExit (l : ℝ) : ℝ := (1 : ℝ) / 4 + 2 * l
noncomputable def acceptAllExit (s l : ℝ) : ℝ := (1 : ℝ) / 4 + 2 * (s + l)
noncomputable def candidateRate (s l : ℝ) : ℝ :=
  (48 * candidateLowExit s + 2 * candidateHighExit l) /
    (13 * candidateLowExit s + 3 * candidateHighExit l)

theorem candidate_exit_bounds (s l : ℝ)
    (hslo : (195 : ℝ) / 1000 ≤ s) (hshi : s ≤ (199 : ℝ) / 1000)
    (hllo : (474 : ℝ) / 1000 ≤ l) (hlhi : l ≤ (477 : ℝ) / 1000) :
    (16 : ℝ) / 25 ≤ candidateLowExit s ∧
      candidateLowExit s ≤ (81 : ℝ) / 125 ∧
      (599 : ℝ) / 500 ≤ candidateHighExit l ∧
      candidateHighExit l ≤ (301 : ℝ) / 250 := by
  unfold candidateLowExit candidateHighExit
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem candidate_rate_bounds (s l : ℝ)
    (hslo : (195 : ℝ) / 1000 ≤ s) (hshi : s ≤ (199 : ℝ) / 1000)
    (hllo : (474 : ℝ) / 1000 ≤ l) (hlhi : l ≤ (477 : ℝ) / 1000) :
    (277 : ℝ) / 100 ≤ candidateRate s l ∧ candidateRate s l ≤ (14 : ℝ) / 5 := by
  have hd : 0 < 13 * candidateLowExit s + 3 * candidateHighExit l := by
    unfold candidateLowExit candidateHighExit
    linarith
  unfold candidateRate
  constructor
  · apply (le_div_iff₀ hd).2
    unfold candidateLowExit candidateHighExit
    nlinarith
  · apply (div_le_iff₀ hd).2
    unfold candidateLowExit candidateHighExit
    nlinarith

/-- Both unilateral cutoff deviations improve on the both-state accept-all
aggregate, whose rate is 7/3. These formulas use the fixed witness primitives. -/
theorem unilateral_cutoff_improvements (s l : ℝ)
    (hslo : (195 : ℝ) / 1000 ≤ s) (hshi : s ≤ (199 : ℝ) / 1000)
    (hllo : (474 : ℝ) / 1000 ≤ l) (hlhi : l ≤ (477 : ℝ) / 1000) :
    (7 : ℝ) / 3 <
        (56 * candidateLowExit s + 2 * acceptAllExit s l) /
          (15 * candidateLowExit s + 3 * acceptAllExit s l) ∧
      (7 : ℝ) / 3 <
        (48 * acceptAllExit s l + 14 * candidateHighExit l) /
          (13 * acceptAllExit s l + 15 * candidateHighExit l) := by
  have hd0 : 0 < 15 * candidateLowExit s + 3 * acceptAllExit s l := by
    unfold candidateLowExit acceptAllExit
    linarith
  have hd1 : 0 < 13 * acceptAllExit s l + 15 * candidateHighExit l := by
    unfold acceptAllExit candidateHighExit
    linarith
  constructor
  · apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd0).2
    unfold candidateLowExit acceptAllExit
    nlinarith
  · apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd1).2
    unfold acceptAllExit candidateHighExit
    nlinarith





set_option maxHeartbeats 1000000 in
/-- If the eight exact coefficient floors hold, their bilinear combination
bounds the candidate-relative reward gap by the certified polynomial. -/
theorem coefficient_floor_polynomial_le_gap
    (u v w z a b c d e f g h gap : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (ha : (14 : ℝ) / 100 ≤ a) (hb : (1396 : ℝ) / 100 ≤ b)
    (hc : (85 : ℝ) / 100 ≤ c) (hd : (309 : ℝ) / 100 ≤ d)
    (he : - (53 : ℝ) / 100 ≤ e) (hf : - (257 : ℝ) / 100 ≤ f)
    (hg : (589 : ℝ) / 100 ≤ g) (hh : - (702 : ℝ) / 100 ≤ h)
    (hgap : gap = a * u + b * v + c * w + d * z +
      e * (u * w) + f * (u * z) + g * (v * w) + h * (v * z)) :
    (14 : ℝ) / 100 * u + (1396 : ℝ) / 100 * v +
      (85 : ℝ) / 100 * w + (309 : ℝ) / 100 * z -
      (53 : ℝ) / 100 * u * w - (257 : ℝ) / 100 * u * z +
      (589 : ℝ) / 100 * v * w - (702 : ℝ) / 100 * v * z ≤ gap := by
  have h0 := mul_nonneg (sub_nonneg.mpr ha) hu
  have h1 := mul_nonneg (sub_nonneg.mpr hb) hv
  have h2 := mul_nonneg (sub_nonneg.mpr hc) hw
  have h3 := mul_nonneg (sub_nonneg.mpr hd) hz
  have h4 := mul_nonneg (sub_nonneg.mpr he) (mul_nonneg hu hw)
  have h5 := mul_nonneg (sub_nonneg.mpr hf) (mul_nonneg hu hz)
  have h6 := mul_nonneg (sub_nonneg.mpr hg) (mul_nonneg hv hw)
  have h7 := mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg hv hz)
  nlinarith only [h0, h1, h2, h3, h4, h5, h6, h7, hgap]

/-- The certified lower bound is nonnegative and is zero only if every
normalized deviation is zero. -/
theorem bilinear_gap_nonnegative_and_unique
    (u v w z gap : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hw0 : 0 ≤ w) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hfloor : (14 : ℝ) / 100 * u + (1396 : ℝ) / 100 * v +
      (85 : ℝ) / 100 * w + (309 : ℝ) / 100 * z -
      (53 : ℝ) / 100 * u * w - (257 : ℝ) / 100 * u * z +
      (589 : ℝ) / 100 * v * w - (702 : ℝ) / 100 * v * z ≤ gap) :
    0 ≤ gap ∧ (gap ≤ 0 → u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0) := by
  have h := four_deviation_certificate u v w z hu0 hu1 hv0 hw0 hz0 hz1
  constructor
  · nlinarith
  · intro hgap
    exact four_deviations_zero_of_nonpositive_gap u v w z gap
      hu0 hu1 hv0 hw0 hz0 hz1 hfloor hgap





/-- Assemble the eight coefficient bounds for the exact candidate-relative
bilinear expression. A nonpositive gap forces all four deviation fractions to
vanish. If a deviation set has zero mass, its normalized moment parameters may
be chosen arbitrarily inside the appropriate rectangle. -/
theorem normalized_policy_gap_certificate
    (r A B xs0 ys0 xl0 yl0 xs1 ys1 xl1 yl1 u v w z gap : ℝ)
    (hrlo : (277 : ℝ) / 100 ≤ r) (hrhi : r ≤ (14 : ℝ) / 5)
    (hAlo : (16 : ℝ) / 25 ≤ A) (hAhi : A ≤ (81 : ℝ) / 125)
    (hBlo : (599 : ℝ) / 500 ≤ B) (hBhi : B ≤ (301 : ℝ) / 250)
    (hs0 : ShortMomentBounds xs0 ys0) (hl0 : LongMomentBounds xl0 yl0)
    (hs1 : ShortMomentBounds xs1 ys1) (hl1 : LongMomentBounds xl1 yl1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hw0 : 0 ≤ w) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hgap : gap =
      B * (r - 1) * (-xs0 * u + xl0 * v) +
      (13 * r - 48) * (-ys0 * u + yl0 * v) +
      A * (r - 4) * (xs1 * w - xl1 * z) +
      (3 * r - 2) * (ys1 * w - yl1 * z) +
      (r - 1) * (ys1 * w - yl1 * z) * (-xs0 * u + xl0 * v) +
      (r - 4) * (-ys0 * u + yl0 * v) * (xs1 * w - xl1 * z)) :
    0 ≤ gap ∧ (gap ≤ 0 → u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0) := by
  let a : ℝ := (48 - 13 * r) * ys0 * 1 - B * (r - 1) * xs0
  let b : ℝ := B * (r - 1) * xl0 - (48 - 13 * r) * yl0 * 1
  let c : ℝ := (3 * r - 2) * ys1 * 1 - A * (4 - r) * xs1
  let d : ℝ := A * (4 - r) * xl1 - (3 * r - 2) * yl1 * 1
  let e : ℝ := (4 - r) * ys0 * xs1 - (r - 1) * xs0 * ys1
  let f : ℝ := (r - 1) * xs0 * yl1 - (4 - r) * ys0 * xl1
  let g : ℝ := (r - 1) * xl0 * ys1 - (4 - r) * yl0 * xs1
  let h : ℝ := (4 - r) * yl0 * xl1 - (r - 1) * xl0 * yl1
  have hcoeff := eight_coefficient_floors
    r A B xs0 ys0 xl0 yl0 xs1 ys1 xl1 yl1
    hrlo hrhi hAlo hAhi hBlo hBhi hs0 hl0 hs1 hl1
  rcases hcoeff with ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
  have hexpand : gap = a * u + b * v + c * w + d * z +
      e * (u * w) + f * (u * z) + g * (v * w) + h * (v * z) := by
    rw [hgap]
    dsimp [a, b, c, d, e, f, g, h]
    ring
  have hpoly := coefficient_floor_polynomial_le_gap
    u v w z a b c d e f g h gap hu0 hv0 hw0 hz0
    (by dsimp [a]; convert ha using 1 <;> norm_num)
    (by dsimp [b]; convert hb using 1 <;> norm_num)
    (by dsimp [c]; convert hc using 1 <;> norm_num)
    (by dsimp [d]; exact hd)
    (by dsimp [e]; convert he using 1 <;> norm_num)
    (by dsimp [f]; convert hf using 1 <;> norm_num)
    (by dsimp [g]; exact hg)
    (by dsimp [h]; convert hh using 1 <;> norm_num)
    hexpand
  exact bilinear_gap_nonnegative_and_unique u v w z gap
    hu0 hu1 hv0 hw0 hz0 hz1 hpoly




/- Exact measure-theoretic bounds for the two-bin witness.
These bounds apply to arbitrary measurable subpolicies, not just cutoffs. -/
open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.TwoCutoffWitness
open scoped ENNReal


theorem bounded_integral_on_measurable_set
    (μ : Measure TripLength) [IsFiniteMeasure μ]
    (A : Set TripLength) (hA : MeasurableSet A)
    (f : TripLength → ℝ) (hf : Integrable f μ) (lo hi : ℝ)
    (hlo : ∀ x ∈ A, lo ≤ f x) (hhi : ∀ x ∈ A, f x ≤ hi) :
    lo * (μ A).toReal ≤ (∫ x in A, f x ∂μ) ∧
      (∫ x in A, f x ∂μ) ≤ hi * (μ A).toReal := by
  have hae : ∀ᵐ x ∂μ.restrict A, x ∈ A := ae_restrict_mem hA
  have hl := integral_mono_ae (integrable_const lo) hf.restrict
    (hae.mono fun x hx => hlo x hx)
  have hh := integral_mono_ae hf.restrict (integrable_const hi)
    (hae.mono fun x hx => hhi x hx)
  constructor
  · simpa [integral_const, Measure.restrict_apply_univ, measureReal_def, mul_comm] using hl
  · simpa [integral_const, Measure.restrict_apply_univ, measureReal_def, mul_comm] using hh

theorem subset_short_mass_le_half (A : Set TripLength)
    (hA : A ⊆ rejectLongTripsPolicy 2) :
    (theorem2BothStatesContinuousMix A).toReal ≤ (1 : ℝ) / 2 := by
  letI : IsFiniteMeasure theorem2BothStatesContinuousMix := ⟨by
    rw [theorem2BothStatesContinuousMix_mass_univ]
    norm_num⟩
  have hm := ENNReal.toReal_mono
    (measure_ne_top theorem2BothStatesContinuousMix (rejectLongTripsPolicy 2))
    (measure_mono hA)
  have hb : (theorem2BothStatesContinuousMix (rejectLongTripsPolicy 2)).toReal = (1 : ℝ) / 2 := by
    simpa [singleStateTripMass] using theorem2BothStatesContinuousMix_rejectLong_mass
  rw [hb] at hm
  exact hm

theorem subset_long_mass_le_half (A : Set TripLength)
    (hA : A ⊆ rejectShortTripsPolicy 2) :
    (theorem2BothStatesContinuousMix A).toReal ≤ (1 : ℝ) / 2 := by
  letI : IsFiniteMeasure theorem2BothStatesContinuousMix := ⟨by
    rw [theorem2BothStatesContinuousMix_mass_univ]
    norm_num⟩
  have hm := ENNReal.toReal_mono
    (measure_ne_top theorem2BothStatesContinuousMix (rejectShortTripsPolicy 2))
    (measure_mono hA)
  have hb : (theorem2BothStatesContinuousMix (rejectShortTripsPolicy 2)).toReal = (1 : ℝ) / 2 := by
    simpa [singleStateTripMass] using theorem2BothStatesContinuousMix_rejectShort_mass
  rw [hb] at hm
  exact hm

theorem short_bin_integral_bounds
    (A : Set TripLength) (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc ((99 : ℝ) / 100) ((101 : ℝ) / 100)) :
    (99 : ℝ) / 100 * (theorem2BothStatesContinuousMix A).toReal ≤
        (∫ x in A, x ∂theorem2BothStatesContinuousMix) ∧
    (∫ x in A, x ∂theorem2BothStatesContinuousMix) ≤
        (101 : ℝ) / 100 * (theorem2BothStatesContinuousMix A).toReal ∧
    (195 : ℝ) / 1000 * (theorem2BothStatesContinuousMix A).toReal ≤
        (∫ x in A, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix) ∧
    (∫ x in A, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix) ≤
        (199 : ℝ) / 1000 * (theorem2BothStatesContinuousMix A).toReal := by
  letI : IsFiniteMeasure theorem2BothStatesContinuousMix := ⟨by
    rw [theorem2BothStatesContinuousMix_mass_univ]; norm_num⟩
  have ht := bounded_integral_on_measurable_set theorem2BothStatesContinuousMix A hA
    (fun x => x) witness_time_integrable ((99 : ℝ) / 100) ((101 : ℝ) / 100)
    (fun x hx => (hsub hx).1) (fun x hx => (hsub hx).2)
  have hq := bounded_integral_on_measurable_set theorem2BothStatesContinuousMix A hA
    theorem2BothStatesContinuousSwitch witness_switch_integrable ((195 : ℝ) / 1000) ((199 : ℝ) / 1000)
    (fun x hx => (short_interval_switch_bounds x (hsub hx).1 (hsub hx).2).1)
    (fun x hx => (short_interval_switch_bounds x (hsub hx).1 (hsub hx).2).2)
  exact ⟨ht.1, ht.2, hq.1, hq.2⟩

theorem long_bin_integral_bounds
    (A : Set TripLength) (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc ((599 : ℝ) / 100) ((601 : ℝ) / 100)) :
    (599 : ℝ) / 100 * (theorem2BothStatesContinuousMix A).toReal ≤
        (∫ x in A, x ∂theorem2BothStatesContinuousMix) ∧
    (∫ x in A, x ∂theorem2BothStatesContinuousMix) ≤
        (601 : ℝ) / 100 * (theorem2BothStatesContinuousMix A).toReal ∧
    (474 : ℝ) / 1000 * (theorem2BothStatesContinuousMix A).toReal ≤
        (∫ x in A, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix) ∧
    (∫ x in A, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix) ≤
        (477 : ℝ) / 1000 * (theorem2BothStatesContinuousMix A).toReal := by
  letI : IsFiniteMeasure theorem2BothStatesContinuousMix := ⟨by
    rw [theorem2BothStatesContinuousMix_mass_univ]; norm_num⟩
  have ht := bounded_integral_on_measurable_set theorem2BothStatesContinuousMix A hA
    (fun x => x) witness_time_integrable ((599 : ℝ) / 100) ((601 : ℝ) / 100)
    (fun x hx => (hsub hx).1) (fun x hx => (hsub hx).2)
  have hq := bounded_integral_on_measurable_set theorem2BothStatesContinuousMix A hA
    theorem2BothStatesContinuousSwitch witness_switch_integrable ((474 : ℝ) / 1000) ((477 : ℝ) / 1000)
    (fun x hx => (long_interval_switch_bounds x (hsub hx).1 (hsub hx).2).1)
    (fun x hx => (long_interval_switch_bounds x (hsub hx).1 (hsub hx).2).2)
  exact ⟨ht.1, ht.2, hq.1, hq.2⟩

/-- Difference between policy integrals uses exactly the added and removed sets. -/
theorem integral_policy_symmetric_difference
    (μ : Measure TripLength) (P C : Set TripLength)
    (hP : MeasurableSet P) (hC : MeasurableSet C)
    (f : TripLength → ℝ) (hf : Integrable f μ) :
    (∫ x in P, f x ∂μ) - (∫ x in C, f x ∂μ) =
      (∫ x in P \ C, f x ∂μ) - (∫ x in C \ P, f x ∂μ) := by
  have hp : P = (P ∩ C) ∪ (P \ C) := by ext x; by_cases h : x ∈ C <;> simp [h]
  have hc : C = (P ∩ C) ∪ (C \ P) := by ext x; by_cases h : x ∈ P <;> simp [h]
  have hpdis : Disjoint (P ∩ C) (P \ C) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy.2 hx.2
  have hcdis : Disjoint (P ∩ C) (C \ P) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy.2 hx.1
  have hpi : (∫ x in P, f x ∂μ) =
      (∫ x in P ∩ C, f x ∂μ) + (∫ x in P \ C, f x ∂μ) := by
    conv_lhs => rw [hp]
    exact setIntegral_union hpdis (hP.diff hC) hf.restrict hf.restrict
  have hci : (∫ x in C, f x ∂μ) =
      (∫ x in P ∩ C, f x ∂μ) + (∫ x in C \ P, f x ∂μ) := by
    conv_lhs => rw [hc]
    exact setIntegral_union hcdis (hC.diff hP) hf.restrict hf.restrict
  rw [hpi, hci]
  ring

def shortSupport : Set TripLength := Set.Icc ((99 : ℝ) / 100) ((101 : ℝ) / 100)
def longSupport : Set TripLength := Set.Icc ((599 : ℝ) / 100) ((601 : ℝ) / 100)

theorem witness_support_two_bins :
    ∀ᵐ x ∂theorem2BothStatesContinuousMix, x ∈ shortSupport ∪ longSupport := by
  have hs0 : ∀ᵐ x ∂(volume.restrict shortSupport), x ∈ shortSupport :=
    ae_restrict_mem measurableSet_Icc
  have hl0 : ∀ᵐ x ∂(volume.restrict longSupport), x ∈ longSupport :=
    ae_restrict_mem measurableSet_Icc
  have hs : ∀ᵐ x ∂theorem2BothStatesContinuousShortUniform,
      x ∈ shortSupport ∪ longSupport := by
    rw [theorem2BothStatesContinuousShortUniform]
    exact (Measure.ae_ennreal_smul_measure_iff (by norm_num : (50 : ℝ≥0∞) ≠ 0)).2
      (hs0.mono fun x hx => Or.inl hx)
  have hl : ∀ᵐ x ∂theorem2BothStatesContinuousLongUniform,
      x ∈ shortSupport ∪ longSupport := by
    rw [theorem2BothStatesContinuousLongUniform]
    exact (Measure.ae_ennreal_smul_measure_iff (by norm_num : (50 : ℝ≥0∞) ≠ 0)).2
      (hl0.mono fun x hx => Or.inr hx)
  rw [theorem2BothStatesContinuousMix, ae_add_measure_iff]
  exact ⟨(Measure.ae_ennreal_smul_measure_iff
    (by norm_num : ((1 : ℝ≥0∞) / 2) ≠ 0)).2 hs,
    (Measure.ae_ennreal_smul_measure_iff
    (by norm_num : ((1 : ℝ≥0∞) / 2) ≠ 0)).2 hl⟩

theorem integral_restrict_witness_support (A : Set TripLength) (f : TripLength → ℝ) :
    (∫ x in A, f x ∂theorem2BothStatesContinuousMix) =
      ∫ x in A ∩ (shortSupport ∪ longSupport), f x ∂theorem2BothStatesContinuousMix := by
  apply setIntegral_congr_set
  filter_upwards [witness_support_two_bins] with x hx
  apply propext
  change x ∈ A ↔ x ∈ A ∩ (shortSupport ∪ longSupport)
  simp only [Set.mem_inter_iff, and_iff_left hx]

theorem integral_witness_two_bins (A : Set TripLength) (hA : MeasurableSet A)
    (f : TripLength → ℝ) (hf : Integrable f theorem2BothStatesContinuousMix) :
    (∫ x in A, f x ∂theorem2BothStatesContinuousMix) =
      (∫ x in A ∩ shortSupport, f x ∂theorem2BothStatesContinuousMix) +
      (∫ x in A ∩ longSupport, f x ∂theorem2BothStatesContinuousMix) := by
  have hsplit : A ∩ (shortSupport ∪ longSupport) =
      (A ∩ shortSupport) ∪ (A ∩ longSupport) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, and_or_left]
  have hdis : Disjoint (A ∩ shortSupport) (A ∩ longSupport) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hs := hx.2.2
    have hl := hy.2.1
    linarith
  calc
    (∫ x in A, f x ∂theorem2BothStatesContinuousMix) =
        ∫ x in A ∩ (shortSupport ∪ longSupport), f x ∂theorem2BothStatesContinuousMix :=
      integral_restrict_witness_support A f
    _ = ∫ x in (A ∩ shortSupport) ∪ (A ∩ longSupport), f x ∂theorem2BothStatesContinuousMix := by rw [hsplit]
    _ = _ := setIntegral_union hdis (hA.inter measurableSet_Icc) hf.restrict hf.restrict

theorem witness_short_cutoff_ae :
    rejectLongTripsPolicy 2 =ᵐ[theorem2BothStatesContinuousMix] shortSupport := by
  filter_upwards [witness_support_two_bins] with x hx
  apply propext
  change x ∈ rejectLongTripsPolicy 2 ↔ x ∈ shortSupport
  rcases hx with hs | hl
  · have hr : x ∈ rejectLongTripsPolicy 2 :=
      theorem2BothStatesContinuous_shortInterval_subset_rejectLong hs
    simp [hs, hr]
  · have hns : x ∉ shortSupport := by
      intro hs
      have hs' := hs.2
      have hl' := hl.1
      linarith
    have hnr : x ∉ rejectLongTripsPolicy 2 := by
      intro hr
      have hr' : x < 2 := hr.2
      have hl' := hl.1
      linarith
    simp [hns, hnr]

theorem witness_long_cutoff_ae :
    rejectShortTripsPolicy 2 =ᵐ[theorem2BothStatesContinuousMix] longSupport := by
  filter_upwards [witness_support_two_bins] with x hx
  apply propext
  change x ∈ rejectShortTripsPolicy 2 ↔ x ∈ longSupport
  rcases hx with hs | hl
  · have hnl : x ∉ longSupport := by
      intro hl
      have hs' := hs.2
      have hl' := hl.1
      linarith
    have hnr : x ∉ rejectShortTripsPolicy 2 := by
      intro hr
      have hr' : 2 < x := hr.2
      have hs' := hs.2
      linarith
    simp [hnl, hnr]
  · have hr : x ∈ rejectShortTripsPolicy 2 :=
      theorem2BothStatesContinuous_longInterval_subset_rejectShort hl
    simp [hl, hr]




/- Normalized average moments, including empty deviation sets. -/
open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.TwoCutoffWitness


theorem normalize_two_moments
    (m t q lt ut lq uq : ℝ) (hm : 0 ≤ m) (htbounds : lt ≤ ut) (hqbounds : lq ≤ uq)
    (htlo : lt * m ≤ t) (hthi : t ≤ ut * m)
    (hqlo : lq * m ≤ q) (hqhi : q ≤ uq * m) :
    ∃ x y : ℝ,
      2 * lt ≤ x ∧ x ≤ 2 * ut ∧ 2 * lq ≤ y ∧ y ≤ 2 * uq ∧
      4 * t = x * (2 * m) ∧ 4 * q = y * (2 * m) := by
  by_cases hz : m = 0
  · subst m
    have ht : t = 0 := by linarith
    have hq : q = 0 := by linarith
    subst t
    subst q
    refine ⟨2 * lt, 2 * lq, le_rfl, ?_, le_rfl, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · ring
    · ring
  · have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
    refine ⟨2 * t / m, 2 * q / m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply (le_div_iff₀ hpos).2
      nlinarith
    · apply (div_le_iff₀ hpos).2
      nlinarith
    · apply (le_div_iff₀ hpos).2
      nlinarith
    · apply (div_le_iff₀ hpos).2
      nlinarith
    · field_simp
      ring
    · field_simp
      ring

theorem short_set_normalized_moments
    (A : Set TripLength) (hA : MeasurableSet A) (hsub : A ⊆ shortSupport) :
    ∃ x y : ℝ, ShortMomentBounds x y ∧
      4 * (∫ t in A, t ∂theorem2BothStatesContinuousMix) =
        x * (2 * (theorem2BothStatesContinuousMix A).toReal) ∧
      4 * (∫ t in A, theorem2BothStatesContinuousSwitch t ∂theorem2BothStatesContinuousMix) =
        y * (2 * (theorem2BothStatesContinuousMix A).toReal) := by
  have hb := short_bin_integral_bounds A hA hsub
  obtain ⟨x, y, hxlo, hxhi, hylo, hyhi, htx, hqy⟩ :=
    normalize_two_moments (theorem2BothStatesContinuousMix A).toReal
      (∫ t in A, t ∂theorem2BothStatesContinuousMix)
      (∫ t in A, theorem2BothStatesContinuousSwitch t ∂theorem2BothStatesContinuousMix)
      ((99 : ℝ) / 100) ((101 : ℝ) / 100) ((195 : ℝ) / 1000) ((199 : ℝ) / 1000)
      ENNReal.toReal_nonneg (by norm_num) (by norm_num) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  refine ⟨x, y, ?_, htx, hqy⟩
  unfold ShortMomentBounds
  constructor
  · norm_num at hxlo ⊢; exact hxlo
  constructor
  · norm_num at hxhi ⊢; exact hxhi
  constructor
  · norm_num at hylo ⊢; exact hylo
  · norm_num at hyhi ⊢; exact hyhi

theorem long_set_normalized_moments
    (A : Set TripLength) (hA : MeasurableSet A) (hsub : A ⊆ longSupport) :
    ∃ x y : ℝ, LongMomentBounds x y ∧
      4 * (∫ t in A, t ∂theorem2BothStatesContinuousMix) =
        x * (2 * (theorem2BothStatesContinuousMix A).toReal) ∧
      4 * (∫ t in A, theorem2BothStatesContinuousSwitch t ∂theorem2BothStatesContinuousMix) =
        y * (2 * (theorem2BothStatesContinuousMix A).toReal) := by
  have hb := long_bin_integral_bounds A hA hsub
  obtain ⟨x, y, hxlo, hxhi, hylo, hyhi, htx, hqy⟩ :=
    normalize_two_moments (theorem2BothStatesContinuousMix A).toReal
      (∫ t in A, t ∂theorem2BothStatesContinuousMix)
      (∫ t in A, theorem2BothStatesContinuousSwitch t ∂theorem2BothStatesContinuousMix)
      ((599 : ℝ) / 100) ((601 : ℝ) / 100) ((474 : ℝ) / 1000) ((477 : ℝ) / 1000)
      ENNReal.toReal_nonneg (by norm_num) (by norm_num) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  refine ⟨x, y, ?_, htx, hqy⟩
  unfold LongMomentBounds
  constructor
  · norm_num at hxlo ⊢; exact hxlo
  constructor
  · norm_num at hxhi ⊢; exact hxhi
  constructor
  · norm_num at hylo ⊢; exact hylo
  · norm_num at hyhi ⊢; exact hyhi




/- Actual policy changes on the witness's two support bins. -/
open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.TwoCutoffWitness
open scoped ENNReal

theorem witness_support_bins_disjoint : Disjoint shortSupport longSupport := by
  apply Set.disjoint_left.mpr
  intro x hs hl
  have hs' := hs.2
  have hl' := hl.1
  linarith

theorem policy_removed_short_ae (P : Set TripLength) :
    ∀ᵐ x ∂theorem2BothStatesContinuousMix, x ∈ P \ shortSupport ↔ x ∈ P ∩ longSupport := by
  filter_upwards [witness_support_two_bins] with x hx
  change x ∈ P \ shortSupport ↔ x ∈ P ∩ longSupport
  rcases hx with hs | hl
  · have hn : x ∉ longSupport := fun hl => Set.disjoint_left.mp witness_support_bins_disjoint hs hl
    simp [hs, hn]
  · have hn : x ∉ shortSupport := fun hs => Set.disjoint_left.mp witness_support_bins_disjoint hs hl
    simp [hl, hn]

theorem policy_removed_long_ae (P : Set TripLength) :
    ∀ᵐ x ∂theorem2BothStatesContinuousMix, x ∈ P \ longSupport ↔ x ∈ P ∩ shortSupport := by
  filter_upwards [witness_support_two_bins] with x hx
  change x ∈ P \ longSupport ↔ x ∈ P ∩ shortSupport
  rcases hx with hs | hl
  · have hn : x ∉ longSupport := fun hl => Set.disjoint_left.mp witness_support_bins_disjoint hs hl
    simp [hs, hn]
  · have hn : x ∉ shortSupport := fun hs => Set.disjoint_left.mp witness_support_bins_disjoint hs hl
    simp [hl, hn]

theorem policy_integral_delta_short
    (P : Set TripLength) (hP : MeasurableSet P)
    (f : TripLength → ℝ) (hf : Integrable f theorem2BothStatesContinuousMix) :
    (∫ x in P, f x ∂theorem2BothStatesContinuousMix) -
      (∫ x in shortSupport, f x ∂theorem2BothStatesContinuousMix) =
    (∫ x in P ∩ longSupport, f x ∂theorem2BothStatesContinuousMix) -
      (∫ x in shortSupport \ P, f x ∂theorem2BothStatesContinuousMix) := by
  rw [integral_policy_symmetric_difference theorem2BothStatesContinuousMix P shortSupport
    hP measurableSet_Icc f hf]
  have hae : (P \ shortSupport : Set TripLength) =ᵐ[theorem2BothStatesContinuousMix]
      (P ∩ longSupport : Set TripLength) :=
    (policy_removed_short_ae P).mono fun _ h => propext h
  have hi : (∫ x in P \ shortSupport, f x ∂theorem2BothStatesContinuousMix) =
      (∫ x in P ∩ longSupport, f x ∂theorem2BothStatesContinuousMix) := setIntegral_congr_set hae
  rw [hi]

theorem policy_integral_delta_long
    (P : Set TripLength) (hP : MeasurableSet P)
    (f : TripLength → ℝ) (hf : Integrable f theorem2BothStatesContinuousMix) :
    (∫ x in P, f x ∂theorem2BothStatesContinuousMix) -
      (∫ x in longSupport, f x ∂theorem2BothStatesContinuousMix) =
    (∫ x in P ∩ shortSupport, f x ∂theorem2BothStatesContinuousMix) -
      (∫ x in longSupport \ P, f x ∂theorem2BothStatesContinuousMix) := by
  rw [integral_policy_symmetric_difference theorem2BothStatesContinuousMix P longSupport
    hP measurableSet_Icc f hf]
  have hae : (P \ longSupport : Set TripLength) =ᵐ[theorem2BothStatesContinuousMix]
      (P ∩ shortSupport : Set TripLength) :=
    (policy_removed_long_ae P).mono fun _ h => propext h
  have hi : (∫ x in P \ longSupport, f x ∂theorem2BothStatesContinuousMix) =
      (∫ x in P ∩ shortSupport, f x ∂theorem2BothStatesContinuousMix) := setIntegral_congr_set hae
  rw [hi]




open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.TwoCutoffWitness


/-- Four support-contained deviation sets have nonnegative certified gap; a
nonpositive gap makes each deviation mass zero. -/
theorem four_deviation_sets_gap_certificate
    (r A B gap : ℝ)
    (S0 L0 S1 L1 : Set TripLength)
    (hS0 : MeasurableSet S0) (hL0 : MeasurableSet L0)
    (hS1 : MeasurableSet S1) (hL1 : MeasurableSet L1)
    (hs0sub : S0 ⊆ shortSupport) (hl0sub : L0 ⊆ longSupport)
    (hs1sub : S1 ⊆ shortSupport) (hl1sub : L1 ⊆ longSupport)
    (hrlo : (277 : ℝ) / 100 ≤ r) (hrhi : r ≤ (14 : ℝ) / 5)
    (hAlo : (16 : ℝ) / 25 ≤ A) (hAhi : A ≤ (81 : ℝ) / 125)
    (hBlo : (599 : ℝ) / 500 ≤ B) (hBhi : B ≤ (301 : ℝ) / 250)
    (hgap : gap =
      B * (r - 1) *
        (-(4 * (∫ x in S0, x ∂theorem2BothStatesContinuousMix)) +
          4 * (∫ x in L0, x ∂theorem2BothStatesContinuousMix)) +
      (13 * r - 48) *
        (-(4 * (∫ x in S0, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) +
          4 * (∫ x in L0, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) +
      A * (r - 4) *
        (4 * (∫ x in S1, x ∂theorem2BothStatesContinuousMix) -
          4 * (∫ x in L1, x ∂theorem2BothStatesContinuousMix)) +
      (3 * r - 2) *
        (4 * (∫ x in S1, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix) -
          4 * (∫ x in L1, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) +
      (r - 1) *
        (4 * (∫ x in S1, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix) -
          4 * (∫ x in L1, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) *
        (-(4 * (∫ x in S0, x ∂theorem2BothStatesContinuousMix)) +
          4 * (∫ x in L0, x ∂theorem2BothStatesContinuousMix)) +
      (r - 4) *
        (-(4 * (∫ x in S0, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) +
          4 * (∫ x in L0, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) *
        (4 * (∫ x in S1, x ∂theorem2BothStatesContinuousMix) -
          4 * (∫ x in L1, x ∂theorem2BothStatesContinuousMix))) :
    0 ≤ gap ∧ (gap ≤ 0 →
      (theorem2BothStatesContinuousMix S0).toReal = 0 ∧
      (theorem2BothStatesContinuousMix L0).toReal = 0 ∧
      (theorem2BothStatesContinuousMix S1).toReal = 0 ∧
      (theorem2BothStatesContinuousMix L1).toReal = 0) := by
  obtain ⟨xs0, ys0, hs0, htS0, hqS0⟩ :=
    short_set_normalized_moments S0 hS0 hs0sub
  obtain ⟨xl0, yl0, hl0, htL0, hqL0⟩ :=
    long_set_normalized_moments L0 hL0 hl0sub
  obtain ⟨xs1, ys1, hs1, htS1, hqS1⟩ :=
    short_set_normalized_moments S1 hS1 hs1sub
  obtain ⟨xl1, yl1, hl1, htL1, hqL1⟩ :=
    long_set_normalized_moments L1 hL1 hl1sub
  let u : ℝ := 2 * (theorem2BothStatesContinuousMix S0).toReal
  let v : ℝ := 2 * (theorem2BothStatesContinuousMix L0).toReal
  let w : ℝ := 2 * (theorem2BothStatesContinuousMix S1).toReal
  let z : ℝ := 2 * (theorem2BothStatesContinuousMix L1).toReal
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    have h := subset_short_mass_le_half S0
      (hs0sub.trans theorem2BothStatesContinuous_shortInterval_subset_rejectLong)
    linarith
  have hz1 : z ≤ 1 := by
    dsimp [z]
    have h := subset_long_mass_le_half L1
      (hl1sub.trans theorem2BothStatesContinuous_longInterval_subset_rejectShort)
    linarith
  have hfactor : gap =
      B * (r - 1) * (-xs0 * u + xl0 * v) +
      (13 * r - 48) * (-ys0 * u + yl0 * v) +
      A * (r - 4) * (xs1 * w - xl1 * z) +
      (3 * r - 2) * (ys1 * w - yl1 * z) +
      (r - 1) * (ys1 * w - yl1 * z) * (-xs0 * u + xl0 * v) +
      (r - 4) * (-ys0 * u + yl0 * v) * (xs1 * w - xl1 * z) := by
    dsimp [u, v, w, z]
    rw [hgap]
    simp only [htS0, htL0, htS1, htL1, hqS0, hqL0, hqS1, hqL1]
    <;> ring
  have hc := normalized_policy_gap_certificate
    r A B xs0 ys0 xl0 yl0 xs1 ys1 xl1 yl1 u v w z gap
    hrlo hrhi hAlo hAhi hBlo hBhi hs0 hl0 hs1 hl1 hu0 hu1 hv0 hw0 hz0 hz1 hfactor
  constructor
  · exact hc.1
  · intro hnonpos
    obtain ⟨hu, hv, hw, hz⟩ := hc.2 hnonpos
    dsimp [u] at hu
    dsimp [v] at hv
    dsimp [w] at hw
    dsimp [z] at hz
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩




open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.TwoCutoffWitness


noncomputable def scaledTimeMoment (P : TripPolicy) : ℝ :=
  4 * (∫ x in P, x ∂theorem2BothStatesContinuousMix)

noncomputable def scaledSwitchMoment (P : TripPolicy) : ℝ :=
  4 * (∫ x in P, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)

noncomputable def policyNumerator (P0 P1 : TripPolicy) : ℝ :=
  ((1 : ℝ) / 4 + scaledSwitchMoment P0) * (4 * scaledTimeMoment P1) +
    ((1 : ℝ) / 4 + scaledSwitchMoment P1) * scaledTimeMoment P0

noncomputable def policyDenominator (P0 P1 : TripPolicy) : ℝ :=
  ((1 : ℝ) / 4 + scaledSwitchMoment P0) * (1 + scaledTimeMoment P1) +
    ((1 : ℝ) / 4 + scaledSwitchMoment P1) * (1 + scaledTimeMoment P0)

noncomputable def policyGap (r : ℝ) (P0 P1 : TripPolicy) : ℝ :=
  r * policyDenominator P0 P1 - policyNumerator P0 P1

/-- The cross-multiplied gap increment as four deviation-set integrals. -/
noncomputable def deviationGap (r A B : ℝ)
    (S0 L0 S1 L1 : Set TripLength) : ℝ :=
  B * (r - 1) *
    (-(4 * (∫ x in S0, x ∂theorem2BothStatesContinuousMix)) +
      4 * (∫ x in L0, x ∂theorem2BothStatesContinuousMix)) +
  (13 * r - 48) *
    (-(4 * (∫ x in S0, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) +
      4 * (∫ x in L0, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) +
  A * (r - 4) *
    (4 * (∫ x in S1, x ∂theorem2BothStatesContinuousMix) -
      4 * (∫ x in L1, x ∂theorem2BothStatesContinuousMix)) +
  (3 * r - 2) *
    (4 * (∫ x in S1, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix) -
      4 * (∫ x in L1, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) +
  (r - 1) *
    (4 * (∫ x in S1, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix) -
      4 * (∫ x in L1, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) *
    (-(4 * (∫ x in S0, x ∂theorem2BothStatesContinuousMix)) +
      4 * (∫ x in L0, x ∂theorem2BothStatesContinuousMix)) +
  (r - 4) *
    (-(4 * (∫ x in S0, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) +
      4 * (∫ x in L0, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) *
    (4 * (∫ x in S1, x ∂theorem2BothStatesContinuousMix) -
      4 * (∫ x in L1, x ∂theorem2BothStatesContinuousMix))

/-- Exact algebra linking arbitrary measurable policy moments to the four
added/removed support-bin sets. -/
theorem policy_gap_difference_decomposition
    (r A B : ℝ) (P0 P1 : TripPolicy)
    (hP0 : MeasurableSet P0) (hP1 : MeasurableSet P1)
    (hT0 : scaledTimeMoment shortSupport = 2)
    (hT1 : scaledTimeMoment longSupport = 12)
    (hQ0 : (1 : ℝ) / 4 + scaledSwitchMoment shortSupport = A)
    (hQ1 : (1 : ℝ) / 4 + scaledSwitchMoment longSupport = B) :
    policyGap r P0 P1 - policyGap r shortSupport longSupport =
      deviationGap r A B (shortSupport \ P0) (P0 ∩ longSupport)
        (P1 ∩ shortSupport) (longSupport \ P1) := by
  have hdt0 := policy_integral_delta_short P0 hP0 (fun x : TripLength => x)
    witness_time_integrable
  have hdt1 := policy_integral_delta_long P1 hP1 (fun x : TripLength => x)
    witness_time_integrable
  have hdq0 := policy_integral_delta_short P0 hP0 theorem2BothStatesContinuousSwitch
    witness_switch_integrable
  have hdq1 := policy_integral_delta_long P1 hP1 theorem2BothStatesContinuousSwitch
    witness_switch_integrable
  have ht0 : scaledTimeMoment P0 = 2 +
      (-(4 * (∫ x in shortSupport \ P0, x ∂theorem2BothStatesContinuousMix)) +
        4 * (∫ x in P0 ∩ longSupport, x ∂theorem2BothStatesContinuousMix)) := by
    have hb := hT0
    dsimp [scaledTimeMoment] at hb ⊢
    linarith only [hdt0, hb]
  have ht1 : scaledTimeMoment P1 = 12 +
      (4 * (∫ x in P1 ∩ shortSupport, x ∂theorem2BothStatesContinuousMix) -
        4 * (∫ x in longSupport \ P1, x ∂theorem2BothStatesContinuousMix)) := by
    have hb := hT1
    dsimp [scaledTimeMoment] at hb ⊢
    linarith only [hdt1, hb]
  have hq0 : (1 : ℝ) / 4 + scaledSwitchMoment P0 = A +
      (-(4 * (∫ x in shortSupport \ P0, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) +
        4 * (∫ x in P0 ∩ longSupport, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) := by
    have hb := hQ0
    dsimp [scaledSwitchMoment] at hb ⊢
    linarith only [hdq0, hb]
  have hq1 : (1 : ℝ) / 4 + scaledSwitchMoment P1 = B +
      (4 * (∫ x in P1 ∩ shortSupport, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix) -
        4 * (∫ x in longSupport \ P1, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix)) := by
    have hb := hQ1
    dsimp [scaledSwitchMoment] at hb ⊢
    linarith only [hdq1, hb]
  unfold policyGap policyDenominator policyNumerator
  simp only [ht0, ht1, hq0, hq1, hT0, hT1, hQ0, hQ1]
  unfold deviationGap
  ring

/-- Applying the checked set certificate to the concrete policy sets. -/
theorem policy_gap_difference_nonnegative_and_unique
    (r A B : ℝ) (P0 P1 : TripPolicy)
    (hP0 : MeasurableSet P0) (hP1 : MeasurableSet P1)
    (hT0 : scaledTimeMoment shortSupport = 2)
    (hT1 : scaledTimeMoment longSupport = 12)
    (hQ0 : (1 : ℝ) / 4 + scaledSwitchMoment shortSupport = A)
    (hQ1 : (1 : ℝ) / 4 + scaledSwitchMoment longSupport = B)
    (hrlo : (277 : ℝ) / 100 ≤ r) (hrhi : r ≤ (14 : ℝ) / 5)
    (hAlo : (16 : ℝ) / 25 ≤ A) (hAhi : A ≤ (81 : ℝ) / 125)
    (hBlo : (599 : ℝ) / 500 ≤ B) (hBhi : B ≤ (301 : ℝ) / 250) :
    0 ≤ policyGap r P0 P1 - policyGap r shortSupport longSupport ∧
      (policyGap r P0 P1 - policyGap r shortSupport longSupport ≤ 0 →
        (theorem2BothStatesContinuousMix (shortSupport \ P0)).toReal = 0 ∧
        (theorem2BothStatesContinuousMix (P0 ∩ longSupport)).toReal = 0 ∧
        (theorem2BothStatesContinuousMix (P1 ∩ shortSupport)).toReal = 0 ∧
        (theorem2BothStatesContinuousMix (longSupport \ P1)).toReal = 0) := by
  have hdecomp := policy_gap_difference_decomposition r A B P0 P1
    hP0 hP1 hT0 hT1 hQ0 hQ1
  have h := four_deviation_sets_gap_certificate
    r A B (policyGap r P0 P1 - policyGap r shortSupport longSupport)
    (shortSupport \ P0) (P0 ∩ longSupport) (P1 ∩ shortSupport) (longSupport \ P1)
    (measurableSet_Icc.diff hP0) (hP0.inter measurableSet_Icc)
    (hP1.inter measurableSet_Icc) (measurableSet_Icc.diff hP1)
    Set.diff_subset Set.inter_subset_right Set.inter_subset_right Set.diff_subset
    hrlo hrhi hAlo hAhi hBlo hBhi (by simpa [deviationGap] using hdecomp)
  exact h




/- Per-policy calendar-to-aggregate identification for the concrete witness.
This does not assert a common almost-everywhere event for all policies. -/
open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.TwoCutoffWitness
open GN21DriverSurgePricing.PositiveTripLawBridge GN21DriverSurgePricing.StructuredCalendarPricing
open scoped ENNReal



theorem both_state_calendar_matches_aggregate
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hopen : dynamicFeasibleOpenPolicy policy) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure
      (positiveTripLaw theorem2BothStatesContinuousMix)
      (positiveTripLaw theorem2BothStatesContinuousMix)
      4 4 ((1 : ℝ) / 4) ((1 : ℝ) / 4),
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) policy seed =
          bothStateReward policy := by
  letI : IsFiniteMeasure theorem2BothStatesContinuousMix := ⟨by
    rw [theorem2BothStatesContinuousMix_mass_univ]
    norm_num⟩
  have hmeas : ∀ i, MeasurableSet (policy i) := fun i => (hopen i).2.measurableSet
  have hsubset : ∀ i, policy i ⊆ acceptAllPolicy := fun i => (hopen i).1
  have hw : ∀ i, Measurable (multiplicativePricing (bothStateMultiplier i)) := by
    intro i
    exact (continuous_const.mul continuous_id).measurable
  have ht : ∀ i, IntegrableOn (fun t : TripLength => t) (policy i)
      (gn21CycleMarkLaw theorem2BothStatesContinuousMix theorem2BothStatesContinuousMix i) := by
    intro i
    fin_cases i <;> simpa [gn21CycleMarkLaw] using witness_time_integrable.restrict
  have hp : ∀ i, IntegrableOn (multiplicativePricing (bothStateMultiplier i))
      (policy i) (gn21CycleMarkLaw theorem2BothStatesContinuousMix theorem2BothStatesContinuousMix i) := by
    intro i
    exact integrableOn_multiplicativePricing _ _ _ (ht i)
  have h := PositiveTripLawBridge.ae_calendar_lifetime_original_aggregate
    theorem2BothStatesContinuousMix theorem2BothStatesContinuousMix
    theorem2BothStatesContinuousMix_acceptAll_mass theorem2BothStatesContinuousMix_acceptAll_mass
    4 4 ((1 : ℝ) / 4) ((1 : ℝ) / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    initial (fun i => multiplicativePricing (bothStateMultiplier i)) policy
    hmeas hsubset hw ht hp
  filter_upwards [h] with seed hseed
  simpa [bothStateReward, gn21AggregateMultiplicativeDynamicReward_apply,
    theorem2BothStatesContinuousMu, bothStateArrival] using hseed.2




/- Moment bounds for the two-state fixed witness. -/
open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.TwoCutoffWitness
open scoped ENNReal

theorem witness_conditional_switch_bounds :
    (195 : ℝ) / 1000 ≤ theorem2BothStatesContinuousQShort ∧
      theorem2BothStatesContinuousQShort ≤ (199 : ℝ) / 1000 ∧
      (474 : ℝ) / 1000 ≤ theorem2BothStatesContinuousQLong ∧
      theorem2BothStatesContinuousQLong ≤ (477 : ℝ) / 1000 := by
  letI : IsFiniteMeasure theorem2BothStatesContinuousShortUniform := ⟨by
    rw [theorem2BothStatesContinuousShortUniform_mass_univ]; norm_num⟩
  letI : IsFiniteMeasure theorem2BothStatesContinuousLongUniform := ⟨by
    rw [theorem2BothStatesContinuousLongUniform_mass_univ]; norm_num⟩
  have hshort : ∀ᵐ t ∂theorem2BothStatesContinuousShortUniform, t ∈ shortSupport := by
    rw [theorem2BothStatesContinuousShortUniform]
    exact (Measure.ae_ennreal_smul_measure_iff (by norm_num : (50 : ℝ≥0∞) ≠ 0)).2
      (ae_restrict_mem measurableSet_Icc)
  have hlong : ∀ᵐ t ∂theorem2BothStatesContinuousLongUniform, t ∈ longSupport := by
    rw [theorem2BothStatesContinuousLongUniform]
    exact (Measure.ae_ennreal_smul_measure_iff (by norm_num : (50 : ℝ≥0∞) ≠ 0)).2
      (ae_restrict_mem measurableSet_Icc)
  have hslo := integral_mono_ae (integrable_const ((195 : ℝ) / 1000))
    integrable_theorem2BothStatesContinuousSwitch_shortUniform
    (hshort.mono fun x hx => (short_interval_switch_bounds x hx.1 hx.2).1)
  have hshi := integral_mono_ae integrable_theorem2BothStatesContinuousSwitch_shortUniform
    (integrable_const ((199 : ℝ) / 1000))
    (hshort.mono fun x hx => (short_interval_switch_bounds x hx.1 hx.2).2)
  have hllo := integral_mono_ae (integrable_const ((474 : ℝ) / 1000))
    integrable_theorem2BothStatesContinuousSwitch_longUniform
    (hlong.mono fun x hx => (long_interval_switch_bounds x hx.1 hx.2).1)
  have hlhi := integral_mono_ae integrable_theorem2BothStatesContinuousSwitch_longUniform
    (integrable_const ((477 : ℝ) / 1000))
    (hlong.mono fun x hx => (long_interval_switch_bounds x hx.1 hx.2).2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [theorem2BothStatesContinuousQShort, Measure.real,
      theorem2BothStatesContinuousShortUniform_mass_univ] using hslo
  · simpa [theorem2BothStatesContinuousQShort, Measure.real,
      theorem2BothStatesContinuousShortUniform_mass_univ] using hshi
  · simpa [theorem2BothStatesContinuousQLong, Measure.real,
      theorem2BothStatesContinuousLongUniform_mass_univ] using hllo
  · simpa [theorem2BothStatesContinuousQLong, Measure.real,
      theorem2BothStatesContinuousLongUniform_mass_univ] using hlhi


theorem candidate_low_exit_identity :
    gn21ExitWeightIntegral theorem2BothStatesContinuousMix 4
      ((1 : ℝ) / 4) ((1 : ℝ) / 4) (rejectLongTripsPolicy 2) =
    candidateLowExit theorem2BothStatesContinuousQShort := by
  unfold gn21ExitWeightIntegral candidateLowExit theorem2BothStatesContinuousQShort
  rw [theorem2BothStatesContinuousMix_rejectLong_integral]
  simp only [theorem2BothStatesContinuousSwitch]
  ring

theorem candidate_high_exit_identity :
    gn21ExitWeightIntegral theorem2BothStatesContinuousMix 4
      ((1 : ℝ) / 4) ((1 : ℝ) / 4) (rejectShortTripsPolicy 2) =
    candidateHighExit theorem2BothStatesContinuousQLong := by
  unfold gn21ExitWeightIntegral candidateHighExit theorem2BothStatesContinuousQLong
  rw [theorem2BothStatesContinuousMix_rejectShort_integral]
  simp only [theorem2BothStatesContinuousSwitch]
  ring

theorem candidate_low_time_identity :
    gn21ScaledStateTime theorem2BothStatesContinuousMix 4 (rejectLongTripsPolicy 2) = 3 := by
  unfold gn21ScaledStateTime
  rw [theorem2BothStatesContinuousMix_time_rejectLong]
  norm_num

theorem candidate_high_time_identity :
    gn21ScaledStateTime theorem2BothStatesContinuousMix 4 (rejectShortTripsPolicy 2) = 13 := by
  unfold gn21ScaledStateTime
  rw [theorem2BothStatesContinuousMix_time_rejectShort]
  norm_num

theorem candidate_low_earning_identity :
    gn21ScaledStateEarning theorem2BothStatesContinuousMix 4 (multiplicativePricing 1)
      (rejectLongTripsPolicy 2) = 2 := by
  rw [gn21ScaledStateEarning_multiplicativePricing, candidate_low_time_identity]
  norm_num

theorem candidate_high_earning_identity :
    gn21ScaledStateEarning theorem2BothStatesContinuousMix 4 (multiplicativePricing 4)
      (rejectShortTripsPolicy 2) = 48 := by
  rw [gn21ScaledStateEarning_multiplicativePricing, candidate_high_time_identity]
  norm_num

theorem both_state_candidate_rate :
    bothStateReward twoBinCandidate =
      candidateRate theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong := by
  unfold bothStateReward
  rw [gn21AggregateMultiplicativeDynamicReward_apply]
  change gn21MeasuredAggregateRewardPrimitives
    theorem2BothStatesContinuousMix theorem2BothStatesContinuousMix 4 4
    ((1 : ℝ) / 4) ((1 : ℝ) / 4) (multiplicativePricing 1) (multiplicativePricing 4)
    (rejectLongTripsPolicy 2) (rejectShortTripsPolicy 2) = _
  unfold gn21MeasuredAggregateRewardPrimitives
  rw [candidate_low_exit_identity, candidate_high_exit_identity,
    candidate_low_time_identity, candidate_high_time_identity,
    candidate_low_earning_identity, candidate_high_earning_identity]
  unfold gn21AggregateDynamicReward candidateRate
  ring

theorem short_support_time_moment : scaledTimeMoment shortSupport = 2 := by
  unfold scaledTimeMoment
  rw [← setIntegral_congr_set witness_short_cutoff_ae]
  change 4 * singleStateTripTime theorem2BothStatesContinuousMix (rejectLongTripsPolicy 2) = 2
  rw [theorem2BothStatesContinuousMix_time_rejectLong]
  norm_num

theorem long_support_time_moment : scaledTimeMoment longSupport = 12 := by
  unfold scaledTimeMoment
  rw [← setIntegral_congr_set witness_long_cutoff_ae]
  change 4 * singleStateTripTime theorem2BothStatesContinuousMix (rejectShortTripsPolicy 2) = 12
  rw [theorem2BothStatesContinuousMix_time_rejectShort]
  norm_num

theorem short_support_switch_moment :
    (1 : ℝ) / 4 + scaledSwitchMoment shortSupport =
      candidateLowExit theorem2BothStatesContinuousQShort := by
  unfold scaledSwitchMoment
  rw [← setIntegral_congr_set witness_short_cutoff_ae]
  change gn21ExitWeightIntegral theorem2BothStatesContinuousMix 4
    ((1 : ℝ) / 4) ((1 : ℝ) / 4) (rejectLongTripsPolicy 2) = _
  exact candidate_low_exit_identity

theorem long_support_switch_moment :
    (1 : ℝ) / 4 + scaledSwitchMoment longSupport =
      candidateHighExit theorem2BothStatesContinuousQLong := by
  unfold scaledSwitchMoment
  rw [← setIntegral_congr_set witness_long_cutoff_ae]
  change gn21ExitWeightIntegral theorem2BothStatesContinuousMix 4
    ((1 : ℝ) / 4) ((1 : ℝ) / 4) (rejectShortTripsPolicy 2) = _
  exact candidate_high_exit_identity




open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.TwoCutoffWitness


/-- Candidate support-bin time and exit identities, using the existing cutoff
integrals and the checked a.e. cutoff/bin equivalences. -/
theorem support_bin_baseline_identities :
    scaledTimeMoment shortSupport = 2 ∧
    scaledTimeMoment longSupport = 12 ∧
    (1 : ℝ) / 4 + scaledSwitchMoment shortSupport =
      candidateLowExit theorem2BothStatesContinuousQShort ∧
    (1 : ℝ) / 4 + scaledSwitchMoment longSupport =
      candidateHighExit theorem2BothStatesContinuousQLong := by
  exact ⟨short_support_time_moment, long_support_time_moment,
    short_support_switch_moment, long_support_switch_moment⟩

/-- The independently defined gap agrees with the actual aggregate reward. -/
theorem both_state_reward_as_policy_quotient (σ : Fin 2 → TripPolicy) :
    bothStateReward σ = policyNumerator (σ 0) (σ 1) / policyDenominator (σ 0) (σ 1) := by
  unfold bothStateReward
  rw [gn21AggregateMultiplicativeDynamicReward_apply]
  change gn21MeasuredAggregateRewardPrimitives
    theorem2BothStatesContinuousMix theorem2BothStatesContinuousMix 4 4
    ((1 : ℝ) / 4) ((1 : ℝ) / 4) (multiplicativePricing 1) (multiplicativePricing 4)
    (σ 0) (σ 1) = _
  unfold gn21MeasuredAggregateRewardPrimitives gn21AggregateDynamicReward
    policyNumerator policyDenominator scaledTimeMoment scaledSwitchMoment
  simp only [gn21ExitWeightIntegral, gn21ScaledStateTime, gn21ScaledStateEarning,
    singleStateTripPayment_multiplicativePricing, theorem2BothStatesContinuousSwitch,
    singleStateTripTime]
  congr 1 <;> ring

theorem witness_switch_integral_nonneg (A : TripPolicy) :
    0 ≤ ∫ x in A, theorem2BothStatesContinuousSwitch x ∂theorem2BothStatesContinuousMix := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae witness_support_two_bins] with x hx
  apply theorem2BothStatesContinuousSwitch_nonneg_of_nonneg
  rcases hx with hs | hl
  · linarith [hs.1]
  · linarith [hl.1]

theorem policy_denominator_positive
    (P0 P1 : TripPolicy) (hm0 : MeasurableSet P0) (hm1 : MeasurableSet P1)
    (hsub0 : P0 ⊆ acceptAllPolicy) (hsub1 : P1 ⊆ acceptAllPolicy) :
    0 < policyDenominator P0 P1 := by
  have hq0 := witness_switch_integral_nonneg P0
  have hq1 := witness_switch_integral_nonneg P1
  have ht0 := singleStateTripTime_nonneg_of_subset_acceptAll
    theorem2BothStatesContinuousMix P0 hm0 hsub0
  have ht1 := singleStateTripTime_nonneg_of_subset_acceptAll
    theorem2BothStatesContinuousMix P1 hm1 hsub1
  have hQ0 : 0 < (1 : ℝ) / 4 + scaledSwitchMoment P0 := by
    unfold scaledSwitchMoment
    linarith
  have hQ1 : 0 < (1 : ℝ) / 4 + scaledSwitchMoment P1 := by
    unfold scaledSwitchMoment
    linarith
  have hT0 : 0 < 1 + scaledTimeMoment P0 := by
    unfold scaledTimeMoment
    unfold singleStateTripTime at ht0
    linarith
  have hT1 : 0 < 1 + scaledTimeMoment P1 := by
    unfold scaledTimeMoment
    unfold singleStateTripTime at ht1
    linarith
  unfold policyDenominator
  exact add_pos (mul_pos hQ0 hT1) (mul_pos hQ1 hT0)

theorem two_bin_candidate_feasible : dynamicFeasibleOpenPolicy twoBinCandidate := by
  intro i
  fin_cases i
  · change rejectLongTripsPolicy 2 ⊆ acceptAllPolicy ∧ IsOpen (rejectLongTripsPolicy 2)
    constructor
    · intro x hx; exact hx.1
    · unfold rejectLongTripsPolicy; exact isOpen_Ioi.inter isOpen_Iio
  · change rejectShortTripsPolicy 2 ⊆ acceptAllPolicy ∧ IsOpen (rejectShortTripsPolicy 2)
    constructor
    · intro x hx; exact hx.1
    · unfold rejectShortTripsPolicy; exact isOpen_Ioi.inter isOpen_Ioi

/-- The candidate's support-bin representation has zero gap at its own rate. -/
theorem candidate_support_gap_zero :
    policyGap (candidateRate theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong)
      shortSupport longSupport = 0 := by
  obtain ⟨hT0, hT1, hQ0, hQ1⟩ := support_bin_baseline_identities
  have hb := witness_conditional_switch_bounds
  have he := candidate_exit_bounds theorem2BothStatesContinuousQShort
    theorem2BothStatesContinuousQLong hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hd : 13 * candidateLowExit theorem2BothStatesContinuousQShort +
      3 * candidateHighExit theorem2BothStatesContinuousQLong ≠ 0 := by
    have hpos : 0 < 13 * candidateLowExit theorem2BothStatesContinuousQShort +
        3 * candidateHighExit theorem2BothStatesContinuousQLong := by linarith [he.1, he.2.2.1]
    exact ne_of_gt hpos
  unfold policyGap policyDenominator policyNumerator
  simp only [hT0, hT1, hQ0, hQ1]
  have hr : candidateRate theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong *
        (candidateLowExit theorem2BothStatesContinuousQShort * (1 + 12) +
          candidateHighExit theorem2BothStatesContinuousQLong * (1 + 2)) -
      (candidateLowExit theorem2BothStatesContinuousQShort * (4 * 12) +
        candidateHighExit theorem2BothStatesContinuousQLong * 2) =
      candidateRate theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong *
        (13 * candidateLowExit theorem2BothStatesContinuousQShort +
          3 * candidateHighExit theorem2BothStatesContinuousQLong) -
      (48 * candidateLowExit theorem2BothStatesContinuousQShort +
        2 * candidateHighExit theorem2BothStatesContinuousQLong) := by ring
  rw [hr]
  unfold candidateRate
  rw [div_mul_cancel₀ _ hd]
  ring

/-- Aggregate optimality over all feasible open policies. Source-lifetime
interpretation is separately supplied policy-by-policy by the calendar bridge. -/
theorem two_bin_candidate_aggregate_optimal :
    dynamicOpenOptimal bothStateReward twoBinCandidate := by
  refine ⟨two_bin_candidate_feasible, ?_⟩
  intro ρ hρ
  obtain ⟨hT0, hT1, hQ0, hQ1⟩ := support_bin_baseline_identities
  have hb := witness_conditional_switch_bounds
  have he := candidate_exit_bounds theorem2BothStatesContinuousQShort
    theorem2BothStatesContinuousQLong hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hr := candidate_rate_bounds theorem2BothStatesContinuousQShort
    theorem2BothStatesContinuousQLong hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hc := policy_gap_difference_nonnegative_and_unique
    (candidateRate theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong)
    (candidateLowExit theorem2BothStatesContinuousQShort)
    (candidateHighExit theorem2BothStatesContinuousQLong)
    (ρ 0) (ρ 1) (hρ 0).2.measurableSet (hρ 1).2.measurableSet
    hT0 hT1 hQ0 hQ1 hr.1 hr.2 he.1 he.2.1 he.2.2.1 he.2.2.2
  have hgap : 0 ≤ policyGap
      (candidateRate theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong)
      (ρ 0) (ρ 1) := by
    rw [candidate_support_gap_zero] at hc
    linarith [hc.1]
  have hd := policy_denominator_positive (ρ 0) (ρ 1)
    (hρ 0).2.measurableSet (hρ 1).2.measurableSet (hρ 0).1 (hρ 1).1
  rw [both_state_reward_as_policy_quotient ρ, both_state_candidate_rate]
  apply (div_le_iff₀ hd).2
  unfold policyGap at hgap
  linarith



open AppliedModelingLib MeasureTheory GN21DriverSurgePricing
open GN21DriverSurgePricing.TwoCutoffWitness
open GN21DriverSurgePricing.PositiveTripLawBridge GN21DriverSurgePricing.StructuredCalendarPricing
open scoped ENNReal


/-- Each optimal cutoff accepts and rejects exactly half of the witness law. -/
theorem two_bin_candidate_shapes_and_masses :
    rejectsLongTrips 2 (twoBinCandidate 0) ∧
      rejectsShortTrips 2 (twoBinCandidate 1) ∧
      singleStateTripMass theorem2BothStatesContinuousMix (twoBinCandidate 0) = (1 : ℝ) / 2 ∧
      singleStateTripMass theorem2BothStatesContinuousMix (acceptAllPolicy \ twoBinCandidate 0) = (1 : ℝ) / 2 ∧
      singleStateTripMass theorem2BothStatesContinuousMix (twoBinCandidate 1) = (1 : ℝ) / 2 ∧
      singleStateTripMass theorem2BothStatesContinuousMix (acceptAllPolicy \ twoBinCandidate 1) = (1 : ℝ) / 2 := by
  letI : IsFiniteMeasure theorem2BothStatesContinuousMix := ⟨by
    rw [theorem2BothStatesContinuousMix_mass_univ]; norm_num⟩
  have hs0 : rejectLongTripsPolicy 2 ⊆ acceptAllPolicy := by
    intro x hx; exact hx.1
  have hs1 : rejectShortTripsPolicy 2 ⊆ acceptAllPolicy := by
    intro x hx; exact hx.1
  have hr0 : singleStateTripMass theorem2BothStatesContinuousMix
      (acceptAllPolicy \ rejectLongTripsPolicy 2) = (1 : ℝ) / 2 := by
    rw [singleStateTripMass_acceptAll_diff theorem2BothStatesContinuousMix
      (rejectLongTripsPolicy 2) hs0 (measurableSet_rejectLongTripsPolicy 2)
      (measure_ne_top _ _), theorem2BothStatesContinuousMix_acceptAll_mass,
      theorem2BothStatesContinuousMix_rejectLong_mass]
    norm_num
  have hr1 : singleStateTripMass theorem2BothStatesContinuousMix
      (acceptAllPolicy \ rejectShortTripsPolicy 2) = (1 : ℝ) / 2 := by
    rw [singleStateTripMass_acceptAll_diff theorem2BothStatesContinuousMix
      (rejectShortTripsPolicy 2) hs1 (measurableSet_rejectShortTripsPolicy 2)
      (measure_ne_top _ _), theorem2BothStatesContinuousMix_acceptAll_mass,
      theorem2BothStatesContinuousMix_rejectShort_mass]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [twoBinCandidate, witnessPolicy, rejectLongTripsPolicy, hx]
  · intro x hx
    simp [twoBinCandidate, witnessPolicy, rejectShortTripsPolicy, hx]
  · simpa [twoBinCandidate, witnessPolicy] using theorem2BothStatesContinuousMix_rejectLong_mass
  · simpa [twoBinCandidate, witnessPolicy] using hr0
  · simpa [twoBinCandidate, witnessPolicy] using theorem2BothStatesContinuousMix_rejectShort_mass
  · simpa [twoBinCandidate, witnessPolicy] using hr1


/-- Both unilateral deviations belong to the source's open-policy domain. -/
theorem both_state_unilateral_deviations_feasible :
    dynamicFeasibleOpenPolicy lowOnlyDeviation ∧ dynamicFeasibleOpenPolicy highOnlyDeviation := by
  constructor
  · intro i
    fin_cases i
    · change rejectLongTripsPolicy 2 ⊆ acceptAllPolicy ∧ IsOpen (rejectLongTripsPolicy 2)
      exact ⟨fun _ hx => hx.1, isOpen_Ioi.inter isOpen_Iio⟩
    · change acceptAllPolicy ⊆ acceptAllPolicy ∧ IsOpen acceptAllPolicy
      exact ⟨Set.Subset.rfl, isOpen_Ioi⟩
  · intro i
    fin_cases i
    · change acceptAllPolicy ⊆ acceptAllPolicy ∧ IsOpen acceptAllPolicy
      exact ⟨Set.Subset.rfl, isOpen_Ioi⟩
    · change rejectShortTripsPolicy 2 ⊆ acceptAllPolicy ∧ IsOpen (rejectShortTripsPolicy 2)
      exact ⟨fun _ hx => hx.1, isOpen_Ioi.inter isOpen_Ioi⟩

theorem both_state_accept_all_exit :
    gn21ExitWeightIntegral theorem2BothStatesContinuousMix 4
      ((1 : ℝ) / 4) ((1 : ℝ) / 4) acceptAllPolicy =
      acceptAllExit theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong := by
  unfold gn21ExitWeightIntegral acceptAllExit theorem2BothStatesContinuousQShort
    theorem2BothStatesContinuousQLong
  rw [theorem2BothStatesContinuousMix_acceptAll_integral]
  · simp only [theorem2BothStatesContinuousSwitch]
    ring
  · exact integrable_theorem2BothStatesContinuousSwitch_shortUniform
  · exact integrable_theorem2BothStatesContinuousSwitch_longUniform

theorem both_state_accept_all_time :
    gn21ScaledStateTime theorem2BothStatesContinuousMix 4 acceptAllPolicy = 15 := by
  unfold gn21ScaledStateTime
  rw [theorem2BothStatesContinuousMix_time_acceptAll]
  norm_num

theorem both_state_accept_all_low_earning :
    gn21ScaledStateEarning theorem2BothStatesContinuousMix 4
      (multiplicativePricing 1) acceptAllPolicy = 14 := by
  rw [gn21ScaledStateEarning_multiplicativePricing, both_state_accept_all_time]
  norm_num

theorem both_state_accept_all_high_earning :
    gn21ScaledStateEarning theorem2BothStatesContinuousMix 4
      (multiplicativePricing 4) acceptAllPolicy = 56 := by
  rw [gn21ScaledStateEarning_multiplicativePricing, both_state_accept_all_time]
  norm_num

/-- The fixed instance satisfies the source's surge-dominance premise. -/
theorem both_state_source_surge_dominance :
    gn21SourceSurgeStateDominance theorem2BothStatesContinuousMu bothStateArrival
      (fun i => multiplicativePricing (bothStateMultiplier i)) := by
  letI : IsFiniteMeasure theorem2BothStatesContinuousMix := ⟨by
    rw [theorem2BothStatesContinuousMix_mass_univ]; norm_num⟩
  have hmass : singleStateTripMass theorem2BothStatesContinuousMix acceptAllPolicy ≠ 0 := by
    rw [theorem2BothStatesContinuousMix_acceptAll_mass]; norm_num
  have hprod : (4 : ℝ) * singleStateTripMass theorem2BothStatesContinuousMix acceptAllPolicy ≠ 0 := by
    rw [theorem2BothStatesContinuousMix_acceptAll_mass]; norm_num
  have hright : gn21MeasuredStateRewardRate theorem2BothStatesContinuousMix 4
      (multiplicativePricing 4) acceptAllPolicy = (56 : ℝ) / 15 := by
    rw [gn21MeasuredStateRewardRate_eq_scaled_primitives
      theorem2BothStatesContinuousMix 4 (multiplicativePricing 4) acceptAllPolicy hmass hprod,
      both_state_accept_all_high_earning, both_state_accept_all_time]
  unfold gn21SourceSurgeStateDominance
  refine ⟨acceptAllPolicy, Set.Subset.rfl, isOpen_Ioi, ?_⟩
  intro P hP hopen
  change gn21MeasuredStateRewardRate theorem2BothStatesContinuousMix 4
      (multiplicativePricing 1) P <
    gn21MeasuredStateRewardRate theorem2BothStatesContinuousMix 4
      (multiplicativePricing 4) acceptAllPolicy
  rw [hright]
  have hnonneg : 0 ≤ singleStateTripMass theorem2BothStatesContinuousMix P := by
    unfold singleStateTripMass
    exact ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hnonneg with hzero | hpositive
  · have hz : singleStateTripMass theorem2BothStatesContinuousMix P = 0 := hzero.symm
    have hm : theorem2BothStatesContinuousMix P = 0 :=
      measure_zero_of_singleStateTripMass_eq_zero_of_ne_top hz (measure_ne_top _ _)
    have hp : singleStateTripPayment theorem2BothStatesContinuousMix (multiplicativePricing 1) P = 0 :=
      singleStateTripPayment_eq_zero_of_measure_zero theorem2BothStatesContinuousMix
        (multiplicativePricing 1) P hm
    rw [gn21MeasuredStateRewardRate_eq_zero_of_payment_zero
      theorem2BothStatesContinuousMix 4 (multiplicativePricing 1) P hp]
    norm_num
  · have ht : IntegrableOn (fun x : TripLength => x) P theorem2BothStatesContinuousMix :=
      witness_time_integrable.restrict
    have hp : IntegrableOn (multiplicativePricing 1) P theorem2BothStatesContinuousMix :=
      integrableOn_multiplicativePricing theorem2BothStatesContinuousMix 1 P ht
    have hupper := gn21MeasuredStateRewardRate_le_of_pointwise_payment_le_rate
      theorem2BothStatesContinuousMix 4 (multiplicativePricing 1) P 1
      (by norm_num) hopen.measurableSet hP hpositive ht hp
      (by norm_num) (by intro x hx; simp [multiplicativePricing])
    linarith

theorem both_state_all_reward : bothStateReward acceptAllDynamicPolicy = (7 : ℝ) / 3 := by
  unfold bothStateReward
  rw [gn21AggregateMultiplicativeDynamicReward_apply]
  change gn21MeasuredAggregateRewardPrimitives
    theorem2BothStatesContinuousMix theorem2BothStatesContinuousMix 4 4
    ((1 : ℝ) / 4) ((1 : ℝ) / 4) (multiplicativePricing 1) (multiplicativePricing 4)
    acceptAllPolicy acceptAllPolicy = _
  unfold gn21MeasuredAggregateRewardPrimitives
  rw [both_state_accept_all_exit,
    both_state_accept_all_time,
    both_state_accept_all_low_earning, both_state_accept_all_high_earning]
  unfold gn21AggregateDynamicReward
  have hb := witness_conditional_switch_bounds
  have hA : 0 < acceptAllExit theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong := by
    unfold acceptAllExit
    linarith [hb.1, hb.2.2.1]
  have hden : acceptAllExit theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong * 15 +
      acceptAllExit theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong * 15 ≠ 0 := by positivity
  apply (div_eq_iff_mul_eq hden).2
  ring

theorem both_state_low_deviation_reward :
    bothStateReward lowOnlyDeviation =
      (56 * candidateLowExit theorem2BothStatesContinuousQShort +
        2 * acceptAllExit theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong) /
      (15 * candidateLowExit theorem2BothStatesContinuousQShort +
        3 * acceptAllExit theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong) := by
  unfold bothStateReward
  rw [gn21AggregateMultiplicativeDynamicReward_apply]
  change gn21MeasuredAggregateRewardPrimitives
    theorem2BothStatesContinuousMix theorem2BothStatesContinuousMix 4 4
    ((1 : ℝ) / 4) ((1 : ℝ) / 4) (multiplicativePricing 1) (multiplicativePricing 4)
    (rejectLongTripsPolicy 2) acceptAllPolicy = _
  unfold gn21MeasuredAggregateRewardPrimitives
  rw [candidate_low_exit_identity, both_state_accept_all_exit,
    candidate_low_time_identity, both_state_accept_all_time,
    candidate_low_earning_identity, both_state_accept_all_high_earning]
  unfold gn21AggregateDynamicReward
  congr 1 <;> ring

theorem both_state_high_deviation_reward :
    bothStateReward highOnlyDeviation =
      (48 * acceptAllExit theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong +
        14 * candidateHighExit theorem2BothStatesContinuousQLong) /
      (13 * acceptAllExit theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong +
        15 * candidateHighExit theorem2BothStatesContinuousQLong) := by
  unfold bothStateReward
  rw [gn21AggregateMultiplicativeDynamicReward_apply]
  change gn21MeasuredAggregateRewardPrimitives
    theorem2BothStatesContinuousMix theorem2BothStatesContinuousMix 4 4
    ((1 : ℝ) / 4) ((1 : ℝ) / 4) (multiplicativePricing 1) (multiplicativePricing 4)
    acceptAllPolicy (rejectShortTripsPolicy 2) = _
  unfold gn21MeasuredAggregateRewardPrimitives
  rw [both_state_accept_all_exit, candidate_high_exit_identity,
    both_state_accept_all_time, candidate_high_time_identity,
    both_state_accept_all_low_earning, candidate_high_earning_identity]
  unfold gn21AggregateDynamicReward
  congr 1 <;> ring

/-- The two separate single-state deviations both strictly beat accept-all. -/
theorem both_state_unilateral_deviations_profitable :
    dynamicProfitableDeviation bothStateReward lowOnlyDeviation ∧
      dynamicProfitableDeviation bothStateReward highOnlyDeviation := by
  have hb := witness_conditional_switch_bounds
  have h := unilateral_cutoff_improvements theorem2BothStatesContinuousQShort
    theorem2BothStatesContinuousQLong hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  constructor
  · unfold dynamicProfitableDeviation
    rw [both_state_all_reward, both_state_low_deviation_reward]
    exact h.1
  · unfold dynamicProfitableDeviation
    rw [both_state_all_reward, both_state_high_deviation_reward]
    exact h.2

theorem both_state_not_incentive_compatible :
    ¬ dynamicIncentiveCompatible bothStateReward :=
  not_dynamicIncentiveCompatible_of_profitableDeviation
    bothStateReward lowOnlyDeviation both_state_unilateral_deviations_profitable.1

/-- A fixed source-feasible aggregate improvement remains a strict calendar
improvement on the intersection of its event and the accept-all event. -/
theorem calendar_profitable_deviation_of_aggregate
    (initial : Fin 2) (ρ : Fin 2 → TripPolicy)
    (hρ : dynamicFeasibleOpenPolicy ρ)
    (hdev : dynamicProfitableDeviation bothStateReward ρ) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure
      (positiveTripLaw theorem2BothStatesContinuousMix)
      (positiveTripLaw theorem2BothStatesContinuousMix)
      4 4 ((1 : ℝ) / 4) ((1 : ℝ) / 4),
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) acceptAllDynamicPolicy seed <
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) ρ seed := by
  have hall : dynamicFeasibleOpenPolicy acceptAllDynamicPolicy := by
    intro i
    exact ⟨Set.Subset.rfl, isOpen_Ioi⟩
  have hbase := both_state_calendar_matches_aggregate initial acceptAllDynamicPolicy hall
  have hpolicy := both_state_calendar_matches_aggregate initial ρ hρ
  filter_upwards [hbase, hpolicy] with seed hbase_seed hpolicy_seed
  rw [hbase_seed, hpolicy_seed]
  exact hdev

/-- The two stated unilateral deviations improve calendar lifetime reward;
the displayed event is only the finite intersection for these fixed policies. -/
theorem both_state_unilateral_deviations_profitable_calendar (initial : Fin 2) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure
      (positiveTripLaw theorem2BothStatesContinuousMix)
      (positiveTripLaw theorem2BothStatesContinuousMix)
      4 4 ((1 : ℝ) / 4) ((1 : ℝ) / 4),
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) acceptAllDynamicPolicy seed <
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) lowOnlyDeviation seed ∧
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) acceptAllDynamicPolicy seed <
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) highOnlyDeviation seed := by
  have hlow := calendar_profitable_deviation_of_aggregate initial lowOnlyDeviation
    both_state_unilateral_deviations_feasible.1 both_state_unilateral_deviations_profitable.1
  have hhigh := calendar_profitable_deviation_of_aggregate initial highOnlyDeviation
    both_state_unilateral_deviations_feasible.2 both_state_unilateral_deviations_profitable.2
  filter_upwards [hlow, hhigh] with seed hlow_seed hhigh_seed
  exact ⟨hlow_seed, hhigh_seed⟩

/-- The actual source-law calendar reward of the fixed optimizer, for each
initial state, equals the aggregate optimum almost surely. -/
theorem both_state_candidate_calendar (initial : Fin 2) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure
      (positiveTripLaw theorem2BothStatesContinuousMix)
      (positiveTripLaw theorem2BothStatesContinuousMix)
      4 4 ((1 : ℝ) / 4) ((1 : ℝ) / 4),
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) twoBinCandidate seed =
          candidateRate theorem2BothStatesContinuousQShort theorem2BothStatesContinuousQLong := by
  have h := both_state_calendar_matches_aggregate initial twoBinCandidate two_bin_candidate_feasible
  filter_upwards [h] with seed hseed
  rw [both_state_candidate_rate] at hseed
  exact hseed

/-- Compare the candidate to one fixed feasible policy on the intersection of
their two per-policy probability-one events. -/
theorem both_state_candidate_calendar_dominates_fixed_policy
    (initial : Fin 2) (ρ : Fin 2 → TripPolicy) (hρ : dynamicFeasibleOpenPolicy ρ) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure
      (positiveTripLaw theorem2BothStatesContinuousMix)
      (positiveTripLaw theorem2BothStatesContinuousMix)
      4 4 ((1 : ℝ) / 4) ((1 : ℝ) / 4),
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) ρ seed ≤
      calendarLifetime (positiveTripLaw theorem2BothStatesContinuousMix)
        (positiveTripLaw theorem2BothStatesContinuousMix) initial
        (fun i => multiplicativePricing (bothStateMultiplier i)) twoBinCandidate seed := by
  have hc := both_state_calendar_matches_aggregate initial twoBinCandidate two_bin_candidate_feasible
  have hp := both_state_calendar_matches_aggregate initial ρ hρ
  filter_upwards [hc, hp] with seed hcseed hpseed
  rw [hcseed, hpseed]
  exact two_bin_candidate_aggregate_optimal.2 ρ hρ

theorem both_state_seed_measure_probability : IsProbabilityMeasure bothStateSeedMeasure := by
  letI : IsProbabilityMeasure (positiveTripLaw theorem2BothStatesContinuousMix) :=
    isProbabilityMeasure_positiveTripLaw theorem2BothStatesContinuousMix
      theorem2BothStatesContinuousMix_acceptAll_mass
  unfold bothStateSeedMeasure
  exact isProbabilityMeasure_gn21RawCycleSeedMeasure
    (positiveTripLaw theorem2BothStatesContinuousMix)
    (positiveTripLaw theorem2BothStatesContinuousMix)
    4 4 ((1 : ℝ) / 4) ((1 : ℝ) / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end GN21DriverSurgePricing.TwoCutoffWitness

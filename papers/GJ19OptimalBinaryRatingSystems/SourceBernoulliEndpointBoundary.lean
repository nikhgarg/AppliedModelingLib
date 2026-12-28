import GJ19OptimalBinaryRatingSystems.AuditInterface

/-!
# Bernoulli rate-function support at deterministic endpoints

The real logarithmic formula represents Bernoulli relative entropy only on
its valid support. Its total-real evaluation can be negative at deterministic
probabilities. Restricting only the threshold to the unit interval leaves
this defect unchanged. The actual finite-law Legendre rate assigns infinity
to an interior empirical success rate under a deterministic Bernoulli law.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open AppliedModelingLib.Probability

/-- Bernoulli relative entropy as the actual finite-law Legendre rate.
The probability bounds are source domain constraints; support values and
infinity are determined by the law, not by a logarithm convention. -/
def sourceBernoulliLawRate (a b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : WithTop ℝ :=
  finiteRateFunctionTop (realBernoulliPMF b hb0 hb1) binaryRatingScore a

theorem sourceBernoulliLawRate_nonneg (a b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (0 : WithTop ℝ) ≤ sourceBernoulliLawRate a b hb0 hb1 :=
  finiteRateFunctionTop_nonneg _ _ _

/-- On the open probability support, the law rate is exactly the printed
Bernoulli logarithmic formula. -/
theorem sourceBernoulliLawRate_eq_real_formula_interior {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    sourceBernoulliLawRate a b hb0.le hb1.le = (sourceBernoulliKL a b : WithTop ℝ) :=
  finiteRateFunctionTop_realBernoulliPMF_binaryRatingScore_eq_bernoulliKL hb0 hb1 ha0 ha1

private theorem bernoulli_zero_law_score_const (r : Bool)
    (hr : 0 < (realBernoulliPMF 0 (by norm_num) (by norm_num) r).toReal) :
    binaryRatingScore r = 0 := by
  cases r <;> norm_num [realBernoulliPMF, binaryRatingScore] at hr ⊢
  change (0 : ℝ) < 0 at hr
  exact (lt_irrefl 0) hr

private theorem bernoulli_one_law_score_const (r : Bool)
    (hr : 0 < (realBernoulliPMF 1 (by norm_num) (by norm_num) r).toReal) :
    binaryRatingScore r = 1 := by
  cases r <;> norm_num [realBernoulliPMF, binaryRatingScore] at hr ⊢
  change (0 : ℝ) < ((1 : ENNReal) - 1).toReal at hr
  simp at hr

theorem sourceBernoulliLawRate_zero_probability {a : ℝ} (ha : a ≠ 0) :
    sourceBernoulliLawRate a 0 (by norm_num) (by norm_num) = ⊤ :=
  finiteRateFunctionTop_eq_top_of_support_score_eq_const_of_ne _ _ 0 a
    bernoulli_zero_law_score_const ha

theorem sourceBernoulliLawRate_one_probability {a : ℝ} (ha : a ≠ 1) :
    sourceBernoulliLawRate a 1 (by norm_num) (by norm_num) = ⊤ :=
  finiteRateFunctionTop_eq_top_of_support_score_eq_const_of_ne _ _ 1 a
    bernoulli_one_law_score_const ha

theorem sourceBernoulliLawRate_zero_zero :
    sourceBernoulliLawRate 0 0 (by norm_num) (by norm_num) = 0 :=
  finiteRateFunctionTop_eq_zero_of_support_score_eq_const _ _ 0 bernoulli_zero_law_score_const

theorem sourceBernoulliLawRate_one_one :
    sourceBernoulliLawRate 1 1 (by norm_num) (by norm_num) = 0 :=
  finiteRateFunctionTop_eq_zero_of_support_score_eq_const _ _ 1 bernoulli_one_law_score_const

/-- Total real logarithms do not implement the zero-probability support
convention for Bernoulli relative entropy. -/
theorem sourceBernoulliKL_half_zero_eq_neg_log_two_half :
    sourceBernoulliKL (1 / 2) 0 = -(Real.log 2) / 2 := by
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    simp
  norm_num [sourceBernoulliKL, bernoulliKL, hlog]
  ring

theorem sourceBernoulliKL_half_zero_negative :
    sourceBernoulliKL (1 / 2) 0 < 0 := by
  rw [sourceBernoulliKL_half_zero_eq_neg_log_two_half]
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

/-- Threshold-support restriction alone does not repair endpoint values. -/
theorem sourceBernoulliKLTop_half_zero_eq_neg_log_two_half :
    sourceBernoulliKLTop (1 / 2) 0 = ((-(Real.log 2) / 2 : ℝ) : WithTop ℝ) := by
  have ha : 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [sourceBernoulliKLTop, if_pos ha, sourceBernoulliKL_half_zero_eq_neg_log_two_half]

/-- The actual degenerate Bernoulli law has infinite rate at an impossible
interior empirical success probability. -/
theorem bernoulli_zero_law_half_finiteRateFunctionTop_eq_top :
    finiteRateFunctionTop (realBernoulliPMF 0 (by norm_num) (by norm_num))
      binaryRatingScore (1 / 2) = ⊤ := by
  exact sourceBernoulliLawRate_zero_probability (by norm_num)

theorem sourceBernoulliKLTop_half_zero_ne_actual_rate :
    sourceBernoulliKLTop (1 / 2) 0 ≠
      finiteRateFunctionTop (realBernoulliPMF 0 (by norm_num) (by norm_num))
        binaryRatingScore (1 / 2) := by
  rw [sourceBernoulliKLTop_half_zero_eq_neg_log_two_half,
    bernoulli_zero_law_half_finiteRateFunctionTop_eq_top]
  exact WithTop.coe_ne_top

end
end GJ19OptimalBinaryRatingSystems

import GJ19OptimalBinaryRatingSystems.SourceBernoulliEndpointBoundary
import GJ19OptimalBinaryRatingSystems.PairwiseBoundaryRates

/-!
# Closed empirical-success support of the actual Bernoulli law rate

The empirical targets `0` and `1` have rates equal to the negative logarithms
of their native Bernoulli atom masses. Targets outside `[0,1]` are impossible
under every source Bernoulli law, including the deterministic laws, and have
infinite extended rate. These are consequences of the finite-law Legendre
definition, not conventions imposed on the legacy total-real KL formula.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open AppliedModelingLib.Probability

/-- At empirical success target zero, the native failure atom gives the
endpoint rate. The probability may itself be zero, but not one. -/
theorem sourceBernoulliLawRate_zero_target {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    sourceBernoulliLawRate 0 b hb0 hb1.le = ((-Real.log (1 - b) : ℝ) : WithTop ℝ) := by
  apply finiteRateFunctionTop_eq_neg_log_pmfProb_score_eq_zero_of_support_nonneg
  · intro r _hr
    cases r <;> norm_num [binaryRatingScore]
  · exact realBernoulliPMF_binaryRatingScore_zero_prob b hb0 hb1.le
  · exact sub_pos.mpr hb1

/-- At empirical success target one, the native success atom gives the
endpoint rate. The probability may itself be one, but not zero. -/
theorem sourceBernoulliLawRate_one_target {b : ℝ}
    (hb0 : 0 < b) (hb1 : b ≤ 1) :
    sourceBernoulliLawRate 1 b hb0.le hb1 = ((-Real.log b : ℝ) : WithTop ℝ) := by
  apply pairwise_finiteRateFunctionTop_eq_neg_log_upper_atom
  · intro r _hr
    cases r <;> norm_num [binaryRatingScore]
  · exact realBernoulliPMF_binaryRatingScore_one_prob b hb0.le hb1
  · exact hb0

/-- Every binary score exceeds a negative empirical-success target, hence
the actual finite-law rate is infinite below the unit interval. -/
theorem sourceBernoulliLawRate_eq_top_of_target_neg {a b : ℝ}
    (ha : a < 0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    sourceBernoulliLawRate a b hb0 hb1 = ⊤ := by
  unfold sourceBernoulliLawRate
  rw [finiteRateFunctionTop_score_eq_shift_at_score]
  apply finiteRateFunctionTop_eq_top_of_support_pos
  intro r _hr
  cases r <;> norm_num [binaryRatingScore] <;> linarith

/-- Every binary score lies below an empirical-success target greater than
one, hence reflection gives infinite actual finite-law rate above support. -/
theorem sourceBernoulliLawRate_eq_top_of_one_lt_target {a b : ℝ}
    (ha : 1 < a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    sourceBernoulliLawRate a b hb0 hb1 = ⊤ := by
  unfold sourceBernoulliLawRate
  rw [pairwise_finiteRateFunctionTop_reflect_at_threshold]
  apply finiteRateFunctionTop_eq_top_of_support_pos
  intro r _hr
  cases r <;> norm_num [binaryRatingScore] <;> linarith

/-- Source probability bounds do not make impossible empirical targets
finite: the actual law rate is infinity everywhere outside `[0,1]`. -/
theorem sourceBernoulliLawRate_eq_top_of_target_not_mem_unit {a b : ℝ}
    (ha : a ∉ Set.Icc (0 : ℝ) 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    sourceBernoulliLawRate a b hb0 hb1 = ⊤ := by
  rcases not_and_or.mp ha with hnegative | habove
  · exact sourceBernoulliLawRate_eq_top_of_target_neg (lt_of_not_ge hnegative) hb0 hb1
  · exact sourceBernoulliLawRate_eq_top_of_one_lt_target (lt_of_not_ge habove) hb0 hb1

end

end GJ19OptimalBinaryRatingSystems

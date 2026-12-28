import GGSG19TopThree.MainTheorems

namespace GGSG19TopThree

open AppliedModelingLib.Probability
open scoped BigOperators

noncomputable section

/-- The Chernoff bound at an extended rate. At infinite rate even a single
ballot suffices. An empty sample gives the trivial bound one at any rate. -/
def finiteSampleBound (n : ℕ) : WithTop ℝ → ℝ :=
  WithTop.recTopCoe (if n = 0 then 1 else 0) (fun r => Real.exp (-(n : ℝ) * r))

/-- Proposition 2, including the case of a perfectly separated pair.
A positive error probability bounds every dual value by -log(error)/n.
Taking the supremum in WithTop therefore also handles infinite rates. -/
theorem pairwiseError_le_finiteSampleBound
    {Signal : Type*} [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (hiScore loScore : Signal → ℝ)
    (hmean : 0 ≤ AppliedModelingLib.pmfExp law (fun s => hiScore s - loScore s))
    (n : ℕ) {r : WithTop ℝ} (hr : r ≤ pairwiseScoringExtendedRate law hiScore loScore) :
    pairwiseScoringErrorProb law hiScore loScore n ≤ finiteSampleBound n r := by
  let gap : Signal → ℝ := fun s => hiScore s - loScore s
  let p := pairwiseScoringErrorProb law hiScore loScore n
  have hbasic : p ≤ 1 := AppliedModelingLib.pmfProb_le_one
    (AppliedModelingLib.pmfProduct (Fin n) Signal law)
    (fun sample => finiteIidScoreSum gap sample ≤ 0)
  by_cases hn : n = 0
  · have h : finiteSampleBound n r = 1 := by
      subst n
      induction r <;> simp [finiteSampleBound]
    rw [h]
    exact hbasic
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases hp : 0 < p
  · have hb : r ≤ ((-Real.log p / n : ℝ) : WithTop ℝ) := by
      refine hr.trans ?_
      unfold pairwiseScoringExtendedRate finiteRateFunctionTop
      refine csSup_le ⟨(finiteLegendreValue law gap 0 0 : WithTop ℝ), ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨z, rfl⟩
      apply WithTop.coe_le_coe.mpr
      apply (le_div_iff₀ hn').mpr
      change finiteLegendreValue law gap 0 z * n ≤ -Real.log p
      simp only [finiteLegendreValue, mul_zero, zero_sub]
      rcases le_total z 0 with hz | hz
      · have h : Real.log p ≤ -(n : ℝ) * (-finiteLogMGF law gap z) :=
          (Real.log_le_iff_le_exp hp).mpr
            (pairwiseScoringErrorProb_le_exp_of_nonpos_dual_rate_le
              law hiScore loScore hz le_rfl n)
        linarith
      · have hz' := finiteLogMGF_nonneg_of_nonneg_dual_of_pmfExp_nonneg law gap hmean hz
        exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz') hn'.le).trans
          (neg_nonneg.mpr (Real.log_nonpos hp.le hbasic))
    have hne : r ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hb (WithTop.coe_lt_top _))
    lift r to ℝ using hne
    have h := (le_div_iff₀ hn').mp (WithTop.coe_le_coe.mp hb)
    exact (Real.log_le_iff_le_exp hp).mp (by linarith)
  · apply (le_of_not_gt hp).trans
    induction r
    · simp [finiteSampleBound, hn]
    · exact (Real.exp_pos _).le

/-- Proposition 4. A pair that never makes a mistake cannot reduce the
minimum rate. If every pair is separated, the bound is zero for n > 0. -/
theorem outcomeError_le_card_sq_mul_finiteSampleBound
    {Pair Candidate Signal : Type*} [Fintype Pair] [Nonempty Pair]
    [Fintype Candidate] [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (score : Candidate → Signal → ℝ) (hi lo : Pair → Candidate)
    (hmean : ∀ i, 0 ≤ AppliedModelingLib.pmfExp law
      (fun s => score (hi i) s - score (lo i) s))
    (hcard : Fintype.card Pair ≤ Fintype.card Candidate ^ 2) (n : ℕ) :
    (∑ i : Pair, finiteScoreGapPairwiseErrorProb law score (hi i) (lo i) n) ≤
      (Fintype.card Candidate : ℝ) ^ 2 * finiteSampleBound n
        (finiteOutcomeLearningExtendedRate
          (fun i => pairwiseScoringExtendedRate law (score (hi i)) (score (lo i)))) := by
  let rates := fun i => pairwiseScoringExtendedRate law (score (hi i)) (score (lo i))
  let r := finiteOutcomeLearningExtendedRate rates
  have hnonneg : 0 ≤ finiteSampleBound n r := by
    generalize hr : r = x
    induction x
    · simp [finiteSampleBound]; split <;> norm_num
    · exact (Real.exp_pos _).le
  calc
    _ ≤ ∑ _i : Pair, finiteSampleBound n r := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact pairwiseError_le_finiteSampleBound law (score (hi i)) (score (lo i))
        (hmean i) n (finiteOutcomeLearningExtendedRate_le rates i)
    _ = (Fintype.card Pair : ℝ) * finiteSampleBound n r := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnonneg

end
end GGSG19TopThree

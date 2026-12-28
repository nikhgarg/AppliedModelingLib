import GGSG19TopThree.MainTheorems

namespace GGSG19TopThree

open scoped BigOperators
open AppliedModelingLib.Probability

noncomputable section

/--
Extended Legendre rates are monotone under pointwise log-MGF domination.  This
does not assume a finite real infimum: if the static log-MGF is unbounded
below, its extended rate is `⊤`.
-/
theorem finiteRateFunctionTop_mono_of_logMGF_le
    {StaticSignal RandomSignal : Type*}
    [Fintype StaticSignal] [DecidableEq StaticSignal]
    [Fintype RandomSignal] [DecidableEq RandomSignal]
    (staticLaw : PMF StaticSignal) (randomLaw : PMF RandomSignal)
    (staticGap : StaticSignal → ℝ) (randomGap : RandomSignal → ℝ)
    (hlog : ∀ z : ℝ,
      finiteLogMGF staticLaw staticGap z ≤
        finiteLogMGF randomLaw randomGap z) :
    finiteRateFunctionTop randomLaw randomGap 0 ≤
      finiteRateFunctionTop staticLaw staticGap 0 := by
  unfold finiteRateFunctionTop
  refine csSup_le ⟨(finiteLegendreValue randomLaw randomGap 0 0 : WithTop ℝ), ⟨0, rfl⟩⟩ ?_
  intro value hvalue
  rcases hvalue with ⟨z, rfl⟩
  have hpoint :
      finiteLegendreValue randomLaw randomGap 0 z ≤
        finiteLegendreValue staticLaw staticGap 0 z := by
    simp only [finiteLegendreValue]
    linarith [hlog z]
  exact (WithTop.coe_le_coe.mpr hpoint).trans
    (finiteRateFunctionTop_ge_eval staticLaw staticGap 0 z)

/-- The extended finite outcome rate is monotone under pairwise domination. -/
theorem finiteOutcomeLearningExtendedRate_mono
    {Pair : Type*} [Fintype Pair] [Nonempty Pair]
    {lowRate highRate : Pair → WithTop ℝ}
    (hpair : ∀ pair, lowRate pair ≤ highRate pair) :
    finiteOutcomeLearningExtendedRate lowRate ≤
      finiteOutcomeLearningExtendedRate highRate := by
  unfold finiteOutcomeLearningExtendedRate
  exact Finset.le_inf' _ _ (fun pair hpair_mem =>
    (Finset.inf'_le _ hpair_mem).trans (hpair pair))

/--
Extended-rate version of the source Theorem 1 Jensen step for an arbitrary
finite outcome pair set.  It retains the source finite randomized mechanism
but permits a strict-support static boundary, whose rate is `⊤`.
-/
theorem randomizedScoringActual_outcomeExtendedRate_le_static_of_weighted_score
    {Pair Rule Signal : Type*} [Fintype Pair] [Nonempty Pair]
    [Fintype Rule] [DecidableEq Rule] [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (weight : Rule → ℝ)
    (gap : Pair → Rule → Signal → ℝ)
    (staticGap : Pair → Signal → ℝ)
    (hstatic :
      ∀ pair signal,
        staticGap pair signal =
          ∑ rule : Rule, weight rule * gap pair rule signal)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1) :
    finiteOutcomeLearningExtendedRate
        (fun pair =>
          finiteRateFunctionTop
            (randomizedScoringSamplingLaw law weight hweight hsum)
            (fun signal : Rule × Signal => gap pair signal.1 signal.2) 0) ≤
      finiteOutcomeLearningExtendedRate
        (fun pair => finiteRateFunctionTop law (staticGap pair) 0) := by
  apply finiteOutcomeLearningExtendedRate_mono
  intro pair
  apply finiteRateFunctionTop_mono_of_logMGF_le
  intro z
  rw [randomizedScoringSamplingLaw_finiteLogMGF_eq_mixtureLogMGF
    law weight hweight hsum (gap pair) z]
  exact finiteLogMGF_weightedScore_le_randomizedScoringMixtureLogMGF
    law weight (gap pair) (staticGap pair) z
    (hstatic pair) hweight hsum

end

end GGSG19TopThree

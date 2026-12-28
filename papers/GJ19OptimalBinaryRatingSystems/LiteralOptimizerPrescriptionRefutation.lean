import GJ19OptimalBinaryRatingSystems.LiteralCellInfimumRefutation
import GJ19OptimalBinaryRatingSystems.SourceGeneralAdjacentRate

/-! General level-domain and literal KL bridges for the printed raw optimizer
prescription. No endpoint-normalization premise is imposed on competitors. -/

namespace GJ19OptimalBinaryRatingSystems
noncomputable section
open Set Filter MeasureTheory AppliedModelingLib AppliedModelingLib.Probability
open AppliedModelingLib.Optimization
open scoped Topology Classical

def literalStrictProbabilityLevels {N : ℕ} (level : Fin N → ℝ) : Prop :=
  StrictMono level ∧ ∀ i, 0 ≤ level i ∧ level i ≤ 1

/-- Normalizing the extremes weakly improves the minimum for every strict
bounded level vector and every positive numerical coefficient vector. -/
theorem literalGeneralClosedObjective_le_normalized {m : ℕ} (hm : 0 < m)
    (level coefficient : Fin (m + 2) → ℝ)
    (hlevel : literalStrictProbabilityLevels level) (hc : ∀ i, 0 < coefficient i) :
    sourceGeneralFiniteAdjacentRateObjective hm level coefficient ≤
      binaryEndpointAwareAdjacentRateObjective (sourceNormalizeEndpointLevels level) coefficient := by
  apply le_finiteMin
  intro i
  exact (finiteMin_le _ i).trans
    (sourceNormalizeEndpointLevels_old_adjacent_rate_le hm level coefficient hlevel.1 hlevel.2 hc i)

theorem literalGeneralClosedObjective_eq_endpoint {m : ℕ} (hm : 0 < m)
    (level coefficient : Fin (m + 2) → ℝ) (hl : BinaryEndpointLevelVector level)
    (hc : ∀ i, 0 < coefficient i) :
    sourceGeneralFiniteAdjacentRateObjective hm level coefficient =
      binaryEndpointAwareAdjacentRateObjective level coefficient := by
  unfold sourceGeneralFiniteAdjacentRateObjective binaryEndpointAwareAdjacentRateObjective
  congr 1
  funext i
  exact endpointNormalized_closedRate_eq_adjacentRate hm level coefficient hl hc i

/-- An endpoint maximizer is a genuine global maximizer over the entire
original strict bounded probability domain. This is numerical raw optimization;
no essential-coefficient substitution or actual population rate is assumed. -/
theorem literalEndpointMaximizer_global_closed {m : ℕ} (hm : 0 < m)
    (coefficient level : Fin (m + 2) → ℝ) (hc : ∀ i, 0 < coefficient i)
    (hmax : IsMaximizerOn BinaryEndpointLevelVector
      (fun t => binaryEndpointAwareAdjacentRateObjective t coefficient) level) :
    IsMaximizerOn literalStrictProbabilityLevels
      (fun t => sourceGeneralFiniteAdjacentRateObjective hm t coefficient) level := by
  refine ⟨⟨sourceEndpointLevels_strictMono hmax.1,
    sourceEndpointLevels_probability_bounds hmax.1⟩, ?_⟩
  intro alt halt
  change sourceGeneralFiniteAdjacentRateObjective hm alt coefficient ≤
    sourceGeneralFiniteAdjacentRateObjective hm level coefficient
  rw [literalGeneralClosedObjective_eq_endpoint hm level coefficient hmax.1 hc]
  exact (literalGeneralClosedObjective_le_normalized hm alt coefficient halt hc).trans
    (hmax.2 _ (sourceNormalizeEndpointLevels_feasible hm alt halt.1 halt.2))

/-- A fixed Bernoulli Legendre affine minorant is below KL everywhere on the
closed threshold interval, including a=0 and a=1. -/
theorem literalBernoulli_legendre_le_KL {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    finiteLegendreValue (realBernoulliPMF p hp0.le hp1.le) binaryRatingScore a z ≤
      bernoulliKL a p := by
  by_cases ha0 : a = 0
  · subst a
    have hlog := Real.log_le_log (sub_pos.mpr hp1)
      (le_add_of_nonneg_right (mul_pos hp0 (Real.exp_pos z)).le)
    simpa [finiteLegendreValue, finiteLogMGF_realBernoulliPMF_binaryRatingScore,
      bernoulliKL, Real.log_inv] using neg_le_neg hlog
  by_cases ha1 : a = 1
  · subst a
    have hpe : 0 < p * Real.exp z := mul_pos hp0 (Real.exp_pos _)
    have hlog := Real.log_le_log hpe
      (show p * Real.exp z ≤ (1 - p) + p * Real.exp z by linarith)
    rw [Real.log_mul hp0.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    simpa [finiteLegendreValue, finiteLogMGF_realBernoulliPMF_binaryRatingScore,
      bernoulliKL, Real.log_inv] using (show z - Real.log ((1 - p) + p * Real.exp z) ≤
        -Real.log p by linarith)
  have ha0' : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
  have ha1' : a < 1 := lt_of_le_of_ne ha.2 ha1
  have hd := finiteLogMGF_realBernoulliPMF_binaryRatingScore_hasDerivAt_inverse
    p a hp0 hp1 ha0' ha1'
  have hb := finiteLegendreValue_bddAbove_of_logMGF_hasDerivAt _ _ _ _ hd
  rw [← finiteRateFunction_realBernoulliPMF_binaryRatingScore_eq_bernoulliKL hp0 hp1 ha0' ha1']
  exact finiteRateFunction_ge_eval _ _ _ _ hb

/-- Global minimum bound for the actual literal weighted KL expression.
The dual balance is discharged at the existing weighted common threshold. -/
theorem literalWeightedKL_closed_lower {gHi gLo pHi pLo a : ℝ}
    (hgHi : 0 < gHi) (hgLo : 0 < gLo)
    (hHi0 : 0 < pHi) (hHi1 : pHi < 1) (hLo0 : 0 < pLo) (hLo1 : pLo < 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    weightedBernoulliClosedThresholdRate gHi gLo pHi pLo ≤
      gHi * bernoulliKL a pHi + gLo * bernoulliKL a pLo := by
  let q := weightedBernoulliCommonThreshold gHi gLo pHi pLo
  let zHi := binaryLogMGFDerivativeArg pHi q
  let zLo := binaryLogMGFDerivativeArg pLo q
  have hq0 : 0 < q := weightedBernoulliCommonThreshold_pos hHi0 hHi1 hLo0 hLo1
  have hq1 : q < 1 := weightedBernoulliCommonThreshold_lt_one hHi0 hHi1 hLo0 hLo1
  have hHi := literalBernoulli_legendre_le_KL hHi0 hHi1 ha zHi
  have hLo := literalBernoulli_legendre_le_KL hLo0 hLo1 ha zLo
  have eHi := finiteLegendreValue_realBernoulliPMF_binaryRatingScore_inverse_eq_bernoulliKL
    hHi0 hHi1 hq0 hq1
  have eLo := finiteLegendreValue_realBernoulliPMF_binaryRatingScore_inverse_eq_bernoulliKL
    hLo0 hLo1 hq0 hq1
  have bal : gHi * zHi = -(gLo * zLo) :=
    weightedBernoulliCommonThreshold_dual_balance (add_pos hgHi hgLo).ne' hHi0 hHi1 hLo0 hLo1
  have val := twoBernoulliThresholdRate_weightedCommonThreshold_eq_closed
    (add_pos hgHi hgLo).ne' hHi0 hHi1 hLo0 hLo1
  change gHi * bernoulliKL q pHi + gLo * bernoulliKL q pLo = _ at val
  change finiteLegendreValue _ _ q zHi = _ at eHi
  change finiteLegendreValue _ _ q zLo = _ at eLo
  unfold finiteLegendreValue at hHi hLo eHi eLo
  rw [← val]
  calc
    _ = gHi * (zHi * q - finiteLogMGF (realBernoulliPMF pHi hHi0.le hHi1.le)
          binaryRatingScore zHi) +
        gLo * (zLo * q - finiteLogMGF (realBernoulliPMF pLo hLo0.le hLo1.le)
          binaryRatingScore zLo) := by rw [eHi, eLo]
    _ = gHi * (zHi * a - finiteLogMGF (realBernoulliPMF pHi hHi0.le hHi1.le)
          binaryRatingScore zHi) +
        gLo * (zLo * a - finiteLogMGF (realBernoulliPMF pLo hLo0.le hLo1.le)
          binaryRatingScore zLo) := by
      nlinarith [congrArg (fun x => x * a) bal, congrArg (fun x => x * q) bal]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hHi hgHi.le)
      (mul_le_mul_of_nonneg_left hLo hgLo.le)

def literalWeightedKLInf (gHi gLo pHi pLo : ℝ) : EReal :=
  ⨅ a : ℝ, (gHi : EReal) * literalBernoulliKL a pHi +
    (gLo : EReal) * literalBernoulliKL a pLo

/-- Interior means: the original support-correct threshold infimum equals
the closed rate, with its global lower bound proved rather than supplied. -/
theorem literalWeightedKLInf_interior {gHi gLo pHi pLo : ℝ}
    (hgHi : 0 < gHi) (hgLo : 0 < gLo)
    (hHi0 : 0 < pHi) (hHi1 : pHi < 1) (hLo0 : 0 < pLo) (hLo1 : pLo < 1) :
    literalWeightedKLInf gHi gLo pHi pLo =
      (weightedBernoulliClosedThresholdRate gHi gLo pHi pLo : EReal) := by
  have hkl (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
      literalBernoulliKL a p = (bernoulliKL a p : EReal) := by
    simp [literalBernoulliKL, ha, hp0.ne', ne_of_lt hp1]
  apply le_antisymm
  · let q := weightedBernoulliCommonThreshold gHi gLo pHi pLo
    have hq : q ∈ Icc (0 : ℝ) 1 :=
      ⟨(weightedBernoulliCommonThreshold_pos hHi0 hHi1 hLo0 hLo1).le,
        (weightedBernoulliCommonThreshold_lt_one hHi0 hHi1 hLo0 hLo1).le⟩
    calc
      _ ≤ (gHi : EReal) * literalBernoulliKL q pHi +
          (gLo : EReal) * literalBernoulliKL q pLo := iInf_le _ q
      _ = _ := by
        rw [hkl q hq pHi hHi0 hHi1, hkl q hq pLo hLo0 hLo1, ← EReal.coe_mul,
          ← EReal.coe_mul, ← EReal.coe_add]
        exact congrArg (fun r : ℝ => (r : EReal))
          (twoBernoulliThresholdRate_weightedCommonThreshold_eq_closed
            (add_pos hgHi hgLo).ne' hHi0 hHi1 hLo0 hLo1)
  · apply le_iInf
    intro a
    by_cases ha : a ∈ Icc (0 : ℝ) 1
    · rw [hkl a ha pHi hHi0 hHi1, hkl a ha pLo hLo0 hLo1,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr
        (literalWeightedKL_closed_lower hgHi hgLo hHi0 hHi1 hLo0 hLo1 ha)
    · simp [literalBernoulliKL, ha, EReal.coe_mul_top_of_pos hgHi,
        EReal.coe_mul_top_of_pos hgLo]

theorem literalWeightedKLInf_low_zero {gHi gLo p : ℝ}
    (hgHi : 0 < gHi) (hgLo : 0 < gLo) (hp0 : 0 < p) (hp1 : p < 1) :
    literalWeightedKLInf gHi gLo p 0 = ((gHi * (-Real.log (1 - p)) : ℝ) : EReal) := by
  have h0 : (gHi : EReal) * literalBernoulliKL 0 p +
      (gLo : EReal) * literalBernoulliKL 0 0 =
        ((gHi * (-Real.log (1 - p)) : ℝ) : EReal) := by
    rw [literalBernoulliKL_zero hp0 hp1]
    simp [literalBernoulliKL, EReal.coe_mul]
  apply le_antisymm
  · exact (iInf_le _ (0 : ℝ)).trans_eq h0
  · apply le_iInf
    intro a
    by_cases ha : a = 0
    · subst a; exact le_of_eq h0.symm
    · by_cases hmem : a ∈ Icc (0 : ℝ) 1
      · simp [literalBernoulliKL, ha, hmem, hp0.ne', ne_of_lt hp1,
          EReal.coe_mul_top_of_pos hgLo, ← EReal.coe_mul]
      · simp [literalBernoulliKL, hmem, EReal.coe_mul_top_of_pos hgHi,
          EReal.coe_mul_top_of_pos hgLo]

theorem literalWeightedKLInf_high_one {gHi gLo p : ℝ}
    (hgHi : 0 < gHi) (hgLo : 0 < gLo) (hp0 : 0 < p) (hp1 : p < 1) :
    literalWeightedKLInf gHi gLo 1 p = ((gLo * (-Real.log p) : ℝ) : EReal) := by
  have h1 : (gHi : EReal) * literalBernoulliKL 1 1 +
      (gLo : EReal) * literalBernoulliKL 1 p =
        ((gLo * (-Real.log p) : ℝ) : EReal) := by
    simp [literalBernoulliKL, hp0.ne', ne_of_lt hp1, bernoulliKL,
      Real.log_inv, EReal.coe_mul]
  apply le_antisymm
  · exact (iInf_le _ (1 : ℝ)).trans_eq h1
  · apply le_iInf
    intro a
    by_cases ha : a = 1
    · subst a; exact le_of_eq h1.symm
    · by_cases hmem : a ∈ Icc (0 : ℝ) 1
      · simp [literalBernoulliKL, ha, hmem, hp0.ne', ne_of_lt hp1,
          EReal.coe_mul_top_of_pos hgHi, ← EReal.coe_mul]
      · simp [literalBernoulliKL, hmem, EReal.coe_mul_top_of_pos hgHi,
          EReal.coe_mul_top_of_pos hgLo]

/-- Complete nonperfect ordered bounded-pair bridge. It includes both
deterministic endpoint branches and imposes no interiority assumption. -/
theorem literalWeightedKLInf_nonperfect {gHi gLo pHi pLo : ℝ}
    (hgHi : 0 < gHi) (hgLo : 0 < gLo)
    (hLo0 : 0 ≤ pLo) (hord : pLo < pHi) (hHi1 : pHi ≤ 1)
    (hnp : 0 < pLo ∨ pHi < 1) :
    literalWeightedKLInf gHi gLo pHi pLo =
      (weightedBernoulliClosedThresholdRate gHi gLo pHi pLo : EReal) := by
  by_cases hlo : pLo = 0
  · subst pLo
    have hhi : pHi < 1 := hnp.resolve_left (by simp)
    rw [literalWeightedKLInf_low_zero hgHi hgLo hord hhi,
      weightedBernoulliClosedThresholdRate_low_zero hgHi hgLo hhi]
  · have hlo0 : 0 < pLo := lt_of_le_of_ne hLo0 (Ne.symm hlo)
    by_cases hhi : pHi = 1
    · subst pHi
      rw [literalWeightedKLInf_high_one hgHi hgLo hlo0 hord,
        weightedBernoulliClosedThresholdRate_high_one hgHi hgLo hlo0]
    · exact literalWeightedKLInf_interior hgHi hgLo (hlo0.trans hord)
        (lt_of_le_of_ne hHi1 hhi) hlo0 (hord.trans_le hHi1)

def literalNumericalAdjacentKLRate {N : ℕ} (level coefficient : Fin N → ℝ) : EReal :=
  Finset.univ.inf fun ij : Fin N × Fin N =>
    if ij.2.val = ij.1.val + 1 then
      literalWeightedKLInf (coefficient ij.2) (coefficient ij.1) (level ij.2) (level ij.1)
    else ⊤

theorem literalAdjacentKLInf_eq_closed {m : ℕ} (hm : 0 < m)
    (level coefficient : Fin (m + 2) → ℝ)
    (hl : literalStrictProbabilityLevels level) (hc : ∀ i, 0 < coefficient i)
    (i : Fin (m + 1)) :
    literalWeightedKLInf (coefficient (adjacentHighIndex i)) (coefficient (adjacentLowIndex i))
      (level (adjacentHighIndex i)) (level (adjacentLowIndex i)) =
      (weightedBernoulliClosedThresholdRate
        (coefficient (adjacentHighIndex i)) (coefficient (adjacentLowIndex i))
        (level (adjacentHighIndex i)) (level (adjacentLowIndex i)) : EReal) := by
  apply literalWeightedKLInf_nonperfect (hc _) (hc _) (hl.2 _).1
    (hl.1 (by simp [adjacentLowIndex, adjacentHighIndex])) (hl.2 _).2
  by_cases hi : i.val = 0
  · right
    exact sourceStrictLevels_lt_one_of_not_last level hl.1 hl.2 _ (by
      change i.val + 1 ≠ m + 1; omega)
  · left
    exact sourceStrictLevels_pos_of_not_first level hl.1 hl.2 _ hi

/-- The original extended KL minimum equals the numerical general closed
objective on the full source probability domain with at least three levels. -/
theorem literalNumericalAdjacentKLRate_eq_closed {m : ℕ} (hm : 0 < m)
    (level coefficient : Fin (m + 2) → ℝ)
    (hl : literalStrictProbabilityLevels level) (hc : ∀ i, 0 < coefficient i) :
    literalNumericalAdjacentKLRate level coefficient =
      (sourceGeneralFiniteAdjacentRateObjective hm level coefficient : EReal) := by
  let f := fun i : Fin (m + 1) => weightedBernoulliClosedThresholdRate
    (coefficient (adjacentHighIndex i)) (coefficient (adjacentLowIndex i))
    (level (adjacentHighIndex i)) (level (adjacentLowIndex i))
  change _ = (finiteMin f : EReal)
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_finiteMin_eq f
    calc
      _ ≤ literalWeightedKLInf (coefficient (adjacentHighIndex i))
          (coefficient (adjacentLowIndex i)) (level (adjacentHighIndex i))
          (level (adjacentLowIndex i)) := by
        have H := Finset.inf_le
          (f := fun ij : Fin (m + 2) × Fin (m + 2) =>
            if ij.2.val = ij.1.val + 1 then
              literalWeightedKLInf (coefficient ij.2) (coefficient ij.1) (level ij.2) (level ij.1)
            else (⊤ : EReal))
          (by simp : (adjacentLowIndex i, adjacentHighIndex i) ∈ Finset.univ)
        simpa [literalNumericalAdjacentKLRate, adjacentLowIndex, adjacentHighIndex] using H
      _ = (f i : EReal) := literalAdjacentKLInf_eq_closed hm level coefficient hl hc i
      _ = _ := by rw [hi]
  · apply Finset.le_inf
    intro ij _
    by_cases hij : ij.2.val = ij.1.val + 1
    · let i : Fin (m + 1) := ⟨ij.1.val, by have H := ij.2.isLt; omega⟩
      have hlo : adjacentLowIndex i = ij.1 := Fin.ext rfl
      have hhi : adjacentHighIndex i = ij.2 := Fin.ext hij.symm
      rw [if_pos hij, ← hlo, ← hhi, literalAdjacentKLInf_eq_closed hm level coefficient hl hc i]
      exact EReal.coe_le_coe_iff.mpr (finiteMin_le f i)
    · simp [hij]

/-- The missing domain bridge: every endpoint raw maximizer maximizes the
literal original KL infimum over ALL strict bounded source levels. -/
theorem literalEndpointMaximizer_global_KL {m : ℕ} (hm : 0 < m)
    (coefficient level : Fin (m + 2) → ℝ) (hc : ∀ i, 0 < coefficient i)
    (hmax : IsMaximizerOn BinaryEndpointLevelVector
      (fun t => binaryEndpointAwareAdjacentRateObjective t coefficient) level) :
    literalStrictProbabilityLevels level ∧
      ∀ alt : Fin (m + 2) → ℝ, literalStrictProbabilityLevels alt →
        literalNumericalAdjacentKLRate alt coefficient ≤ literalNumericalAdjacentKLRate level coefficient := by
  have hg := literalEndpointMaximizer_global_closed hm coefficient level hc hmax
  refine ⟨hg.1, ?_⟩
  intro alt halt
  rw [literalNumericalAdjacentKLRate_eq_closed hm alt coefficient halt hc,
    literalNumericalAdjacentKLRate_eq_closed hm level coefficient hg.1 hc]
  exact EReal.coe_le_coe_iff.mpr (hg.2 alt halt)

/-- Conversely, normalizing any global literal-KL maximizer gives an actual
endpoint-class maximizer. It suffices that the old vector weakly improves;
strict improvement or uniqueness of the unnormalized optimizer is unnecessary. -/
theorem literalGlobalKLMaximizer_normalized_endpoint {m : ℕ} (hm : 0 < m)
    (coefficient level : Fin (m + 2) → ℝ) (hc : ∀ i, 0 < coefficient i)
    (hl : literalStrictProbabilityLevels level)
    (hmax : ∀ alt : Fin (m + 2) → ℝ, literalStrictProbabilityLevels alt →
      literalNumericalAdjacentKLRate alt coefficient ≤ literalNumericalAdjacentKLRate level coefficient) :
    IsMaximizerOn BinaryEndpointLevelVector
      (fun t => binaryEndpointAwareAdjacentRateObjective t coefficient)
      (sourceNormalizeEndpointLevels level) := by
  refine ⟨sourceNormalizeEndpointLevels_feasible hm level hl.1 hl.2, ?_⟩
  intro alt halt
  have hAlt : literalStrictProbabilityLevels alt :=
    ⟨sourceEndpointLevels_strictMono halt, sourceEndpointLevels_probability_bounds halt⟩
  have h := hmax alt hAlt
  rw [literalNumericalAdjacentKLRate_eq_closed hm alt coefficient hAlt hc,
    literalNumericalAdjacentKLRate_eq_closed hm level coefficient hl hc] at h
  have h' := EReal.coe_le_coe_iff.mp h
  rw [literalGeneralClosedObjective_eq_endpoint hm alt coefficient halt hc] at h'
  exact h'.trans (literalGeneralClosedObjective_le_normalized hm level coefficient hl hc)

/-- Literal ordinary-infimum numerical input for the realized source cells. -/
def literalRawSourceDesignRate {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ) (g : ℝ → ℝ) : EReal :=
  literalOriginalAdjacentKLRate (sourceRatingCurve hN cut level) g level

/-- The actual fibers, including their lower cutpoints, prove the numerical
coefficient vector is independent of the chosen strict probability levels. -/
theorem literalRawSourceDesignRate_eq_numerical {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last N) = 1)
    (level : Fin N → ℝ) (hl : literalStrictProbabilityLevels level)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    literalRawSourceDesignRate hN cut level g =
      literalNumericalAdjacentKLRate level (fun i => g (cut i.castSucc)) := by
  have hc : literalOrdinaryCellCoefficient (sourceRatingCurve hN cut level) g level =
      fun i => g (cut i.castSucc) := funext fun i =>
    literalOrdinaryCellCoefficient_sourceRatingCurve hN cut hcut hzero hone level hl.1 hl.2 g hg i
  change literalNumericalAdjacentKLRate level
    (literalOrdinaryCellCoefficient (sourceRatingCurve hN cut level) g level) = _
  rw [hc]

/-- The already checked four-cell raw maximizer is global for the literal
source objective over every strict bounded source probability vector. -/
theorem literalFourLevelRaw_maximizer_global_source
    (level : Fin 4 → ℝ)
    (hmax : IsMaximizerOn BinaryEndpointLevelVector
      (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) level) :
    literalStrictProbabilityLevels level ∧
      ∀ alt : Fin 4 → ℝ, literalStrictProbabilityLevels alt →
        literalRawSourceDesignRate (by norm_num : 0 < 4) fourLevelCuts alt fourLevelJump ≤
          literalRawSourceDesignRate (by norm_num : 0 < 4) fourLevelCuts level fourLevelJump := by
  have H := literalEndpointMaximizer_global_KL (by norm_num : 0 < 2)
    fourLevelRaw level fourLevelRaw_pos hmax
  have hc : (fun i : Fin 4 => fourLevelJump (fourLevelCuts i.castSucc)) = fourLevelRaw := by
    funext i
    fin_cases i <;> norm_num [fourLevelJump, fourLevelCuts, fourLevelRaw]
  refine ⟨H.1, ?_⟩
  intro alt halt
  rw [literalRawSourceDesignRate_eq_numerical _ fourLevelCuts fourLevelCuts_strict
      (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts]) alt halt
      fourLevelJump fourLevelJump_source,
    literalRawSourceDesignRate_eq_numerical _ fourLevelCuts fourLevelCuts_strict
      (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts]) level H.1
      fourLevelJump fourLevelJump_source, hc]
  exact H.2 alt halt

def literalSourceDesignGap {N : ℕ} (hN : 0 < N) (cut : Fin (N + 1) → ℝ)
    (level : Fin N → ℝ) (hl : literalStrictProbabilityLevels level)
    (g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : ℕ → ℝ :=
  literalSourcePopulationGap (sourceRatingCurve hN cut level) g
    (fun θ _ => sourceRatingCurve_probability_bounds hN cut level hl.2 θ) w

def literalSourceDesignValue {N : ℕ} (hN : 0 < N) (cut : Fin (N + 1) → ℝ)
    (level : Fin N → ℝ) (w : ℝ × ℝ → ℝ) : ℝ :=
  sourcePopulationCrossBinLimitingObjective (fun θ => sourceRatingCurve hN cut level θ.val) w

namespace PaperInterface

/-- The printed two-stage optimizer prescription, over its original full
strict bounded level domain. Each primary interval partition and each GLOBAL
raw ordinary-infimum argmax must produce an actual value-then-rate optimum.
The source interval realization uses its lower-closed right-cell convention;
no endpoint normalization or coefficient replacement is an input condition.
The assertion is about the prescribed raw argmax choices, not mere existence
of an optimizer of the actual population rate. -/
def literal_source_theorem31_raw_optimizer_prescriptionSpec : Prop :=
  ∀ N : ℕ, ∀ hN : 0 < N, ∀ g : ℝ → ℝ, SourceMatchingFunction g →
    ∀ w : ℝ × ℝ → ℝ,
    (∫ q, w q ∂lemmaC4SourceOrderedPairMeasure) = 1 →
    (∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) →
    ∀ cut : Fin (N + 1) → ℝ, StrictMono cut → cut 0 = 0 → cut (Fin.last N) = 1 →
    (∀ alt : Fin (N + 1) → ℝ, StrictMono alt → alt 0 = 0 → alt (Fin.last N) = 1 →
      sourceWeightedPartitionValue N alt w ≤ sourceWeightedPartitionValue N cut w) →
    ∀ level : Fin N → ℝ, ∀ hl : literalStrictProbabilityLevels level,
    (∀ alt : Fin N → ℝ, literalStrictProbabilityLevels alt →
      literalRawSourceDesignRate hN cut alt g ≤ literalRawSourceDesignRate hN cut level g) →
    ∃ rate : WithTop ℝ, (0 : WithTop ℝ) < rate ∧
      HasExtendedExponentialRate (literalSourceDesignGap hN cut level hl g w) rate ∧
      ∀ altcut : Fin (N + 1) → ℝ, StrictMono altcut →
        altcut 0 = 0 → altcut (Fin.last N) = 1 →
        ∀ alt : Fin N → ℝ, ∀ halt : literalStrictProbabilityLevels alt,
        literalSourceDesignValue hN altcut alt w ≤ literalSourceDesignValue hN cut level w ∧
        (literalSourceDesignValue hN altcut alt w = literalSourceDesignValue hN cut level w →
          ∃ altRate : WithTop ℝ, (0 : WithTop ℝ) < altRate ∧
            HasExtendedExponentialRate (literalSourceDesignGap hN altcut alt halt g w) altRate ∧
            altRate ≤ rate)

end PaperInterface

/-- A positive finite actual rate excludes the eventually-zero top branch.
Hence an extended-rate witness for that same actual gap has its unique value. -/
theorem literalExtendedRate_eq_positive_finite {gap : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hactual : HasExponentialRate gap r) {R : WithTop ℝ}
    (hR : HasExtendedExponentialRate gap R) : R = (r : WithTop ℝ) := by
  cases hR with
  | finite hfinite => exact congrArg (fun x : ℝ => (x : WithTop ℝ)) (hfinite.unique hactual)
  | infinite hz =>
    have hzero : HasExponentialRate gap 0 := by
      apply (show Tendsto (fun _n : ℕ => (0 : ℝ)) atTop (nhds 0) from tendsto_const_nhds).congr'
      filter_upwards [hz] with n hn
      simp [logDecay, hn]
    have he := hactual.unique hzero
    exact False.elim (by linarith)

/-- Direct negation of the full printed optimizer prescription. The raw
maximizer is proved global over the unrestricted source level domain. Both
compared population exponents and primary optimality are independently derived
under the original matching law and normalized constant weight. -/
theorem literal_source_theorem31_raw_optimizer_prescription_refuted :
    ¬ PaperInterface.literal_source_theorem31_raw_optimizer_prescriptionSpec := by
  intro H
  obtain ⟨level, hmax⟩ := fourLevelRaw_maximizer_exists
  have hg := literalFourLevelRaw_maximizer_global_source level hmax
  have hc : literalStrictProbabilityLevels fourLevelUniform :=
    ⟨sourceEndpointLevels_strictMono fourLevelUniform_feasible,
      sourceEndpointLevels_probability_bounds fourLevelUniform_feasible⟩
  obtain ⟨Rstar, _, hstar, hcompare⟩ := H 4 (by norm_num) fourLevelJump fourLevelJump_source
    (fun _ => 2) fourLevelWeight_normalized (by intros; norm_num)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    (fun alt hcut hz ho => fourLevelCuts_actual_primary_optimal alt hcut hz ho)
    level hg.1 hg.2
  have halt := hcompare fourLevelCuts fourLevelCuts_strict
    (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts]) fourLevelUniform hc
  have hs : literalSourceDesignValue (by norm_num : 0 < 4) fourLevelCuts fourLevelUniform (fun _ => 2) =
      literalSourceDesignValue (by norm_num : 0 < 4) fourLevelCuts level (fun _ => 2) :=
    (fourLevel_same_primary level hmax.1).symm
  obtain ⟨Ralt, _, hRateAlt, hle⟩ := halt.2 hs
  obtain ⟨rRaw, rComp, hrRaw, hloss, hRaw, hComp⟩ :=
    fourLevelRaw_maximizer_population_rate_loss level hmax
  have heqStar := literalExtendedRate_eq_positive_finite hrRaw hRaw hstar
  have heqAlt := literalExtendedRate_eq_positive_finite (hrRaw.trans hloss) hComp hRateAlt
  rw [heqStar, heqAlt] at hle
  exact (not_le_of_gt hloss) (WithTop.coe_le_coe.mp hle)

/-- Stronger fixed-instance quantifier boundary: EVERY raw argmax over the
full strict bounded source level domain loses actual population exponent to
the same-primary uniform competitor. No endpoint assumption is imposed on
the given maximizer and no rate or optimizer output is supplied as evidence. -/
theorem literalFourLevel_all_global_raw_maximizers_population_loss
    (level : Fin 4 → ℝ) (hl : literalStrictProbabilityLevels level)
    (hmax : ∀ alt : Fin 4 → ℝ, literalStrictProbabilityLevels alt →
      literalRawSourceDesignRate (by norm_num : 0 < 4) fourLevelCuts alt fourLevelJump ≤
        literalRawSourceDesignRate (by norm_num : 0 < 4) fourLevelCuts level fourLevelJump) :
    ∃ rRaw rComp : ℝ, 0 < rRaw ∧ rRaw < rComp ∧
      HasExponentialRate (literalSourceDesignGap (by norm_num) fourLevelCuts level hl
        fourLevelJump (fun _ => 2)) rRaw ∧
      HasExponentialRate (sourceEndpointPopulationGap fourLevelCuts fourLevelUniform
        fourLevelUniform_feasible fourLevelJump (fun _ => 2)) rComp := by
  have hc : (fun i : Fin 4 => fourLevelJump (fourLevelCuts i.castSucc)) = fourLevelRaw := by
    funext i
    fin_cases i <;> norm_num [fourLevelJump, fourLevelCuts, fourLevelRaw]
  have hnmax := literalGlobalKLMaximizer_normalized_endpoint (by norm_num : 0 < 2)
    fourLevelRaw level fourLevelRaw_pos hl (by
      intro alt halt
      have h := hmax alt halt
      rw [literalRawSourceDesignRate_eq_numerical _ fourLevelCuts fourLevelCuts_strict
          (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts]) alt halt
          fourLevelJump fourLevelJump_source,
        literalRawSourceDesignRate_eq_numerical _ fourLevelCuts fourLevelCuts_strict
          (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts]) level hl
          fourLevelJump fourLevelJump_source, hc] at h
      exact h)
  let S := sourceRatingCurve_finiteCells (by norm_num : 0 < 4) fourLevelCuts
    fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    level hl.1 hl.2
  obtain ⟨rRaw, hrRaw, hRaw, hbound⟩ := sourceProperFiniteCells_gap_rate_le_normalized_objective
    S (by norm_num : 0 < 2)
    (sourceRatingCurve_monotoneOn_source _ _ _ hl.1.monotone)
    (fun θ _ => sourceRatingCurve_probability_bounds _ _ _ hl.2 θ)
    fourLevelJump fourLevelJump_source (fun _ => 2) (integrable_const 2)
    (by intros; norm_num)
  have hcoeff : sourceEssentialCellCoefficients fourLevelCuts fourLevelJump = fourLevelEssential :=
    funext fourLevelEssential_is_source
  change rRaw ≤ binaryEndpointAwareAdjacentRateObjective (sourceNormalizeEndpointLevels level)
    (sourceEssentialCellCoefficients fourLevelCuts fourLevelJump) at hbound
  rw [hcoeff] at hbound
  have hloss := fourLevelRaw_maximizer_actual_rate_loss (sourceNormalizeEndpointLevels level) hnmax
  have hComp := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    fourLevelUniform fourLevelUniform_feasible fourLevelJump fourLevelJump_source
    (fun _ => 2) (integrable_const 2) (by intros; norm_num)
  rw [hcoeff] at hComp
  exact ⟨rRaw, _, hrRaw, hbound.trans_lt hloss, hRaw, hComp.2⟩

end
end GJ19OptimalBinaryRatingSystems

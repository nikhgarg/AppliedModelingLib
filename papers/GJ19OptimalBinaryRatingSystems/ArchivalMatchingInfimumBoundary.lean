import GJ19OptimalBinaryRatingSystems.MatchingInfimumBoundary
import GJ19OptimalBinaryRatingSystems.PopulationSpearmanBridge
import GJ19OptimalBinaryRatingSystems.EquispacedAttainment
import GJ19OptimalBinaryRatingSystems.SourceRuntimeBound

/-!
# An ordinary-infimum boundary for the archival ranking objective

The three-level matching example has identical sampled score laws within
each open rating bin.  Its same-bin signed accuracy is therefore zero at
every horizon.  The literal all-pairs objective coincides with its cross-bin
objective, so the matching-rate infimum discrepancy remains visible without
altering the archival comparison domain.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set AppliedModelingLib.Probability
open scoped Classical BigOperators ENNReal

/-- Off the exceptional cutpoint, the rating bin determines the matching rate. -/
theorem archivalMatchingInfimumJump_eq_rating_band (θ : ℝ) (hne : θ ≠ 1 / 3) :
    matchingInfimumJump θ =
      if matchingInfimumThreeLevelProbability θ = 0 then 1 / 4 else 3 / 4 := by
  by_cases hfirst : θ < 1 / 3
  · have hle : θ ≤ 1 / 3 := hfirst.le
    simp only [matchingInfimumJump, if_pos hle,
      matchingInfimumThreeLevelProbability, if_pos hfirst]
    norm_num
  · have hgt : (1 / 3 : ℝ) < θ :=
      lt_of_le_of_ne (not_lt.mp hfirst) (Ne.symm hne)
    by_cases hmiddle : θ < 2 / 3
    · norm_num [matchingInfimumJump, not_le.mpr hgt,
        matchingInfimumThreeLevelProbability, hfirst, hmiddle]
    · norm_num [matchingInfimumJump, not_le.mpr hgt,
        matchingInfimumThreeLevelProbability, hfirst, hmiddle]

/-- Identical rating probabilities give identical matching rates off the null cutpoint. -/
theorem archivalMatchingInfimum_same_bin_matching_rate
    (a b : ℝ) (ha : a ≠ 1 / 3) (hb : b ≠ 1 / 3)
    (hβ : matchingInfimumThreeLevelProbability a = matchingInfimumThreeLevelProbability b) :
    matchingInfimumJump a = matchingInfimumJump b := by
  rw [archivalMatchingInfimumJump_eq_rating_band a ha,
    archivalMatchingInfimumJump_eq_rating_band b hb, hβ]

/-- Same-bin samples have zero signed ranking accuracy, including zero-count horizons. -/
theorem archivalMatchingInfimum_same_bin_Pk_zero
    (k : ℕ) (q : ℝ × ℝ) (hlo : q.1 ≠ 1 / 3) (hhi : q.2 ≠ 1 / 3)
    (hβ : matchingInfimumThreeLevelProbability q.1 = matchingInfimumThreeLevelProbability q.2) :
    twoSampleFloorPkObjectiveProb matchingInfimumThreeLevelModel
      matchingInfimumJump q.2 q.1 k = 0 := by
  have hg := archivalMatchingInfimum_same_bin_matching_rate q.1 q.2 hlo hhi hβ
  have he := matchingInfimumThreeLevelError_congr k q.swap q hβ.symm hβ hg.symm hg
  unfold matchingInfimumThreeLevelError at he
  simp only [Prod.fst_swap, Prod.snd_swap,
    twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb] at he
  have hanti := population_twoSampleFloorPkObjectiveProb_swap
    matchingInfimumThreeLevelModel matchingInfimumJump q.2 q.1 k
  linarith

/-- The cancellation follows from the fixed model almost everywhere on the quality plane. -/
theorem archivalMatchingInfimum_same_bin_Pk_zero_ae (k : ℕ) :
    ∀ᵐ q ∂volume.prod volume,
      matchingInfimumThreeLevelProbability q.1 = matchingInfimumThreeLevelProbability q.2 →
        twoSampleFloorPkObjectiveProb matchingInfimumThreeLevelModel
          matchingInfimumJump q.2 q.1 k = 0 := by
  have hu : MeasurableSet {θ : ℝ | θ ≠ 1 / 3} :=
    (measurableSet_singleton (1 / 3 : ℝ)).compl
  have hpair : ∀ᵐ q ∂volume.prod volume,
      q ∈ ({θ : ℝ | θ ≠ 1 / 3} ×ˢ {θ : ℝ | θ ≠ 1 / 3}) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hu.prod hu)).mpr
    filter_upwards [volume.ae_ne (1 / 3 : ℝ)] with a ha
    filter_upwards [volume.ae_ne (1 / 3 : ℝ)] with b hb
    exact ⟨ha, hb⟩
  filter_upwards [hpair] with q hq hβ
  exact archivalMatchingInfimum_same_bin_Pk_zero k q hq.1 hq.2 hβ

/-- The original signed-ranking objective on all strictly ordered source qualities. -/
def archivalMatchingInfimumFiniteValue (k : ℕ) : ℝ :=
  ∫ q in matchingInfimumOrderedQualityDomain,
    2 * twoSampleFloorPkObjectiveProb matchingInfimumThreeLevelModel
      matchingInfimumJump q.2 q.1 k ∂(volume.prod volume)

/-- The level-dependent population value: ties within a rating bin contribute zero. -/
def archivalMatchingInfimumLimitingValue : ℝ :=
  ∫ q in matchingInfimumOrderedQualityDomain,
    if matchingInfimumThreeLevelProbability q.1 = matchingInfimumThreeLevelProbability q.2
      then (0 : ℝ) else 2 ∂(volume.prod volume)

private theorem archivalMatchingInfimum_cross_domain_inter :
    matchingInfimumCrossBinDomain =
      matchingInfimumOrderedQualityDomain ∩
        {q : ℝ × ℝ | matchingInfimumThreeLevelProbability q.1 ≠
          matchingInfimumThreeLevelProbability q.2} := by
  ext q
  simp only [matchingInfimumCrossBinDomain, matchingInfimumOrderedQualityDomain,
    mem_inter_iff, mem_setOf_eq, and_assoc]

private theorem archivalMatchingInfimum_cross_bin_measurable :
    MeasurableSet {q : ℝ × ℝ | matchingInfimumThreeLevelProbability q.1 ≠
      matchingInfimumThreeLevelProbability q.2} :=
  (measurableSet_eq_fun (matchingInfimumThreeLevelProbability_measurable.comp measurable_fst)
    (matchingInfimumThreeLevelProbability_measurable.comp measurable_snd)).compl

/-- For this fixed instance, the archival and clarified finite objectives agree at every horizon. -/
theorem archivalMatchingInfimumFiniteValue_eq_cross (k : ℕ) :
    archivalMatchingInfimumFiniteValue k = matchingInfimumSourceCrossBinFiniteValue k := by
  let H := {q : ℝ × ℝ | matchingInfimumThreeLevelProbability q.1 ≠
    matchingInfimumThreeLevelProbability q.2}
  let f : ℝ × ℝ → ℝ := fun q =>
    2 * twoSampleFloorPkObjectiveProb matchingInfimumThreeLevelModel
      matchingInfimumJump q.2 q.1 k
  have hH : MeasurableSet H := archivalMatchingInfimum_cross_bin_measurable
  unfold archivalMatchingInfimumFiniteValue matchingInfimumSourceCrossBinFiniteValue
  change (∫ q in matchingInfimumOrderedQualityDomain, f q ∂(volume.prod volume)) =
    ∫ q in matchingInfimumCrossBinDomain, f q ∂(volume.prod volume)
  calc
    _ = ∫ q in matchingInfimumOrderedQualityDomain, H.indicator f q
        ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (archivalMatchingInfimum_same_bin_Pk_zero_ae k)] with q hq
      by_cases hβ : matchingInfimumThreeLevelProbability q.1 = matchingInfimumThreeLevelProbability q.2
      · simp [f, hq hβ, H, indicator, hβ]
      · simp [H, indicator, hβ]
    _ = _ := by
      rw [setIntegral_indicator hH, archivalMatchingInfimum_cross_domain_inter]

/-- The actual archival population limit is the cross-bin mass, not the full normalized weight. -/
theorem archivalMatchingInfimumLimitingValue_eq_cross :
    archivalMatchingInfimumLimitingValue = matchingInfimumSourceCrossBinLimitingValue := by
  let H := {q : ℝ × ℝ | matchingInfimumThreeLevelProbability q.1 ≠
    matchingInfimumThreeLevelProbability q.2}
  have hH : MeasurableSet H := archivalMatchingInfimum_cross_bin_measurable
  unfold archivalMatchingInfimumLimitingValue matchingInfimumSourceCrossBinLimitingValue
  calc
    _ = ∫ q in matchingInfimumOrderedQualityDomain, H.indicator (fun _ => (2 : ℝ)) q
        ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards with q
      by_cases hβ : matchingInfimumThreeLevelProbability q.1 = matchingInfimumThreeLevelProbability q.2
      · simp [H, indicator, hβ]
      · simp [H, indicator, hβ]
    _ = _ := by
      rw [setIntegral_indicator hH, archivalMatchingInfimum_cross_domain_inter]

theorem archivalMatchingInfimumFiniteValue_tendsto :
    Filter.Tendsto archivalMatchingInfimumFiniteValue Filter.atTop
      (nhds archivalMatchingInfimumLimitingValue) := by
  have hfun : archivalMatchingInfimumFiniteValue = matchingInfimumSourceCrossBinFiniteValue :=
    funext archivalMatchingInfimumFiniteValue_eq_cross
  rw [hfun, archivalMatchingInfimumLimitingValue_eq_cross]
  exact matchingInfimumSourceCrossBinFiniteValue_tendsto

/-- The unchanged archival all-pairs gap has the essential-cell rate `3/4 log 2`. -/
theorem archivalMatchingInfimum_gap_rate :
    HasExponentialRate
      (fun k => archivalMatchingInfimumLimitingValue - archivalMatchingInfimumFiniteValue k)
      ((3 / 4 : ℝ) * Real.log 2) := by
  apply HasExponentialRate.congr_of_forall ?_ matchingInfimumSourceCrossBin_gap_rate
  intro k
  rw [archivalMatchingInfimumLimitingValue_eq_cross, archivalMatchingInfimumFiniteValue_eq_cross]

/-- The ordinary-cell infimum formula does not give the archival gap's rate either. -/
theorem archivalMatchingInfimum_gap_not_ordinary_cell_rate :
    ¬ HasExponentialRate
      (fun k => archivalMatchingInfimumLimitingValue - archivalMatchingInfimumFiniteValue k)
      (binaryEndpointAwareAdjacentRateObjective matchingInfimumThreeLevels
        matchingInfimumThreeCellRates) := by
  intro h
  apply matchingInfimumSourceCrossBin_gap_not_ordinary_cell_rate
  apply HasExponentialRate.congr_of_forall ?_ h
  intro k
  rw [archivalMatchingInfimumLimitingValue_eq_cross, archivalMatchingInfimumFiniteValue_eq_cross]

private theorem archivalMatchingInfimum_initial_Pk_zero (q : ℝ × ℝ) :
    twoSampleFloorPkObjectiveProb matchingInfimumThreeLevelModel
      matchingInfimumJump q.2 q.1 0 = 0 := by
  simp [twoSampleFloorPkObjectiveProb, floorSampleCount, twoSamplePkObjectiveProb,
    twoSampleScoreGapStrictRightProb, twoSampleScoreGapStrictLeftProb,
    twoSampleScoreGapSum]

private theorem archivalMatchingInfimum_initial_error_one (q : ℝ × ℝ) :
    matchingInfimumThreeLevelError 0 q = 1 := by
  unfold matchingInfimumThreeLevelError
  rw [twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb,
    archivalMatchingInfimum_initial_Pk_zero]
  norm_num

/-- Only the three cross-bin rectangles contribute population value, giving `2/3`. -/
theorem archivalMatchingInfimumLimitingValue_eq_two_thirds :
    archivalMatchingInfimumLimitingValue = (2 / 3 : ℝ) := by
  rw [archivalMatchingInfimumLimitingValue_eq_cross]
  have hzero : matchingInfimumSourceCrossBinFiniteValue 0 = 0 := by
    simp [matchingInfimumSourceCrossBinFiniteValue, archivalMatchingInfimum_initial_Pk_zero]
  have heq := matchingInfimumSourceCrossBin_gap_eq_error 0
  rw [hzero, sub_zero, matchingInfimumSourceCrossBinError_eq_rectangles,
    matchingInfimumCrossBinRawError_eq_pair_sum] at heq
  norm_num [archivalMatchingInfimum_initial_error_one] at heq
  exact heq

theorem archivalMatchingInfimumFiniteValue_le (k : ℕ) :
    archivalMatchingInfimumFiniteValue k ≤ archivalMatchingInfimumLimitingValue := by
  rw [archivalMatchingInfimumFiniteValue_eq_cross, archivalMatchingInfimumLimitingValue_eq_cross]
  exact matchingInfimumSourceCrossBinFiniteValue_le k

/-- The primary source-cell integral with the normalized constant weight `2`. -/
def archivalMatchingInfimumPrimaryCellObjective (s : ℕ → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    if i < j then
      ∫ _q : ℝ × ℝ in Ico (s i.val) (s (i.val + 1)) ×ˢ
        Ico (s j.val) (s (j.val + 1)), (2 : ℝ) ∂(volume.prod volume)
    else 0

theorem archivalMatchingInfimumPrimaryCellObjective_eq_twice (s : ℕ → ℝ) :
    archivalMatchingInfimumPrimaryCellObjective s = 2 * kendallCellIntegralObjective 3 s := by
  unfold archivalMatchingInfimumPrimaryCellObjective kendallCellIntegralObjective
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hij : i < j
  · simp only [if_pos hij]
    rw [← integral_const_mul]
    congr 1
    funext q
    norm_num
  · simp only [if_neg hij, mul_zero]

/-- Equal thirds are the actual primary maximizer in the source's three-cell problem. -/
theorem archivalMatchingInfimum_equispaced_primary_isMaximizerOn :
    AppliedModelingLib.Optimization.IsMaximizerOn
      (finiteIntervalPartitionFeasible 3) archivalMatchingInfimumPrimaryCellObjective
      (fun n : ℕ => (n : ℝ) / 3) := by
  have hK : AppliedModelingLib.Optimization.IsMaximizerOn
      (finiteIntervalPartitionFeasible 3) (kendallCellIntegralObjective 3)
      (fun n : ℕ => (n : ℝ) / 3) := by
    apply (lemmaC11_cell_integral_isMaximizerOn_iff_equispaced (by norm_num) _).mpr
    intro k hk
    rfl
  refine ⟨hK.1, ?_⟩
  intro s hs
  rw [archivalMatchingInfimumPrimaryCellObjective_eq_twice,
    archivalMatchingInfimumPrimaryCellObjective_eq_twice]
  exact mul_le_mul_of_nonneg_left (hK.2 s hs) (by norm_num)

private theorem archivalMatchingInfimumThreeLevels_eq_half :
    matchingInfimumThreeLevels = binaryEndpointOneInteriorHalfLevel := by
  funext i
  fin_cases i <;> norm_num [matchingInfimumThreeLevels, binaryEndpointOneInteriorHalfLevel]

private theorem archivalMatchingInfimumThreeCellRates_pos :
    ∀ i : Fin (1 + 2), 0 < matchingInfimumThreeCellRates i := by
  intro i
  fin_cases i <;> norm_num [matchingInfimumThreeCellRates, matchingInfimumJump]

/-- The printed three-level construction equalizes its two endpoint rates. -/
theorem archivalMatchingInfimumThreeLevels_equalizes :
    BinaryEndpointAwareAdjacentRatesEqualize matchingInfimumThreeLevels
      matchingInfimumThreeCellRates := by
  rw [archivalMatchingInfimumThreeLevels_eq_half]
  exact binaryEndpointOneInteriorHalfLevel_equalizes _

/-- `0,1/2,1` maximizes the ordinary-cell adjacent formula in the printed endpoint domain. -/
theorem archivalMatchingInfimumThreeLevels_isMaximizerOn :
    AppliedModelingLib.Optimization.IsMaximizerOn BinaryEndpointLevelVector
      (fun levels => binaryEndpointAwareAdjacentRateObjective levels matchingInfimumThreeCellRates)
      matchingInfimumThreeLevels := by
  have h := theorem32WeightedNestedBisectionOutput_three_levels_isMaximizerOn
    matchingInfimumThreeCellRates archivalMatchingInfimumThreeCellRates_pos
  rw [theorem32WeightedNestedBisectionOutput_three_levels] at h
  rw [archivalMatchingInfimumThreeLevels_eq_half]
  exact h

/-- The fixed continuum rating rule is nondecreasing, as required by the source design domain. -/
theorem archivalMatchingInfimum_rating_rule_monotone :
    Monotone matchingInfimumThreeLevelProbability := by
  intro x y hxy
  by_cases hxfirst : x < 1 / 3
  · rw [matchingInfimumThreeLevelProbability, if_pos hxfirst]
    exact matchingInfimumThreeLevelProbability_nonneg y
  · have hyfirst : ¬ y < 1 / 3 := not_lt.mpr ((not_lt.mp hxfirst).trans hxy)
    by_cases hxmiddle : x < 2 / 3
    · by_cases hymiddle : y < 2 / 3
      · simp only [matchingInfimumThreeLevelProbability, if_neg hxfirst,
          if_neg hyfirst, if_pos hxmiddle, if_pos hymiddle, le_refl]
      · norm_num only [matchingInfimumThreeLevelProbability, if_neg hxfirst,
          if_neg hyfirst, if_pos hxmiddle, if_neg hymiddle]
    · have hymiddle : ¬ y < 2 / 3 := not_lt.mpr ((not_lt.mp hxmiddle).trans hxy)
      simp only [matchingInfimumThreeLevelProbability, if_neg hxfirst,
        if_neg hyfirst, if_neg hxmiddle, if_neg hymiddle, le_refl]

/-- The displayed finite vector also equals the infima on the literal half-open source cells. -/
theorem archivalMatchingInfimumThreeCellRates_eq_half_open_inf (i : Fin (1 + 2)) :
    matchingInfimumThreeCellRates i =
      sInf (matchingInfimumJump ''
        Ico ((i.val : ℝ) / 3) (((i.val + 1 : ℕ) : ℝ) / 3)) := by
  let a : ℝ := (i.val : ℝ) / 3
  let b : ℝ := ((i.val + 1 : ℕ) : ℝ) / 3
  have hab : a < b := by
    dsimp [a, b]
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact_mod_cast Nat.lt_succ_self i.val
  have hmem : matchingInfimumJump a ∈ matchingInfimumJump '' Ico a b :=
    ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have hlower : ∀ v ∈ matchingInfimumJump '' Ico a b, matchingInfimumJump a ≤ v := by
    rintro v ⟨θ, hθ, rfl⟩
    exact matchingInfimumJump_monotone hθ.1
  change matchingInfimumJump a = sInf (matchingInfimumJump '' Ico a b)
  apply le_antisymm (le_csInf ⟨_, hmem⟩ hlower)
  exact csInf_le ⟨_, hlower⟩ hmem

end
end GJ19OptimalBinaryRatingSystems

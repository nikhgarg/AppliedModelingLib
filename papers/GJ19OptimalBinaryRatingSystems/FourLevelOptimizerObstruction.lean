import GJ19OptimalBinaryRatingSystems.SourceAllLevelContracts
import GJ19OptimalBinaryRatingSystems.SourcePartitionValue
import GJ19OptimalBinaryRatingSystems.EquispacedAttainment
import GJ19OptimalBinaryRatingSystems.ArchivalMatchingInfimumBoundary

/-!
# Raw cell coefficients can select a suboptimal actual four-level design

At four equal quality cells, a matching jump at the first interior cut changes
one raw coefficient while leaving its positive-mass coefficient unchanged.
Every raw-formula maximizer has smaller actual cross-bin population-gap rate
than the canonical uniform four-level competitor. The statement concerns the
ideal raw optimizer; no finite bisection execution is asserted.
-/

namespace GJ19OptimalBinaryRatingSystems
noncomputable section
open Set MeasureTheory AppliedModelingLib AppliedModelingLib.Optimization
open AppliedModelingLib.Probability
open scoped BigOperators

def fourLevelJump (θ : ℝ) : ℝ := if θ ≤ 1 / 4 then 1 / 4 else 3 / 4

theorem fourLevelJump_monotone : Monotone fourLevelJump := by
  intro x y hxy
  unfold fourLevelJump
  split_ifs <;> linarith

theorem fourLevelJump_source : SourceMatchingFunction fourLevelJump := by
  refine ⟨fourLevelJump_monotone.monotoneOn _, ?_, 1 / 8, by norm_num, ?_⟩
  · intro θ _; unfold fourLevelJump; split_ifs <;> norm_num
  · intro θ _; unfold fourLevelJump; split_ifs <;> norm_num

def fourLevelCuts (i : Fin 5) : ℝ := (i : ℝ) / 4

theorem fourLevelCuts_strict : StrictMono fourLevelCuts := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by norm_num)

def fourLevelRaw : Fin (2 + 2) → ℝ := ![1 / 4, 1 / 4, 3 / 4, 3 / 4]
def fourLevelEssential : Fin (2 + 2) → ℝ := ![1 / 4, 3 / 4, 3 / 4, 3 / 4]

theorem fourLevelRaw_pos (i : Fin (2 + 2)) : 0 < fourLevelRaw i := by
  fin_cases i <;> norm_num [fourLevelRaw]

theorem fourLevelEssential_pos (i : Fin (2 + 2)) : 0 < fourLevelEssential i := by
  fin_cases i <;> norm_num [fourLevelEssential]

theorem fourLevelRaw_is_source_infimum (i : Fin (2 + 2)) :
    sourceCellMatchingRate (fun n => (n : ℝ) / 4) fourLevelJump i = fourLevelRaw i := by
  rw [sourceCellMatchingRate_eq_lower_cutpoint _ _ i
    (by dsimp; gcongr; exact_mod_cast Nat.le_succ i.val)
    (fourLevelJump_monotone.monotoneOn _)]
  fin_cases i <;> norm_num [fourLevelJump, fourLevelRaw]

theorem fourLevelEssential_is_source (i : Fin (2 + 2)) :
    sourceEssentialCellCoefficients fourLevelCuts fourLevelJump i = fourLevelEssential i := by
  unfold sourceEssentialCellCoefficients matchingCellEssentialRate
  have himage : fourLevelJump '' Ioo (fourLevelCuts i.castSucc) (fourLevelCuts i.succ) =
      {fourLevelEssential i} := by
    ext v
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      fin_cases i <;> norm_num [fourLevelCuts, fourLevelEssential] at hθ ⊢ <;>
        unfold fourLevelJump <;> split_ifs <;> linarith
    · rintro rfl
      refine ⟨(fourLevelCuts i.castSucc + fourLevelCuts i.succ) / 2, ?_, ?_⟩
      · have h := fourLevelCuts_strict (Fin.castSucc_lt_succ (i := i))
        constructor <;> linarith
      · fin_cases i <;> norm_num [fourLevelCuts, fourLevelEssential, fourLevelJump]
  rw [himage, csInf_singleton]

/-- The first matching coefficient does not enter the first endpoint rate. -/
theorem fourLevelEssential_rate_scale (levels : Fin (2 + 2) → ℝ) (i : Fin (2 + 1)) :
    binaryEndpointAwareAdjacentRate levels fourLevelEssential i =
      (3 / 4) * binaryEndpointAwareAdjacentRate levels (fun _ => 1) i := by
  fin_cases i
  · simp [binaryEndpointAwareAdjacentRate, fourLevelEssential, adjacentHighIndex]
  · simp only [binaryEndpointAwareAdjacentRate, one_ne_zero, if_false,
      show ¬ (1 : ℕ) = 2 by decide, fourLevelEssential, adjacentHighIndex, adjacentLowIndex]
    convert weightedBernoulliClosedThresholdRate_same_weights_eq_mul_uniform
      (pHi := levels 2) (pLo := levels 1) (by norm_num : (0 : ℝ) < 3 / 4) using 1
  · simp [binaryEndpointAwareAdjacentRate, fourLevelEssential, adjacentLowIndex]

def fourLevelUniform : Fin (2 + 2) → ℝ := canonicalUniformEqualizedEndpointLevels 2

theorem fourLevelUniform_feasible : BinaryEndpointLevelVector fourLevelUniform :=
  canonicalUniformEqualizedEndpointLevels_levelVector 2

theorem fourLevelUniform_essential_equalizes :
    BinaryEndpointAwareAdjacentRatesEqualize fourLevelUniform fourLevelEssential := by
  intro i j
  rw [fourLevelEssential_rate_scale, fourLevelEssential_rate_scale]
  exact congrArg (fun x : ℝ => (3 / 4) * x)
    (canonicalUniformEqualizedEndpointLevels_equalizes_uniform 2 i j)

theorem fourLevelUniform_not_raw_equalizer :
    ¬ BinaryEndpointAwareAdjacentRatesEqualize fourLevelUniform fourLevelRaw := by
  intro h
  have he := h (0 : Fin 3) (2 : Fin 3)
  have hm := BinaryEndpointAwareAdjacentRatesEqualize_uniform_one_sub_first_high_eq_last_low
    (by norm_num : 0 < 2) fourLevelUniform fourLevelUniform_feasible
    (canonicalUniformEqualizedEndpointLevels_equalizes_uniform 2)
  have hpos : 0 < fourLevelUniform 2 :=
    BinaryEndpointLevelVector_pos_of_not_first fourLevelUniform_feasible 2 (by decide)
  have hlt : fourLevelUniform 2 < 1 :=
    BinaryEndpointLevelVector_lt_one_of_not_last fourLevelUniform_feasible 2 (by decide)
  have hlog : Real.log (fourLevelUniform 2) < 0 := Real.log_neg hpos hlt
  norm_num [binaryEndpointAwareAdjacentRate, fourLevelRaw, adjacentLowIndex,
    adjacentHighIndex] at he
  norm_num [firstAdjacentIndex, lastAdjacentIndex, adjacentLowIndex, adjacentHighIndex] at hm
  rw [hm] at he
  change (1 / 4 : ℝ) * Real.log (fourLevelUniform 2) =
    (3 / 4) * Real.log (fourLevelUniform 2) at he
  linarith

/-- The raw coefficient objective has an actual feasible maximizer. -/
theorem fourLevelRaw_maximizer_exists :
    ∃ levels : Fin (2 + 2) → ℝ,
      IsMaximizerOn BinaryEndpointLevelVector
        (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) levels := by
  have H := sourceAllLevels_equalization_and_maximality fourLevelRaw
    (fun k hk => by rw [binaryEndpointSampleRateNat_of_lt _ hk]; exact fourLevelRaw_pos _)
  obtain ⟨levels, hlevels, _⟩ := H.1
  refine ⟨levels, hlevels.1, ?_⟩
  intro alt halt
  have hl := (H.2 levels hlevels.1).mpr hlevels.2 alt halt
  simpa [sourceEndpointExtendedAdjacentRate] using hl

/-- Every raw-formula maximizer loses strictly to the same essential competitor. -/
theorem fourLevelRaw_maximizer_actual_rate_loss
    (levels : Fin (2 + 2) → ℝ)
    (hmax : IsMaximizerOn BinaryEndpointLevelVector
      (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) levels) :
    binaryEndpointAwareAdjacentRateObjective levels fourLevelEssential <
      binaryEndpointAwareAdjacentRateObjective fourLevelUniform fourLevelEssential := by
  have H := sourceAllLevels_equalization_and_maximality fourLevelRaw
    (fun k hk => by rw [binaryEndpointSampleRateNat_of_lt _ hk]; exact fourLevelRaw_pos _)
  have heq : BinaryEndpointAwareAdjacentRatesEqualize levels fourLevelRaw := by
    apply (H.2 levels hmax.1).mp
    intro alt halt
    simpa [sourceEndpointExtendedAdjacentRate] using hmax.2 alt halt
  have hne : levels ≠ fourLevelUniform := by
    intro h
    exact fourLevelUniform_not_raw_equalizer (h ▸ heq)
  obtain ⟨r, hr⟩ := fourLevelUniform_essential_equalizes.exists_common_rate
  exact (binaryEndpointAwareAdjacentRateObjective_isStrictMaximizerOn_of_equalized
    (by norm_num : 0 < 2) fourLevelEssential fourLevelUniform fourLevelUniform_feasible
    (fun i => fourLevelEssential_pos _) (fun i => fourLevelEssential_pos _) hr).2
    levels hmax.1 hne

/-- Constant2 has unit mass on the source ordered quality triangle. -/
theorem fourLevelWeight_normalized :
    (∫ _q, (2 : ℝ) ∂lemmaC4SourceOrderedPairMeasure) = 1 := by
  rw [sourcePiecewiseOrderedMeasure_eq_volume]
  have hm : MeasurableSet (strictUpperPairSet ∩
      (sourceQualityDomain ×ˢ sourceQualityDomain)) :=
    isOpen_strictUpperPairSet.measurableSet.inter (measurableSet_Icc.prod measurableSet_Icc)
  rw [← integral_indicator hm, ← integral_prod_swap]
  have heq : (fun q : ℝ × ℝ =>
      (strictUpperPairSet ∩ (sourceQualityDomain ×ˢ sourceQualityDomain)).indicator
        (fun _ => (2 : ℝ)) q.swap) =
      matchingInfimumOrderedQualityDomain.indicator (fun _ => (2 : ℝ)) := by
    funext q
    simp only [Set.indicator, mem_inter_iff, mem_prod, strictUpperPairSet,
      sourceQualityDomain, matchingInfimumOrderedQualityDomain, mem_setOf_eq,
      Prod.swap]
    congr 1
    exact propext (by tauto)
  rw [heq, integral_indicator]
  · exact matchingInfimumSourceWeight_normalized
  · change MeasurableSet ((Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩
      ((Prod.snd ⁻¹' Icc (0 : ℝ) 1) ∩ {q : ℝ × ℝ | q.1 < q.2}))
    exact (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (isOpen_lt continuous_fst continuous_snd).measurableSet)


/-- The current primary partition value is the literal source cell integral.
This identifies its optimizer with the existing Kendall cell-integral theorem. -/
theorem fourLevel_partition_value_eq_cell_integral
    (cut : Fin 5 → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last 4) = 1) :
    sourceWeightedPartitionValue 4 cut (fun _ => 2) =
      2 * kendallCellIntegralObjective 4
        (fun n => cut ⟨min n 4, by omega⟩) := by
  let S := sourceEndpointRatingCurve_finiteCells cut hcut hzero hone
    fourLevelUniform fourLevelUniform_feasible
  change sourceWeightedPartitionValue 4 S.cut (fun _ => 2) = _
  rw [S.weighted_partition_value_eq_sum_half_open_rectangles (fun _ => 2) (integrable_const 2)]
  change (∑ p : {p : Fin 4 × Fin 4 // p.2 < p.1},
    ∫ _q in Ico (cut p.val.1.castSucc) (cut p.val.1.succ) ×ˢ
      Ico (cut p.val.2.castSucc) (cut p.val.2.succ), (2 : ℝ) ∂(volume.prod volume)) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.2 < p.1))
    (by simp) (fun p => ∫ _q in Ico (cut p.1.castSucc) (cut p.1.succ) ×ˢ
      Ico (cut p.2.castSucc) (cut p.2.succ), (2 : ℝ) ∂(volume.prod volume))]
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, kendallCellIntegralObjective,
    integral_const, Measure.real, Measure.prod_prod]
  ring

/-- Equal quarters maximize the literal primary cell-integral objective with weight2. -/
theorem fourLevelCuts_primary_optimal :
    IsMaximizerOn (finiteIntervalPartitionFeasible 4)
      (fun s => 2 * kendallCellIntegralObjective 4 s) (fun n => (n : ℝ) / 4) := by
  have H : IsMaximizerOn (finiteIntervalPartitionFeasible 4) (kendallCellIntegralObjective 4)
      (fun n => (n : ℝ) / 4) :=
    (lemmaC11_cell_integral_isMaximizerOn_iff_equispaced (by norm_num) _).mpr
      (fun _ _ => rfl)
  exact ⟨H.1, fun s hs => mul_le_mul_of_nonneg_left (H.2 s hs) (by norm_num)⟩

theorem fourLevelCuts_actual_primary_optimal
    (cut : Fin 5 → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last 4) = 1) :
    sourceWeightedPartitionValue 4 cut (fun _ => 2) ≤
      sourceWeightedPartitionValue 4 fourLevelCuts (fun _ => 2) := by
  rw [fourLevel_partition_value_eq_cell_integral cut hcut hzero hone,
    fourLevel_partition_value_eq_cell_integral fourLevelCuts fourLevelCuts_strict
      (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])]
  have hs : finiteIntervalPartitionFeasible 4 (fun n => cut ⟨min n 4, by omega⟩) := by
    refine ⟨by simpa using hzero, by simpa using hone, ?_⟩
    intro i
    apply sub_nonneg.mpr
    apply hcut.monotone
    exact_mod_cast min_le_min (Nat.le_succ i.val) le_rfl
  have hK := fourLevelCuts_primary_optimal.2 _ hs
  have hfinite : ∀ k : ℕ, k ≤ 4 →
      fourLevelCuts ⟨min k 4, by omega⟩ = (k : ℝ) / 4 := by
    intro k hk
    simp [fourLevelCuts, min_eq_left hk]
  have hcongr : kendallCellIntegralObjective 4 (fun n => fourLevelCuts ⟨min n 4, by omega⟩) =
      kendallCellIntegralObjective 4 (fun n => (n : ℝ) / 4) := by
    have hfeas := fourLevelCuts_primary_optimal.1
    rw [kendallCellIntegralObjective_eq_orderedPair_of_feasible]
    · rw [kendallOrderedPairIntervalObjective_congr_finite hfinite]
      exact (kendallCellIntegralObjective_eq_orderedPair_of_feasible hfeas).symm
    · exact ⟨by norm_num [fourLevelCuts], by norm_num [fourLevelCuts], fun i => by
        apply sub_nonneg.mpr
        apply fourLevelCuts_strict.monotone
        exact_mod_cast min_le_min (Nat.le_succ i.val) le_rfl⟩
  rw [hcongr]
  exact hK

/-- The two actual rating curves have exactly the same primary source value. -/
theorem fourLevel_same_primary (levels : Fin (2 + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels) :
    sourcePopulationCrossBinLimitingObjective
        (fun θ => sourceEndpointRatingCurve fourLevelCuts levels θ.val) (fun _ => 2) =
      sourcePopulationCrossBinLimitingObjective
        (fun θ => sourceEndpointRatingCurve fourLevelCuts fourLevelUniform θ.val) (fun _ => 2) := by
  let S := sourceEndpointRatingCurve_finiteCells fourLevelCuts fourLevelCuts_strict
    (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts]) levels hlevels
  let T := sourceEndpointRatingCurve_finiteCells fourLevelCuts fourLevelCuts_strict
    (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    fourLevelUniform fourLevelUniform_feasible
  exact (S.limiting_objective_eq_weighted_partition_value (fun _ => 2)).trans
    (T.limiting_objective_eq_weighted_partition_value (fun _ => 2)).symm


/-- Both compared exponents are derived rates of the actual sampled population
cross-bin gaps, with the same matching law, cuts and positive constant weight. -/
theorem fourLevelRaw_maximizer_population_rate_loss
    (levels : Fin (2 + 2) → ℝ)
    (hmax : IsMaximizerOn BinaryEndpointLevelVector
      (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) levels) :
    ∃ rRaw rCompetitor : ℝ,
      0 < rRaw ∧ rRaw < rCompetitor ∧
      HasExponentialRate
        (sourceEndpointPopulationGap fourLevelCuts levels hmax.1 fourLevelJump (fun _ => 2)) rRaw ∧
      HasExponentialRate (sourceEndpointPopulationGap fourLevelCuts fourLevelUniform
        fourLevelUniform_feasible fourLevelJump (fun _ => 2)) rCompetitor := by
  have hcoeff : sourceEssentialCellCoefficients fourLevelCuts fourLevelJump = fourLevelEssential :=
    funext fourLevelEssential_is_source
  have hraw := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    levels hmax.1 fourLevelJump fourLevelJump_source (fun _ => 2) (integrable_const 2)
    (fun _ _ _ _ => by norm_num)
  have hcomp := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    fourLevelUniform fourLevelUniform_feasible fourLevelJump fourLevelJump_source
    (fun _ => 2) (integrable_const 2) (fun _ _ _ _ => by norm_num)
  rw [hcoeff] at hraw hcomp
  exact ⟨_, _, hraw.1, fourLevelRaw_maximizer_actual_rate_loss levels hmax, hraw.2, hcomp.2⟩

/-- An actual raw-prescribed source design and a same-primary, same-law
competitor with a strictly better population-gap exponent exist. -/
theorem fourLevel_raw_prescription_suboptimal_exists :
    ∃ levels : Fin (2 + 2) → ℝ,
      ∃ hmax : IsMaximizerOn BinaryEndpointLevelVector
        (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) levels,
      sourcePopulationCrossBinLimitingObjective
          (fun θ => sourceEndpointRatingCurve fourLevelCuts levels θ.val) (fun _ => 2) =
        sourcePopulationCrossBinLimitingObjective
          (fun θ => sourceEndpointRatingCurve fourLevelCuts fourLevelUniform θ.val) (fun _ => 2) ∧
      ∃ rRaw rCompetitor : ℝ,
        0 < rRaw ∧ rRaw < rCompetitor ∧
        HasExponentialRate (sourceEndpointPopulationGap fourLevelCuts levels
          hmax.1 fourLevelJump (fun _ => 2)) rRaw ∧
        HasExponentialRate (sourceEndpointPopulationGap fourLevelCuts fourLevelUniform
          fourLevelUniform_feasible fourLevelJump (fun _ => 2)) rCompetitor := by
  obtain ⟨levels, hmax⟩ := fourLevelRaw_maximizer_exists
  exact ⟨levels, hmax, fourLevel_same_primary levels hmax.1,
    fourLevelRaw_maximizer_population_rate_loss levels hmax⟩

end
end GJ19OptimalBinaryRatingSystems

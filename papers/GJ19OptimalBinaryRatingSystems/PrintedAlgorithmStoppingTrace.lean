import GJ19OptimalBinaryRatingSystems.RawAlgorithmPopulationGap
import GJ19OptimalBinaryRatingSystems.FourCellArchivalObjectiveTransfer

/-!
# The first-stopping four-cell raw-input trace

Each printed while loop stops at its first width not exceeding half the grid.
The dyadic width identity determines that finite count independently of its
Boolean branch outcomes. Inner counts may vary with the shooting high. The
first source prefix forces the penultimate level above `4/5`, and subsequent
steps preserve that bound through the first outer stop. Actual population
rates retain the original matching law and time scale.
-/
namespace GJ19OptimalBinaryRatingSystems
noncomputable section
open Set MeasureTheory Filter Topology AppliedModelingLib AppliedModelingLib.Optimization
open AppliedModelingLib.Probability
open scoped Classical BigOperators

def fourCellPrintedEpsilon : ℝ := 1 / 100
def fourCellPrintedGrid : ℝ := 2 / 5625

theorem fourCellPrintedGrid_pos : 0 < fourCellPrintedGrid := by
  norm_num [fourCellPrintedGrid]

theorem fourCellPrintedGrid_small : fourCellPrintedGrid ≤ 1 / 100 := by
  norm_num [fourCellPrintedGrid]

/-- Coefficient normalization multiplies NUMERICAL rates by four, so the
normal grid uses four times the ORIGINAL rate tolerance. The population law
and requested actual-rate tolerance are never rescaled. -/
theorem fourCellPrintedGrid_calibration :
    theorem32WeightedSourceGrid fourLevelRawNormalized (4 * fourCellPrintedEpsilon) =
      fourCellPrintedGrid := by
  norm_num [theorem32WeightedSourceGrid, fourLevelRawNormalized, fourLevelRaw,
    fourCellPrintedGrid, fourCellPrintedEpsilon, adjacentLowIndex, lastAdjacentIndex]

/-- The calibrated grid is source-small relative to a genuinely constructed
raw optimizer, not to an assumed target gap or desired output. -/
theorem fourCellPrintedGrid_source_small :
    ∃ optimal : Fin (2 + 2) → ℝ,
      IsMaximizerOn BinaryEndpointLevelVector
        (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) optimal ∧
      fourCellPrintedGrid ≤ theorem32WeightedSourceGapMin optimal / 2 := by
  have H := sourceAllLevels_equalization_and_maximality fourLevelRawNormalized
    (fun k hk => by rw [binaryEndpointSampleRateNat_of_lt _ hk]; exact fourLevelRawNormalized_pos _)
  obtain ⟨optimal, ⟨hopt, heq⟩, _⟩ := H.1
  have heqRaw : BinaryEndpointAwareAdjacentRatesEqualize optimal fourLevelRaw := by
    have h := BinaryEndpointAwareAdjacentRatesEqualize_div_sampleRate
      (by norm_num : (0 : ℝ) < 4) heq
    simpa [fourLevelRawNormalized] using h
  have Hraw := sourceAllLevels_equalization_and_maximality fourLevelRaw
    (fun k hk => by rw [binaryEndpointSampleRateNat_of_lt _ hk]; exact fourLevelRaw_pos _)
  have hmax : IsMaximizerOn BinaryEndpointLevelVector
      (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) optimal := by
    refine ⟨hopt, ?_⟩
    intro alt halt
    simpa [sourceEndpointExtendedAdjacentRate] using
      ((Hraw.2 optimal hopt).mpr heqRaw) alt halt
  have hs := theorem32WeightedSourceGrid_spec (by norm_num : 1 < 2)
    optimal fourLevelRawNormalized (4 * fourCellPrintedEpsilon) hopt heq
    fourLevelRawNormalized_pos
    (fun h => fourLevelRawNormalized_mono (by exact_mod_cast h))
    (by norm_num [fourLevelRawNormalized, fourLevelRaw, adjacentHighIndex, firstAdjacentIndex])
    (by norm_num [fourCellPrintedEpsilon])
  rw [fourCellPrintedGrid_calibration] at hs
  exact ⟨optimal, hmax, hs.2.1⟩

private theorem fourCell_dyadic_depth_exists (width : ℝ) :
    ∃ n : ℕ, width / (2 : ℝ) ^ n ≤ fourCellPrintedGrid / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_le_delta_mul_pow_two
    (budget := width) (delta := fourCellPrintedGrid / 2)
    (by exact half_pos fourCellPrintedGrid_pos)
  exact ⟨n, (div_le_iff₀ (pow_pos (by norm_num) n)).2 hn⟩

/-- The FIRST width-based stopping count used by a printed source loop. -/
def fourCellPrintedStoppingDepth (width : ℝ) : ℕ :=
  Nat.find (fourCell_dyadic_depth_exists width)

theorem fourCellPrintedStoppingDepth_spec (width : ℝ) :
    width / (2 : ℝ) ^ fourCellPrintedStoppingDepth width ≤ fourCellPrintedGrid / 2 :=
  Nat.find_spec (fourCell_dyadic_depth_exists width)

theorem fourCellPrintedStoppingDepth_before (width : ℝ) {n : ℕ}
    (hn : n < fourCellPrintedStoppingDepth width) :
    fourCellPrintedGrid / 2 < width / (2 : ℝ) ^ n := by
  by_contra hnot
  have hle := Nat.find_min' (fourCell_dyadic_depth_exists width) (le_of_not_gt hnot)
  change fourCellPrintedStoppingDepth width ≤ n at hle
  omega

theorem fourCellPrintedStoppingDepth_pos {width : ℝ}
    (hwidth : fourCellPrintedGrid / 2 < width) :
    0 < fourCellPrintedStoppingDepth width := by
  by_contra hnot
  have hz : fourCellPrintedStoppingDepth width = 0 := by omega
  have hs := fourCellPrintedStoppingDepth_spec width
  rw [hz] at hs
  norm_num at hs
  linarith

/-- This trace characterization binds the least dyadic count to the EXACT
printed guard: all earlier brackets continue, and the returned bracket stops. -/
theorem fourCell_printed_bisection_first_stop
    (above : ℝ → Bool) (lower upper : ℝ) (hlu : lower ≤ upper) :
    let N := fourCellPrintedStoppingDepth (upper - lower)
    (realBisectionRun above N lower upper).2 -
        (realBisectionRun above N lower upper).1 ≤ fourCellPrintedGrid / 2 ∧
      ∀ n : ℕ, n < N → fourCellPrintedGrid / 2 <
        (realBisectionRun above n lower upper).2 -
          (realBisectionRun above n lower upper).1 := by
  dsimp only
  constructor
  · rw [realBisectionRun_width_eq above hlu]
    exact fourCellPrintedStoppingDepth_spec _
  · intro n hn
    rw [realBisectionRun_width_eq above hlu]
    exact fourCellPrintedStoppingDepth_before _ hn

/-- The literal inner call with its own high-dependent FIRST stopping count. -/
def fourCellPrintedCandidate (high : ℝ) : Fin (2 + 2) → ℝ :=
  theorem32WeightedBackwardGridRateBisectionLevels 2
    (fourCellPrintedStoppingDepth (high - fourCellPrintedGrid)) fourLevelRaw
    fourCellPrintedGrid ((3 / 4) * (-Real.log high)) high

def fourCellPrintedOuterAbove (high : ℝ) : Bool :=
  theorem32OuterSourceWeightedRateAbove (fourCellPrintedCandidate high) fourLevelRaw

def fourCellPrintedOuterDepth : ℕ :=
  fourCellPrintedStoppingDepth ((1 - fourCellPrintedGrid) - (1 - 1 / 3))

def fourCellPrintedPenultimate : ℝ :=
  (realBisectionRun fourCellPrintedOuterAbove fourCellPrintedOuterDepth
    (1 - 1 / 3) (1 - fourCellPrintedGrid)).2

/-- The final source call is also stopped at its OWN first inner width exit. -/
def fourCellPrintedLevels : Fin (2 + 2) → ℝ :=
  fourCellPrintedCandidate fourCellPrintedPenultimate

/-- All inner calls on the actual source outer interval use the first exit,
not an arbitrary sufficient fixed budget. -/
theorem fourCellPrinted_inner_first_stop (high : ℝ)
    (hhigh : high ∈ Icc (1 - 1 / 3 : ℝ) (1 - fourCellPrintedGrid)) :
    let above := theorem32InnerSourceWeightedRateAbove (3 / 4) (1 / 4) high
      ((3 / 4) * (-Real.log high))
    let N := fourCellPrintedStoppingDepth (high - fourCellPrintedGrid)
    (realBisectionRun above N 0 (high - fourCellPrintedGrid)).2 -
        (realBisectionRun above N 0 (high - fourCellPrintedGrid)).1 ≤ fourCellPrintedGrid / 2 ∧
      ∀ n : ℕ, n < N → fourCellPrintedGrid / 2 <
        (realBisectionRun above n 0 (high - fourCellPrintedGrid)).2 -
          (realBisectionRun above n 0 (high - fourCellPrintedGrid)).1 := by
  dsimp only
  have hlu : (0 : ℝ) ≤ high - fourCellPrintedGrid := by
    have := hhigh.1
    norm_num [fourCellPrintedGrid] at *
    linarith
  simpa only [sub_zero] using fourCell_printed_bisection_first_stop
    (theorem32InnerSourceWeightedRateAbove (3 / 4) (1 / 4) high
      ((3 / 4) * (-Real.log high))) 0 (high - fourCellPrintedGrid) hlu

/-- The actual outer return is likewise its first printed guard exit. -/
theorem fourCellPrinted_outer_first_stop :
    (realBisectionRun fourCellPrintedOuterAbove fourCellPrintedOuterDepth
      (1 - 1 / 3) (1 - fourCellPrintedGrid)).2 -
        (realBisectionRun fourCellPrintedOuterAbove fourCellPrintedOuterDepth
          (1 - 1 / 3) (1 - fourCellPrintedGrid)).1 ≤ fourCellPrintedGrid / 2 ∧
      ∀ n : ℕ, n < fourCellPrintedOuterDepth → fourCellPrintedGrid / 2 <
        (realBisectionRun fourCellPrintedOuterAbove n (1 - 1 / 3) (1 - fourCellPrintedGrid)).2 -
          (realBisectionRun fourCellPrintedOuterAbove n (1 - 1 / 3) (1 - fourCellPrintedGrid)).1 := by
  exact fourCell_printed_bisection_first_stop fourCellPrintedOuterAbove
    (1 - 1 / 3) (1 - fourCellPrintedGrid) (by norm_num [fourCellPrintedGrid])

/-- The first certified prefix cannot be skipped by either printed guard. -/
theorem fourCellPrinted_initial_guards_active :
    0 < fourCellPrintedOuterDepth ∧
      0 < fourCellPrintedStoppingDepth
        ((5 / 6 - fourCellPrintedGrid / 2) - fourCellPrintedGrid) := by
  constructor
  · apply fourCellPrintedStoppingDepth_pos
    norm_num [fourCellPrintedGrid]
  · apply fourCellPrintedStoppingDepth_pos
    norm_num [fourCellPrintedGrid]

/-- At the first OUTER midpoint, the real variable-depth inner call has the
same certified branch as every positive-depth call. -/
theorem fourCellPrinted_first_outer_branch :
    fourCellPrintedOuterAbove (5 / 6 - fourCellPrintedGrid / 2) = false := by
  have hpos := fourCellPrinted_initial_guards_active.2
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  unfold fourCellPrintedOuterAbove fourCellPrintedCandidate
  rw [hn]
  exact fourLevel_first_outer_branch fourCellPrintedGrid_pos fourCellPrintedGrid_small n

private theorem first_false_upper_ge_midpoint
    (above : ℝ → Bool) {lower upper : ℝ} (hlu : lower ≤ upper)
    (hbranch : above (realBisectionMidpoint lower upper) = false) (n : ℕ) :
    realBisectionMidpoint lower upper ≤ (realBisectionRun above (n + 1) lower upper).2 := by
  have hstep : realBisectionStepFn above (lower, upper) =
      (realBisectionMidpoint lower upper, upper) := by
    simp [realBisectionStepFn, realBisectionStep, hbranch]
  have hrun : realBisectionRun above (n + 1) lower upper =
      realBisectionRun above n (realBisectionMidpoint lower upper) upper := by
    simp only [realBisectionRun, Function.iterate_succ_apply, hstep]
  rw [hrun]
  exact (theorem32_realBisectionRun_initial_lower_le_lower above
    (realBisectionMidpoint_le_upper hlu)).trans
      (realBisectionRun_lower_le_upper above (realBisectionMidpoint_le_upper hlu))

/-- The bound survives EVERY later branch until the ACTUAL first outer stop. -/
theorem fourCellPrinted_penultimate_bounds :
    (4 / 5 : ℝ) ≤ fourCellPrintedPenultimate ∧
      fourCellPrintedPenultimate ≤ 1 - fourCellPrintedGrid := by
  have hlu : (1 - 1 / 3 : ℝ) ≤ 1 - fourCellPrintedGrid := by norm_num [fourCellPrintedGrid]
  constructor
  · have hpos := fourCellPrinted_initial_guards_active.1
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hmid : realBisectionMidpoint (1 - 1 / 3 : ℝ) (1 - fourCellPrintedGrid) =
        5 / 6 - fourCellPrintedGrid / 2 := by
      dsimp [realBisectionMidpoint]; ring
    have hbranch : fourCellPrintedOuterAbove
        (realBisectionMidpoint (1 - 1 / 3 : ℝ) (1 - fourCellPrintedGrid)) = false := by
      rw [hmid]; exact fourCellPrinted_first_outer_branch
    have hb := first_false_upper_ge_midpoint fourCellPrintedOuterAbove hlu hbranch n
    change (4 / 5 : ℝ) ≤ (realBisectionRun fourCellPrintedOuterAbove
      fourCellPrintedOuterDepth (1 - 1 / 3) (1 - fourCellPrintedGrid)).2
    rw [hn, hmid] at *
    have hsmall := fourCellPrintedGrid_small
    linarith
  · exact realBisectionRun_upper_le_initial fourCellPrintedOuterAbove hlu

/-- The stopped output is a genuine source endpoint vector. Its first level
is positive by finite nonzero bracket width; its upper endpoint lies below
`q-grid`, so adjacent strictness is derived from the actual stopped run. -/
theorem fourCellPrinted_feasible : BinaryEndpointLevelVector fourCellPrintedLevels := by
  let q := fourCellPrintedPenultimate
  let N := fourCellPrintedStoppingDepth (q - fourCellPrintedGrid)
  let above := theorem32InnerSourceWeightedRateAbove (3 / 4) (1 / 4) q
    ((3 / 4) * (-Real.log q))
  have hq := fourCellPrinted_penultimate_bounds
  have hlu : (0 : ℝ) < q - fourCellPrintedGrid := by
    dsimp [q]; have := fourCellPrintedGrid_small; linarith [hq.1]
  have hrunlt := theorem32_realBisectionRun_lower_lt_upper_of_initial_lt
    (above := above) (n := N) hlu
  have hrunlo := theorem32_realBisectionRun_initial_lower_le_lower
    (above := above) (n := N) hlu.le
  have hfirst : 0 < fourCellPrintedLevels (adjacentHighIndex (firstAdjacentIndex : Fin 3)) := by
    have hpos : 0 < (realBisectionRun above N 0 (q - fourCellPrintedGrid)).2 :=
      lt_of_le_of_lt hrunlo hrunlt
    simpa [fourCellPrintedLevels, fourCellPrintedCandidate, q, N, above,
      theorem32WeightedBackwardGridRateBisectionLevels,
      theorem32WeightedBackwardGridRateBisectionFromTop, fourLevelRaw,
      adjacentHighIndex, adjacentLowIndex, firstAdjacentIndex] using hpos
  exact theorem32WeightedBackwardGridRateBisectionLevels_isEndpointLevelVector_of_first_high_pos
    (by norm_num : 1 < 2) fourLevelRaw fourCellPrintedGrid
    ((3 / 4) * (-Real.log q)) q fourCellPrintedGrid_pos
    (by dsimp [q]; linarith [hq.2, fourCellPrintedGrid_pos]) hfirst

/-- Its recorded penultimate level is the exact returned outer endpoint. -/
theorem fourCellPrinted_level_penultimate : fourCellPrintedLevels 2 = fourCellPrintedPenultimate := by
  simp [fourCellPrintedLevels, fourCellPrintedCandidate,
    theorem32WeightedBackwardGridRateBisectionLevels,
    theorem32WeightedBackwardGridRateBisectionFromTop]

/-- The true rate advantage is compared DIRECTLY with the ORIGINAL epsilon,
not with its coefficient-normalized numerical budget. -/
theorem fourCellPrinted_actual_rate_loss :
    fourCellPrintedEpsilon <
      binaryEndpointAwareAdjacentRateObjective fourLevelUniform fourLevelEssential -
        binaryEndpointAwareAdjacentRateObjective fourCellPrintedLevels fourLevelEssential := by
  have hq : (4 / 5 : ℝ) ≤ fourCellPrintedLevels 2 := by
    rw [fourCellPrinted_level_penultimate]
    exact fourCellPrinted_penultimate_bounds.1
  have hobj : binaryEndpointAwareAdjacentRateObjective fourCellPrintedLevels fourLevelEssential ≤
      -(3 / 4 : ℝ) * Real.log (fourCellPrintedLevels 2) := by
    have h := AppliedModelingLib.finiteMin_le
      (binaryEndpointAwareAdjacentRate fourCellPrintedLevels fourLevelEssential) (2 : Fin 3)
    simpa [binaryEndpointAwareAdjacentRateObjective, binaryEndpointAwareAdjacentRate,
      fourLevelEssential, adjacentLowIndex] using h
  have hcomp : binaryEndpointAwareAdjacentRateObjective fourLevelUniform fourLevelEssential =
      -(3 / 4 : ℝ) * Real.log (3 / 4) := by
    rw [binaryEndpointAwareAdjacentRateObjective_eq_rate_of_equalizes _ _
      fourLevelUniform_essential_equalizes (2 : Fin 3)]
    simp [binaryEndpointAwareAdjacentRate, fourLevelEssential, adjacentLowIndex,
      fourLevelUniform_penultimate]
  have hlogq := Real.log_le_log (by norm_num : (0 : ℝ) < 4 / 5) hq
  have hdiff : Real.log (4 / 5 : ℝ) - Real.log (3 / 4 : ℝ) =
      Real.log (16 / 15 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
  norm_num at hlog
  rw [hcomp]
  norm_num [fourCellPrintedEpsilon]
  linarith

/-- A concrete FIRST-stopped raw source design loses more than the requested
original epsilon in actual archival population rate to a same-law competitor
with the SAME actual primary limiting value. -/
theorem fourCellPrinted_archival_population_epsilon_failure :
    fourLevelArchivalLimitingValue fourCellPrintedLevels (fun _ => 2) =
      fourLevelArchivalLimitingValue fourLevelUniform (fun _ => 2) ∧
    ∃ rRun rCompetitor : ℝ,
      0 < rRun ∧ fourCellPrintedEpsilon < rCompetitor - rRun ∧
      HasExponentialRate
        (fun k => fourLevelArchivalLimitingValue fourCellPrintedLevels (fun _ => 2) -
          fourLevelArchivalFiniteValue fourCellPrintedLevels fourCellPrinted_feasible (fun _ => 2) k)
        rRun ∧
      HasExponentialRate
        (fun k => fourLevelArchivalLimitingValue fourLevelUniform (fun _ => 2) -
          fourLevelArchivalFiniteValue fourLevelUniform fourLevelUniform_feasible (fun _ => 2) k)
        rCompetitor := by
  have hcoeff : sourceEssentialCellCoefficients fourLevelCuts fourLevelJump = fourLevelEssential :=
    funext fourLevelEssential_is_source
  have hrun := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    fourCellPrintedLevels fourCellPrinted_feasible fourLevelJump fourLevelJump_source
    (fun _ => 2) (integrable_const 2) (fun _ _ _ _ => by norm_num)
  have hcomp := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    fourLevelUniform fourLevelUniform_feasible fourLevelJump fourLevelJump_source
    (fun _ => 2) (integrable_const 2) (fun _ _ _ _ => by norm_num)
  rw [hcoeff] at hrun hcomp
  refine ⟨fourLevel_archival_same_primary fourCellPrintedLevels fourCellPrinted_feasible,
    _, _, hrun.1, fourCellPrinted_actual_rate_loss, ?_, ?_⟩
  · exact HasExponentialRate.congr_of_forall
      (fun k => (fourLevel_archival_gap_eq_cross fourCellPrintedLevels fourCellPrinted_feasible
        (fun _ => 2) k).symm) hrun.2
  · exact HasExponentialRate.congr_of_forall
      (fun k => (fourLevel_archival_gap_eq_cross fourLevelUniform fourLevelUniform_feasible
        (fun _ => 2) k).symm) hcomp.2

end
end GJ19OptimalBinaryRatingSystems

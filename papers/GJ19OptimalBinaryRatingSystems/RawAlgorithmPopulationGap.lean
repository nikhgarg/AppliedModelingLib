import GJ19OptimalBinaryRatingSystems.FourLevelOptimizerObstruction
import GJ19OptimalBinaryRatingSystems.SourceRuntimeBound
import GJ19OptimalBinaryRatingSystems.SourceUnshiftedUniformConvergence

/-!
# A finite raw-input run loses actual population rate

The Boolean nested bisection is evaluated on its printed pointwise cell
coefficients. A first-branch invariant bounds its returned penultimate level.
The population comparison uses the original matching law and its proved
essential adjacent rates, at the same primary-optimal equal-quarter cuts.
-/
namespace GJ19OptimalBinaryRatingSystems
noncomputable section
open Set MeasureTheory AppliedModelingLib AppliedModelingLib.Optimization
open AppliedModelingLib.Probability

private theorem quarter_rpow_four (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem three_quarter_rpow_four (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- A rational lower bound on the exact weighted affinity, at the first
inner midpoint of the first four-level outer call. -/
theorem fourLevel_first_inner_affinity {p x : ℝ}
    (hp : (2 / 5 : ℝ) ≤ p) (hp' : p ≤ 5 / 12)
    (hx : (4 / 5 : ℝ) ≤ x) (hx' : x ≤ 5 / 6) :
    x ^ (3 / 4 : ℝ) ≤ weightedBernoulliClosedRateBase (3 / 4) (1 / 4) x p := by
  have hp0 : 0 ≤ p := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hp1 : 0 ≤ 1 - p := by linarith
  have hx1 : 0 ≤ 1 - x := by linarith
  have hsuccess : (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) ≤
      p ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0 _)
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
      (Real.rpow_nonneg hp0 _)
    rw [quarter_rpow_four p hp0]
    norm_num
    linarith
  have hx3 : x ^ 3 ≤ (5 / 6 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx' 3
  have hfail3 : (1 / 6 : ℝ) ^ 3 ≤ (1 - x) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hproduct : (7 / 12 : ℝ) * (1 / 6 : ℝ) ^ 3 ≤ (1 - p) * (1 - x) ^ 3 :=
    mul_le_mul (by linarith) hfail3 (by norm_num) hp1
  have hfailure : (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) ≤
      (1 - p) ^ (1 / 4 : ℝ) * (1 - x) ^ (3 / 4 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
      (mul_nonneg (Real.rpow_nonneg hp1 _) (Real.rpow_nonneg hx1 _))
    rw [mul_pow, mul_pow, quarter_rpow_four _ hp1,
      three_quarter_rpow_four _ hx1, three_quarter_rpow_four _ hx0]
    norm_num at hx3 hproduct ⊢
    nlinarith
  unfold weightedBernoulliClosedRateBase weightedBernoulliFailureBase
    weightedBernoulliSuccessBase
  norm_num
  linarith

/-- The first literal inner branch shrinks its upper endpoint. -/
theorem fourLevel_first_inner_branch {grid : ℝ}
    (hgrid : 0 < grid) (hsmall : grid ≤ 1 / 100) :
    let x : ℝ := 5 / 6 - grid / 2
    theorem32InnerSourceWeightedRateAbove (3 / 4) (1 / 4) x
      ((3 / 4) * (-Real.log x)) ((x - grid) / 2) = true := by
  dsimp
  apply (theorem32InnerSourceWeightedRateAbove_eq_true_iff _ _ _ _ _).2
  have hx : 0 < (5 / 6 : ℝ) - grid / 2 := by linarith
  have hb := fourLevel_first_inner_affinity
    (p := ((5 / 6 - grid / 2) - grid) / 2) (x := 5 / 6 - grid / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx (3 / 4)) hb
  rw [Real.log_rpow hx] at hlog
  unfold weightedBernoulliClosedThresholdRate
  norm_num
  linarith

private theorem bisection_first_true_upper {above : ℝ → Bool} {lower upper : ℝ}
    (h : lower ≤ upper) (hmid : above (realBisectionMidpoint lower upper) = true)
    (n : ℕ) :
    (realBisectionRun above (n + 1) lower upper).2 ≤
      realBisectionMidpoint lower upper := by
  have hstep : realBisectionStepFn above (lower, upper) =
      (lower, realBisectionMidpoint lower upper) := by
    simp [realBisectionStepFn, realBisectionStep, hmid]
  have hrun : realBisectionRun above (n + 1) lower upper =
      realBisectionRun above n lower (realBisectionMidpoint lower upper) := by
    simp only [realBisectionRun, Function.iterate_succ_apply, hstep]
  rw [hrun]
  exact realBisectionRun_upper_le_initial above
    (realBisectionMidpoint_lower_le h)

private theorem bisection_first_false_lower {above : ℝ → Bool} {lower upper : ℝ}
    (h : lower ≤ upper) (hmid : above (realBisectionMidpoint lower upper) = false)
    (n : ℕ) :
    realBisectionMidpoint lower upper ≤
      (realBisectionRun above (n + 1) lower upper).2 := by
  have hstep : realBisectionStepFn above (lower, upper) =
      (realBisectionMidpoint lower upper, upper) := by
    simp [realBisectionStepFn, realBisectionStep, hmid]
  have hrun : realBisectionRun above (n + 1) lower upper =
      realBisectionRun above n (realBisectionMidpoint lower upper) upper := by
    simp only [realBisectionRun, Function.iterate_succ_apply, hstep]
  rw [hrun]
  exact (theorem32_realBisectionRun_initial_lower_le_lower above
    (realBisectionMidpoint_le_upper h)).trans
      (realBisectionRun_lower_le_upper above (realBisectionMidpoint_le_upper h))

/-- The actual backward call at the first outer midpoint returns its first
interior level below `5/12`, at every positive inner depth. -/
theorem fourLevel_first_outer_first_level {grid : ℝ}
    (hgrid : 0 < grid) (hsmall : grid ≤ 1 / 100) (n : ℕ) :
    theorem32WeightedBackwardGridRateBisectionLevels 2 (n + 1) fourLevelRaw grid
      ((3 / 4) * (-Real.log (5 / 6 - grid / 2))) (5 / 6 - grid / 2) 1 ≤ 5 / 12 := by
  have hbranch := fourLevel_first_inner_branch hgrid hsmall
  dsimp only at hbranch
  have hupper := bisection_first_true_upper
    (above := theorem32InnerSourceWeightedRateAbove (3 / 4) (1 / 4)
      (5 / 6 - grid / 2) ((3 / 4) * (-Real.log (5 / 6 - grid / 2))))
    (lower := 0) (upper := (5 / 6 - grid / 2) - grid)
    (by linarith) (by simpa [realBisectionMidpoint] using hbranch) n
  have hmid : realBisectionMidpoint 0 ((5 / 6 - grid / 2) - grid) ≤ 5 / 12 := by
    dsimp [realBisectionMidpoint]; linarith
  have hupper' : theorem32WeightedBackwardGridRateBisectionLevels 2 (n + 1) fourLevelRaw grid
      ((3 / 4) * (-Real.log (5 / 6 - grid / 2))) (5 / 6 - grid / 2) 1 ≤
      realBisectionMidpoint 0 ((5 / 6 - grid / 2) - grid) := by
    simpa [theorem32WeightedBackwardGridRateBisectionLevels,
      theorem32WeightedBackwardGridRateBisectionFromTop, fourLevelRaw,
      adjacentHighIndex, adjacentLowIndex] using hupper
  exact hupper'.trans hmid

/-- The first outer test raises the lower endpoint for the literal raw data. -/
theorem fourLevel_first_outer_branch {grid : ℝ}
    (hgrid : 0 < grid) (hsmall : grid ≤ 1 / 100) (n : ℕ) :
    theorem32OuterSourceWeightedRateAbove
      (theorem32WeightedBackwardGridRateBisectionLevels 2 (n + 1) fourLevelRaw grid
        ((3 / 4) * (-Real.log (5 / 6 - grid / 2))) (5 / 6 - grid / 2))
      fourLevelRaw = false := by
  let x : ℝ := 5 / 6 - grid / 2
  let v := theorem32WeightedBackwardGridRateBisectionLevels 2 (n + 1) fourLevelRaw grid
    ((3 / 4) * (-Real.log x)) x
  have hp : v 1 ≤ 5 / 12 := fourLevel_first_outer_first_level hgrid hsmall n
  have hx : 0 < x := by dsimp [x]; linarith
  have hx' : x ≤ 5 / 6 := by dsimp [x]; linarith
  have hx3 : x ^ 3 ≤ (5 / 6 : ℝ) ^ 3 := pow_le_pow_left₀ hx.le hx' 3
  have hlt : x ^ 3 < 1 - v 1 := by norm_num at hx3; linarith
  have hlog := Real.log_lt_log (pow_pos hx 3) hlt
  rw [Real.log_pow] at hlog
  norm_num at hlog
  apply (theorem32OuterSourceWeightedRateAbove_eq_false_iff _ _).2
  change binaryEndpointAwareAdjacentRate v fourLevelRaw firstAdjacentIndex <
    binaryEndpointAwareAdjacentRate v fourLevelRaw lastAdjacentIndex
  have hv2 : v 2 = x := by
    simp [v, theorem32WeightedBackwardGridRateBisectionLevels,
      theorem32WeightedBackwardGridRateBisectionFromTop]
  norm_num [binaryEndpointAwareAdjacentRate, fourLevelRaw, firstAdjacentIndex,
    lastAdjacentIndex, adjacentHighIndex, adjacentLowIndex]
  change (3 / 4 : ℝ) * Real.log (v 2) < (1 / 4 : ℝ) * Real.log (1 - v 1)
  rw [hv2]
  linarith

/-- Every positive-depth literal raw run is trapped above `4/5` at its
penultimate level, irrespective of its later Boolean decisions. -/
theorem fourLevel_raw_run_penultimate_ge {grid : ℝ}
    (hgrid : 0 < grid) (hsmall : grid ≤ 1 / 100) (outer inner : ℕ) :
    (4 / 5 : ℝ) ≤
      theorem32WeightedNestedBisectionOutput 2 (outer + 1) (inner + 1)
        fourLevelRaw grid 2 := by
  let candidate : ℝ → Fin 4 → ℝ := fun x =>
    theorem32WeightedBackwardGridRateBisectionLevels 2 (inner + 1) fourLevelRaw grid
      ((3 / 4) * (-Real.log x)) x
  let above := fun x => theorem32OuterSourceWeightedRateAbove (candidate x) fourLevelRaw
  have hbranch : above (realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid)) = false := by
    have hx : realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid) = 5 / 6 - grid / 2 := by
      dsimp [realBisectionMidpoint]; ring
    rw [hx]
    exact fourLevel_first_outer_branch hgrid hsmall inner
  have hlow := bisection_first_false_lower (above := above)
    (lower := 1 - 1 / (3 : ℝ)) (upper := 1 - grid) (by linarith) hbranch outer
  have hlast := theorem32WeightedNestedBisectionOutput_last_low
    (m := 2) (outerSteps := outer + 1) (innerSteps := inner + 1)
    (by norm_num) fourLevelRaw grid
  dsimp only at hlast
  have heq : theorem32WeightedNestedBisectionOutput 2 (outer + 1) (inner + 1)
      fourLevelRaw grid 2 = (realBisectionRun above (outer + 1) (1 - 1 / (3 : ℝ)) (1 - grid)).2 := by
    simpa [above, candidate, adjacentLowIndex, lastAdjacentIndex, fourLevelRaw] using hlast
  rw [heq]
  have hmid : (4 / 5 : ℝ) ≤ realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid) := by
    dsimp [realBisectionMidpoint]; linarith
  exact hmid.trans hlow

/-- The unchanged primitive coefficient normalization used by the normal
source-grid construction. It changes no branch at a fixed grid. -/
def fourLevelRawNormalized : Fin (2 + 2) → ℝ := fun i => 4 * fourLevelRaw i

theorem fourLevelRawNormalized_pos (i : Fin (2 + 2)) : 0 < fourLevelRawNormalized i :=
  mul_pos (by norm_num) (fourLevelRaw_pos i)

theorem fourLevelRawNormalized_mono : Monotone fourLevelRawNormalized := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [fourLevelRawNormalized, fourLevelRaw] <;> norm_num

theorem fourLevel_raw_source_grid :
    theorem32WeightedSourceGrid fourLevelRawNormalized (1 / 100) = (1 / 11250 : ℝ) := by
  norm_num [theorem32WeightedSourceGrid, fourLevelRawNormalized, fourLevelRaw,
    adjacentLowIndex, lastAdjacentIndex]

theorem fourLevel_raw_normalized_run (outer inner : ℕ) (grid : ℝ) :
    theorem32WeightedNestedBisectionOutput 2 outer inner fourLevelRawNormalized grid =
      theorem32WeightedNestedBisectionOutput 2 outer inner fourLevelRaw grid := by
  exact theorem32WeightedNestedBisectionOutput_mul_sampleRate (by norm_num) 2 outer inner
    fourLevelRaw grid

/-- No feasibility or optimizer certificate is supplied by the caller: the
normal source-grid theorem derives feasibility of every actual finite run. -/
theorem fourLevel_raw_source_grid_feasible (outer inner : ℕ) :
    BinaryEndpointLevelVector
      (theorem32WeightedNestedBisectionOutput 2 outer inner fourLevelRaw (1 / 11250)) := by
  have H := sourceAllLevels_equalization_and_maximality fourLevelRawNormalized
    (fun k hk => by rw [binaryEndpointSampleRateNat_of_lt _ hk]; exact fourLevelRawNormalized_pos _)
  obtain ⟨optimal, ⟨hopt, heq⟩, _⟩ := H.1
  have h := theorem32WeightedNestedBisectionOutput_sourceGrid_isEndpointLevelVector
    (by norm_num : 1 < 2) optimal fourLevelRawNormalized (by norm_num : (0 : ℝ) < 1 / 100)
    hopt heq fourLevelRawNormalized_pos
    (fun h => fourLevelRawNormalized_mono (by exact_mod_cast h))
    (by norm_num [fourLevelRawNormalized, fourLevelRaw, adjacentHighIndex, firstAdjacentIndex])
    outer inner
  rwa [fourLevel_raw_source_grid, fourLevel_raw_normalized_run] at h

/-- The same-law canonical four-level competitor has last interior level
`3/4`; this follows from the already checked sine formula. -/
theorem fourLevelUniform_penultimate : fourLevelUniform 2 = (3 / 4 : ℝ) := by
  rw [fourLevelUniform, canonicalUniformEqualizedEndpointLevels_eq_sine]
  have hangle : sourceUniformAngleStep 2 * ((2 : Fin 4).val : ℝ) = Real.pi / 3 := by
    norm_num [sourceUniformAngleStep]
    ring
  simp only [sourceUniformSineLevels, hangle]
  rw [Real.sin_pi_div_three]
  norm_num [div_pow, Real.sq_sqrt]

/-- A rationally separated loss in the TRUE adjacent rate, for every positive
finite-depth run on the normal epsilon-calibrated raw source grid. -/
theorem fourLevel_raw_finite_run_actual_rate_gap (outer inner : ℕ) :
    (1 / 100 : ℝ) <
      binaryEndpointAwareAdjacentRateObjective fourLevelUniform fourLevelEssential -
        binaryEndpointAwareAdjacentRateObjective
          (theorem32WeightedNestedBisectionOutput 2 (outer + 1) (inner + 1)
            fourLevelRaw (1 / 11250)) fourLevelEssential := by
  let v := theorem32WeightedNestedBisectionOutput 2 (outer + 1) (inner + 1)
    fourLevelRaw (1 / 11250)
  have hq : (4 / 5 : ℝ) ≤ v 2 :=
    fourLevel_raw_run_penultimate_ge (by norm_num) (by norm_num) outer inner
  have hobj : binaryEndpointAwareAdjacentRateObjective v fourLevelEssential ≤
      -(3 / 4 : ℝ) * Real.log (v 2) := by
    have h := AppliedModelingLib.finiteMin_le
      (binaryEndpointAwareAdjacentRate v fourLevelEssential) (2 : Fin 3)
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
  change (1 / 100 : ℝ) < -(3 / 4 : ℝ) * Real.log (3 / 4) -
    binaryEndpointAwareAdjacentRateObjective v fourLevelEssential
  linarith

/-- An actual finite epsilon-calibrated raw-input output and the same-primary
competitor have original-law population exponents separated by more than
`1/100`. This is an operational runner theorem, not an ideal optimizer premise. -/
theorem fourLevel_raw_finite_run_population_gap (outer inner : ℕ) :
    let levels := theorem32WeightedNestedBisectionOutput 2 (outer + 1) (inner + 1)
      fourLevelRaw (1 / 11250)
    ∃ hlevels : BinaryEndpointLevelVector levels,
      sourcePopulationCrossBinLimitingObjective
        (fun θ => sourceEndpointRatingCurve fourLevelCuts levels θ.val) (fun _ => 2) =
      sourcePopulationCrossBinLimitingObjective
        (fun θ => sourceEndpointRatingCurve fourLevelCuts fourLevelUniform θ.val) (fun _ => 2) ∧
      ∃ rRun rCompetitor : ℝ,
        0 < rRun ∧ (1 / 100 : ℝ) < rCompetitor - rRun ∧
        HasExponentialRate
          (sourceEndpointPopulationGap fourLevelCuts levels hlevels fourLevelJump (fun _ => 2)) rRun ∧
        HasExponentialRate (sourceEndpointPopulationGap fourLevelCuts fourLevelUniform
          fourLevelUniform_feasible fourLevelJump (fun _ => 2)) rCompetitor := by
  dsimp only
  let levels := theorem32WeightedNestedBisectionOutput 2 (outer + 1) (inner + 1)
    fourLevelRaw (1 / 11250)
  have hlevels : BinaryEndpointLevelVector levels := fourLevel_raw_source_grid_feasible _ _
  have hcoeff : sourceEssentialCellCoefficients fourLevelCuts fourLevelJump = fourLevelEssential :=
    funext fourLevelEssential_is_source
  have hrun := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    levels hlevels fourLevelJump fourLevelJump_source (fun _ => 2) (integrable_const 2)
    (fun _ _ _ _ => by norm_num)
  have hcomp := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    fourLevelUniform fourLevelUniform_feasible fourLevelJump fourLevelJump_source
    (fun _ => 2) (integrable_const 2) (fun _ _ _ _ => by norm_num)
  rw [hcoeff] at hrun hcomp
  exact ⟨hlevels, fourLevel_same_primary levels hlevels, _, _, hrun.1,
    fourLevel_raw_finite_run_actual_rate_gap outer inner, hrun.2, hcomp.2⟩

/-- Fixed finite depths suffice for the printed stopping-width budgets on
EVERY inner interval in `[0,1]` and on the actual initial outer interval. -/
theorem fourLevel_finite_stopping_widths :
    ((1 - (1 / 11250 : ℝ)) - (1 - 1 / 3)) / (2 : ℝ) ^ 16 ≤ (1 / 11250 : ℝ) / 2 ∧
      ∀ high : ℝ, high ≤ 1 →
        (high - (1 / 11250 : ℝ)) / (2 : ℝ) ^ 15 ≤ (1 / 11250 : ℝ) / 2 := by
  constructor
  · norm_num
  · intro high hhigh
    norm_num
    linarith

/-- A particular finite common-depth raw-input run already exhibits the
population loss; its dyadic widths satisfy the source stopping tolerance. -/
theorem fourLevel_raw_calibrated_finite_population_gap :
    let levels := theorem32WeightedNestedBisectionOutput 2 16 15
      fourLevelRaw (1 / 11250)
    ∃ hlevels : BinaryEndpointLevelVector levels,
      sourcePopulationCrossBinLimitingObjective
        (fun θ => sourceEndpointRatingCurve fourLevelCuts levels θ.val) (fun _ => 2) =
      sourcePopulationCrossBinLimitingObjective
        (fun θ => sourceEndpointRatingCurve fourLevelCuts fourLevelUniform θ.val) (fun _ => 2) ∧
      ∃ rRun rCompetitor : ℝ,
        0 < rRun ∧ (1 / 100 : ℝ) < rCompetitor - rRun ∧
        HasExponentialRate
          (sourceEndpointPopulationGap fourLevelCuts levels hlevels fourLevelJump (fun _ => 2)) rRun ∧
        HasExponentialRate (sourceEndpointPopulationGap fourLevelCuts fourLevelUniform
          fourLevelUniform_feasible fourLevelJump (fun _ => 2)) rCompetitor := by
  exact fourLevel_raw_finite_run_population_gap 15 14

/-- The degenerate zero-inner-depth run also loses actual rate: its two
interior levels are only one grid width apart. -/
theorem fourLevel_raw_zero_inner_actual_rate_gap (outer : ℕ) :
    (1 / 100 : ℝ) <
      binaryEndpointAwareAdjacentRateObjective fourLevelUniform fourLevelEssential -
        binaryEndpointAwareAdjacentRateObjective
          (theorem32WeightedNestedBisectionOutput 2 outer 0
            fourLevelRaw (1 / 11250)) fourLevelEssential := by
  let v := theorem32WeightedNestedBisectionOutput 2 outer 0 fourLevelRaw (1 / 11250)
  have hv : BinaryEndpointLevelVector v := fourLevel_raw_source_grid_feasible _ _
  have hrec := theorem32WeightedNestedBisectionOutput_eq_backward_levels
    (m := 2) (outerSteps := outer) (innerSteps := 0) (by norm_num)
    fourLevelRaw (1 / 11250)
  dsimp only at hrec
  have hpq : v 1 + (1 / 11250 : ℝ) = v 2 := by
    have h := congrFun hrec (1 : Fin 4)
    simp [theorem32WeightedBackwardGridRateBisectionLevels,
      theorem32WeightedBackwardGridRateBisectionFromTop, realBisectionRun,
      adjacentLowIndex, lastAdjacentIndex] at h
    have h' : v 1 = v 2 - 1 / 11250 := by
      simpa only [v, one_div] using h
    linarith
  have hwidth := weightedBernoulliClosedThresholdRate_one_one_le_neg_log_one_sub_width
    (BinaryEndpointLevelVector_nonneg hv 1) (by norm_num : (0 : ℝ) ≤ 1 / 11250)
    (by rw [hpq]; exact BinaryEndpointLevelVector_le_one hv 2)
    (by norm_num : (1 / 11250 : ℝ) < 1)
  rw [hpq] at hwidth
  have hobj : binaryEndpointAwareAdjacentRateObjective v fourLevelEssential ≤
      (3 / 4 : ℝ) * (-Real.log (1 - 1 / 11250 : ℝ)) := by
    have h := AppliedModelingLib.finiteMin_le
      (binaryEndpointAwareAdjacentRate v fourLevelEssential) (1 : Fin 3)
    have he : binaryEndpointAwareAdjacentRate v fourLevelEssential (1 : Fin 3) =
        (3 / 4 : ℝ) * weightedBernoulliClosedThresholdRate 1 1 (v 2) (v 1) := by
      rw [fourLevelEssential_rate_scale]
      simp [binaryEndpointAwareAdjacentRate, adjacentHighIndex, adjacentLowIndex]
    exact h.trans (he ▸ mul_le_mul_of_nonneg_left hwidth (by norm_num))
  have hcomp : binaryEndpointAwareAdjacentRateObjective fourLevelUniform fourLevelEssential =
      -(3 / 4 : ℝ) * Real.log (3 / 4) := by
    rw [binaryEndpointAwareAdjacentRateObjective_eq_rate_of_equalizes _ _
      fourLevelUniform_essential_equalizes (2 : Fin 3)]
    simp [binaryEndpointAwareAdjacentRate, fourLevelEssential, adjacentLowIndex,
      fourLevelUniform_penultimate]
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have hlogsmall := Real.one_sub_inv_le_log_of_pos
    (by norm_num : (0 : ℝ) < 1 - 1 / 11250)
  have hloginv : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
    rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  norm_num at hlog hlogsmall
  rw [hcomp]
  change (1 / 100 : ℝ) < -(3 / 4 : ℝ) * Real.log (3 / 4) -
    binaryEndpointAwareAdjacentRateObjective v fourLevelEssential
  linarith

/-- The paired-depth output used by the existing numerical epsilon theorem
loses actual rate at EVERY depth, including its zero-inner-depth boundary. -/
theorem fourLevel_raw_paired_run_actual_rate_gap (L : ℕ) :
    (1 / 100 : ℝ) <
      binaryEndpointAwareAdjacentRateObjective fourLevelUniform fourLevelEssential -
        binaryEndpointAwareAdjacentRateObjective
          (theorem32WeightedNestedBisectionOutput 2 (L + 1) L
            fourLevelRaw (1 / 11250)) fourLevelEssential := by
  cases L with
  | zero => exact fourLevel_raw_zero_inner_actual_rate_gap 1
  | succ L => exact fourLevel_raw_finite_run_actual_rate_gap (L + 1) L

/-- The actual primitive raw numerical approximation theorem and a strictly
larger actual-population rate loss coexist at one finite operational output.
Thus correctness for the raw numerical objective cannot be transported to
an actual-population epsilon guarantee on this admitted source instance. -/
theorem fourLevel_raw_numerically_certified_population_loss :
    ∃ optimal : Fin (2 + 2) → ℝ,
      IsMaximizerOn BinaryEndpointLevelVector
        (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) optimal ∧
      ∃ L : ℕ,
        let levels := theorem32WeightedNestedBisectionOutput 2 (L + 1) L
          fourLevelRaw (1 / 11250)
        ∃ hlevels : BinaryEndpointLevelVector levels,
          binaryEndpointAwareAdjacentRateObjective optimal fourLevelRaw -
            binaryEndpointAwareAdjacentRateObjective levels fourLevelRaw ≤ (1 / 100 : ℝ) ∧
          sourcePopulationCrossBinLimitingObjective
            (fun θ => sourceEndpointRatingCurve fourLevelCuts levels θ.val) (fun _ => 2) =
          sourcePopulationCrossBinLimitingObjective
            (fun θ => sourceEndpointRatingCurve fourLevelCuts fourLevelUniform θ.val) (fun _ => 2) ∧
          ∃ rRun rCompetitor : ℝ,
            0 < rRun ∧ (1 / 100 : ℝ) < rCompetitor - rRun ∧
            HasExponentialRate
              (sourceEndpointPopulationGap fourLevelCuts levels hlevels fourLevelJump (fun _ => 2)) rRun ∧
            HasExponentialRate (sourceEndpointPopulationGap fourLevelCuts fourLevelUniform
              fourLevelUniform_feasible fourLevelJump (fun _ => 2)) rCompetitor := by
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
  obtain ⟨L, hlevelsN, hnum, _⟩ :=
    theorem32WeightedNestedBisectionOutput_exists_source_log_depth
      (by norm_num : 1 < 2) optimal fourLevelRawNormalized
      (eps := 1 / 100) (G := 3) (by norm_num) (by norm_num) (by norm_num)
      hopt heq fourLevelRawNormalized_pos
      (fun h => fourLevelRawNormalized_mono (by exact_mod_cast h))
      (by norm_num [fourLevelRawNormalized, fourLevelRaw, adjacentHighIndex, firstAdjacentIndex])
      (by norm_num [fourLevelRawNormalized, fourLevelRaw, adjacentLowIndex, lastAdjacentIndex])
  rw [fourLevel_raw_source_grid, fourLevel_raw_normalized_run] at hlevelsN hnum
  let levels := theorem32WeightedNestedBisectionOutput 2 (L + 1) L fourLevelRaw (1 / 11250)
  have hnumRaw : binaryEndpointAwareAdjacentRateObjective optimal fourLevelRaw -
      binaryEndpointAwareAdjacentRateObjective levels fourLevelRaw ≤ (1 / 100 : ℝ) := by
    change binaryEndpointAwareAdjacentRateObjective optimal fourLevelRawNormalized -
      binaryEndpointAwareAdjacentRateObjective levels fourLevelRawNormalized ≤ (1 / 100 : ℝ) at hnum
    have hsopt : binaryEndpointAwareAdjacentRateObjective optimal fourLevelRawNormalized =
        4 * binaryEndpointAwareAdjacentRateObjective optimal fourLevelRaw :=
      binaryEndpointAwareAdjacentRateObjective_mul_sampleRate (by norm_num) optimal fourLevelRaw
    have hsrun : binaryEndpointAwareAdjacentRateObjective levels fourLevelRawNormalized =
        4 * binaryEndpointAwareAdjacentRateObjective levels fourLevelRaw :=
      binaryEndpointAwareAdjacentRateObjective_mul_sampleRate (by norm_num) levels fourLevelRaw
    linarith
  have hcoeff : sourceEssentialCellCoefficients fourLevelCuts fourLevelJump = fourLevelEssential :=
    funext fourLevelEssential_is_source
  have hrun := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    levels hlevelsN fourLevelJump fourLevelJump_source (fun _ => 2) (integrable_const 2)
    (fun _ _ _ _ => by norm_num)
  have hcomp := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    fourLevelUniform fourLevelUniform_feasible fourLevelJump fourLevelJump_source
    (fun _ => 2) (integrable_const 2) (fun _ _ _ _ => by norm_num)
  rw [hcoeff] at hrun hcomp
  exact ⟨optimal, hmax, L, hlevelsN, hnumRaw, fourLevel_same_primary levels hlevelsN,
    _, _, hrun.1, fourLevel_raw_paired_run_actual_rate_gap L, hrun.2, hcomp.2⟩

end
end GJ19OptimalBinaryRatingSystems

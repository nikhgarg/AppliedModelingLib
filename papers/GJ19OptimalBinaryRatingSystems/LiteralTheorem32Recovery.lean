import GJ19OptimalBinaryRatingSystems.PrintedAlgorithmStoppingTrace
import GJ19OptimalBinaryRatingSystems.LiteralCellInfimumRefutation
import GJ19OptimalBinaryRatingSystems.SourceGeneralAdjacentRate

/-!
# Theorem 3.2: original first-stop program and the population-rate boundary

The numerical reading and the inherited actual-population reading are stated
separately. The original epsilon and matching law are retained. This module
does not assert that numerical approximation or its runtime bound is false.
-/
namespace GJ19OptimalBinaryRatingSystems
noncomputable section
open Set MeasureTheory Filter Topology AppliedModelingLib AppliedModelingLib.Probability
open AppliedModelingLib.Optimization
open scoped BigOperators Classical

private theorem literalT32_depth_exists (grid : ℝ) (hgrid : 0 < grid) (width : ℝ) :
    ∃ n : ℕ, width / (2 : ℝ) ^ n ≤ grid / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_le_delta_mul_pow_two
    (budget := width) (delta := grid / 2) (half_pos hgrid)
  exact ⟨n, (div_le_iff₀ (pow_pos (by norm_num) n)).2 hn⟩

/-- Least width-exit count at the actual requested grid, independently of
branch outcomes, as justified by the existing exact bisection width identity. -/
def literalT32StopDepth (grid : ℝ) (hgrid : 0 < grid) (width : ℝ) : ℕ :=
  Nat.find (literalT32_depth_exists grid hgrid width)

theorem literalT32_first_width_exit (grid : ℝ) (hgrid : 0 < grid)
    (above : ℝ → Bool) (lower upper : ℝ) (hlu : lower ≤ upper) :
    let N := literalT32StopDepth grid hgrid (upper - lower)
    (realBisectionRun above N lower upper).2 - (realBisectionRun above N lower upper).1 ≤ grid / 2 ∧
      ∀ n : ℕ, n < N → grid / 2 <
        (realBisectionRun above n lower upper).2 - (realBisectionRun above n lower upper).1 := by
  dsimp only
  constructor
  · rw [realBisectionRun_width_eq above hlu]
    exact Nat.find_spec (literalT32_depth_exists grid hgrid (upper - lower))
  · intro n hn
    rw [realBisectionRun_width_eq above hlu]
    by_contra h
    have hle := Nat.find_min' (literalT32_depth_exists grid hgrid (upper - lower))
      (le_of_not_gt h)
    change literalT32StopDepth grid hgrid (upper - lower) ≤ n at hle
    omega

theorem literalT32_depth_pos (grid : ℝ) (hgrid : 0 < grid) (width : ℝ)
    (hwidth : grid / 2 < width) : 0 < literalT32StopDepth grid hgrid width := by
  by_contra hn
  have hz : literalT32StopDepth grid hgrid width = 0 := by omega
  have hs := Nat.find_spec (literalT32_depth_exists grid hgrid width)
  change width / (2 : ℝ) ^ literalT32StopDepth grid hgrid width ≤ grid / 2 at hs
  rw [hz] at hs
  norm_num at hs
  linarith

/-- Original backward calculation: every inner call uses its OWN least
width-exit count, instead of a single imposed common iteration budget. -/
def literalT32BackwardFromTop (m : ℕ) (coefficient : Fin (m + 2) → ℝ)
    (grid : ℝ) (hgrid : 0 < grid) (target high : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => high
  | d + 2 =>
      let upper := literalT32BackwardFromTop m coefficient grid hgrid target high (d + 1)
      let adj : Fin (m + 1) := ⟨m - d - 1, by omega⟩
      (realBisectionRun
        (theorem32InnerSourceWeightedRateAbove (coefficient (adjacentHighIndex adj))
          (coefficient (adjacentLowIndex adj)) upper target)
        (literalT32StopDepth grid hgrid (upper - grid)) 0 (upper - grid)).2

def literalT32Candidate (m : ℕ) (coefficient : Fin (m + 2) → ℝ)
    (grid : ℝ) (hgrid : 0 < grid) (high : ℝ) : Fin (m + 2) → ℝ := fun i =>
  if i.val = 0 then 0 else
    literalT32BackwardFromTop m coefficient grid hgrid
      (coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))) * (-Real.log high))
      high (m + 1 - i.val)

def literalT32OuterAbove (m : ℕ) (coefficient : Fin (m + 2) → ℝ)
    (grid : ℝ) (hgrid : 0 < grid) (high : ℝ) : Bool :=
  theorem32OuterSourceWeightedRateAbove (literalT32Candidate m coefficient grid hgrid high) coefficient

def literalT32OuterDepth (m : ℕ) (grid : ℝ) (hgrid : 0 < grid) : ℕ :=
  literalT32StopDepth grid hgrid ((1 - grid) - (1 - 1 / ((m + 1 : ℕ) : ℝ)))

def literalT32ReturnedHigh (m : ℕ) (coefficient : Fin (m + 2) → ℝ)
    (grid : ℝ) (hgrid : 0 < grid) : ℝ :=
  (realBisectionRun (literalT32OuterAbove m coefficient grid hgrid)
    (literalT32OuterDepth m grid hgrid) (1 - 1 / ((m + 1 : ℕ) : ℝ)) (1 - grid)).2

/-- The two-level direct return is the existing unique endpoint boundary.
At every nontrivial size this is the original adaptive first-stop program. -/
def literalT32Output (m : ℕ) (coefficient : Fin (m + 2) → ℝ)
    (grid : ℝ) (hgrid : 0 < grid) : Fin (m + 2) → ℝ :=
  if m = 0 then (fun i => (i.val : ℝ)) else
    literalT32Candidate m coefficient grid hgrid (literalT32ReturnedHigh m coefficient grid hgrid)

/-- Actual inner comparison calls in a backward reconstruction. -/
def literalT32InnerCount (m : ℕ) (coefficient : Fin (m + 2) → ℝ)
    (grid : ℝ) (hgrid : 0 < grid) (high : ℝ) : ℕ :=
  ∑ d ∈ Finset.range (m - 1), literalT32StopDepth grid hgrid
    (literalT32BackwardFromTop m coefficient grid hgrid
      (coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))) * (-Real.log high))
      high (d + 1) - grid)

/-- Comparison-call count obtained from the actual outer prefix and each
actual inner call, including final reconstruction; no runtime field is supplied. -/
def literalT32OperationCount (m : ℕ) (coefficient : Fin (m + 2) → ℝ)
    (grid : ℝ) (hgrid : 0 < grid) : ℕ :=
  if m = 0 then 0 else
    (Finset.range (literalT32OuterDepth m grid hgrid)).sum (fun n =>
      let bracket := realBisectionRun (literalT32OuterAbove m coefficient grid hgrid) n
        (1 - 1 / ((m + 1 : ℕ) : ℝ)) (1 - grid)
      1 + literalT32InnerCount m coefficient grid hgrid
        (realBisectionMidpoint bracket.1 bracket.2)) +
      literalT32InnerCount m coefficient grid hgrid (literalT32ReturnedHigh m coefficient grid hgrid)

def literalT32SourceCoefficients {m : ℕ} (cut : Fin ((m + 2) + 1) → ℝ)
    (g : ℝ → ℝ) : Fin (m + 2) → ℝ := fun i => g (cut i.castSucc)

def literalT32StrictLevels {N : ℕ} (level : Fin N → ℝ) : Prop :=
  StrictMono level ∧ ∀ i, 0 ≤ level i ∧ level i ≤ 1

/-- The program's lower-cut inputs are EXACT ordinary infima of the actual
source level cells, with no essential/right-limit replacement. -/
theorem literalT32SourceCoefficients_eq_actual_inf {m : ℕ}
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (level : Fin (m + 2) → ℝ) (hl : literalT32StrictLevels level)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    literalT32SourceCoefficients cut g =
      literalOrdinaryCellCoefficient (sourceRatingCurve (by omega : 0 < m + 2) cut level) g level := by
  funext i
  exact (literalOrdinaryCellCoefficient_sourceRatingCurve (by omega) cut hcut hzero hone
    level hl.1 hl.2 g hg i).symm

def literalT32ActualGap {m : ℕ} (cut : Fin ((m + 2) + 1) → ℝ)
    (level : Fin (m + 2) → ℝ) (hl : literalT32StrictLevels level)
    (g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : ℕ → ℝ :=
  literalSourcePopulationGap (sourceRatingCurve (by omega : 0 < m + 2) cut level) g
    (fun θ _ => sourceRatingCurve_probability_bounds _ cut level hl.2 θ) w

theorem literalT32_rate_congr_levels {m : ℕ} {cut : Fin ((m + 2) + 1) → ℝ}
    {g : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {level alt : Fin (m + 2) → ℝ}
    (heq : level = alt) {hl : literalT32StrictLevels level} {ha : literalT32StrictLevels alt}
    {R : WithTop ℝ} (hr : HasExtendedExponentialRate (literalT32ActualGap cut level hl g w) R) :
    HasExtendedExponentialRate (literalT32ActualGap cut alt ha g w) R := by
  cases heq
  exact hr

/-- C.6's sufficient original-rate error budget. C is existentially chosen
by the theorem, not a new model premise. At two levels no finite calibration
formula is needed. The requested epsilon is not normalized or replaced. -/
def literalT32Calibrated {m : ℕ} (coefficient : Fin (m + 2) → ℝ)
    (C eps grid : ℝ) : Prop :=
  0 < m → grid ≤ eps /
    (coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))) *
      ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) + C * (((m + 2 : ℕ) : ℝ) ^ 3)))

namespace PaperInterface

/-- Actual-population reading of the printed epsilon/runtime promise,
inheriting r's actual exponent meaning from Eq3 and C6's sufficient grid
calibration. All strictly ordered bounded competitor levels are compared.
No returned vector, rate, stopping trace or runtime certificate is an input. -/
def literal_source_theorem32_actual_population_algorithmSpec : Prop :=
  ∀ g : ℝ → ℝ, SourceMatchingFunction g →
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ (m : ℕ) (cut : Fin ((m + 2) + 1) → ℝ), StrictMono cut →
        cut 0 = 0 → cut (Fin.last (m + 2)) = 1 →
        ∀ eps : ℝ, 0 < eps →
          ∃ grid : ℝ, ∃ hgrid : 0 < grid,
            literalT32Calibrated (literalT32SourceCoefficients cut g) C eps grid ∧
            let returned := literalT32Output m (literalT32SourceCoefficients cut g) grid hgrid
            ∃ hreturned : literalT32StrictLevels returned,
              ((literalT32OperationCount m (literalT32SourceCoefficients cut g) grid hgrid : ℕ) : ℝ) ≤
                ((m + 2 : ℕ) : ℝ) * K *
                  (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2 ∧
              ∀ w : ℝ × ℝ → ℝ, (∫ q, w q ∂lemmaC4SourceOrderedPairMeasure) = 1 →
                (∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
                  q.2 < q.1 → 0 < w q) →
                ∃ rate : WithTop ℝ, (0 : WithTop ℝ) < rate ∧
                  HasExtendedExponentialRate (literalT32ActualGap cut returned hreturned g w) rate ∧
                  ∀ (level : Fin (m + 2) → ℝ) (hl : literalT32StrictLevels level),
                    ∃ altRate : WithTop ℝ, (0 : WithTop ℝ) < altRate ∧
                      HasExtendedExponentialRate (literalT32ActualGap cut level hl g w) altRate ∧
                      altRate ≤ rate + (eps : WithTop ℝ)

/-- Raw numerical reading of the SAME source algorithm, calibration and
operation count. This Spec is not refuted by the population-rate defect.
Its exact adaptive first-stop numerical/runtime closure is not asserted here. -/
def literal_source_theorem32_raw_numerical_algorithmSpec : Prop :=
  ∀ g : ℝ → ℝ, SourceMatchingFunction g →
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ (m : ℕ) (cut : Fin ((m + 2) + 1) → ℝ), StrictMono cut →
        cut 0 = 0 → cut (Fin.last (m + 2)) = 1 →
        ∀ eps : ℝ, 0 < eps →
          ∃ grid : ℝ, ∃ hgrid : 0 < grid,
            literalT32Calibrated (literalT32SourceCoefficients cut g) C eps grid ∧
            let returned := literalT32Output m (literalT32SourceCoefficients cut g) grid hgrid
            literalT32StrictLevels returned ∧
              ((literalT32OperationCount m (literalT32SourceCoefficients cut g) grid hgrid : ℕ) : ℝ) ≤
                ((m + 2 : ℕ) : ℝ) * K *
                  (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2 ∧
              ∀ (level : Fin (m + 2) → ℝ), literalT32StrictLevels level →
                literalOriginalAdjacentKLRate (sourceRatingCurve (by omega : 0 < m + 2) cut level)
                    g level ≤
                  literalOriginalAdjacentKLRate
                    (sourceRatingCurve (by omega : 0 < m + 2) cut returned) g returned + (eps : EReal)

end PaperInterface

/-- At four cells the complete adaptive backward program is exactly the
retained direct-rate recursion at that call's own first stopping count. -/
theorem literalT32Candidate_four (grid : ℝ) (hgrid : 0 < grid) (high : ℝ) :
    literalT32Candidate 2 fourLevelRaw grid hgrid high =
      theorem32WeightedBackwardGridRateBisectionLevels 2
        (literalT32StopDepth grid hgrid (high - grid)) fourLevelRaw grid
        ((3 / 4) * (-Real.log high)) high := by
  funext i
  fin_cases i <;> simp [literalT32Candidate, literalT32BackwardFromTop,
    theorem32WeightedBackwardGridRateBisectionLevels,
    theorem32WeightedBackwardGridRateBisectionFromTop, fourLevelRaw,
    adjacentHighIndex, adjacentLowIndex, lastAdjacentIndex]

/-- The retained first-stopped witness is an exact instance of this complete
program; no output equivalence or changed stopping policy is assumed. -/
theorem literalT32Output_eq_retained_first_stopped :
    literalT32Output 2 fourLevelRaw fourCellPrintedGrid fourCellPrintedGrid_pos = fourCellPrintedLevels := by
  have hd (width : ℝ) : literalT32StopDepth fourCellPrintedGrid fourCellPrintedGrid_pos width =
      fourCellPrintedStoppingDepth width := by rfl
  have hc (high : ℝ) : literalT32Candidate 2 fourLevelRaw fourCellPrintedGrid
      fourCellPrintedGrid_pos high = fourCellPrintedCandidate high := by
    rw [literalT32Candidate_four, hd]
    rfl
  have ha : literalT32OuterAbove 2 fourLevelRaw fourCellPrintedGrid fourCellPrintedGrid_pos =
      fourCellPrintedOuterAbove := by
    funext high
    unfold literalT32OuterAbove fourCellPrintedOuterAbove
    rw [hc]
  have hn : literalT32OuterDepth 2 fourCellPrintedGrid fourCellPrintedGrid_pos =
      fourCellPrintedOuterDepth := by
    unfold literalT32OuterDepth
    rw [hd]
    rfl
  change literalT32Candidate 2 fourLevelRaw fourCellPrintedGrid fourCellPrintedGrid_pos
    (literalT32ReturnedHigh 2 fourLevelRaw fourCellPrintedGrid fourCellPrintedGrid_pos) = _
  rw [hc]
  congr 1

/-- Uniform-in-grid prefix transport; all original first-stop counts are
computed by the program, and the existing generic raw first branch is reused. -/
theorem literalT32_four_penultimate_bounds (grid : ℝ) (hgrid : 0 < grid)
    (hsmall : grid ≤ 1 / 100) :
    (4 / 5 : ℝ) ≤ literalT32ReturnedHigh 2 fourLevelRaw grid hgrid ∧
      literalT32ReturnedHigh 2 fourLevelRaw grid hgrid ≤ 1 - grid := by
  let above := literalT32OuterAbove 2 fourLevelRaw grid hgrid
  have hlu : (1 - 1 / (3 : ℝ)) ≤ 1 - grid := by linarith
  have hp : 0 < literalT32OuterDepth 2 grid hgrid := by
    apply literalT32_depth_pos
    norm_num
    linarith
  have hip : 0 < literalT32StopDepth grid hgrid ((5 / 6 - grid / 2) - grid) := by
    apply literalT32_depth_pos
    linarith
  obtain ⟨inner, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hip)
  have hbranch : above (realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid)) = false := by
    have hm : realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid) = 5 / 6 - grid / 2 := by
      unfold realBisectionMidpoint; ring
    dsimp [above, literalT32OuterAbove]
    rw [hm, literalT32Candidate_four, hi]
    exact fourLevel_first_outer_branch hgrid hsmall inner
  obtain ⟨outer, ho⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hstep : realBisectionStepFn above (1 - 1 / (3 : ℝ), 1 - grid) =
      (realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid), 1 - grid) := by
    change (if above (realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid)) = true then
      (1 - 1 / 3, realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid)) else
      (realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid), 1 - grid)) = _
    rw [hbranch]
    rfl
  have hrun : realBisectionRun above (outer + 1) (1 - 1 / (3 : ℝ)) (1 - grid) =
      realBisectionRun above outer (realBisectionMidpoint (1 - 1 / (3 : ℝ)) (1 - grid))
        (1 - grid) := by
    simp only [realBisectionRun, Function.iterate_succ_apply, hstep]
  constructor
  · have hb := (theorem32_realBisectionRun_initial_lower_le_lower above
      (realBisectionMidpoint_le_upper hlu) (n := outer)).trans
      (realBisectionRun_lower_le_upper above (realBisectionMidpoint_le_upper hlu))
    change (4 / 5 : ℝ) ≤ (realBisectionRun above (literalT32OuterDepth 2 grid hgrid)
      (1 - 1 / 3) (1 - grid)).2
    rw [ho, hrun]
    dsimp [realBisectionMidpoint] at hb ⊢
    linarith
  · exact realBisectionRun_upper_le_initial above hlu

theorem literalT32_four_output_penultimate (grid : ℝ) (hgrid : 0 < grid) :
    literalT32Output 2 fourLevelRaw grid hgrid 2 = literalT32ReturnedHigh 2 fourLevelRaw grid hgrid := by
  simp [literalT32Output, literalT32Candidate, literalT32BackwardFromTop]

theorem literalT32_four_feasible (grid : ℝ) (hgrid : 0 < grid)
    (hsmall : grid ≤ 1 / 100) : BinaryEndpointLevelVector (literalT32Output 2 fourLevelRaw grid hgrid) := by
  let q := literalT32ReturnedHigh 2 fourLevelRaw grid hgrid
  let N := literalT32StopDepth grid hgrid (q - grid)
  let above := theorem32InnerSourceWeightedRateAbove (3 / 4) (1 / 4) q ((3 / 4) * (-Real.log q))
  have hq := literalT32_four_penultimate_bounds grid hgrid hsmall
  have hlu : (0 : ℝ) < q - grid := by dsimp [q]; linarith [hq.1]
  have hrunlt := theorem32_realBisectionRun_lower_lt_upper_of_initial_lt (above := above) (n := N) hlu
  have hrunlo := theorem32_realBisectionRun_initial_lower_le_lower above (n := N) hlu.le
  have hf : 0 < (theorem32WeightedBackwardGridRateBisectionLevels 2 N fourLevelRaw grid
      ((3 / 4) * (-Real.log q)) q) (adjacentHighIndex (firstAdjacentIndex : Fin 3)) := by
    have hp : 0 < (realBisectionRun above N 0 (q - grid)).2 := lt_of_le_of_lt hrunlo hrunlt
    simpa [above, theorem32WeightedBackwardGridRateBisectionLevels,
      theorem32WeightedBackwardGridRateBisectionFromTop, fourLevelRaw,
      adjacentHighIndex, adjacentLowIndex, firstAdjacentIndex] using hp
  change BinaryEndpointLevelVector (literalT32Candidate 2 fourLevelRaw grid hgrid q)
  rw [literalT32Candidate_four]
  exact theorem32WeightedBackwardGridRateBisectionLevels_isEndpointLevelVector_of_first_high_pos
    (by norm_num : 1 < 2) fourLevelRaw grid ((3 / 4) * (-Real.log q)) q hgrid
    (by dsimp [q]; linarith [hq.2, hgrid]) hf

theorem literalT32_four_actual_rate_loss (grid : ℝ) (hgrid : 0 < grid)
    (hsmall : grid ≤ 1 / 100) :
    (1 / 100 : ℝ) <
      binaryEndpointAwareAdjacentRateObjective fourLevelUniform fourLevelEssential -
        binaryEndpointAwareAdjacentRateObjective (literalT32Output 2 fourLevelRaw grid hgrid)
          fourLevelEssential := by
  let returned := literalT32Output 2 fourLevelRaw grid hgrid
  have hq : (4 / 5 : ℝ) ≤ returned 2 := by
    rw [show returned 2 = literalT32ReturnedHigh 2 fourLevelRaw grid hgrid from
      literalT32_four_output_penultimate grid hgrid]
    exact (literalT32_four_penultimate_bounds grid hgrid hsmall).1
  have hb := finiteMin_le (binaryEndpointAwareAdjacentRate returned fourLevelEssential) (2 : Fin 3)
  have hb' : binaryEndpointAwareAdjacentRateObjective returned fourLevelEssential ≤
      -(3 / 4 : ℝ) * Real.log (returned 2) := by
    simpa [binaryEndpointAwareAdjacentRateObjective, binaryEndpointAwareAdjacentRate,
      fourLevelEssential, adjacentLowIndex] using hb
  have hc : binaryEndpointAwareAdjacentRateObjective fourLevelUniform fourLevelEssential =
      -(3 / 4 : ℝ) * Real.log (3 / 4) := by
    rw [binaryEndpointAwareAdjacentRateObjective_eq_rate_of_equalizes _ _
      fourLevelUniform_essential_equalizes (2 : Fin 3)]
    simp [binaryEndpointAwareAdjacentRate, fourLevelEssential, adjacentLowIndex,
      fourLevelUniform_penultimate]
  have hlogq := Real.log_le_log (by norm_num : (0 : ℝ) < 4 / 5) hq
  have hd : Real.log (4 / 5 : ℝ) - Real.log (3 / 4 : ℝ) = Real.log (16 / 15 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
  norm_num at hlog
  rw [hc]
  linarith

theorem literalT32_four_source_coefficients : literalT32SourceCoefficients fourLevelCuts fourLevelJump =
    fourLevelRaw := by
  funext i
  fin_cases i <;> norm_num [literalT32SourceCoefficients, fourLevelCuts, fourLevelJump, fourLevelRaw]

/-- Every positive C6-calibrated grid at the original epsilon lies in the
uniform obstruction interval. No choice of the unknown constant escapes it. -/
theorem literalT32_four_calibration_small {C grid : ℝ} (hC : 0 < C)
    (hcal : literalT32Calibrated fourLevelRaw C (1 / 100) grid) : grid ≤ 1 / 100 := by
  have h := hcal (by norm_num : 0 < 2)
  norm_num [fourLevelRaw, adjacentLowIndex, lastAdjacentIndex] at h
  have hd : 0 < (3 / 4 : ℝ) * (3 / 2 + C * 64) := by positivity
  have hb : (1 / 100 : ℝ) / ((3 / 4) * (3 / 2 + C * 64)) ≤ 1 / 100 := by
    apply (div_le_iff₀ hd).2
    nlinarith
  exact h.trans hb

theorem literalT32_extended_eq_positive_finite {gap : ℕ → ℝ} {r : ℝ}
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

/-- Full inherited population-rate reading: the C6 tolerance procedure
cannot deliver the actual epsilon promise on the original raw source inputs.
This is not a refutation of the separate raw numerical Spec above. -/
theorem literal_source_theorem32_actual_population_algorithm_refuted :
    ¬ PaperInterface.literal_source_theorem32_actual_population_algorithmSpec := by
  intro H
  obtain ⟨C, K, hC, _, Hrun⟩ := H fourLevelJump fourLevelJump_source
  have hwhole := Hrun 2 fourLevelCuts fourLevelCuts_strict
    (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts]) (1 / 100) (by norm_num)
  simp only [literalT32_four_source_coefficients] at hwhole
  obtain ⟨grid, hgrid, hcal, hl, _, Hrate⟩ := hwhole
  have hsmall := literalT32_four_calibration_small hC hcal
  let returned := literalT32Output 2 fourLevelRaw grid hgrid
  have hret := literalT32_four_feasible grid hgrid hsmall
  obtain ⟨Rrun, _, hRrun, Hcomp⟩ := Hrate (fun _ => 2) fourLevelWeight_normalized
    (by intros; norm_num)
  obtain ⟨Rcomp, _, hRcomp, hle⟩ := Hcomp fourLevelUniform
    ⟨sourceEndpointLevels_strictMono fourLevelUniform_feasible,
      sourceEndpointLevels_probability_bounds fourLevelUniform_feasible⟩
  have hcoeff : sourceEssentialCellCoefficients fourLevelCuts fourLevelJump = fourLevelEssential :=
    funext fourLevelEssential_is_source
  have hRun := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    returned hret fourLevelJump fourLevelJump_source (fun _ => 2) (integrable_const 2)
    (by intros; norm_num)
  have hComp := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    fourLevelUniform fourLevelUniform_feasible fourLevelJump fourLevelJump_source
    (fun _ => 2) (integrable_const 2) (by intros; norm_num)
  rw [hcoeff] at hRun hComp
  have hOut := congrArg (fun coefficient => literalT32Output 2 coefficient grid hgrid)
    literalT32_four_source_coefficients
  have hRrun' : HasExtendedExponentialRate
      (sourceEndpointPopulationGap fourLevelCuts returned hret fourLevelJump (fun _ => 2)) Rrun :=
    literalT32_rate_congr_levels (ha := ⟨sourceEndpointLevels_strictMono hret,
      sourceEndpointLevels_probability_bounds hret⟩) hOut hRrun
  have er := literalT32_extended_eq_positive_finite hRun.1 hRun.2 hRrun'
  have ec := literalT32_extended_eq_positive_finite hComp.1 hComp.2 hRcomp
  rw [er, ec, ← WithTop.coe_add] at hle
  have hle' := WithTop.coe_le_coe.mp hle
  have hloss := literalT32_four_actual_rate_loss grid hgrid hsmall
  linarith

end
end GJ19OptimalBinaryRatingSystems

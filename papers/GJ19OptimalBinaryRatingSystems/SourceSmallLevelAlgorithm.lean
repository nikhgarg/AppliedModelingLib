import GJ19OptimalBinaryRatingSystems.SourceSingleLevelDesign
import GJ19OptimalBinaryRatingSystems.SourceRuntimeBound

/-!
# Explicit small-level companions of the finite-rate source runner

The literal two-level runner already returns the unique endpoint vector
`0,1`; no bisection is necessary. Its actual cross-bin source gap is eventually
zero and has infinite extended rate. There is no finite epsilon-rate subtraction
in this boundary case.

One level has no representation in the `Fin(m+2)` literal runner and cannot
satisfy both endpoint normalizations. Its constant source vector is returned
by a mathematical direct-return convention with zero search operations, not
by invoking an absent literal NestedBisection implementation. Its actual
cross-bin gap is identically zero and likewise has infinite extended rate.
The operation counts concern search/comparison calls, not writing the output.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter AppliedModelingLib AppliedModelingLib.Probability

/-- With no interior level, every literal weighted output is the unique
two-level endpoint vector, independently of grid and iteration parameters. -/
theorem theorem32WeightedNestedBisectionOutput_two_levels
    (outerSteps innerSteps : ℕ) (sampleRate : Fin (0 + 2) → ℝ) (grid : ℝ) :
    theorem32WeightedNestedBisectionOutput 0 outerSteps innerSteps sampleRate grid =
      sourceTwoLevelEndpointLevels := by
  funext i
  fin_cases i <;> simp [theorem32WeightedNestedBisectionOutput,
    theorem32WeightedBackwardGridRateBisectionLevels,
    theorem32WeightedBackwardGridRateBisectionFromTop, sourceTwoLevelEndpointLevels]

/-- Zero outer and inner iterations incur zero literal search calls; the
two fixed endpoint coordinates are still returned by the literal definition. -/
theorem theorem32_two_levels_operation_count_zero :
    nestedBisectionOperationCount 2 0 0 = 0 := by
  rfl

/-- Primitive proper source cuts, variable source matching, and an integrable
weight produce the actual two-level literal return with a positive grid below
one, zero search operations, and eventually zero cross-bin gap. The infinity
conclusion follows from the actual deterministic source law, not a finite
logarithm convention or an assumed rate certificate. -/
theorem sourceTwoLevelAlgorithm_actual_cross_bin_gap_zero_and_infinite
    (cut : Fin ((0 + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (0 + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    ∃ grid : ℝ, 0 < grid ∧ grid < 1 ∧
      let level := theorem32WeightedNestedBisectionOutput 0 0 0
        (sourceEssentialCellCoefficients cut g) grid
      ∃ hlevel : BinaryEndpointLevelVector level,
        level = sourceTwoLevelEndpointLevels ∧ nestedBisectionOperationCount 2 0 0 = 0 ∧
        (∀ᶠ n : ℕ in atTop, sourceEndpointPopulationGap cut level hlevel g w n = 0) ∧
        HasExtendedExponentialRate (sourceEndpointPopulationGap cut level hlevel g w) ⊤ := by
  let grid : ℝ := 1 / 2
  let level := theorem32WeightedNestedBisectionOutput 0 0 0 (sourceEssentialCellCoefficients cut g) grid
  have houtput : level = sourceTwoLevelEndpointLevels :=
    theorem32WeightedNestedBisectionOutput_two_levels 0 0 _ grid
  have hlevel : BinaryEndpointLevelVector level := by
    rw [houtput]
    exact sourceTwoLevelEndpointLevels_feasible
  have hrate := sourceEndpointPopulationGap_two_levels_infinite_rate
    cut hcut hzero hone level hlevel g hg w hw
  have heventually : ∀ᶠ n : ℕ in atTop, sourceEndpointPopulationGap cut level hlevel g w n = 0 := by
    cases hrate with
    | infinite hzero => exact hzero
  exact ⟨grid, by norm_num [grid], by norm_num [grid], hlevel, houtput,
    theorem32_two_levels_operation_count_zero, heventually, hrate⟩

/-- Zero search calls for directly returning the one fixed source level.
This is a mathematical boundary convention, not a call to a nonexistent
one-level instance of the literal `Fin(m+2)` runner. -/
def sourceSingleLevelDirectReturnOperationCount : ℕ := 0

/-- The direct one-level convention returns the existing source vector,
uses zero search operations, and has identically zero actual cross-bin gap.
No matching or weight regularity is needed because no cross-bin pair exists. -/
theorem sourceSingleLevelAlgorithm_actual_cross_bin_gap_zero_and_infinite
    (g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    ∃ level : Fin 1 → ℝ, level = sourceSingleLevelLevels ∧
      sourceSingleLevelDirectReturnOperationCount = 0 ∧
      (∀ n : ℕ, sourceSingleLevelPopulationGap (sourceUniformPartitionCut 1) g w n = 0) ∧
      HasExtendedExponentialRate (sourceSingleLevelPopulationGap (sourceUniformPartitionCut 1) g w) ⊤ := by
  have hprob : ∀ θ ∈ sourceQualityDomain,
      0 ≤ sourceRatingCurve (by norm_num : 0 < 1) (sourceUniformPartitionCut 1) sourceSingleLevelLevels θ ∧
        sourceRatingCurve (by norm_num : 0 < 1) (sourceUniformPartitionCut 1) sourceSingleLevelLevels θ ≤ 1 :=
    fun θ _ => sourceRatingCurve_probability_bounds (by norm_num) (sourceUniformPartitionCut 1)
      sourceSingleLevelLevels sourceSingleLevelLevels_probability_bounds θ
  have hgap : ∀ n : ℕ, sourceSingleLevelPopulationGap (sourceUniformPartitionCut 1) g w n = 0 :=
    sourceSingleLevelProperCells.one_cell_gap_eq_zero hprob g w
  exact ⟨sourceSingleLevelLevels, rfl, rfl, hgap,
    HasExtendedExponentialRate.infinite (Eventually.of_forall hgap)⟩

end

end GJ19OptimalBinaryRatingSystems

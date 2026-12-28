import GJ19OptimalBinaryRatingSystems.EssentialAdjacentRates
import GJ19OptimalBinaryRatingSystems.SourceRuntimeBound
import GJ19OptimalBinaryRatingSystems.SourcePiecewiseIntegralRate

/-!
# The literal source runner with essential matching coefficients

One matching-function constant is chosen before the level count, strict
quality partition, and error tolerance. The source's positive matching lower
bound holds on every open cell and therefore bounds all essential coefficients
uniformly. The checked unnormalized runner theorem then applies directly;
no supplied optimum, rate certificate, or normalization premise is needed.

This is the mathematical essential-infimum version of the source runtime
statement. It does not adopt a source correction or validate replacing these
coefficients by the ordinary lower-closed-cell infima at discontinuous cuts.

The final composition concerns the actual source objective on strictly
ordered *cross-bin* quality pairs, as in the frozen C.3 comparison-domain
convention. A proper source design must actually assign the returned levels
on its open cells. No surrogate probability curve, constant-within-cell
matching law, or desired integral-rate premise is introduced.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set AppliedModelingLib AppliedModelingLib.Probability

/-- One positive lower bound from the source matching function works for
every strict source partition, not merely for one fixed vector of cell rates. -/
theorem SourceMatchingFunction_exists_uniform_essential_cell_lower_bound
    {g : ℝ → ℝ} (hg : SourceMatchingFunction g) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (n : ℕ) (cut : Fin (n + 1) → ℝ), StrictMono cut →
        cut 0 = 0 → cut (Fin.last n) = 1 →
        ∀ i : Fin n, c ≤ sourceEssentialCellCoefficients cut g i := by
  obtain ⟨c, hc, hclower⟩ := hg.2.2
  have hzero : (0 : ℝ) ∈ sourceQualityDomain := ⟨le_rfl, by norm_num⟩
  refine ⟨c, hc, (hclower 0 hzero).le.trans (hg.2.1 0 hzero), ?_⟩
  intro n cut hcut hcut0 hcut1 i
  have hab := hcut (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have hcell := sourceEssentialCell_closed_cell_subset cut hcut hcut0 hcut1 i
  apply le_csInf ((nonempty_Ioo.mpr hab).image g)
  rintro v ⟨θ, hθ, rfl⟩
  exact (hclower θ (hcell ⟨hθ.1.le, hθ.2.le⟩)).le

/-- The exact three-level branch of the literal runner remains valid for
essential source coefficients. Its output is the half-level optimizer. -/
theorem sourceEssential_nestedBisection_three_levels_exact
    (cut : Fin ((1 + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (1 + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    theorem32WeightedNestedBisectionOutput 1 1 0
        (sourceEssentialCellCoefficients cut g) (1 / 2) = binaryEndpointOneInteriorHalfLevel ∧
      AppliedModelingLib.Optimization.IsMaximizerOn BinaryEndpointLevelVector
        (fun levels => binaryEndpointAwareAdjacentRateObjective levels (sourceEssentialCellCoefficients cut g))
        (theorem32WeightedNestedBisectionOutput 1 1 0
          (sourceEssentialCellCoefficients cut g) (1 / 2)) :=
  ⟨theorem32WeightedNestedBisectionOutput_three_levels _,
    theorem32WeightedNestedBisectionOutput_three_levels_isMaximizerOn _
      (fun i => (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg i).1)⟩

/-- For a fixed primitive source matching function, a single constant works
for all strict finite source partitions with at least three cells and all
positive tolerances. The literal nested runner returns a feasible endpoint
vector and is epsilon-optimal against every feasible endpoint vector, with
`M * C(g) * log₂(M / min(eps,1))²` operations. -/
theorem SourceMatchingFunction_essential_nestedBisection_uniform_log_bound_all_eps
    {g : ℝ → ℝ} (hg : SourceMatchingFunction g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (_hm : 0 < m) (cut : Fin ((m + 2) + 1) → ℝ),
        StrictMono cut → cut 0 = 0 → cut (Fin.last (m + 2)) = 1 →
        ∀ eps : ℝ, 0 < eps →
          ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
            BinaryEndpointLevelVector
              (theorem32WeightedNestedBisectionOutput m (L + 1) L
                (sourceEssentialCellCoefficients cut g) grid) ∧
            (∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
              binaryEndpointAwareAdjacentRateObjective levels (sourceEssentialCellCoefficients cut g) -
                binaryEndpointAwareAdjacentRateObjective
                  (theorem32WeightedNestedBisectionOutput m (L + 1) L
                    (sourceEssentialCellCoefficients cut g) grid)
                  (sourceEssentialCellCoefficients cut g) ≤ eps) ∧
            ((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
              ((m + 2 : ℕ) : ℝ) * C *
                (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2 := by
  obtain ⟨c, hc, hc1, hclower⟩ := SourceMatchingFunction_exists_uniform_essential_cell_lower_bound hg
  have hG : 1 ≤ 1 / c := (le_div_iff₀ hc).2 (by simpa using hc1)
  have hlog : 0 ≤ Real.logb 2 (1 / c) := Real.logb_nonneg (by norm_num) hG
  let C : ℝ := (7 + Real.logb 2 (1 / c)) ^ 2
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, by linarith, ?_⟩
  intro m hm cut hcut hcut0 hcut1 eps heps
  have heps_work : 0 < min eps 1 := lt_min heps (by norm_num)
  have hpos : ∀ i, 0 < sourceEssentialCellCoefficients cut g i :=
    fun i => (sourceEssentialCellCoefficients_bounds cut hcut hcut0 hcut1 g hg i).1
  by_cases hm_large : 1 < m
  · obtain ⟨grid, hgrid, L, hreturned, hloss, hruntime⟩ :=
      theorem32SourceMatchingRates_exists_log_depth hm_large (sourceEssentialCellCoefficients cut g)
        heps_work (min_le_right _ _) hc
        (hclower (m + 2) cut hcut hcut0 hcut1)
        (fun i => (sourceEssentialCellCoefficients_bounds cut hcut hcut0 hcut1 g hg i).2)
        (fun hij => sourceEssentialCellCoefficients_monotone cut hcut hcut0 hcut1 g hg hij)
    exact ⟨grid, hgrid, L, hreturned,
      fun levels hlevels => (hloss levels hlevels).trans (min_le_left _ _), hruntime⟩
  · have hm_one : m = 1 := by omega
    subst m
    have hmax := (sourceEssential_nestedBisection_three_levels_exact cut hcut hcut0 hcut1 g hg).2
    refine ⟨1 / 2, by norm_num, 0, hmax.1, ?_, ?_⟩
    · intro levels hlevels
      have hle := hmax.2 levels hlevels
      linarith
    · have hratio : (2 : ℝ) ≤ 3 / min eps 1 :=
        (le_div_iff₀ heps_work).2 (by linarith [min_le_right eps (1 : ℝ)])
      have hlog_ratio : 1 ≤ Real.logb 2 (3 / min eps 1) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (by norm_num : (0 : ℝ) < 2) hratio
        simpa using h
      have hsquare : 1 ≤ Real.logb 2 (3 / min eps 1) ^ 2 := by nlinarith
      have hprod : Real.logb 2 (3 / min eps 1) ^ 2 ≤ C * Real.logb 2 (3 / min eps 1) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg (Real.logb 2 (3 / min eps 1)))]
      norm_num [nestedBisectionOperationCount]
      nlinarith

/-- When a primitive proper source design actually uses the returned levels,
its actual variable-matching cross-bin objective gap has the returned
essential adjacent rate. Feasibility here is the runner's mathematical
output property; it is not a supplied optimizer or integral certificate. -/
theorem sourceEssential_nestedBisection_actual_population_gap_rate
    {m : ℕ} {β : ℝ → ℝ} (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (grid : ℝ) (L : ℕ)
    (hreturned : BinaryEndpointLevelVector
      (theorem32WeightedNestedBisectionOutput m (L + 1) L (sourceEssentialCellCoefficients S.cut g) grid))
    (hactual : S.level =
      theorem32WeightedNestedBisectionOutput m (L + 1) L (sourceEssentialCellCoefficients S.cut g) grid)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (w : ℝ × ℝ → ℝ) (hw : MeasureTheory.Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    0 < binaryEndpointAwareAdjacentRateObjective
      (theorem32WeightedNestedBisectionOutput m (L + 1) L (sourceEssentialCellCoefficients S.cut g) grid)
      (sourceEssentialCellCoefficients S.cut g) ∧
      HasExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n)
        (binaryEndpointAwareAdjacentRateObjective
          (theorem32WeightedNestedBisectionOutput m (L + 1) L (sourceEssentialCellCoefficients S.cut g) grid)
          (sourceEssentialCellCoefficients S.cut g)) := by
  have hlevels : BinaryEndpointLevelVector S.level := by rw [hactual]; exact hreturned
  simpa only [hactual] using S.source_endpointNormalized_population_gap_adjacent_rate
    hm hlevels g hβmono hβ hg w hw hpositive

/-- The uniform ESS runner guarantee and actual-gap interpretation in one
source-native statement. One constant is fixed before every partition,
tolerance, and source design. The optional interpretation applies to any
proper design whose actual cuts and actual levels are those of this run.
All feasible finite level vectors remain the optimization comparison domain;
the actual objective comparison domain remains strictly ordered cross-bin
quality pairs. Essential coefficients are not equated to printed ordinary
cell infima without a separately proved no-right-jump condition. -/
theorem SourceMatchingFunction_essential_nestedBisection_uniform_runtime_and_actual_gap
    {g : ℝ → ℝ} (hg : SourceMatchingFunction g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (_hm : 0 < m) (cut : Fin ((m + 2) + 1) → ℝ),
        StrictMono cut → cut 0 = 0 → cut (Fin.last (m + 2)) = 1 →
        ∀ eps : ℝ, 0 < eps →
          ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
            BinaryEndpointLevelVector
              (theorem32WeightedNestedBisectionOutput m (L + 1) L
                (sourceEssentialCellCoefficients cut g) grid) ∧
            (∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
              binaryEndpointAwareAdjacentRateObjective levels (sourceEssentialCellCoefficients cut g) -
                binaryEndpointAwareAdjacentRateObjective
                  (theorem32WeightedNestedBisectionOutput m (L + 1) L
                    (sourceEssentialCellCoefficients cut g) grid)
                  (sourceEssentialCellCoefficients cut g) ≤ eps) ∧
            (((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
              ((m + 2 : ℕ) : ℝ) * C *
                (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2) ∧
            ∀ (β : ℝ → ℝ) (S : SourceProperFiniteCells (m + 2) β),
              S.cut = cut →
              S.level = theorem32WeightedNestedBisectionOutput m (L + 1) L
                (sourceEssentialCellCoefficients cut g) grid →
              MonotoneOn β sourceQualityDomain →
              ∀ (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
                (w : ℝ × ℝ → ℝ),
                MeasureTheory.Integrable w lemmaC4SourceOrderedPairMeasure →
                (∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
                  q.2 < q.1 → 0 < w q) →
                0 < binaryEndpointAwareAdjacentRateObjective
                  (theorem32WeightedNestedBisectionOutput m (L + 1) L
                    (sourceEssentialCellCoefficients cut g) grid) (sourceEssentialCellCoefficients cut g) ∧
                HasExponentialRate
                  (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
                    sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                      (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                      (fun θ => g θ.val) w n)
                  (binaryEndpointAwareAdjacentRateObjective
                    (theorem32WeightedNestedBisectionOutput m (L + 1) L
                      (sourceEssentialCellCoefficients cut g) grid) (sourceEssentialCellCoefficients cut g)) := by
  obtain ⟨C, hC, hbound⟩ := SourceMatchingFunction_essential_nestedBisection_uniform_log_bound_all_eps hg
  refine ⟨C, hC, ?_⟩
  intro m hm cut hcut hcut0 hcut1 eps heps
  obtain ⟨grid, hgrid, L, hreturned, hloss, hruntime⟩ :=
    hbound m hm cut hcut hcut0 hcut1 eps heps
  refine ⟨grid, hgrid, L, hreturned, hloss, hruntime, ?_⟩
  intro β S hcuts hactual hβmono hβ w hw hpositive
  have hSreturned : BinaryEndpointLevelVector
      (theorem32WeightedNestedBisectionOutput m (L + 1) L (sourceEssentialCellCoefficients S.cut g) grid) := by
    simpa only [hcuts] using hreturned
  have hSactual : S.level =
      theorem32WeightedNestedBisectionOutput m (L + 1) L (sourceEssentialCellCoefficients S.cut g) grid := by
    simpa only [hcuts] using hactual
  simpa only [hcuts] using sourceEssential_nestedBisection_actual_population_gap_rate
    S hm g hg grid L hSreturned hSactual hβmono hβ w hw hpositive

end

end GJ19OptimalBinaryRatingSystems

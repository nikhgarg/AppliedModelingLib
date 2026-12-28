import GJ19OptimalBinaryRatingSystems.SourceEndpointNormalization

/-!
# General finite-level adjacent rates for the actual source cross-bin gap

A proper finite source curve may have any strictly increasing probability
levels in `[0,1]`; its first and last levels need not be zero and one. Every
nonperfect ordered cell pair is dominated by an adjacent cell pair. The actual
source gap therefore has the adjacent minimum evaluated at the essential
matching coefficients of its own cells.

For at least three levels all adjacent pairs are nonperfect and the rate is a
positive finite real number. For two levels the only pair gives its actual
closed rate unless the levels are exactly zero and one, in which case the
extended rate is infinity. A one-level cross-bin gap has infinite extended
rate because the comparison family is empty almost everywhere.

These are statements about the actual variable-matching floor-sample law and
the achievable cross-bin welfare gap. They do not replace essential cell
coefficients by ordinary closed-cell infima or assert an all-pairs archival
objective identity.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory AppliedModelingLib AppliedModelingLib.Probability

/-- The closed adjacent minimum for a chain with at least three levels.
The strict bounded source levels make every adjacent pair nonperfect. -/
def sourceGeneralFiniteAdjacentRateObjective {m : ℕ} (_hm : 0 < m)
    (level coefficient : Fin (m + 2) → ℝ) : ℝ :=
  finiteMin (fun i : Fin (m + 1) =>
    weightedBernoulliClosedThresholdRate
      (coefficient (adjacentHighIndex i)) (coefficient (adjacentLowIndex i))
      (level (adjacentHighIndex i)) (level (adjacentLowIndex i)))

/-- Actual source coefficient monotonicity and arbitrary strict bounded
levels supply an adjacent comparison no harder than any nonperfect pair.
Endpoint branches are selected by probability values, not by index alone. -/
theorem sourceProperFiniteCells_adjacent_witness_dominates_nonperfect_pair
    {m : ℕ} {β : ℝ → ℝ}
    (S : SourceProperFiniteCells (m + 2) β) (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) (p : S.NonperfectPair) :
    ∃ i : Fin (m + 1),
      weightedBernoulliClosedThresholdRate
        (sourceEssentialCellCoefficients S.cut g (adjacentHighIndex i))
        (sourceEssentialCellCoefficients S.cut g (adjacentLowIndex i))
        (S.level (adjacentHighIndex i)) (S.level (adjacentLowIndex i)) ≤
        S.pairRate g p.val := by
  let γ := sourceEssentialCellCoefficients S.cut g
  have hγpos : ∀ i, 0 < γ i := fun i =>
    (sourceEssentialCellCoefficients_bounds S.cut S.cut_strict S.cut_zero S.cut_last g hg i).1
  have hγmono : Monotone γ :=
    sourceEssentialCellCoefficients_monotone S.cut S.cut_strict S.cut_zero S.cut_last g hg
  let lo := p.val.val.2
  let hi := p.val.val.1
  have hord : lo.val + 1 ≤ hi.val := Nat.succ_le_of_lt p.val.property
  change ∃ i : Fin (m + 1),
    weightedBernoulliClosedThresholdRate (γ (adjacentHighIndex i)) (γ (adjacentLowIndex i))
      (S.level (adjacentHighIndex i)) (S.level (adjacentLowIndex i)) ≤
      weightedBernoulliClosedThresholdRate (γ hi) (γ lo) (S.level hi) (S.level lo)
  by_cases hlo : S.level lo = 0
  · have hloIdx : lo = firstLevelIndex := by
      apply Fin.ext
      by_contra hn
      have H := sourceStrictLevels_pos_of_not_first S.level S.level_strict S.level_bounds lo hn
      rw [hlo] at H
      exact lt_irrefl 0 H
    have hhiLt : S.level hi < 1 := p.property.resolve_right (by simp [lo, hlo])
    have hfirstLow : S.level (adjacentLowIndex (firstAdjacentIndex : Fin (m + 1))) = 0 := by
      simpa [hloIdx, adjacentLowIndex, firstAdjacentIndex, firstLevelIndex] using hlo
    have hfirstHiLt : S.level (adjacentHighIndex (firstAdjacentIndex : Fin (m + 1))) < 1 := by
      apply lt_of_le_of_lt (S.level_strict.monotone ?_) hhiLt
      change 1 ≤ hi.val
      omega
    refine ⟨firstAdjacentIndex, ?_⟩
    rw [hfirstLow, hlo,
      weightedBernoulliClosedThresholdRate_low_zero (hγpos _) (hγpos _) hfirstHiLt,
      weightedBernoulliClosedThresholdRate_low_zero (hγpos _) (hγpos _) hhiLt]
    exact theorem31_first_endpoint_adjacent_rate_le_nonadjacent_endpoint_rate γ S.level
      (fun i => (hγpos i).le) (fun hab => hγmono hab)
      (fun hab => S.level_strict.monotone hab) (S.level_bounds _).1 hi (by omega) hhiLt
  · have hloPos : 0 < S.level lo := lt_of_le_of_ne (S.level_bounds lo).1 (Ne.symm hlo)
    by_cases hhi : S.level hi = 1
    · let i : Fin (m + 1) := ⟨lo.val, by have H := hi.isLt; omega⟩
      have hloEq : adjacentLowIndex i = lo := Fin.ext (by rfl)
      refine ⟨i, ?_⟩
      rw [hloEq, hhi, weightedBernoulliClosedThresholdRate_high_one
        (hγpos hi) (hγpos lo) hloPos]
      exact sourceClosedThresholdRate_le_low_success_endpoint (hγpos _) (hγpos lo)
        hloPos (S.level_strict (by change lo.val < lo.val + 1; omega)) (S.level_bounds _).2
    · exact theorem31_monotone_finite_chain_adjacent_witness_dominates_ordered_pair
        γ S.level hγpos (fun hab => hγmono hab) (fun hab => S.level_strict.monotone hab)
        lo hi hord hloPos (lt_of_le_of_ne (S.level_bounds hi).2 hhi)

/-- For arbitrary strict bounded levels, the actual nonperfect-pair minimum
equals the adjacent minimum. No endpoint normalization is assumed. -/
theorem sourceProperFiniteCells_minimum_rate_eq_general_adjacent
    {m : ℕ} {β : ℝ → ℝ}
    (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    sourceNonperfectPairRateMinimum S (by omega) g =
      sourceGeneralFiniteAdjacentRateObjective hm S.level (sourceEssentialCellCoefficients S.cut g) := by
  letI : Nonempty S.NonperfectPair := S.nonperfectPair_nonempty_of_three_le (by omega)
  unfold sourceGeneralFiniteAdjacentRateObjective
  apply le_antisymm
  · apply le_finiteMin
    exact sourceNonperfectPairRateMinimum_le_adjacent S hm g
  · change finiteMin _ ≤ finiteMin (fun p : S.NonperfectPair => S.pairRate g p.val)
    apply le_finiteMin
    intro p
    obtain ⟨i, hi⟩ := sourceProperFiniteCells_adjacent_witness_dominates_nonperfect_pair S g hg p
    exact (finiteMin_le _ i).trans hi

/-- The actual variable-matching cross-bin population gap of any proper
source design with at least three strict bounded levels has its positive
finite general adjacent rate. The population-to-cell bridge is reused rather
than supplied as a rate certificate or an objective identity premise. -/
theorem sourceProperFiniteCells_population_gap_general_adjacent_rate
    {m : ℕ} {β : ℝ → ℝ}
    (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    let r := sourceGeneralFiniteAdjacentRateObjective hm S.level (sourceEssentialCellCoefficients S.cut g)
    0 < r ∧ HasExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun θ => g θ.val) w n) r := by
  have H := sourceProperFiniteCells_gap_has_minimum_rate S (by omega)
    hβmono hβ g hg w hw hpositive
  rw [sourceProperFiniteCells_minimum_rate_eq_general_adjacent S hm g hg] at H
  exact H

/-- The printed unit weight normalization derives integrability for the
general actual cross-bin adjacent-rate endpoint. -/
theorem sourceNormalizedWeight_population_gap_general_adjacent_rate
    {m : ℕ} {β : ℝ → ℝ}
    (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    let r := sourceGeneralFiniteAdjacentRateObjective hm S.level (sourceEssentialCellCoefficients S.cut g)
    0 < r ∧ HasExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun θ => g θ.val) w n) r := by
  have hw : Integrable w lemmaC4SourceOrderedPairMeasure := by
    by_contra hnot
    rw [integral_undef hnot] at hnorm
    norm_num at hnorm
  exact sourceProperFiniteCells_population_gap_general_adjacent_rate S hm hβmono hβ g hg w hw hpositive

/-- An arbitrary nonperfect two-level source design has the rate of its
unique adjacent pair. Neither probability is artificially normalized. -/
theorem sourceTwoLevel_population_gap_nonperfect_rate {β : ℝ → ℝ}
    (S : SourceProperFiniteCells 2 β)
    (hfinite : S.level 1 < 1 ∨ 0 < S.level 0)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    let r := weightedBernoulliClosedThresholdRate
      (sourceEssentialCellCoefficients S.cut g 1) (sourceEssentialCellCoefficients S.cut g 0)
      (S.level 1) (S.level 0)
    0 < r ∧ HasExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun θ => g θ.val) w n) r := by
  let p : S.NonperfectPair := ⟨⟨(1, 0), by decide⟩, hfinite⟩
  obtain ⟨pMin, _hmin, hpos, hrate⟩ := S.sourcePopulation_gap_hasExponentialRate_of_nonperfectPair
    g hβmono hβ hg w hw hpositive p
  have hlo : pMin.val.val.2 = 0 := by
    apply Fin.ext
    have H := pMin.val.property
    have Hhi := pMin.val.val.1.isLt
    change pMin.val.val.2.val = 0
    omega
  have hhi : pMin.val.val.1 = 1 := by
    apply Fin.ext
    have H := pMin.val.property
    have Hhi := pMin.val.val.1.isLt
    change pMin.val.val.1.val = 1
    omega
  simp only [SourceProperFiniteCells.pairRate, hlo, hhi] at hpos hrate
  exact ⟨hpos, hrate⟩

/-- The complete two-level rate is finite at its actual closed pair rate,
except for the genuinely deterministic zero/one pair, whose rate is infinity.
No finite real-logarithm formula is asserted at the perfect pair. -/
theorem sourceTwoLevel_population_gap_extended_rate {β : ℝ → ℝ}
    (S : SourceProperFiniteCells 2 β)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    let r : WithTop ℝ := if S.level 0 = 0 ∧ S.level 1 = 1 then ⊤ else
      (weightedBernoulliClosedThresholdRate
        (sourceEssentialCellCoefficients S.cut g 1) (sourceEssentialCellCoefficients S.cut g 0)
        (S.level 1) (S.level 0) : ℝ)
    (0 : WithTop ℝ) < r ∧ HasExtendedExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun θ => g θ.val) w n) r := by
  dsimp only
  by_cases hperfect : S.level 0 = 0 ∧ S.level 1 = 1
  · rw [if_pos hperfect]
    exact ⟨WithTop.coe_lt_top 0,
      sourcePopulation_gap_infinite_rate_of_two_perfect_cells S hperfect.1 hperfect.2
        g hβmono hβ hg w hw⟩
  · rw [if_neg hperfect]
    have hfinite : S.level 1 < 1 ∨ 0 < S.level 0 := by
      by_contra! hnot
      exact hperfect ⟨le_antisymm hnot.2 (S.level_bounds 0).1,
        le_antisymm (S.level_bounds 1).2 hnot.1⟩
    obtain ⟨hpos, hrate⟩ := sourceTwoLevel_population_gap_nonperfect_rate
      S hfinite hβmono hβ g hg w hw hpositive
    exact ⟨by exact_mod_cast hpos, HasExtendedExponentialRate.finite hrate⟩

/-- A one-effective-level source design has an empty cross-bin comparison
family almost everywhere and hence infinite extended gap rate. -/
theorem sourceOneLevel_population_gap_extended_rate {β : ℝ → ℝ}
    (S : SourceProperFiniteCells 1 β) (g : ℝ → ℝ)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    HasExtendedExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun θ => g θ.val) w n) ⊤ :=
  sourcePopulation_gap_infinite_rate_of_one_cell S g hβmono hβ hg w hw

end

end GJ19OptimalBinaryRatingSystems

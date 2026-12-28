import GJ19OptimalBinaryRatingSystems.SourceSingleLevelDesign
import GJ19OptimalBinaryRatingSystems.SourceLexicographicDesign

/-!
# Joint actual source design for every positive number of levels

The one-level constant and two-level deterministic designs have eventually
zero actual cross-bin gaps, hence extended rate infinity.  For at least
three levels the existing essential-coefficient design has a positive finite
rate.  Splitting these cases gives one primitive source existence statement
without silently excluding either small-level boundary.

Both comparisons use the actual sampled cross-bin source objective.  The
competitor class consists of arbitrary source-monotone bounded curves with
finite interior range and at most the specified number of source levels.
Partitions, objective limits, optimizer witnesses and competitor rates are
derived by the existing primitive source endpoints, not supplied as inputs.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter AppliedModelingLib AppliedModelingLib.Probability
open scoped BigOperators Topology Classical

/-- An actual finite-cut rating curve uses no more interior probabilities
than its supplied finite level vector, including its source cutpoints. -/
theorem sourceRatingCurve_interior_range_card_le {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ) :
    ((sourceRatingCurve hN cut level) '' Ioo (0 : ℝ) 1).ncard ≤ N := by
  let hfinite := sourceRatingCurve_finiteRangeOnIoo hN cut level 0 1
  have hsubset : hfinite.toFinset ⊆ Finset.univ.image level := by
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    obtain ⟨θ, _hθ, rfl⟩ := hp
    exact Finset.mem_image.mpr ⟨sourceRatingCellIndex hN cut θ, Finset.mem_univ _, rfl⟩
  have hcard := (Finset.card_le_card hsubset).trans
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin N))) (f := level))
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

/-- Primitive normalized source data construct an actual rating curve that
jointly maximizes primary value and actual extended rate among primary ties,
for every positive finite level budget.  The chosen curve is globally
monotone and source-bounded, has a finite interior range of size at most `M`,
and its actual population gap has a derived positive extended rate.

The extended formulation keeps the `M=1` and deterministic `M=2` boundaries
honest.  Equalization and the adjacent formula are separate conclusions for
the nondegenerate finite-rate branch, not assumed by this existence theorem. -/
theorem sourceGeneralLexicographicDesign_exists (M : ℕ) (hM : 0 < M)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ βstar : ℝ → ℝ,
      ∃ hβstar : ∀ θ ∈ sourceQualityDomain, 0 ≤ βstar θ ∧ βstar θ ≤ 1,
      Monotone βstar ∧ lemmaC4FiniteRangeOnIoo βstar 0 1 ∧
      (βstar '' Ioo (0 : ℝ) 1).ncard ≤ M ∧
      ∃ rate : WithTop ℝ, (0 : WithTop ℝ) < rate ∧
        HasExtendedExponentialRate
          (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => βstar θ.val) w -
            sourcePopulationCrossBinFiniteObjective (fun θ => βstar θ.val)
              (fun θ => (hβstar θ.val θ.property).1) (fun θ => (hβstar θ.val θ.property).2)
              (fun θ => g θ.val) w n) rate ∧
        (∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
          ∀ _hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
          ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
          (β '' Ioo (0 : ℝ) 1).ncard ≤ M →
            sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
              sourcePopulationCrossBinLimitingObjective (fun θ => βstar θ.val) w) ∧
        ∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
          ∀ hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
          ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
          (β '' Ioo (0 : ℝ) 1).ncard ≤ M →
          sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w =
            sourcePopulationCrossBinLimitingObjective (fun θ => βstar θ.val) w →
          ∃ competitorRate : WithTop ℝ, (0 : WithTop ℝ) < competitorRate ∧
            HasExtendedExponentialRate
              (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
                sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                  (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                  (fun θ => g θ.val) w n) competitorRate ∧
            competitorRate ≤ rate := by
  by_cases hM1 : M = 1
  · subst M
    obtain ⟨cut, _hcut, _hzero, _hone, _hconstant, _hlim, _hgapzero, hrate, hcompare⟩ :=
      sourceSingleLevelLexicographicDesign_exists g hg w hnorm hpositive
    let βstar := sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels
    let hβstar : ∀ θ ∈ sourceQualityDomain, 0 ≤ βstar θ ∧ βstar θ ≤ 1 :=
      fun θ _ => sourceRatingCurve_probability_bounds (by norm_num) cut sourceSingleLevelLevels
        sourceSingleLevelLevels_probability_bounds θ
    refine ⟨βstar, hβstar,
      sourceRatingCurve_monotone (by norm_num) cut sourceSingleLevelLevels
        sourceSingleLevelLevels_strict.monotone,
      sourceRatingCurve_finiteRangeOnIoo (by norm_num) cut sourceSingleLevelLevels 0 1,
      sourceRatingCurve_interior_range_card_le (by norm_num) cut sourceSingleLevelLevels,
      ⊤, by simp, hrate, ?_, ?_⟩
    · intro β hβmono hβ hfinite hcard
      exact (hcompare β hβmono hβ hfinite hcard).1
    · intro β hβmono hβ hfinite hcard _htie
      exact (hcompare β hβmono hβ hfinite hcard).2
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m + 2 := ⟨M - 2, by omega⟩
    by_cases hm0 : m = 0
    · subst m
      obtain ⟨cut, _hcut, _hzero, _hone, hrate, hprimary, hcompetitors⟩ :=
        sourceTwoLevelLexicographicDesign_exists g hg w hnorm hpositive
      let level := sourceTwoLevelEndpointLevels
      let hlevel := sourceTwoLevelEndpointLevels_feasible
      let βstar := sourceEndpointRatingCurve cut level
      let hβstar : ∀ θ ∈ sourceQualityDomain, 0 ≤ βstar θ ∧ βstar θ ≤ 1 :=
        fun θ _ => sourceEndpointRatingCurve_probability_bounds cut level hlevel θ
      refine ⟨βstar, hβstar, sourceEndpointRatingCurve_monotone cut level hlevel,
        sourceRatingCurve_finiteRangeOnIoo (by norm_num) cut level 0 1,
        sourceRatingCurve_interior_range_card_le (by norm_num) cut level,
        ⊤, by simp, hrate, hprimary, ?_⟩
      intro β hβmono hβ hfinite hcard _htie
      exact hcompetitors β hβmono hβ hfinite hcard
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      obtain ⟨cut, level, hlevel, _hcut, _hzero, _hone, hprimary,
        r, hr, _hformula, hrate, hcompetitors⟩ :=
        sourceNormalizedWeight_lexicographicDesign_exists hm g hg w hnorm hpositive
      let βstar := sourceEndpointRatingCurve cut level
      let hβstar : ∀ θ ∈ sourceQualityDomain, 0 ≤ βstar θ ∧ βstar θ ≤ 1 :=
        fun θ _ => sourceEndpointRatingCurve_probability_bounds cut level hlevel θ
      refine ⟨βstar, hβstar, sourceEndpointRatingCurve_monotone cut level hlevel,
        sourceRatingCurve_finiteRangeOnIoo (by omega) cut level 0 1,
        sourceRatingCurve_interior_range_card_le (by omega) cut level,
        (r : WithTop ℝ), by exact_mod_cast hr, HasExtendedExponentialRate.finite hrate,
        hprimary, ?_⟩
      intro β hβmono hβ hfinite hcard htie
      obtain ⟨competitorRate, hpos, hactual, hle⟩ :=
        hcompetitors β hβmono hβ hfinite hcard htie
      exact ⟨(competitorRate : WithTop ℝ), by exact_mod_cast hpos,
        HasExtendedExponentialRate.finite hactual, by exact_mod_cast hle⟩

end
end GJ19OptimalBinaryRatingSystems

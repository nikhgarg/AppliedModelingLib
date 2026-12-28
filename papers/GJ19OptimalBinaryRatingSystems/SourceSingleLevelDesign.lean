import GJ19OptimalBinaryRatingSystems.SourceLexicographicDesign

/-!
# The one-level boundary of actual source lexicographic design

One effective probability level separates no positive-measure source pair.
The exact partition-value identity applies also to the finite Bernoulli-floor
integrand, so both limiting and finite cross-bin objectives are zero at every
time.  A primitive finite-range source curve with at most one interior level
constructs exactly one effective cell; its gap is therefore identically zero.

The canonical witness is the uniform one-cell cut with constant probability
zero.  All comparisons below concern the actual cross-bin objective, not an
archival all-strict-pairs objective or a supplied partition/rate certificate.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter AppliedModelingLib AppliedModelingLib.Probability
open scoped BigOperators Topology Classical

/-- A proper one-cell source curve has zero actual limiting cross-bin value,
even for an arbitrary weight, because its only cuts are the two endpoints. -/
theorem SourceProperFiniteCells.one_cell_limiting_objective_eq_zero
    {β : ℝ → ℝ} (S : SourceProperFiniteCells 1 β) (w : ℝ × ℝ → ℝ) :
    sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w = 0 := by
  rw [S.limiting_objective_eq_weighted_partition_value]
  exact sourceWeightedPartitionValue_one_cell_eq_zero S.cut
    ⟨S.cut_strict.monotone, S.cut_zero, S.cut_last⟩ w

/-- The same one-cell domain identity annihilates the actual finite source
floor-law objective at every time, not merely its limiting value or rate. -/
theorem SourceProperFiniteCells.one_cell_finite_objective_eq_zero
    {β : ℝ → ℝ} (S : SourceProperFiniteCells 1 β)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (n : ℕ) :
    sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
      (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
      (fun θ => g θ.val) w n = 0 := by
  change sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val)
    (fun q => w q * sourcePopulationPkKernel (fun θ => β θ.val)
      (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
      (fun θ => g θ.val) n q) = 0
  exact S.one_cell_limiting_objective_eq_zero _

/-- The actual one-cell cross-bin gap is identically zero, irrespective of
the matching function.  This conclusion is stronger than eventual vanishing. -/
theorem SourceProperFiniteCells.one_cell_gap_eq_zero
    {β : ℝ → ℝ} (S : SourceProperFiniteCells 1 β)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (n : ℕ) :
    sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
      sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
        (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
        (fun θ => g θ.val) w n = 0 := by
  rw [S.one_cell_limiting_objective_eq_zero w, S.one_cell_finite_objective_eq_zero hβ g w n]
  exact sub_self 0

/-- The internally constructed effective partition of a primitive source
curve with at most one interior level has exactly one positive-length cell. -/
theorem sourceFiniteRating_effective_count_one
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1)
    (hcard : (β '' Ioo (0 : ℝ) 1).ncard ≤ 1) :
    (finiteSourcePartition β hβmono hfinite).M = 1 := by
  let P := finiteSourcePartition β hβmono hfinite
  change P.M = 1
  have hle : P.M ≤ 1 := (P.effective_cells_le_range_card hfinite).trans hcard
  have hpos := P.M_pos
  exact le_antisymm hle (Nat.succ_le_of_lt hpos)

/-- No source partition or objective identity is supplied: primitive finite
range and its cardinality construct the one-cell representation and derive
both actual objectives to be zero.  Boundary-only levels are null. -/
theorem sourceFiniteRating_one_level_objectives_eq_zero
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1)
    (hcard : (β '' Ioo (0 : ℝ) 1).ncard ≤ 1)
    (g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w = 0 ∧
      ∀ n, sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
        (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
        (fun θ => g θ.val) w n = 0 := by
  let P := finiteSourcePartition β hβmono hfinite
  have hcount : P.M = 1 := sourceFiniteRating_effective_count_one β hβmono hfinite hcard
  let S : SourceProperFiniteCells 1 β := hcount ▸ P.toSourceProperFiniteCells hβ
  exact ⟨S.one_cell_limiting_objective_eq_zero w, S.one_cell_finite_objective_eq_zero hβ g w⟩

/-- The arbitrary primitive one-level competitor has identically zero actual
gap and thus infinite extended rate.  No matching regularity is needed to
establish this degenerate cross-bin boundary. -/
theorem sourceFiniteRating_one_level_gap_zero_and_infinite_rate
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1)
    (hcard : (β '' Ioo (0 : ℝ) 1).ncard ≤ 1)
    (g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    let gap := fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
      sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
        (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
        (fun θ => g θ.val) w n
    (∀ n, gap n = 0) ∧ HasExtendedExponentialRate gap ⊤ := by
  obtain ⟨hlim, hfiniteZero⟩ := sourceFiniteRating_one_level_objectives_eq_zero
    β hβmono hβ hfinite hcard g w
  have hzero (n : ℕ) : sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
      sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
        (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
        (fun θ => g θ.val) w n = 0 := by rw [hlim, hfiniteZero n]; exact sub_self 0
  exact ⟨hzero, HasExtendedExponentialRate.infinite (Eventually.of_forall hzero)⟩

/-- The canonical one-level Bernoulli probabilities are deterministically zero. -/
def sourceSingleLevelLevels : Fin 1 → ℝ := fun _ => 0

theorem sourceSingleLevelLevels_probability_bounds :
    ∀ i, 0 ≤ sourceSingleLevelLevels i ∧ sourceSingleLevelLevels i ≤ 1 := by
  intro i
  norm_num [sourceSingleLevelLevels]

theorem sourceSingleLevelLevels_strict : StrictMono sourceSingleLevelLevels := by
  intro i j hij
  have heq : i = j := Subsingleton.elim i j
  subst j
  exact False.elim ((lt_irrefl i) hij)

/-- The actual source curve associated with the canonical one-level cuts is
constant, including all source cutpoints and unused real tails. -/
theorem sourceSingleLevelRatingCurve_eq_zero (cut : Fin (1 + 1) → ℝ) (θ : ℝ) :
    sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ = 0 := by
  rw [sourceRatingCurve_one_level_constant]
  rfl

/-- The realized one-level design satisfies the primitive source curve
conditions and has exactly one interior probability value. -/
theorem sourceSingleLevelRatingCurve_source_properties (cut : Fin (1 + 1) → ℝ) :
    MonotoneOn (sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels) sourceQualityDomain ∧
      (∀ θ ∈ sourceQualityDomain,
        0 ≤ sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ ∧
          sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ ≤ 1) ∧
      lemmaC4FiniteRangeOnIoo (sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels) 0 1 ∧
      ((sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels) '' Ioo (0 : ℝ) 1).ncard = 1 := by
  refine ⟨sourceRatingCurve_monotoneOn_source (by norm_num) cut sourceSingleLevelLevels
    sourceSingleLevelLevels_strict.monotone,
    fun θ _ => sourceRatingCurve_probability_bounds (by norm_num) cut sourceSingleLevelLevels
      sourceSingleLevelLevels_probability_bounds θ,
    sourceRatingCurve_finiteRangeOnIoo (by norm_num) cut sourceSingleLevelLevels 0 1, ?_⟩
  have himage : (sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels) ''
      Ioo (0 : ℝ) 1 = {0} := by
    ext p
    constructor
    · rintro ⟨θ, _hθ, rfl⟩
      rw [sourceSingleLevelRatingCurve_eq_zero]
      exact mem_singleton 0
    · intro hp
      have hp0 : p = 0 := mem_singleton_iff.mp hp
      refine ⟨(1 / 2 : ℝ), by constructor <;> norm_num, ?_⟩
      rw [sourceSingleLevelRatingCurve_eq_zero]
      exact hp0.symm
  rw [himage, Set.ncard_singleton]

/-- The actual one-level source population gap, using the native floor-score
law and the probability bounds of the realized constant curve. -/
def sourceSingleLevelPopulationGap (cut : Fin (1 + 1) → ℝ)
    (g : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  sourcePopulationCrossBinLimitingObjective
      (fun θ => sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ.val) w -
    sourcePopulationCrossBinFiniteObjective
      (fun θ => sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ.val)
      (fun θ => (sourceRatingCurve_probability_bounds (by norm_num : 0 < 1)
        cut sourceSingleLevelLevels sourceSingleLevelLevels_probability_bounds θ.val).1)
      (fun θ => (sourceRatingCurve_probability_bounds (by norm_num : 0 < 1)
        cut sourceSingleLevelLevels sourceSingleLevelLevels_probability_bounds θ.val).2)
      (fun θ => g θ.val) w n

/-- The proper one-cell source representation is constructed from the uniform
cut chain and deterministic probabilities, rather than assumed by an endpoint. -/
def sourceSingleLevelProperCells :
    SourceProperFiniteCells 1 (sourceRatingCurve (by norm_num : 0 < 1)
      (sourceUniformPartitionCut 1) sourceSingleLevelLevels) :=
  sourceRatingCurve_finiteCells (by norm_num) (sourceUniformPartitionCut 1)
    (sourceUniformPartitionCut_strict (by norm_num))
    (sourceUniformPartitionCut_mem (by norm_num)).2.1
    (sourceUniformPartitionCut_mem (by norm_num)).2.2
    sourceSingleLevelLevels sourceSingleLevelLevels_strict sourceSingleLevelLevels_probability_bounds

/-- Primitive normalized source data admit a one-level lexicographic design.
Its constant-zero rating curve has zero actual cross-bin value and zero gap
at every time, with infinite extended rate.  Every primitive competitor with
at most one interior source level has exactly the same boundary behavior.
Weight positivity is retained for alignment with the source model, although
no cross-bin pair exists on which it is needed in this one-level case. -/
theorem sourceSingleLevelLexicographicDesign_exists
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (_hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin (1 + 1) → ℝ,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last 1) = 1 ∧
      (∀ θ, sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ = 0) ∧
      sourcePopulationCrossBinLimitingObjective
        (fun θ => sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ.val) w = 0 ∧
      (∀ n, sourceSingleLevelPopulationGap cut g w n = 0) ∧
      HasExtendedExponentialRate (sourceSingleLevelPopulationGap cut g w) ⊤ ∧
      ∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
        ∀ hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
        ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
        (β '' Ioo (0 : ℝ) 1).ncard ≤ 1 →
          sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
            sourcePopulationCrossBinLimitingObjective
              (fun θ => sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ.val) w ∧
          ∃ competitorRate : WithTop ℝ, (0 : WithTop ℝ) < competitorRate ∧
            HasExtendedExponentialRate
              (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
                sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                  (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                  (fun θ => g θ.val) w n) competitorRate ∧
            competitorRate ≤ ⊤ := by
  let cut := sourceUniformPartitionCut 1
  let hprob : ∀ θ ∈ sourceQualityDomain,
      0 ≤ sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ ∧
        sourceRatingCurve (by norm_num : 0 < 1) cut sourceSingleLevelLevels θ ≤ 1 :=
    fun θ _ => sourceRatingCurve_probability_bounds (by norm_num) cut
      sourceSingleLevelLevels sourceSingleLevelLevels_probability_bounds θ
  have hmem := sourceUniformPartitionCut_mem (by norm_num : 0 < 1)
  have hlim := sourceSingleLevelProperCells.one_cell_limiting_objective_eq_zero w
  have hzero := sourceSingleLevelProperCells.one_cell_gap_eq_zero hprob g w
  have hrate := sourcePopulation_gap_infinite_rate_of_one_cell sourceSingleLevelProperCells g
    (sourceRatingCurve_monotoneOn_source (by norm_num) cut sourceSingleLevelLevels
      sourceSingleLevelLevels_strict.monotone) hprob hg w
    (sourceOrderedPairWeight_integrable_of_normalized w hnorm)
  refine ⟨cut, sourceUniformPartitionCut_strict (by norm_num), hmem.2.1, hmem.2.2,
    sourceSingleLevelRatingCurve_eq_zero cut, hlim, hzero, hrate, ?_⟩
  intro β hβmono hβ hfinite hcard
  obtain ⟨hcompLim, _⟩ := sourceFiniteRating_one_level_objectives_eq_zero
    β hβmono hβ hfinite hcard g w
  obtain ⟨_, hcompRate⟩ := sourceFiniteRating_one_level_gap_zero_and_infinite_rate
    β hβmono hβ hfinite hcard g w
  refine ⟨?_, ⊤, by simp, hcompRate, le_top⟩
  rw [hcompLim, hlim]

end
end GJ19OptimalBinaryRatingSystems

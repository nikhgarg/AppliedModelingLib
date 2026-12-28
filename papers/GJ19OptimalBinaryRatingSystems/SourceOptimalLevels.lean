import GJ19OptimalBinaryRatingSystems.SourceRatingCurve

/-!
# Optimal finite source rating curves at essential matching coefficients

For fixed quality cuts, source matching assumptions determine positive
essential cell coefficients. The finite equalization theorem constructs a
maximizing endpoint-normalized level vector, and the right-cell realization
turns that vector into an actual monotone Bernoulli rating curve. Its actual
population gap has the optimized adjacent rate, as do all competing feasible
endpoint vectors with their corresponding actual curves.

The coefficient is the essential infimum seen by cell population mass, not
the ordinary infimum of a closed cell. A matching jump at a null cutpoint can
separate those values. The population objective compares strictly ordered
qualities with distinct assigned probabilities; no cancellation of archival
all-pairs same-level signed terms is asserted. Endpoint normalization defines
the optimization class here, not the class of all finite-range source rules.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set AppliedModelingLib AppliedModelingLib.Optimization
open AppliedModelingLib.Probability

/-- Adjacent strictness of a feasible endpoint vector gives full finite-index
strictness, including the two-level vector. -/
theorem sourceEndpointLevels_strictMono {m : ℕ} {level : Fin (m + 2) → ℝ}
    (hlevel : BinaryEndpointLevelVector level) : StrictMono level := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  simpa only [adjacentLowIndex, adjacentHighIndex] using hlevel.2.2 i

theorem sourceEndpointLevels_probability_bounds {m : ℕ} {level : Fin (m + 2) → ℝ}
    (hlevel : BinaryEndpointLevelVector level) (i : Fin (m + 2)) :
    0 ≤ level i ∧ level i ≤ 1 :=
  ⟨BinaryEndpointLevelVector_nonneg hlevel i, BinaryEndpointLevelVector_le_one hlevel i⟩

/-- Essential coefficients from primitive cuts and source matching construct
an equalized feasible vector for every number of levels at least three. -/
theorem sourceEssential_equalizedLevels_exists {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    ∃ level : Fin (m + 2) → ℝ, BinaryEndpointLevelVector level ∧
      BinaryEndpointAwareAdjacentRatesEqualize level (sourceEssentialCellCoefficients cut g) := by
  have hpos : ∀ i : Fin (m + 2), 0 < sourceEssentialCellCoefficients cut g i :=
    fun i => (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg i).1
  by_cases hlarge : 1 < m
  · have hnat : ∀ k : ℕ, k < m + 2 →
        0 < binaryEndpointSampleRateNat (sourceEssentialCellCoefficients cut g) k := by
      intro k hk
      rw [binaryEndpointSampleRateNat_of_lt _ hk]
      exact hpos ⟨k, hk⟩
    obtain ⟨level, hlevel, _⟩ :=
      binaryEndpointAwareAdjacentRatesEqualize_existsUnique_of_forward_clipped hlarge
        (sourceEssentialCellCoefficients cut g) hnat
    exact ⟨level, hlevel⟩
  · have hm_one : m = 1 := by omega
    subst m
    obtain ⟨level, hlevel, _⟩ :=
      binaryEndpointAwareAdjacentRatesEqualize_existsUnique_one
        (sourceEssentialCellCoefficients cut g)
        (fun i => hpos (adjacentHighIndex i)) (fun i => hpos (adjacentLowIndex i))
    exact ⟨level, hlevel⟩

/-- A level optimizer selected from the native existence theorem. It depends
only on the fixed source cuts and matching function, not on a supplied
optimizer, desired rate, or population objective. -/
def sourceOptimalEndpointLevels {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) : Fin (m + 2) → ℝ :=
  Classical.choose (sourceEssential_equalizedLevels_exists hm cut hcut hzero hone g hg)

theorem sourceOptimalEndpointLevels_feasible_and_equalized {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    BinaryEndpointLevelVector (sourceOptimalEndpointLevels hm cut hcut hzero hone g hg) ∧
      BinaryEndpointAwareAdjacentRatesEqualize
        (sourceOptimalEndpointLevels hm cut hcut hzero hone g hg)
        (sourceEssentialCellCoefficients cut g) :=
  Classical.choose_spec (sourceEssential_equalizedLevels_exists hm cut hcut hzero hone g hg)

/-- The constructed vector maximizes the exact essential-coefficient adjacent
formula over every feasible endpoint vector. -/
theorem sourceOptimalEndpointLevels_isMaximizerOn {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    IsMaximizerOn BinaryEndpointLevelVector
      (fun level => binaryEndpointAwareAdjacentRateObjective level
        (sourceEssentialCellCoefficients cut g))
      (sourceOptimalEndpointLevels hm cut hcut hzero hone g hg) := by
  obtain ⟨hlevel, heq⟩ := sourceOptimalEndpointLevels_feasible_and_equalized
    hm cut hcut hzero hone g hg
  have hpos : ∀ i : Fin (m + 2), 0 < sourceEssentialCellCoefficients cut g i :=
    fun i => (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg i).1
  exact binaryEndpointAwareAdjacentRateObjective_isMaximizerOn_of_pairwise_equalized
    hm _ _ hlevel (fun i => hpos (adjacentHighIndex i))
    (fun i => hpos (adjacentLowIndex i)) heq

/-- Actual source realization of any finite endpoint level vector. -/
def sourceEndpointRatingCurve {m : ℕ}
    (cut : Fin ((m + 2) + 1) → ℝ) (level : Fin (m + 2) → ℝ) : ℝ → ℝ :=
  sourceRatingCurve (by omega : 0 < m + 2) cut level

theorem sourceEndpointRatingCurve_monotone {m : ℕ}
    (cut : Fin ((m + 2) + 1) → ℝ) (level : Fin (m + 2) → ℝ)
    (hlevel : BinaryEndpointLevelVector level) : Monotone (sourceEndpointRatingCurve cut level) :=
  sourceRatingCurve_monotone _ cut level (sourceEndpointLevels_strictMono hlevel).monotone

theorem sourceEndpointRatingCurve_measurable {m : ℕ}
    (cut : Fin ((m + 2) + 1) → ℝ) (level : Fin (m + 2) → ℝ)
    (hlevel : BinaryEndpointLevelVector level) : Measurable (sourceEndpointRatingCurve cut level) :=
  (sourceEndpointRatingCurve_monotone cut level hlevel).measurable

theorem sourceEndpointRatingCurve_probability_bounds {m : ℕ}
    (cut : Fin ((m + 2) + 1) → ℝ) (level : Fin (m + 2) → ℝ)
    (hlevel : BinaryEndpointLevelVector level) (θ : ℝ) :
    0 ≤ sourceEndpointRatingCurve cut level θ ∧ sourceEndpointRatingCurve cut level θ ≤ 1 :=
  sourceRatingCurve_probability_bounds _ cut level (sourceEndpointLevels_probability_bounds hlevel) θ

/-- The actual curve realizes the primitive finite cells exactly on their
open interiors, with monotone representatives at all cutpoints. -/
def sourceEndpointRatingCurve_finiteCells {m : ℕ}
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level) :
    SourceProperFiniteCells (m + 2) (sourceEndpointRatingCurve cut level) :=
  sourceRatingCurve_finiteCells (by omega) cut hcut hzero hone level
    (sourceEndpointLevels_strictMono hlevel) (sourceEndpointLevels_probability_bounds hlevel)

/-- Limiting-minus-finite gap of the actual sampled cross-bin source
population objective for the realized level vector. -/
def sourceEndpointPopulationGap {m : ℕ}
    (cut : Fin ((m + 2) + 1) → ℝ) (level : Fin (m + 2) → ℝ)
    (hlevel : BinaryEndpointLevelVector level) (g : ℝ → ℝ)
    (w : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  sourcePopulationCrossBinLimitingObjective
      (fun θ => sourceEndpointRatingCurve cut level θ.val) w -
    sourcePopulationCrossBinFiniteObjective
      (fun θ => sourceEndpointRatingCurve cut level θ.val)
      (fun θ => (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1)
      (fun θ => (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2)
      (fun θ => g θ.val) w n

/-- Every feasible endpoint vector, realized as its actual source curve,
has positive population gap rate equal to its essential adjacent formula. -/
theorem sourceEndpointPopulationGap_has_adjacent_rate {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    0 < binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g) ∧
      HasExponentialRate (sourceEndpointPopulationGap cut level hlevel g w)
        (binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g)) := by
  let S := sourceEndpointRatingCurve_finiteCells cut hcut hzero hone level hlevel
  exact S.source_endpointNormalized_population_gap_adjacent_rate hm hlevel g
    ((sourceEndpointRatingCurve_monotone cut level hlevel).monotoneOn sourceQualityDomain)
    (fun θ _ => sourceEndpointRatingCurve_probability_bounds cut level hlevel θ)
    hg w hw hpositive

/-- The actual source rating curve at the constructed essential-coefficient optimum. -/
def sourceOptimalRatingCurve {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) : ℝ → ℝ :=
  sourceEndpointRatingCurve cut (sourceOptimalEndpointLevels hm cut hcut hzero hone g hg)

/-- The chosen optimizer is a globally monotone measurable Bernoulli curve. -/
theorem sourceOptimalRatingCurve_source_properties {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    Monotone (sourceOptimalRatingCurve hm cut hcut hzero hone g hg) ∧
      Measurable (sourceOptimalRatingCurve hm cut hcut hzero hone g hg) ∧
      ∀ θ : ℝ, 0 ≤ sourceOptimalRatingCurve hm cut hcut hzero hone g hg θ ∧
        sourceOptimalRatingCurve hm cut hcut hzero hone g hg θ ≤ 1 := by
  have hlevel := (sourceOptimalEndpointLevels_feasible_and_equalized hm cut hcut hzero hone g hg).1
  exact ⟨sourceEndpointRatingCurve_monotone cut _ hlevel,
    sourceEndpointRatingCurve_measurable cut _ hlevel,
    sourceEndpointRatingCurve_probability_bounds cut _ hlevel⟩

/-- The optimal curve has a derived actual source finite-cell design. -/
def sourceOptimalRatingCurve_finiteCells {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    SourceProperFiniteCells (m + 2) (sourceOptimalRatingCurve hm cut hcut hzero hone g hg) :=
  sourceEndpointRatingCurve_finiteCells cut hcut hzero hone _
    (sourceOptimalEndpointLevels_feasible_and_equalized hm cut hcut hzero hone g hg).1

/-- Exact rate optimality for the actual source curves at fixed cuts. The
constructed curve has positive gap rate equal to the optimized essential
formula; every feasible endpoint competitor has its own actual rate equal
to its formula and no larger than the constructed curve's rate. -/
theorem sourceOptimalLevels_population_gap_rate_optimal {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    let level := sourceOptimalEndpointLevels hm cut hcut hzero hone g hg
    let hlevel := (sourceOptimalEndpointLevels_feasible_and_equalized hm cut hcut hzero hone g hg).1
    let coefficient := sourceEssentialCellCoefficients cut g
    0 < binaryEndpointAwareAdjacentRateObjective level coefficient ∧
      HasExponentialRate (sourceEndpointPopulationGap cut level hlevel g w)
        (binaryEndpointAwareAdjacentRateObjective level coefficient) ∧
      ∀ alt : Fin (m + 2) → ℝ, ∀ halt : BinaryEndpointLevelVector alt,
        HasExponentialRate (sourceEndpointPopulationGap cut alt halt g w)
          (binaryEndpointAwareAdjacentRateObjective alt coefficient) ∧
        binaryEndpointAwareAdjacentRateObjective alt coefficient ≤
          binaryEndpointAwareAdjacentRateObjective level coefficient := by
  let level := sourceOptimalEndpointLevels hm cut hcut hzero hone g hg
  have hlevel := (sourceOptimalEndpointLevels_feasible_and_equalized hm cut hcut hzero hone g hg).1
  obtain ⟨hpos, hrate⟩ := sourceEndpointPopulationGap_has_adjacent_rate
    hm cut hcut hzero hone level hlevel g hg w hw hpositive
  have hmax := sourceOptimalEndpointLevels_isMaximizerOn hm cut hcut hzero hone g hg
  refine ⟨hpos, hrate, ?_⟩
  intro alt halt
  exact ⟨(sourceEndpointPopulationGap_has_adjacent_rate hm cut hcut hzero hone alt halt
    g hg w hw hpositive).2, hmax.le halt⟩

/-- The actual two-level deterministic endpoint vector. -/
def sourceTwoLevelEndpointLevels : Fin (0 + 2) → ℝ := fun i => (i.val : ℝ)

theorem sourceTwoLevelEndpointLevels_feasible : BinaryEndpointLevelVector sourceTwoLevelEndpointLevels := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [sourceTwoLevelEndpointLevels, firstLevelIndex]
  · norm_num [sourceTwoLevelEndpointLevels, lastLevelIndex]
  · intro i
    fin_cases i
    norm_num [sourceTwoLevelEndpointLevels, adjacentLowIndex, adjacentHighIndex]

/-- With two endpoint levels the actual population gap is eventually zero,
so its rate is infinity. This is not a finite rate obtained from `log 0`. -/
theorem sourceEndpointPopulationGap_two_levels_infinite_rate
    (cut : Fin ((0 + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (0 + 2)) = 1)
    (level : Fin (0 + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    HasExtendedExponentialRate (sourceEndpointPopulationGap cut level hlevel g w) ⊤ := by
  let S := sourceEndpointRatingCurve_finiteCells cut hcut hzero hone level hlevel
  exact sourcePopulation_gap_infinite_rate_of_two_perfect_cells S hlevel.1 hlevel.2.1 g
    ((sourceEndpointRatingCurve_monotone cut level hlevel).monotoneOn sourceQualityDomain)
    (fun θ _ => sourceEndpointRatingCurve_probability_bounds cut level hlevel θ)
    hg w hw

/-- Primitive cuts and source matching realize the two-level perfect design
and its infinite actual population gap rate. -/
theorem sourceTwoLevelPopulationGap_infinite_rate
    (cut : Fin ((0 + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (0 + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    HasExtendedExponentialRate
      (sourceEndpointPopulationGap cut sourceTwoLevelEndpointLevels sourceTwoLevelEndpointLevels_feasible g w) ⊤ :=
  sourceEndpointPopulationGap_two_levels_infinite_rate cut hcut hzero hone
    sourceTwoLevelEndpointLevels sourceTwoLevelEndpointLevels_feasible g hg w hw

end

end GJ19OptimalBinaryRatingSystems

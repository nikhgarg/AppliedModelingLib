import GJ19OptimalBinaryRatingSystems.SourcePartitionAttainment
import GJ19OptimalBinaryRatingSystems.SourceOptimalLevels
import GJ19OptimalBinaryRatingSystems.SourceGreatestPartition
import GJ19OptimalBinaryRatingSystems.SourceRateMonotonicity
import GJ19OptimalBinaryRatingSystems.SourceEndpointNormalization
import Mathlib.Data.Set.Card

/-!
# Joint optimization of actual finite source rating designs

The primary objective is the actual weighted mass of quality pairs separated
by the cuts. Endpoint normalization and comparison of essential matching
coefficients control the actual population-gap rate among primary ties.
Source normalization supplies integrability; unused levels cannot achieve a
primary maximum because a new positive-length split has positive gain.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter AppliedModelingLib AppliedModelingLib.Probability
open scoped BigOperators Topology

/-- The source's unit weight normalization implies the integrability used by
the population and finite-partition arguments. -/
theorem sourceOrderedPairWeight_integrable_of_normalized (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1) :
    Integrable w lemmaC4SourceOrderedPairMeasure := by
  by_contra hnot
  rw [integral_undef hnot] at hnorm
  norm_num at hnorm

/-- Repeating a cut leaves the set of separated quality pairs unchanged. -/
theorem sourcePartitionCutSeparationSet_eq_of_range_eq {K N : ℕ}
    (s : Fin (K + 1) → ℝ) (t : Fin (N + 1) → ℝ)
    (hrange : Set.range s = Set.range t) :
    sourcePartitionCutSeparationSet s = sourcePartitionCutSeparationSet t := by
  ext q
  constructor
  · rintro ⟨i, hlo, hhi⟩
    obtain ⟨j, hj⟩ := hrange ▸ (show s i ∈ Set.range s from ⟨i, rfl⟩)
    exact ⟨j, hj.symm ▸ hlo, hj.symm ▸ hhi⟩
  · rintro ⟨i, hlo, hhi⟩
    obtain ⟨j, hj⟩ := hrange.symm ▸ (show t i ∈ Set.range t from ⟨i, rfl⟩)
    exact ⟨j, hj.symm ▸ hlo, hj.symm ▸ hhi⟩

theorem sourceWeightedPartitionValue_eq_of_range_eq {K N : ℕ}
    (s : Fin (K + 1) → ℝ) (t : Fin (N + 1) → ℝ)
    (hrange : Set.range s = Set.range t) (w : ℝ × ℝ → ℝ) :
    sourceWeightedPartitionValue K s w = sourceWeightedPartitionValue N t w := by
  simp only [sourceWeightedPartitionValue,
    sourcePartitionCutSeparationSet_eq_of_range_eq s t hrange]

/-- A smaller source partition embeds into the larger closed cut space by
repetition, preserving every separating cut and its actual primary value. -/
theorem sourceClosedCutSpace_pad_exists {K N : ℕ} (hKN : K ≤ N)
    (s : Fin (K + 1) → ℝ) (hs : s ∈ sourceClosedCutSpace K) :
    ∃ t ∈ sourceClosedCutSpace N, Set.range s = Set.range t := by
  classical
  let cuts := Finset.univ.image s
  have hcuts : (cuts : Set ℝ) = Set.range s := by simp [cuts]
  have hzero : (0 : ℝ) ∈ cuts := by
    rw [← hs.2.1]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hone : (1 : ℝ) ∈ cuts := by
    rw [← hs.2.2]
    exact Finset.mem_image.mpr ⟨Fin.last K, Finset.mem_univ _, rfl⟩
  have hbound : ∀ x ∈ cuts, x ∈ sourceQualityDomain := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact sourceClosedCutSpace_cut_mem hs i
  have hcard : cuts.card ≤ N + 1 := by
    have hle := Finset.card_image_le (s := (Finset.univ : Finset (Fin (K + 1)))) (f := s)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact hle.trans (by omega)
  obtain ⟨t, ht, hrange⟩ := sourceClosedCutSpace_realize_finset cuts hzero hone hbound hcard
  exact ⟨t, ht, hcuts.symm.trans hrange.symm⟩

/-- Positive source weight makes every partition with fewer effective cells
strictly worse than any primary maximizer at the larger cell count. -/
theorem sourceWeightedPartitionValue_lt_max_of_fewer_cells {K N : ℕ}
    (hKN : K < N) (s : Fin (K + 1) → ℝ) (hs : s ∈ sourceClosedCutSpace K)
    (t : Fin (N + 1) → ℝ)
    (w : ℝ × ℝ → ℝ)
    (hmax : ∀ u ∈ sourceClosedCutSpace N,
      sourceWeightedPartitionValue N u w ≤ sourceWeightedPartitionValue N t w)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    sourceWeightedPartitionValue K s w < sourceWeightedPartitionValue N t w := by
  classical
  obtain ⟨padded, hpadded, hrange⟩ := sourceClosedCutSpace_pad_exists hKN.le s hs
  have hnot : ¬ StrictMono padded := by
    intro hstrict
    have himage : Finset.univ.image s = Finset.univ.image padded := by
      apply Finset.coe_injective
      simpa using hrange
    have hcard := Finset.card_image_le (s := (Finset.univ : Finset (Fin (K + 1)))) (f := s)
    rw [himage, Finset.card_image_of_injective _ hstrict.injective] at hcard
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨refined, hrefined, himprove⟩ := sourceWeightedPartitionValue_improve_nonstrict
    hpadded hnot w hw hpositive
  rw [sourceWeightedPartitionValue_eq_of_range_eq s padded hrange w]
  exact himprove.trans_le (hmax refined hrefined)

/-- Effective positive-length cells use distinct probabilities realized by
interior qualities. Isolated boundary probabilities can only increase the
source range cardinality, not the number of effective cells. -/
theorem FiniteSourcePartitionData.effective_cells_le_range_card {β : ℝ → ℝ}
    (P : FiniteSourcePartitionData β) (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) :
    P.M ≤ (β '' Ioo (0 : ℝ) 1).ncard := by
  classical
  have hsubset : Finset.univ.image P.level ⊆ hfinite.toFinset := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    rw [Set.Finite.mem_toFinset]
    refine ⟨finiteSourceCellMidpoint P.cut i, ?_, P.openCell_eq i _ (P.midpoint_mem_cell i)⟩
    exact ⟨(P.cut_mem_sourceDomain i.castSucc).1.trans_lt (P.midpoint_mem_cell i).1,
      (P.midpoint_mem_cell i).2.trans_le (P.cut_mem_sourceDomain i.succ).2⟩
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ P.level_strict.injective] at hcard
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

/-- A primary-maximizing cut vector dominates the actual limiting objective
of every monotone probability rule using at most that many source levels.
The effective quality partition is constructed internally from the rule. -/
theorem sourceFiniteRating_limiting_value_le_partition_max {N : ℕ}
    (cut : Fin (N + 1) → ℝ) (w : ℝ × ℝ → ℝ)
    (hmax : ∀ alternative ∈ sourceClosedCutSpace N,
      sourceWeightedPartitionValue N alternative w ≤ sourceWeightedPartitionValue N cut w)
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1)
    (hcard : (β '' Ioo (0 : ℝ) 1).ncard ≤ N) :
    sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
      sourceWeightedPartitionValue N cut w := by
  let P := finiteSourcePartition β hβmono hfinite
  have hPN : P.M ≤ N := (P.effective_cells_le_range_card hfinite).trans hcard
  obtain ⟨padded, hpadded, hrange⟩ := sourceClosedCutSpace_pad_exists hPN P.cut
    ⟨P.cut_strict.monotone, P.cut_zero, P.cut_one⟩
  rw [(P.toSourceProperFiniteCells hβ).limiting_objective_eq_weighted_partition_value]
  change sourceWeightedPartitionValue P.M P.cut w ≤ _
  rw [sourceWeightedPartitionValue_eq_of_range_eq P.cut padded hrange w]
  exact hmax padded hpadded

/-- A finite source rule tied with a positive-weight primary maximum must
use the full number of positive-length cells; unused levels cannot tie. -/
theorem sourceFiniteRating_effective_count_eq_of_primary_tie {N : ℕ}
    (cut : Fin (N + 1) → ℝ) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q)
    (hmax : ∀ alternative ∈ sourceClosedCutSpace N,
      sourceWeightedPartitionValue N alternative w ≤ sourceWeightedPartitionValue N cut w)
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1)
    (hcard : (β '' Ioo (0 : ℝ) 1).ncard ≤ N)
    (htie : sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w =
      sourceWeightedPartitionValue N cut w) :
    (finiteSourcePartition β hβmono hfinite).M = N := by
  let P := finiteSourcePartition β hβmono hfinite
  have hPN : P.M ≤ N := (P.effective_cells_le_range_card hfinite).trans hcard
  apply le_antisymm hPN
  by_contra hnot
  have hlt := sourceWeightedPartitionValue_lt_max_of_fewer_cells
    (lt_of_not_ge hnot) P.cut ⟨P.cut_strict.monotone, P.cut_zero, P.cut_one⟩
    cut w hmax hw hpositive
  have hvalue := (P.toSourceProperFiniteCells hβ).limiting_objective_eq_weighted_partition_value w
  exact (ne_of_lt hlt) (hvalue.symm.trans htie)

/-- A canonical greatest primary optimizer obtained from primitive source
weight assumptions, independent of the matching function. -/
def sourceGreatestPartitionCut (N : ℕ) (hN : 0 < N) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) : Fin (N + 1) → ℝ :=
  Classical.choose (sourceWeightedPartitionValue_greatest_strict_max_exists hN w hw hpositive)

theorem sourceGreatestPartitionCut_properties (N : ℕ) (hN : 0 < N) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    let cut := sourceGreatestPartitionCut N hN w hw hpositive
    StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last N) = 1 ∧
      (∀ alternative ∈ sourceClosedCutSpace N,
        sourceWeightedPartitionValue N alternative w ≤ sourceWeightedPartitionValue N cut w) ∧
      ∀ alternative ∈ sourceClosedCutSpace N,
        sourceWeightedPartitionValue N alternative w = sourceWeightedPartitionValue N cut w →
          alternative ≤ cut :=
  Classical.choose_spec (sourceWeightedPartitionValue_greatest_strict_max_exists hN w hw hpositive)

/-- Primitive source data produce one actual curve that jointly maximizes
the limiting population objective and its rate among every primary tie.
Competitors are arbitrary monotone probability rules with at most `m+2`
interior source levels; neither their endpoint levels nor a finite partition
nor their population-gap rates are supplied by the caller. The rate uses the
essential matching coefficients of the actual source population law. -/
theorem sourceLexicographicDesign_exists {m : ℕ} (hm : 0 < m)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin ((m + 2) + 1) → ℝ, ∃ level : Fin (m + 2) → ℝ,
      ∃ hlevel : BinaryEndpointLevelVector level,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (m + 2)) = 1 ∧
      (∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
        ∀ _hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
        ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
        (β '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
          sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
            sourcePopulationCrossBinLimitingObjective
              (fun θ => sourceEndpointRatingCurve cut level θ.val) w) ∧
      ∃ rate : ℝ, 0 < rate ∧
        rate = binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g) ∧
        HasExponentialRate (sourceEndpointPopulationGap cut level hlevel g w) rate ∧
        ∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
          ∀ hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
          ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
          (β '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
          sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w =
            sourcePopulationCrossBinLimitingObjective
              (fun θ => sourceEndpointRatingCurve cut level θ.val) w →
          ∃ competitorRate : ℝ, 0 < competitorRate ∧
            HasExponentialRate
              (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
                sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                  (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                  (fun θ => g θ.val) w n) competitorRate ∧
            competitorRate ≤ rate := by
  let cut := sourceGreatestPartitionCut (m + 2) (by omega) w hw hpositive
  obtain ⟨hcut, hzero, hone, hmax, hgreatest⟩ :=
    sourceGreatestPartitionCut_properties (m + 2) (by omega) w hw hpositive
  let level := sourceOptimalEndpointLevels hm cut hcut hzero hone g hg
  have hlevel := (sourceOptimalEndpointLevels_feasible_and_equalized
    hm cut hcut hzero hone g hg).1
  let S := sourceEndpointRatingCurve_finiteCells cut hcut hzero hone level hlevel
  have hvalue := S.limiting_objective_eq_weighted_partition_value w
  change sourcePopulationCrossBinLimitingObjective
    (fun θ => sourceEndpointRatingCurve cut level θ.val) w =
    sourceWeightedPartitionValue (m + 2) cut w at hvalue
  refine ⟨cut, level, hlevel, hcut, hzero, hone, ?_, ?_⟩
  · intro β hβmono hβ hfinite hcard
    rw [hvalue]
    exact sourceFiniteRating_limiting_value_le_partition_max cut w hmax β hβmono hβ hfinite hcard
  · obtain ⟨hpos, hrate⟩ := sourceEndpointPopulationGap_has_adjacent_rate
      hm cut hcut hzero hone level hlevel g hg w hw hpositive
    refine ⟨binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g),
      hpos, rfl, hrate, ?_⟩
    intro β hβmono hβ hfinite hcard htie
    let P := finiteSourcePartition β hβmono hfinite
    have hcount : P.M = m + 2 := sourceFiniteRating_effective_count_eq_of_primary_tie
      cut w hw hpositive hmax β hβmono hβ hfinite hcard (htie.trans hvalue)
    let competitor : SourceProperFiniteCells (m + 2) β := hcount ▸ P.toSourceProperFiniteCells hβ
    have hcompValue := competitor.limiting_objective_eq_weighted_partition_value w
    have hcompMem : competitor.cut ∈ sourceClosedCutSpace (m + 2) :=
      ⟨competitor.cut_strict.monotone, competitor.cut_zero, competitor.cut_last⟩
    have hcuts : competitor.cut ≤ cut :=
      hgreatest competitor.cut hcompMem (hcompValue.symm.trans (htie.trans hvalue))
    obtain ⟨r, hr, hactual, hnormalized⟩ := sourceProperFiniteCells_gap_rate_le_normalized_objective
      competitor hm hβmono hβ g hg w hw hpositive
    have hnormalizedLevel := sourceNormalizeEndpointLevels_feasible hm
      competitor.level competitor.level_strict competitor.level_bounds
    have hcutDominance := sourceEssential_adjacentRateObjective_mono_cuts
      competitor.cut cut competitor.cut_strict hcut competitor.cut_zero competitor.cut_last
      hzero hone g hg hcuts (sourceNormalizeEndpointLevels competitor.level) hnormalizedLevel
    have hlevelMax := sourceOptimalEndpointLevels_isMaximizerOn hm cut hcut hzero hone g hg
    exact ⟨r, hr, hactual, hnormalized.trans
      (hcutDominance.trans (hlevelMax.le hnormalizedLevel))⟩

/-- The printed source normalization suffices for the actual joint design
existence theorem; no separate integrability premise is required. -/
theorem sourceNormalizedWeight_lexicographicDesign_exists {m : ℕ} (hm : 0 < m)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin ((m + 2) + 1) → ℝ, ∃ level : Fin (m + 2) → ℝ,
      ∃ hlevel : BinaryEndpointLevelVector level,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (m + 2)) = 1 ∧
      (∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
        ∀ _hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
        ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
        (β '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
          sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
            sourcePopulationCrossBinLimitingObjective
              (fun θ => sourceEndpointRatingCurve cut level θ.val) w) ∧
      ∃ rate : ℝ, 0 < rate ∧
        rate = binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g) ∧
        HasExponentialRate (sourceEndpointPopulationGap cut level hlevel g w) rate ∧
        ∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
          ∀ hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
          ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
          (β '' Ioo (0 : ℝ) 1).ncard ≤ m + 2 →
          sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w =
            sourcePopulationCrossBinLimitingObjective
              (fun θ => sourceEndpointRatingCurve cut level θ.val) w →
          ∃ competitorRate : ℝ, 0 < competitorRate ∧
            HasExponentialRate
              (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
                sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                  (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                  (fun θ => g θ.val) w n) competitorRate ∧
            competitorRate ≤ rate :=
  sourceLexicographicDesign_exists hm g hg w
    (sourceOrderedPairWeight_integrable_of_normalized w hnorm) hpositive

/-- With two rating levels, primitive source assumptions give a strict
primary optimizer whose deterministic endpoint curve has infinite rate.
Every competing finite source curve has its own derived extended rate,
automatically no larger than infinity. -/
theorem sourceTwoLevelLexicographicDesign_exists
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin ((0 + 2) + 1) → ℝ,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (0 + 2)) = 1 ∧
      HasExtendedExponentialRate
        (sourceEndpointPopulationGap cut sourceTwoLevelEndpointLevels
          sourceTwoLevelEndpointLevels_feasible g w) ⊤ ∧
      (∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
        ∀ _hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
        ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
        (β '' Ioo (0 : ℝ) 1).ncard ≤ 2 →
          sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
            sourcePopulationCrossBinLimitingObjective
              (fun θ => sourceEndpointRatingCurve cut sourceTwoLevelEndpointLevels θ.val) w) ∧
      ∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
        ∀ hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
        ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
        (β '' Ioo (0 : ℝ) 1).ncard ≤ 2 →
          ∃ competitorRate : WithTop ℝ, (0 : WithTop ℝ) < competitorRate ∧
            HasExtendedExponentialRate
              (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
                sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                  (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                  (fun θ => g θ.val) w n) competitorRate ∧
            competitorRate ≤ ⊤ := by
  have hw := sourceOrderedPairWeight_integrable_of_normalized w hnorm
  obtain ⟨cut, hcut, hzero, hone, hmax, _⟩ :=
    sourceWeightedPartitionValue_greatest_strict_max_exists (by norm_num : 0 < (0 + 2))
      w hw hpositive
  let S := sourceEndpointRatingCurve_finiteCells cut hcut hzero hone
    sourceTwoLevelEndpointLevels sourceTwoLevelEndpointLevels_feasible
  have hvalue := S.limiting_objective_eq_weighted_partition_value w
  change sourcePopulationCrossBinLimitingObjective
    (fun θ => sourceEndpointRatingCurve cut sourceTwoLevelEndpointLevels θ.val) w =
    sourceWeightedPartitionValue 2 cut w at hvalue
  refine ⟨cut, hcut, hzero, hone,
    sourceTwoLevelPopulationGap_infinite_rate cut hcut hzero hone g hg w hw, ?_, ?_⟩
  · intro β hβmono hβ hfinite hcard
    rw [hvalue]
    exact sourceFiniteRating_limiting_value_le_partition_max cut w hmax β hβmono hβ hfinite hcard
  · intro β hβmono hβ hfinite _hcard
    obtain ⟨r, hr, hrate⟩ := finite_sourcePopulation_gap_positive_extended_rate
      β g hβmono hβ hfinite hg w hw hpositive
    exact ⟨r, hr, hrate, le_top⟩

end
end GJ19OptimalBinaryRatingSystems

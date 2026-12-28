import GJ19OptimalBinaryRatingSystems.SourceSmallLevelAlgorithm
import GJ19OptimalBinaryRatingSystems.EssentialSourceRuntimeBound

/-!
# Endpoint-normalized source rates for every number of levels at least two

At two levels the unique feasible vector is `(0,1)`. Its actual sampled
cross-bin population gap eventually vanishes, so its extended rate is top.
For at least three levels the existing finite adjacent formula is the actual
gap rate. No finite logarithm convention is used for the two-level boundary.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter AppliedModelingLib AppliedModelingLib.Probability

/-- The extended adjacent source rate: perfect separation at two levels,
and the existing finite adjacent rate when an interior level is present. -/
def sourceEndpointExtendedAdjacentRate {m : ℕ}
    (level sampleRate : Fin (m + 2) → ℝ) : WithTop ℝ :=
  if m = 0 then ⊤ else
    (binaryEndpointAwareAdjacentRateObjective level sampleRate : WithTop ℝ)

/-- The endpoint constraints alone determine every coordinate at two levels. -/
theorem sourceTwoLevelEndpointLevels_unique
    (level : Fin (0 + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level) :
    level = sourceTwoLevelEndpointLevels := by
  funext i
  fin_cases i
  · simpa [sourceTwoLevelEndpointLevels, firstLevelIndex] using hlevel.1
  · simpa [sourceTwoLevelEndpointLevels, lastLevelIndex] using hlevel.2.1

/-- A single adjacent pair satisfies the pairwise equalization equations. -/
theorem sourceTwoLevelEndpointLevels_equalize
    (level sampleRate : Fin (0 + 2) → ℝ) :
    BinaryEndpointAwareAdjacentRatesEqualize level sampleRate := by
  intro i j
  fin_cases i
  fin_cases j
  rfl

/-- The extended adjacent formula is the rate of the actual source gap,
including the eventually-zero two-level boundary. No rate is supplied. -/
theorem sourceEndpointPopulationGap_has_extended_adjacent_rate
    {m : ℕ} (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    HasExtendedExponentialRate (sourceEndpointPopulationGap cut level hlevel g w)
      (sourceEndpointExtendedAdjacentRate level (sourceEssentialCellCoefficients cut g)) := by
  by_cases hz : m = 0
  · subst m
    simpa only [sourceEndpointExtendedAdjacentRate, if_pos rfl] using
      sourceEndpointPopulationGap_two_levels_infinite_rate
        cut hcut hzero hone level hlevel g hg w hw
  · have hm : 0 < m := Nat.pos_of_ne_zero hz
    simpa only [sourceEndpointExtendedAdjacentRate, if_neg hz] using
      HasExtendedExponentialRate.finite
        (sourceEndpointPopulationGap_has_adjacent_rate
          hm cut hcut hzero hone level hlevel g hg w hw hpositive).2

/-- Positive coefficients determine a unique feasible equalizer at every
M=m+2. A feasible vector maximizes the extended adjacent rate exactly when
it equalizes all adjacent rates. At M=2 feasibility itself is unique. -/
theorem sourceAllLevels_equalization_and_maximality
    {m : ℕ} (sampleRate : Fin (m + 2) → ℝ)
    (hsample_pos : ∀ k : ℕ, k < m + 2 →
      0 < binaryEndpointSampleRateNat sampleRate k) :
    (∃! levels : Fin (m + 2) → ℝ,
      BinaryEndpointLevelVector levels ∧
        BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate) ∧
    ∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
      ((∀ alt : Fin (m + 2) → ℝ, BinaryEndpointLevelVector alt →
          sourceEndpointExtendedAdjacentRate alt sampleRate ≤
            sourceEndpointExtendedAdjacentRate levels sampleRate) ↔
        BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate) := by
  by_cases hz : m = 0
  · subst m
    refine ⟨⟨sourceTwoLevelEndpointLevels,
      ⟨sourceTwoLevelEndpointLevels_feasible,
        sourceTwoLevelEndpointLevels_equalize _ _⟩, ?_⟩, ?_⟩
    · intro other hother
      exact sourceTwoLevelEndpointLevels_unique other hother.1
    · intro levels hlevels
      constructor
      · intro _
        exact sourceTwoLevelEndpointLevels_equalize _ _
      · intro _ alt _
        simp [sourceEndpointExtendedAdjacentRate]
  · have hm : 0 < m := Nat.pos_of_ne_zero hz
    have hhigh : ∀ i : Fin (m + 1), 0 < sampleRate (adjacentHighIndex i) := by
      intro i
      have hraw := hsample_pos (adjacentHighIndex i).val (adjacentHighIndex i).isLt
      rw [binaryEndpointSampleRateNat_of_lt sampleRate (adjacentHighIndex i).isLt] at hraw
      exact hraw
    have hlow : ∀ i : Fin (m + 1), 0 < sampleRate (adjacentLowIndex i) := by
      intro i
      have hraw := hsample_pos (adjacentLowIndex i).val (adjacentLowIndex i).isLt
      rw [binaryEndpointSampleRateNat_of_lt sampleRate (adjacentLowIndex i).isLt] at hraw
      exact hraw
    have hexists : ∃ levels : Fin (m + 2) → ℝ,
        BinaryEndpointLevelVector levels ∧
          BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate := by
      by_cases hlarge : 1 < m
      · obtain ⟨levels, hlevels, _⟩ :=
          binaryEndpointAwareAdjacentRatesEqualize_existsUnique_of_forward_clipped
            hlarge sampleRate hsample_pos
        exact ⟨levels, hlevels⟩
      · have hm_one : m = 1 := by omega
        subst m
        obtain ⟨levels, hlevels, _⟩ :=
          binaryEndpointAwareAdjacentRatesEqualize_existsUnique_one sampleRate hhigh hlow
        exact ⟨levels, hlevels⟩
    refine ⟨binaryEndpointAwareAdjacentRatesEqualize_existsUnique_of_exists
      hm sampleRate hhigh hlow hexists, ?_⟩
    obtain ⟨candidate, hcandidate, hequalized⟩ := hexists
    intro levels hlevels
    have hiff := binaryEndpointAwareAdjacentRateObjective_isMaximizerOn_iff_pairwise_equalized
      hm sampleRate candidate levels hcandidate hlevels hhigh hlow hequalized
    constructor
    · intro hmax
      apply hiff.mp
      refine ⟨hlevels, ?_⟩
      intro alt halt
      simpa only [sourceEndpointExtendedAdjacentRate, if_neg hz, WithTop.coe_le_coe]
        using hmax alt halt
    · intro heq alt halt
      simpa only [sourceEndpointExtendedAdjacentRate, if_neg hz, WithTop.coe_le_coe]
        using (hiff.mpr heq).2 alt halt

end
end GJ19OptimalBinaryRatingSystems

import GJ19OptimalBinaryRatingSystems.SourceOptimalLevels
import GJ19OptimalBinaryRatingSystems.PartitionTieSelection

/-!
# Moving source cuts upward increases essential rates

An essential cell coefficient is the right limit of the monotone matching
function at its left cut, independent of the right cut. No equality with the
point value at a discontinuous cut is assumed. Moving left cuts upward thus
increases the essential coefficient vector.

The retained numerical endpoint-aware monotonicity lemmas then apply to these
actual essential coefficients. They are used only as finite rate-formula
lemmas, not through the archival ordinary-infimum coefficient adapter.
Actual population rates below concern strictly ordered cross-bin objectives.
No primary-value optimizer or caller-supplied rate certificate is assumed,
and moving cuts is not asserted to preserve the primary partition value.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory AppliedModelingLib AppliedModelingLib.Probability

/-- With a common left cut, the right endpoint of a nondegenerate source
cell does not change its essential rate. The proof identifies the two right
limits rather than assuming right continuity or a pointwise cut value. -/
theorem sourceMatchingCellEssentialRate_eq_of_same_left
    {g : ℝ → ℝ} {a b d : ℝ} (hg : SourceMatchingFunction g)
    (hab : a < b) (had : a < d)
    (hcellB : Icc a b ⊆ sourceQualityDomain) (hcellD : Icc a d ⊆ sourceQualityDomain) :
    matchingCellEssentialRate g a b = matchingCellEssentialRate g a d :=
  tendsto_nhds_unique
    (matchingCellEssentialRate_right_limit hab (hg.1.mono (Ico_subset_Icc_self.trans hcellB)))
    (matchingCellEssentialRate_right_limit had (hg.1.mono (Ico_subset_Icc_self.trans hcellD)))

/-- Essential rates are ordered by their left boundaries, regardless of
the relative right endpoints. In the strict case an initial point of the
lower cell bounds every matching value in the higher cell. -/
theorem sourceMatchingCellEssentialRate_mono_left_boundary
    {g : ℝ → ℝ} {a b c d : ℝ} (hg : SourceMatchingFunction g)
    (hab : a < b) (hcd : c < d) (hac : a ≤ c)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain) :
    matchingCellEssentialRate g a b ≤ matchingCellEssentialRate g c d := by
  rcases eq_or_lt_of_le hac with rfl | hac
  · exact (sourceMatchingCellEssentialRate_eq_of_same_left hg hab hcd hcellLo hcellHi).le
  · obtain ⟨x, hx⟩ := nonempty_Ioo.mpr (lt_min hab hac)
    have hxab : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    have hxc : x < c := hx.2.trans_le (min_le_right _ _)
    have hLoMono := hg.1.mono (Ico_subset_Icc_self.trans hcellLo)
    have hLoBound := matchingCell_open_image_bddBelow hab hLoMono
    have hrate_x : matchingCellEssentialRate g a b ≤ g x :=
      csInf_le hLoBound (mem_image_of_mem g hxab)
    apply le_csInf ((nonempty_Ioo.mpr hcd).image g)
    rintro v ⟨y, hy, rfl⟩
    exact hrate_x.trans (hg.1
      (hcellLo ⟨hxab.1.le, hxab.2.le⟩) (hcellHi ⟨hy.1.le, hy.2.le⟩) (hxc.trans hy.1).le)

/-- Componentwise upward movement of primitive strict endpoint source cuts
increases every essential cell coefficient. Matching right continuity is
not a hypothesis; even unchanged left cuts may have different right ends. -/
theorem sourceEssentialCellCoefficients_mono_cuts {N : ℕ}
    (s t : Fin (N + 1) → ℝ) (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last N) = 1)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last N) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (hst : s ≤ t) :
    sourceEssentialCellCoefficients s g ≤ sourceEssentialCellCoefficients t g := by
  intro i
  exact sourceMatchingCellEssentialRate_mono_left_boundary hg
    (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    (ht (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (hst i.castSucc)
    (sourceEssentialCell_closed_cell_subset s hs hs0 hs1 i)
    (sourceEssentialCell_closed_cell_subset t ht ht0 ht1 i)

/-- Existing weighted-KL and endpoint monotonicity, instantiated with the
derived essential coefficients, gives adjacent rate dominance at fixed
feasible levels. No archival point-infimum adapter is used. -/
theorem sourceEssential_adjacentRate_mono_cuts {m : ℕ}
    (s t : Fin ((m + 2) + 1) → ℝ) (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (m + 2)) = 1)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (hst : s ≤ t)
    (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level)
    (adj : Fin (m + 1)) :
    binaryEndpointAwareAdjacentRate level (sourceEssentialCellCoefficients s g) adj ≤
      binaryEndpointAwareAdjacentRate level (sourceEssentialCellCoefficients t g) adj :=
  binaryEndpointAwareAdjacentRate_mono_sampleRate level _ _ hlevel
    (fun i => (sourceEssentialCellCoefficients_bounds s hs hs0 hs1 g hg i).1)
    (fun i => (sourceEssentialCellCoefficients_bounds t ht ht0 ht1 g hg i).1)
    (sourceEssentialCellCoefficients_mono_cuts s t hs ht hs0 hs1 ht0 ht1 g hg hst) adj

/-- The finite minimum inherits the same essential-coefficient dominance
at every fixed feasible endpoint-normalized level vector. -/
theorem sourceEssential_adjacentRateObjective_mono_cuts {m : ℕ}
    (s t : Fin ((m + 2) + 1) → ℝ) (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (m + 2)) = 1)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (hst : s ≤ t)
    (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level) :
    binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients s g) ≤
      binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients t g) :=
  binaryEndpointAwareAdjacentRateObjective_mono_sampleRate level _ _ hlevel
    (fun i => (sourceEssentialCellCoefficients_bounds s hs hs0 hs1 g hg i).1)
    (fun i => (sourceEssentialCellCoefficients_bounds t ht ht0 ht1 g hg i).1)
    (sourceEssentialCellCoefficients_mono_cuts s t hs ht hs0 hs1 ht0 ht1 g hg hst)

/-- The actual source curves realizing the same feasible levels on these
two primitive partitions have the ordered positive finite gap rates below.
Both rate identifications are derived from their actual variable-matching
population laws, not supplied as caller certificates. -/
theorem sourceEndpointPopulationGap_rate_mono_cuts {m : ℕ} (hm : 0 < m)
    (s t : Fin ((m + 2) + 1) → ℝ) (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (m + 2)) = 1)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (hst : s ≤ t)
    (level : Fin (m + 2) → ℝ) (hlevel : BinaryEndpointLevelVector level)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    0 < binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients s g) ∧
      0 < binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients t g) ∧
      binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients s g) ≤
        binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients t g) ∧
      HasExponentialRate (sourceEndpointPopulationGap s level hlevel g w)
        (binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients s g)) ∧
      HasExponentialRate (sourceEndpointPopulationGap t level hlevel g w)
        (binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients t g)) := by
  have hsRate := sourceEndpointPopulationGap_has_adjacent_rate hm s hs hs0 hs1 level hlevel g hg w hw hpositive
  have htRate := sourceEndpointPopulationGap_has_adjacent_rate hm t ht ht0 ht1 level hlevel g hg w hw hpositive
  exact ⟨hsRate.1, htRate.1,
    sourceEssential_adjacentRateObjective_mono_cuts s t hs ht hs0 hs1 ht0 ht1 g hg hst level hlevel,
    hsRate.2, htRate.2⟩

/-- Constructing the finite optimal levels on each partition preserves the
cutwise dominance. The optimizer is obtained by the native equalization
theorem, rather than supplied as a primary or secondary source premise. -/
theorem sourceOptimalEndpointRateObjective_mono_cuts {m : ℕ} (hm : 0 < m)
    (s t : Fin ((m + 2) + 1) → ℝ) (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (m + 2)) = 1)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (hst : s ≤ t) :
    binaryEndpointAwareAdjacentRateObjective (sourceOptimalEndpointLevels hm s hs hs0 hs1 g hg)
        (sourceEssentialCellCoefficients s g) ≤
      binaryEndpointAwareAdjacentRateObjective (sourceOptimalEndpointLevels hm t ht ht0 ht1 g hg)
        (sourceEssentialCellCoefficients t g) := by
  have hlevel := (sourceOptimalEndpointLevels_feasible_and_equalized hm s hs hs0 hs1 g hg).1
  have hcutMono := sourceEssential_adjacentRateObjective_mono_cuts
    s t hs ht hs0 hs1 ht0 ht1 g hg hst _ hlevel
  have hmax := sourceOptimalEndpointLevels_isMaximizerOn hm t ht ht0 ht1 g hg
  exact hcutMono.trans (hmax.2 _ hlevel)

end

end GJ19OptimalBinaryRatingSystems

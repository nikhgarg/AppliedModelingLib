import GJ19OptimalBinaryRatingSystems.SourcePiecewiseIntegralRate
import GJ19OptimalBinaryRatingSystems.SourceObjectiveConvergence

/-!
# The actual primary value of a finite source partition

Cutpoints separate a strictly ordered source pair exactly when an interior
cut lies strictly between its two qualities.  The source ordered-pair measure
already confines both qualities to the unit domain.  For proper finite cuts,
this separation value equals the limiting cross-bin ranking objective.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter AppliedModelingLib AppliedModelingLib.Probability
open scoped ENNReal Topology BigOperators Classical

/-- Strictly ordered quality pairs separated by a finite source cutpoint. -/
def sourcePartitionCutSeparationSet {N : ℕ} (cut : Fin (N + 1) → ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ i : Fin (N + 1), q.2 < cut i ∧ cut i < q.1}

/-- The actual weighted primary value of a finite source partition. -/
def sourceWeightedPartitionValue (N : ℕ) (cut : Fin (N + 1) → ℝ)
    (w : ℝ × ℝ → ℝ) : ℝ :=
  ∫ q in sourcePartitionCutSeparationSet cut, w q ∂lemmaC4SourceOrderedPairMeasure

/-- The finite cut-separation domain is measurable without any regularity of a weight. -/
theorem sourcePartitionCutSeparationSet_measurable {N : ℕ} (cut : Fin (N + 1) → ℝ) :
    MeasurableSet (sourcePartitionCutSeparationSet cut) := by
  have hset : sourcePartitionCutSeparationSet cut =
      ⋃ i : Fin (N + 1), Ioi (cut i) ×ˢ Iio (cut i) := by
    ext q
    simp only [sourcePartitionCutSeparationSet, mem_setOf_eq, mem_iUnion, mem_prod,
      mem_Ioi, mem_Iio, and_comm]
  rw [hset]
  exact MeasurableSet.iUnion fun _ => measurableSet_Ioi.prod measurableSet_Iio

/-- Separation by a cut automatically orients the quality pair strictly. -/
theorem sourcePartitionCutSeparationSet_subset_ordered {N : ℕ} (cut : Fin (N + 1) → ℝ) :
    sourcePartitionCutSeparationSet cut ⊆ strictUpperPairSet := by
  rintro q ⟨i, hlo, hhi⟩
  exact hlo.trans hhi

private theorem sourcePartition_cut_boundaries_ae {N : ℕ} (cut : Fin (N + 1) → ℝ) :
    ∀ᵐ q : ℝ × ℝ ∂volume.prod volume,
      (∀ i : Fin (N + 1), q.1 ≠ cut i) ∧ (∀ i : Fin (N + 1), q.2 ≠ cut i) := by
  have hfree : ∀ᵐ θ : ℝ ∂volume, ∀ i : Fin (N + 1), θ ≠ cut i := by
    rw [ae_all_iff]
    intro i
    exact volume.ae_ne (cut i)
  exact (Measure.quasiMeasurePreserving_fst.ae hfree).and
    (Measure.quasiMeasurePreserving_snd.ae hfree)

/-- The source subtype extension and the clamped real extension assign the
same cross-bin domain to every realized pair of qualities. -/
theorem sourcePopulation_crossBinSet_inter_source_eq_clamped_domain (β : ℝ → ℝ) :
    sourcePopulationCrossBinSet (fun θ : sourceQualityDomain => β θ.val) ∩
        (sourceQualityDomain ×ˢ sourceQualityDomain) =
      {q : ℝ × ℝ | lemmaC4QualityExtension β q.1 ≠ lemmaC4QualityExtension β q.2} ∩
        (strictUpperPairSet ∩ (sourceQualityDomain ×ˢ sourceQualityDomain)) := by
  ext q
  constructor
  · rintro ⟨hcross, hsource⟩
    have hhi : populationSourceExtension (fun θ : sourceQualityDomain => β θ.val) q.1 = β q.1 :=
      populationSourceExtension_apply _ ⟨q.1, hsource.1⟩
    have hlo : populationSourceExtension (fun θ : sourceQualityDomain => β θ.val) q.2 = β q.2 :=
      populationSourceExtension_apply _ ⟨q.2, hsource.2⟩
    refine ⟨?_, hcross.1, hsource⟩
    change lemmaC4QualityExtension β q.1 ≠ lemmaC4QualityExtension β q.2
    rw [lemmaC4QualityExtension_eq β hsource.1, lemmaC4QualityExtension_eq β hsource.2]
    simpa only [hhi, hlo] using hcross.2
  · rintro ⟨hne, horder, hsource⟩
    have hhi : populationSourceExtension (fun θ : sourceQualityDomain => β θ.val) q.1 = β q.1 :=
      populationSourceExtension_apply _ ⟨q.1, hsource.1⟩
    have hlo : populationSourceExtension (fun θ : sourceQualityDomain => β θ.val) q.2 = β q.2 :=
      populationSourceExtension_apply _ ⟨q.2, hsource.2⟩
    refine ⟨⟨horder, ?_⟩, hsource⟩
    rw [hhi, hlo]
    change lemmaC4QualityExtension β q.1 ≠ lemmaC4QualityExtension β q.2 at hne
    simpa only [lemmaC4QualityExtension_eq β hsource.1,
      lemmaC4QualityExtension_eq β hsource.2] using hne

/-- The actual limiting objective is the literal weighted realized cross-bin
integral, independent of how unused real tails are extended. -/
theorem sourcePopulation_limiting_objective_eq_clamped_volume (β : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    sourcePopulationCrossBinLimitingObjective (fun θ : sourceQualityDomain => β θ.val) w =
      ∫ q in {q : ℝ × ℝ | lemmaC4QualityExtension β q.1 ≠ lemmaC4QualityExtension β q.2} ∩
        (strictUpperPairSet ∩ (sourceQualityDomain ×ˢ sourceQualityDomain)), w q ∂(volume.prod volume) := by
  have hQ : MeasurableSet sourceQualityDomain := measurableSet_Icc
  have hBox : MeasurableSet (sourceQualityDomain ×ˢ sourceQualityDomain) := hQ.prod hQ
  unfold sourcePopulationCrossBinLimitingObjective populationQualityMeasure
  rw [Measure.prod_restrict, Measure.restrict_restrict' hBox,
    sourcePopulation_crossBinSet_inter_source_eq_clamped_domain]

namespace SourceProperFiniteCells

variable {N : ℕ} {β : ℝ → ℝ} (S : SourceProperFiniteCells N β)

/-- A cut cannot lie strictly between two qualities in the same open cell. -/
theorem not_cut_separated_of_same_cell {i : Fin N} {q : ℝ × ℝ}
    (hlo : q.2 ∈ S.cell i) (hhi : q.1 ∈ S.cell i) :
    q ∉ sourcePartitionCutSeparationSet S.cut := by
  rintro ⟨j, hjlo, hjhi⟩
  by_cases hj : j ≤ i.castSucc
  · have hcut := S.cut_strict.monotone hj
    exact not_lt_of_ge (hcut.trans hlo.1.le) hjlo
  · have hindex : i.succ ≤ j := by
      change i.val + 1 ≤ j.val
      have hnot : ¬ j.val ≤ i.val := hj
      omega
    have hcut := S.cut_strict.monotone hindex
    exact not_lt_of_ge (hhi.2.le.trans hcut) hjhi

/-- Every two distinct ordered open cells are separated by their lower cell's upper cut. -/
theorem rectangle_subset_cut_separation (p : S.OrderedPair) :
    S.rectangle p ⊆ sourcePartitionCutSeparationSet S.cut := by
  intro q hq
  exact ⟨p.val.2.succ, hq.2.2, (S.cut_separation p.property).trans_lt hq.1.1⟩

/-- On realized ordered qualities, cut separation is the open cell-pair partition,
apart from the proved-null finite cutpoint lines. -/
theorem cut_separation_ae_eq_partition_support :
    (sourcePartitionCutSeparationSet S.cut ∩
      (strictUpperPairSet ∩ (sourceQualityDomain ×ˢ sourceQualityDomain)) : Set (ℝ × ℝ)) =ᵐ[volume.prod volume]
        S.openPairPartition.support := by
  filter_upwards [sourcePartition_cut_boundaries_ae S.cut] with q hq
  apply propext
  constructor
  · rintro ⟨hsep, horder, hsource⟩
    have hhi : q.1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hsource.1.1 (by simpa [S.cut_zero] using (hq.1 0).symm),
        lt_of_le_of_ne hsource.1.2 (by simpa [S.cut_last] using hq.1 (Fin.last N))⟩
    have hlo : q.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hsource.2.1 (by simpa [S.cut_zero] using (hq.2 0).symm),
        lt_of_le_of_ne hsource.2.2 (by simpa [S.cut_last] using hq.2 (Fin.last N))⟩
    obtain ⟨i, hi⟩ := S.exists_cell_of_not_cut hlo hq.2
    obtain ⟨j, hj⟩ := S.exists_cell_of_not_cut hhi hq.1
    have hij_le := S.cell_index_monotone hi hj horder.le
    have hij_ne : i ≠ j := by
      intro heq
      subst j
      exact S.not_cut_separated_of_same_cell hi hj hsep
    exact mem_iUnion.mpr ⟨⟨(j, i), lt_of_le_of_ne hij_le hij_ne⟩, hj, hi⟩
  · intro hmem
    obtain ⟨p, hp⟩ := mem_iUnion.mp hmem
    exact ⟨S.rectangle_subset_cut_separation p hp, S.rectangle_subset_ordered p hp⟩

/-- The canonical primary value is the sum of the literal ordered cell-rectangle weight integrals. -/
theorem weighted_partition_value_eq_sum_rectangles (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    sourceWeightedPartitionValue N S.cut w =
      ∑ p : S.OrderedPair, ∫ q in S.rectangle p, w q ∂(volume.prod volume) := by
  unfold sourceWeightedPartitionValue
  rw [sourcePiecewiseOrderedMeasure_eq_volume,
    Measure.restrict_restrict (sourcePartitionCutSeparationSet_measurable S.cut),
    Measure.restrict_congr_set S.cut_separation_ae_eq_partition_support]
  exact S.openPairPartition.setIntegral_eq_sum_componentIntegral w
    (S.weight_integrableOn_rectangle hw)

/-- The literal lower-closed, upper-open source cells have the same primary
weight sum; null cutpoint lines are discarded by equality of restricted measures. -/
theorem weighted_partition_value_eq_sum_half_open_rectangles (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    sourceWeightedPartitionValue N S.cut w =
      ∑ p : S.OrderedPair,
        ∫ q in Ico (S.cut p.val.1.castSucc) (S.cut p.val.1.succ) ×ˢ
          Ico (S.cut p.val.2.castSucc) (S.cut p.val.2.succ), w q ∂(volume.prod volume) := by
  rw [S.weighted_partition_value_eq_sum_rectangles w hw]
  apply Finset.sum_congr rfl
  intro p _hp
  change (∫ q in Ioo (S.cut p.val.1.castSucc) (S.cut p.val.1.succ) ×ˢ
    Ioo (S.cut p.val.2.castSucc) (S.cut p.val.2.succ), w q ∂(volume.prod volume)) = _
  rw [← matchingCell_pair_restrict_open_eq_half_open]

/-- Proper finite source cuts determine the actual limiting cross-bin value;
neither supplied finite-cell weights nor a matching-rate replacement is used. -/
theorem limiting_objective_eq_weighted_partition_value (w : ℝ × ℝ → ℝ) :
    sourcePopulationCrossBinLimitingObjective (fun θ : sourceQualityDomain => β θ.val) w =
      sourceWeightedPartitionValue N S.cut w := by
  rw [sourcePopulation_limiting_objective_eq_clamped_volume]
  unfold sourceWeightedPartitionValue
  rw [sourcePiecewiseOrderedMeasure_eq_volume,
    Measure.restrict_restrict (sourcePartitionCutSeparationSet_measurable S.cut),
    Measure.restrict_congr_set S.cross_domain_ae_eq_partition_support,
    Measure.restrict_congr_set S.cut_separation_ae_eq_partition_support]

/-- The actual source floor objective converges to the canonical weighted
partition value, with variable source matching and only an integrable weight. -/
theorem finite_objective_tendsto_weighted_partition_value
    (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    Tendsto
      (sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
        (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
        (fun θ => g θ.val) w) atTop (𝓝 (sourceWeightedPartitionValue N S.cut w)) := by
  have hmono : Monotone (fun θ : sourceQualityDomain => β θ.val) :=
    fun a b hab => hβmono a.property b.property hab
  have hlimit := theorem31_source_matching_cross_bin_objective_tendsto
    (fun θ => β θ.val) (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
    hmono g hg w (source_weight_integrableOn_crossBin _ w hw)
  rw [S.limiting_objective_eq_weighted_partition_value w] at hlimit
  exact hlimit

end SourceProperFiniteCells

end
end GJ19OptimalBinaryRatingSystems

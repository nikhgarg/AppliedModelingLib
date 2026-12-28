import GJ19OptimalBinaryRatingSystems.SourcePartitionAttainment
import GJ19OptimalBinaryRatingSystems.PartitionTieSelection

/-!
# A greatest primary-maximizing source partition

The source ordered-pair measure uses higher quality first and strict cut
separation.  Away from the proved-null cutpoint lines, swapping coordinates
identifies that separation with the existing finite-cut lattice indicator.
Its supermodularity therefore transfers to the canonical source value.

The existing compact supermodular selection theorem maximizes the finite
coordinate sum within the primary-maximizer set.  Its derived greatest
witness dominates every primary tie, without a uniqueness assumption.
Source off-diagonal positivity forces that greatest cut to be strict.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter Topology
open scoped BigOperators Classical

/-- The canonical strict separation and the existing lower-closed cut
indicator agree off the lower-quality cutpoint lines, after reversing the
quality coordinates. -/
theorem sourcePartitionCutSeparationSet_iff_cutpointSeparatesPair {N : ℕ}
    (cut : Fin (N + 1) → ℝ) (q : ℝ × ℝ)
    (hne : ∀ i, q.2 ≠ cut i) :
    q ∈ sourcePartitionCutSeparationSet cut ↔ cutpointSeparatesPair cut q.swap := by
  constructor
  · rintro ⟨i, hlo, hhi⟩
    exact ⟨i, hlo.le, hhi⟩
  · rintro ⟨i, hlo, hhi⟩
    exact ⟨i, lt_of_le_of_ne hlo (hne i), hhi⟩

/-- Supermodularity of the actual weighted strict-cut indicators holds
almost everywhere.  All four cut-boundary exceptions are derived null sets,
not caller-supplied cancellation or domain-equivalence premises. -/
theorem sourcePartitionCutSeparationSet_indicator_supermodular_ae {N : ℕ}
    {s t : Fin (N + 1) → ℝ} (hs : Monotone s) (ht : Monotone t)
    (w : ℝ × ℝ → ℝ)
    (hw0 : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure, 0 ≤ w q) :
    ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      (sourcePartitionCutSeparationSet s).indicator w q +
        (sourcePartitionCutSeparationSet t).indicator w q ≤
      (sourcePartitionCutSeparationSet (s ⊓ t)).indicator w q +
        (sourcePartitionCutSeparationSet (s ⊔ t)).indicator w q := by
  filter_upwards [hw0, sourcePartitionAttainment_ae_avoid_cut_lines s,
    sourcePartitionAttainment_ae_avoid_cut_lines t,
    sourcePartitionAttainment_ae_avoid_cut_lines (s ⊓ t),
    sourcePartitionAttainment_ae_avoid_cut_lines (s ⊔ t)] with q hwq hqs hqt hmeet hjoin
  have hsepS := sourcePartitionCutSeparationSet_iff_cutpointSeparatesPair s q (fun i => (hqs i).2)
  have hsepT := sourcePartitionCutSeparationSet_iff_cutpointSeparatesPair t q (fun i => (hqt i).2)
  have hsepMeet := sourcePartitionCutSeparationSet_iff_cutpointSeparatesPair (s ⊓ t) q
    (fun i => (hmeet i).2)
  have hsepJoin := sourcePartitionCutSeparationSet_iff_cutpointSeparatesPair (s ⊔ t) q
    (fun i => (hjoin i).2)
  have hle := mul_le_mul_of_nonneg_left
    (cutpointSeparatesPair_indicator_supermodular s t hs ht q.swap) hwq
  simpa only [Set.indicator, hsepS, hsepT, hsepMeet, hsepJoin,
    mul_add, mul_ite, mul_one, mul_zero] using hle

/-- The canonical weighted source value is supermodular on monotone cuts.
Only the actual ordered-source measure and an integrable nonnegative weight
are used, not separately supplied finite-cell weight coefficients. -/
theorem sourceWeightedPartitionValue_supermodular {N : ℕ}
    {s t : Fin (N + 1) → ℝ} (hs : Monotone s) (ht : Monotone t)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hw0 : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure, 0 ≤ w q) :
    sourceWeightedPartitionValue N s w + sourceWeightedPartitionValue N t w ≤
      sourceWeightedPartitionValue N (s ⊓ t) w + sourceWeightedPartitionValue N (s ⊔ t) w := by
  have hint (c : Fin (N + 1) → ℝ) := hw.indicator (sourcePartitionCutSeparationSet_measurable c)
  have hle := integral_mono_ae ((hint s).add (hint t))
    ((hint (s ⊓ t)).add (hint (s ⊔ t)))
    (sourcePartitionCutSeparationSet_indicator_supermodular_ae hs ht w hw0)
  simp only [Pi.add_apply] at hle
  rw [integral_add (hint s) (hint t), integral_add (hint (s ⊓ t)) (hint (s ⊔ t)),
    integral_indicator (sourcePartitionCutSeparationSet_measurable s),
    integral_indicator (sourcePartitionCutSeparationSet_measurable t),
    integral_indicator (sourcePartitionCutSeparationSet_measurable (s ⊓ t)),
    integral_indicator (sourcePartitionCutSeparationSet_measurable (s ⊔ t))] at hle
  exact hle

/-- The existing ordered cut simplex and the canonical source closed cut
space are definitionally the same geometry, not distinct source models. -/
theorem sourceClosedCutSpace_eq_finiteOrderedCutpointSet (N : ℕ) :
    sourceClosedCutSpace N = finiteOrderedCutpointSet N := rfl

/-- With a source-integrable nonnegative weight, the canonical primary
value has one greatest maximizer on the weak finite cut simplex.  The
compactness, continuity and lattice inequality are all derived prerequisites. -/
theorem sourceWeightedPartitionValue_greatest_closed_max_exists {N : ℕ} (hN : 0 < N)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hw0 : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure, 0 ≤ w q) :
    ∃ cut ∈ sourceClosedCutSpace N,
      (∀ alternative ∈ sourceClosedCutSpace N,
        sourceWeightedPartitionValue N alternative w ≤ sourceWeightedPartitionValue N cut w) ∧
      ∀ alternative ∈ sourceClosedCutSpace N,
        sourceWeightedPartitionValue N alternative w = sourceWeightedPartitionValue N cut w →
          alternative ≤ cut := by
  have hinf : ∀ s ∈ sourceClosedCutSpace N, ∀ t ∈ sourceClosedCutSpace N,
      s ⊓ t ∈ sourceClosedCutSpace N := by
    intro s hs t ht
    exact (finiteOrderedCutpointSet_inf_sup s t hs ht).1
  have hsup : ∀ s ∈ sourceClosedCutSpace N, ∀ t ∈ sourceClosedCutSpace N,
      s ⊔ t ∈ sourceClosedCutSpace N := by
    intro s hs t ht
    exact (finiteOrderedCutpointSet_inf_sup s t hs ht).2
  obtain ⟨cut, hcut, hmax, hgreatest⟩ := exists_greatest_value_maximizer
    (sourceClosedCutSpace N) (sourceClosedCutSpace_isCompact N)
    ⟨sourceUniformPartitionCut N, sourceUniformPartitionCut_mem hN⟩ hinf hsup
    (fun c => sourceWeightedPartitionValue N c w) (sourceWeightedPartitionValue_continuous w hw)
    (fun s hs t ht => sourceWeightedPartitionValue_supermodular hs.1 ht.1 w hw hw0)
  exact ⟨cut, hcut, fun alternative halternative => hmax halternative, hgreatest⟩

private theorem sourceGreatest_ordered_pair_mem :
    ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain ∧ q.2 < q.1 := by
  rw [sourcePiecewiseOrderedMeasure_eq_volume]
  filter_upwards [ae_restrict_mem (AppliedModelingLib.isOpen_strictUpperPairSet.measurableSet.inter
    (measurableSet_Icc.prod measurableSet_Icc))] with q hq
  exact ⟨hq.2.1, hq.2.2, hq.1⟩

/-- Primitive source positivity and integrability produce a strict primary
maximizer that is coordinatewise greatest among every primary tie.  No
optimizer, unique-optimizer premise, or argmax certificate is supplied. -/
theorem sourceWeightedPartitionValue_greatest_strict_max_exists {N : ℕ} (hN : 0 < N)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin (N + 1) → ℝ,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last N) = 1 ∧
      (∀ alternative ∈ sourceClosedCutSpace N,
        sourceWeightedPartitionValue N alternative w ≤ sourceWeightedPartitionValue N cut w) ∧
      ∀ alternative ∈ sourceClosedCutSpace N,
        sourceWeightedPartitionValue N alternative w = sourceWeightedPartitionValue N cut w →
          alternative ≤ cut := by
  have hw0 : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure, 0 ≤ w q := by
    filter_upwards [sourceGreatest_ordered_pair_mem] with q hq
    exact (hpositive q hq.1 hq.2.1 hq.2.2).le
  obtain ⟨cut, hcut, hmax, hgreatest⟩ :=
    sourceWeightedPartitionValue_greatest_closed_max_exists hN w hw hw0
  have hstrict : StrictMono cut := by
    by_contra hnot
    obtain ⟨refined, hrefined, himprove⟩ :=
      sourceWeightedPartitionValue_improve_nonstrict hcut hnot w hw hpositive
    exact not_lt_of_ge (hmax refined hrefined) himprove
  exact ⟨cut, hstrict, hcut.2.1, hcut.2.2, hmax, hgreatest⟩

end

end GJ19OptimalBinaryRatingSystems

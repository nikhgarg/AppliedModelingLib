import GJ19OptimalBinaryRatingSystems.FiniteSourcePartition
import GJ19OptimalBinaryRatingSystems.SourcePartitionValue
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Attainment of the source's partition-value maximum

The closed finite cut simplex is compact. Source-integrability of the weight,
not weight continuity or boundedness, controls the separation indicators.
Strict source positivity rules out repeated cuts at a maximum: preserving
all old cut values and inserting a new cut in an unsplit interval adds a
positive-volume ordered rectangle with strictly positive weighted mass.

The objective is owned by `SourcePartitionValue`; it is not redefined here.
Optimizer existence and strict cell lengths must be proved from primitive
source assumptions, not placed in a model or assumed as a certificate.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter Topology

/-- The closed source cut simplex permits repeated cuts temporarily; strict
cell lengths will follow from positivity at an attained maximum. -/
def sourceClosedCutSpace (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  {cut | Monotone cut ∧ cut 0 = 0 ∧ cut (Fin.last N) = 1}

theorem sourceClosedCutSpace_cut_mem {N : ℕ} {cut : Fin (N + 1) → ℝ}
    (hcut : cut ∈ sourceClosedCutSpace N) (i : Fin (N + 1)) :
    cut i ∈ sourceQualityDomain := by
  have hlo := hcut.1 (Fin.zero_le i)
  have hhi := hcut.1 (Fin.le_last i)
  rw [hcut.2.1] at hlo
  rw [hcut.2.2] at hhi
  exact ⟨hlo, hhi⟩

theorem sourceClosedCutSpace_isClosed (N : ℕ) : IsClosed (sourceClosedCutSpace N) := by
  have hmono : IsClosed {cut : Fin (N + 1) → ℝ | Monotone cut} := by
    change IsClosed {cut : Fin (N + 1) → ℝ | ∀ i j, i ≤ j → cut i ≤ cut j}
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _hij => isClosed_le (continuous_apply i) (continuous_apply j)
  exact hmono.inter
    ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_apply (Fin.last N)) continuous_const))

/-- Compactness is derived from the finite closed simplex and its unit-box
bound; no objective or optimizer enters this geometric statement. -/
theorem sourceClosedCutSpace_isCompact (N : ℕ) : IsCompact (sourceClosedCutSpace N) := by
  have hbox : IsCompact (Icc (fun _ : Fin (N + 1) => (0 : ℝ)) (fun _ => (1 : ℝ))) := isCompact_Icc
  apply hbox.of_isClosed_subset (sourceClosedCutSpace_isClosed N)
  intro cut hcut
  constructor <;> intro i
  · exact (sourceClosedCutSpace_cut_mem hcut i).1
  · exact (sourceClosedCutSpace_cut_mem hcut i).2

/-- A concrete strict source cut chain exists for every positive cell count. -/
def sourceUniformPartitionCut (N : ℕ) (i : Fin (N + 1)) : ℝ := (i.val : ℝ) / (N : ℝ)

theorem sourceUniformPartitionCut_strict {N : ℕ} (hN : 0 < N) :
    StrictMono (sourceUniformPartitionCut N) := by
  intro i j hij
  apply div_lt_div_of_pos_right _ (by exact_mod_cast hN)
  exact_mod_cast hij

theorem sourceUniformPartitionCut_mem {N : ℕ} (hN : 0 < N) :
    sourceUniformPartitionCut N ∈ sourceClosedCutSpace N := by
  refine ⟨(sourceUniformPartitionCut_strict hN).monotone, ?_, ?_⟩
  · simp [sourceUniformPartitionCut]
  · simp [sourceUniformPartitionCut, Nat.ne_of_gt hN]

/-- Generic compact-simplex maximization seam. The canonical source theorem
below must derive continuity from the integrable source weight. -/
theorem sourceClosedCutSpace_exists_max_of_continuousOn {N : ℕ} (hN : 0 < N)
    (objective : (Fin (N + 1) → ℝ) → ℝ)
    (hcontinuous : ContinuousOn objective (sourceClosedCutSpace N)) :
    ∃ cut ∈ sourceClosedCutSpace N, ∀ alternative ∈ sourceClosedCutSpace N,
      objective alternative ≤ objective cut :=
  (sourceClosedCutSpace_isCompact N).exists_isMaxOn
    ⟨sourceUniformPartitionCut N, sourceUniformPartitionCut_mem hN⟩ hcontinuous

/-- Sorting a finite source cutset and padding its largest value constructs
a weakly ordered fixed-size cut vector with exactly that cutset. This is a
geometric realization, not an optimizer supplied to the source theorem. -/
theorem sourceClosedCutSpace_realize_finset {N : ℕ} (S : Finset ℝ)
    (hzero : (0 : ℝ) ∈ S) (hone : (1 : ℝ) ∈ S)
    (hbound : ∀ x ∈ S, x ∈ sourceQualityDomain) (hcard : S.card ≤ N + 1) :
    ∃ cut ∈ sourceClosedCutSpace N, Set.range cut = (S : Set ℝ) := by
  classical
  have hK : 0 < S.card := Finset.card_pos.mpr ⟨0, hzero⟩
  let ordered : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let cut : Fin (N + 1) → ℝ := fun i => ordered ⟨min i.val (S.card - 1), by omega⟩
  have hcut_mono : Monotone cut := by
    intro i j hij
    apply ordered.monotone
    exact min_le_min_right (S.card - 1) hij
  have hcut_range : Set.range cut = (S : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact S.orderEmbOfFin_mem rfl _
    · intro hx
      have hx_range : x ∈ Set.range ordered := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨j, rfl⟩ := hx_range
      let i : Fin (N + 1) := ⟨j.val, j.isLt.trans_le hcard⟩
      refine ⟨i, ?_⟩
      dsimp [cut]
      congr 1
      apply Fin.ext
      change min j.val (S.card - 1) = j.val
      exact min_eq_left (by have hj := j.isLt; omega)
  have hcut_bound : ∀ i, cut i ∈ sourceQualityDomain := by
    intro i
    apply hbound
    change cut i ∈ (S : Set ℝ)
    rw [← hcut_range]
    exact ⟨i, rfl⟩
  have hcut0 : cut 0 = 0 := by
    have hz_range : (0 : ℝ) ∈ Set.range cut := by rw [hcut_range]; exact hzero
    obtain ⟨j, hj⟩ := hz_range
    exact le_antisymm (hj ▸ hcut_mono (Fin.zero_le j)) (hcut_bound 0).1
  have hcut1 : cut (Fin.last N) = 1 := by
    have ho_range : (1 : ℝ) ∈ Set.range cut := by rw [hcut_range]; exact hone
    obtain ⟨j, hj⟩ := ho_range
    exact le_antisymm (hcut_bound _).2 (hj ▸ hcut_mono (Fin.le_last j))
  exact ⟨cut, ⟨hcut_mono, hcut0, hcut1⟩, hcut_range⟩

/-- A repeated-cut source chain uses at most `N` distinct cuts out of its
`N+1` coordinates, leaving room for a genuine new cut without changing size. -/
theorem sourceClosedCutSpace_range_card_le_of_not_strict {N : ℕ}
    {cut : Fin (N + 1) → ℝ} (hcut : cut ∈ sourceClosedCutSpace N)
    (hnot : ¬ StrictMono cut) :
    (Finset.univ.image cut).card ≤ N := by
  classical
  have hcard_bound : (Finset.univ.image cut).card ≤ N + 1 := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin (N + 1)))) (f := cut)
  by_contra hcard_not
  have hcard_eq : (Finset.univ.image cut).card = (Finset.univ : Finset (Fin (N + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hinj := Finset.card_image_iff.mp hcard_eq
  apply hnot
  apply hcut.1.strictMono_of_injective
  intro i j hij
  exact hinj (Finset.mem_univ i) (Finset.mem_univ j) hij

private theorem attainment_separation_measurable {N : ℕ} (cut : Fin (N + 1) → ℝ) :
    MeasurableSet (sourcePartitionCutSeparationSet cut) := by
  unfold sourcePartitionCutSeparationSet
  simp only [setOf_exists]
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_lt measurable_snd measurable_const).inter
    (measurableSet_lt measurable_const measurable_fst)

private theorem eventually_lower_lt_iff {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {x : α} (hcont : ContinuousAt f x) {a : ℝ} (hne : f x ≠ a) :
    ∀ᶠ y in 𝓝 x, a < f y ↔ a < f x := by
  by_cases h : a < f x
  · exact (hcont.tendsto.eventually (eventually_gt_nhds h)).mono fun _ hy => iff_of_true hy h
  · have hlt : f x < a := lt_of_le_of_ne (le_of_not_gt h) hne
    exact (hcont.tendsto.eventually (eventually_lt_nhds hlt)).mono
      fun _ hy => iff_of_false (not_lt_of_ge hy.le) h

private theorem eventually_upper_lt_iff {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {x : α} (hcont : ContinuousAt f x) {a : ℝ} (hne : f x ≠ a) :
    ∀ᶠ y in 𝓝 x, f y < a ↔ f x < a := by
  by_cases h : f x < a
  · exact (hcont.tendsto.eventually (eventually_lt_nhds h)).mono fun _ hy => iff_of_true hy h
  · have hlt : a < f x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
    exact (hcont.tendsto.eventually (eventually_gt_nhds hlt)).mono
      fun _ hy => iff_of_false (not_lt_of_ge hy.le) h

/-- For a fixed cut vector, the finitely many coordinate boundary lines are
null under the actual ordered source measure. Diagonal positivity or a
globally positive open-set measure assumption is not needed. -/
theorem sourcePartitionAttainment_ae_avoid_cut_lines {N : ℕ} (cut : Fin (N + 1) → ℝ) :
    ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure, ∀ i : Fin (N + 1), q.1 ≠ cut i ∧ q.2 ≠ cut i := by
  letI : NoAtoms populationQualityMeasure := by
    unfold populationQualityMeasure
    infer_instance
  apply eventually_all.mpr
  intro i
  have hprod : ∀ᵐ q ∂(populationQualityMeasure.prod populationQualityMeasure),
      q.1 ≠ cut i ∧ q.2 ≠ cut i := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
        (measurableSet_eq_fun measurable_snd measurable_const).compl)).mpr
    filter_upwards [populationQualityMeasure.ae_ne (cut i)] with x hx
    filter_upwards [populationQualityMeasure.ae_ne (cut i)] with y hy
    exact ⟨hx, hy⟩
  exact ae_restrict_of_ae hprod

/-- The source partition value is continuous in all finite cut coordinates,
even for a merely integrable signed weight. Dominated convergence uses the
`L¹` norm of the weight and indicator stability off the proved null cut lines. -/
theorem sourceWeightedPartitionValue_continuous {N : ℕ} (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    Continuous (fun cut : Fin (N + 1) → ℝ => sourceWeightedPartitionValue N cut w) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro cut
  have hlim : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      Tendsto (fun alternative : Fin (N + 1) → ℝ =>
        (sourcePartitionCutSeparationSet alternative).indicator w q)
        (𝓝 cut) (𝓝 ((sourcePartitionCutSeparationSet cut).indicator w q)) := by
    filter_upwards [sourcePartitionAttainment_ae_avoid_cut_lines cut] with q hq
    have hcoordinate : ∀ᶠ alternative : Fin (N + 1) → ℝ in 𝓝 cut,
        ∀ i : Fin (N + 1),
          (q.2 < alternative i ∧ alternative i < q.1) ↔ (q.2 < cut i ∧ cut i < q.1) := by
      apply eventually_all.mpr
      intro i
      filter_upwards [eventually_lower_lt_iff (continuous_apply i).continuousAt (Ne.symm (hq i).2),
        eventually_upper_lt_iff (continuous_apply i).continuousAt (Ne.symm (hq i).1)] with alternative hlo hhi
      exact and_congr hlo hhi
    have heq : ∀ᶠ alternative : Fin (N + 1) → ℝ in 𝓝 cut,
        (sourcePartitionCutSeparationSet alternative).indicator w q =
          (sourcePartitionCutSeparationSet cut).indicator w q := by
      filter_upwards [hcoordinate] with alternative hcoordinate
      have hsep : q ∈ sourcePartitionCutSeparationSet alternative ↔ q ∈ sourcePartitionCutSeparationSet cut :=
        exists_congr hcoordinate
      simp only [Set.indicator, hsep]
    exact (tendsto_congr' heq).mpr tendsto_const_nhds
  have htendsto := tendsto_integral_filter_of_dominated_convergence
    (μ := lemmaC4SourceOrderedPairMeasure)
    (fun q => ‖w q‖)
    (Eventually.of_forall (fun alternative => hw.aestronglyMeasurable.indicator
      (attainment_separation_measurable alternative)))
    (Eventually.of_forall (fun alternative => Eventually.of_forall (fun q => by
      by_cases hq : q ∈ sourcePartitionCutSeparationSet alternative
      · simp [Set.indicator, hq]
      · simp [Set.indicator, hq]))) hw.norm hlim
  simpa only [integral_indicator (attainment_separation_measurable _), sourceWeightedPartitionValue] using htendsto

/-- The actual weighted separation value attains a maximum on the closed
source cut simplex. Continuity is derived above, not assumed from the source. -/
theorem sourceWeightedPartitionValue_closed_max_exists {N : ℕ} (hN : 0 < N)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    ∃ cut ∈ sourceClosedCutSpace N, ∀ alternative ∈ sourceClosedCutSpace N,
      sourceWeightedPartitionValue N alternative w ≤ sourceWeightedPartitionValue N cut w :=
  sourceClosedCutSpace_exists_max_of_continuousOn hN _
    (sourceWeightedPartitionValue_continuous w hw).continuousOn

/-- A repeated-cut design can be refined at the same fixed cell count.
Every old separating cut is preserved; a new interior cut separates a
positive-width source rectangle on which no old cut separated the qualities. -/
theorem sourceClosedCutSpace_refine_nonstrict {N : ℕ}
    {cut : Fin (N + 1) → ℝ} (hcut : cut ∈ sourceClosedCutSpace N) (hnot : ¬ StrictMono cut) :
    ∃ refined ∈ sourceClosedCutSpace N,
      sourcePartitionCutSeparationSet cut ⊆ sourcePartitionCutSeparationSet refined ∧
      ∃ a b c d : ℝ,
        a ∈ Ioo (0 : ℝ) 1 ∧ d ∈ Ioo (0 : ℝ) 1 ∧ a < b ∧ b < c ∧ c < d ∧
        Ioo c d ×ˢ Ioo a b ⊆
          sourcePartitionCutSeparationSet refined \ sourcePartitionCutSeparationSet cut := by
  classical
  let S := Finset.univ.image cut
  have hSrange : Set.range cut = (S : Set ℝ) := by simp [S]
  have hS0 : (0 : ℝ) ∈ S := by
    change (0 : ℝ) ∈ (S : Set ℝ)
    rw [← hSrange]
    exact ⟨0, hcut.2.1⟩
  have hS1 : (1 : ℝ) ∈ S := by
    change (1 : ℝ) ∈ (S : Set ℝ)
    rw [← hSrange]
    exact ⟨Fin.last N, hcut.2.2⟩
  have hSbound : ∀ x ∈ S, x ∈ sourceQualityDomain := by
    intro x hx
    change x ∈ (S : Set ℝ) at hx
    rw [← hSrange] at hx
    obtain ⟨i, rfl⟩ := hx
    exact sourceClosedCutSpace_cut_mem hcut i
  have hScard : S.card ≤ N := sourceClosedCutSpace_range_card_le_of_not_strict hcut hnot
  have hopen : IsOpen (Ioo (0 : ℝ) 1 \ (S : Set ℝ)) := isOpen_Ioo.sdiff S.finite_toSet.isClosed
  have hnonempty : (Ioo (0 : ℝ) 1 \ (S : Set ℝ)).Nonempty :=
    ((Ioo_infinite (by norm_num : (0 : ℝ) < 1)).diff S.finite_toSet).nonempty
  obtain ⟨l, u, hlu, hinterval⟩ := hopen.exists_Ioo_subset hnonempty
  let a := (5 * l + u) / 6
  let b := (2 * l + u) / 3
  let t := (l + u) / 2
  let c := (l + 2 * u) / 3
  let d := (l + 5 * u) / 6
  have hla : l < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbt : b < t := by dsimp [b, t]; linarith
  have htc : t < c := by dsimp [t, c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hdu : d < u := by dsimp [d]; linarith
  have ha : a ∈ Ioo (0 : ℝ) 1 := (hinterval ⟨hla, hab.trans (hbt.trans (htc.trans (hcd.trans hdu)))⟩).1
  have hd : d ∈ Ioo (0 : ℝ) 1 := (hinterval ⟨hla.trans (hab.trans (hbt.trans (htc.trans hcd))), hdu⟩).1
  have ht : t ∈ Ioo (0 : ℝ) 1 := (hinterval ⟨hla.trans (hab.trans hbt), htc.trans (hcd.trans hdu)⟩).1
  have hnew0 : (0 : ℝ) ∈ insert t S := Finset.mem_insert_of_mem hS0
  have hnew1 : (1 : ℝ) ∈ insert t S := Finset.mem_insert_of_mem hS1
  have hnewbound : ∀ x ∈ insert t S, x ∈ sourceQualityDomain := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨ht.1.le, ht.2.le⟩
    · exact hSbound x hx
  have hnewcard : (insert t S).card ≤ N + 1 := (Finset.card_insert_le t S).trans (Nat.add_le_add_right hScard 1)
  obtain ⟨refined, hrefined, hrange⟩ := sourceClosedCutSpace_realize_finset
    (insert t S) hnew0 hnew1 hnewbound hnewcard
  have ht_refined : t ∈ Set.range refined := by rw [hrange]; exact Finset.mem_insert_self _ _
  obtain ⟨j, hj⟩ := ht_refined
  refine ⟨refined, hrefined, ?_, a, b, c, d, ha, hd, hab, hbt.trans htc, hcd, ?_⟩
  · rintro q ⟨i, hlo, hhi⟩
    have hi_old : cut i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hi_new : cut i ∈ Set.range refined := by
      rw [hrange]
      exact Finset.mem_insert_of_mem hi_old
    obtain ⟨k, hk⟩ := hi_new
    exact ⟨k, by simpa only [hk] using hlo, by simpa only [hk] using hhi⟩
  · intro q hq
    constructor
    · exact ⟨j, by rw [hj]; exact hq.2.2.trans hbt, by rw [hj]; exact htc.trans hq.1.1⟩
    · rintro ⟨i, hlo, hhi⟩
      have hbetween : cut i ∈ Ioo l u :=
        ⟨hla.trans (hq.2.1.trans hlo), hhi.trans (hq.1.2.trans hdu)⟩
      exact (hinterval hbetween).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

private theorem attainment_ordered_pair_mem :
    ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain ∧ q.2 < q.1 := by
  have hquality : ∀ᵐ q ∂(populationQualityMeasure.prod populationQualityMeasure),
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain := by
    change ∀ᵐ q ∂((volume.restrict sourceQualityDomain).prod
      (volume.restrict sourceQualityDomain)), q ∈ sourceQualityDomain ×ˢ sourceQualityDomain
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [ae_restrict_of_ae hquality,
    ae_restrict_mem AppliedModelingLib.isOpen_strictUpperPairSet.measurableSet] with q hq hstrict
  exact ⟨hq.1, hq.2, hstrict⟩

/-- With source-integrable weight strictly positive on ordered pairs, a
repeated-cut partition is strictly improved by its concrete fixed-size
refinement. The gain is positive weighted mass on a new source rectangle. -/
theorem sourceWeightedPartitionValue_improve_nonstrict {N : ℕ}
    {cut : Fin (N + 1) → ℝ} (hcut : cut ∈ sourceClosedCutSpace N) (hnot : ¬ StrictMono cut)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ refined ∈ sourceClosedCutSpace N,
      sourceWeightedPartitionValue N cut w < sourceWeightedPartitionValue N refined w := by
  obtain ⟨refined, hrefined, hsubset, a, b, c, d, ha, hd, hab, hbc, hcd, hrectangle⟩ :=
    sourceClosedCutSpace_refine_nonstrict hcut hnot
  have hintOld := hw.indicator (attainment_separation_measurable cut)
  have hintNew := hw.indicator (attainment_separation_measurable refined)
  let gain : ℝ × ℝ → ℝ := fun q =>
    (sourcePartitionCutSeparationSet refined).indicator w q -
      (sourcePartitionCutSeparationSet cut).indicator w q
  have hgain_integrable : Integrable gain lemmaC4SourceOrderedPairMeasure := hintNew.sub hintOld
  have hgain_nonneg : ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure, 0 ≤ gain q := by
    filter_upwards [attainment_ordered_pair_mem] with q hq
    have hwq := (hpositive q hq.1 hq.2.1 hq.2.2).le
    by_cases hold : q ∈ sourcePartitionCutSeparationSet cut
    · simp [gain, Set.indicator, hold, hsubset hold]
    · by_cases hnew : q ∈ sourcePartitionCutSeparationSet refined
      · simpa [gain, Set.indicator, hold, hnew] using hwq
      · simp [gain, Set.indicator, hold, hnew]
  have hrectangle_nonzero := lemmaC4_source_rectangle_measure_ne_zero ha hd hab hbc hcd
  have hrectangle_pos : 0 < lemmaC4SourceOrderedPairMeasure (Ioo c d ×ˢ Ioo a b) :=
    lt_of_le_of_ne (zero_le _) (Ne.symm hrectangle_nonzero)
  have hsupp : Ioo c d ×ˢ Ioo a b ⊆ Function.support gain := by
    intro q hq
    have hqHi : q.1 ∈ sourceQualityDomain := by
      constructor <;> linarith [ha.1, hd.2, hq.1.1, hq.1.2]
    have hqLo : q.2 ∈ sourceQualityDomain := by
      constructor <;> linarith [ha.1, hd.2, hq.2.1, hq.2.2]
    have horder : q.2 < q.1 := hq.2.2.trans (hbc.trans hq.1.1)
    have hrect := hrectangle hq
    change gain q ≠ 0
    simpa only [gain, Set.indicator, if_pos hrect.1, if_neg hrect.2, sub_zero] using
      (ne_of_gt (hpositive q hqHi hqLo horder))
  have hgain_pos : 0 < ∫ q, gain q ∂lemmaC4SourceOrderedPairMeasure :=
    (integral_pos_iff_support_of_nonneg_ae hgain_nonneg hgain_integrable).mpr
      (hrectangle_pos.trans_le (measure_mono hsupp))
  change 0 < ∫ q, (sourcePartitionCutSeparationSet refined).indicator w q -
    (sourcePartitionCutSeparationSet cut).indicator w q ∂lemmaC4SourceOrderedPairMeasure at hgain_pos
  rw [integral_sub hintNew hintOld,
    integral_indicator (attainment_separation_measurable refined),
    integral_indicator (attainment_separation_measurable cut)] at hgain_pos
  exact ⟨refined, hrefined, sub_pos.mp hgain_pos⟩

/-- The sole one-cell partition has value zero: its only source cuts are
the two endpoints, which separate no realized quality pair. -/
theorem sourceWeightedPartitionValue_one_cell_eq_zero
    (cut : Fin (1 + 1) → ℝ) (hcut : cut ∈ sourceClosedCutSpace 1) (w : ℝ × ℝ → ℝ) :
    sourceWeightedPartitionValue 1 cut w = 0 := by
  classical
  have heq : (sourcePartitionCutSeparationSet cut).indicator w =ᵐ[lemmaC4SourceOrderedPairMeasure]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [attainment_ordered_pair_mem] with q hq
    have hnot : q ∉ sourcePartitionCutSeparationSet cut := by
      rintro ⟨i, hlo, hhi⟩
      fin_cases i
      · change q.2 < cut 0 at hlo
        rw [hcut.2.1] at hlo
        exact not_lt_of_ge hq.2.1.1 hlo
      · have hlast : cut (1 : Fin 2) = 1 := hcut.2.2
        change cut (1 : Fin 2) < q.1 at hhi
        rw [hlast] at hhi
        exact not_lt_of_ge hq.1.2 hhi
    simp [Set.indicator, hnot]
  rw [sourceWeightedPartitionValue, ← integral_indicator (attainment_separation_measurable cut),
    integral_congr_ae heq, integral_zero]

/-- The source's actual weighted primary partition value has an attained
strict positive-length maximizer for every positive finite cell count.
Continuity, an optimizer, and strict cut feasibility are all derived here
from the source-integrable strictly positive off-diagonal weight. The
maximizer even dominates every weak cut vector on the closed simplex. -/
theorem sourceWeightedPartitionValue_strict_max_exists {N : ℕ} (hN : 0 < N)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin (N + 1) → ℝ,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last N) = 1 ∧
        ∀ alternative ∈ sourceClosedCutSpace N,
          sourceWeightedPartitionValue N alternative w ≤ sourceWeightedPartitionValue N cut w := by
  by_cases hN1 : N = 1
  · subst N
    have hmem := sourceUniformPartitionCut_mem (by norm_num : 0 < (1 : ℕ))
    refine ⟨sourceUniformPartitionCut 1, sourceUniformPartitionCut_strict (by norm_num),
      hmem.2.1, hmem.2.2, ?_⟩
    intro alternative halternative
    rw [sourceWeightedPartitionValue_one_cell_eq_zero alternative halternative,
      sourceWeightedPartitionValue_one_cell_eq_zero _ hmem]
  · obtain ⟨cut, hcut, hmax⟩ := sourceWeightedPartitionValue_closed_max_exists hN w hw
    have hstrict : StrictMono cut := by
      by_contra hnot
      obtain ⟨refined, hrefined, himprove⟩ := sourceWeightedPartitionValue_improve_nonstrict
        hcut hnot w hw hpositive
      exact not_lt_of_ge (hmax refined hrefined) himprove
    exact ⟨cut, hstrict, hcut.2.1, hcut.2.2, hmax⟩

end

end GJ19OptimalBinaryRatingSystems

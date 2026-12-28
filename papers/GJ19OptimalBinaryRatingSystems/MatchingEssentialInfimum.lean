import GJ19OptimalBinaryRatingSystems.SourceDefinitions
import AppliedModelingLib.Foundations.Probability.IntegralLargeDeviations
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Essential matching rates on monotone source cells

For a nondecreasing matching function, the essential matching rate on a
nondegenerate cell is the infimum on its open interior.  Every neighborhood
of this infimum contains an initial open interval of positive length.
The point infimum on a lower-closed cell instead includes the left endpoint;
the two values agree precisely when there is no right jump at that endpoint.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set Filter AppliedModelingLib.Probability
open scoped ENNReal Topology

/-- The matching rate seen by Lebesgue mass in the interior of a source cell. -/
def matchingCellEssentialRate (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (g '' Ioo a b)

/-- Monotonicity on a lower-closed cell supplies the lower bound for its interior. -/
theorem matchingCell_open_image_bddBelow {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ico a b)) :
    BddBelow (g '' Ioo a b) := by
  refine ⟨g a, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact hmono ⟨le_rfl, hab⟩ ⟨hx.1.le, hx.2⟩ hx.1.le

/-- Every strict near-infimum level contains an initial interval inside the cell. -/
theorem matchingCellEssentialRate_near_interval {g : ℝ → ℝ} {a b ε : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ioo a b))
    (hε : 0 < ε) :
    ∃ c ∈ Ioo a b, ∀ x ∈ Ioo a c, g x < matchingCellEssentialRate g a b + ε := by
  have hne : (g '' Ioo a b).Nonempty := (nonempty_Ioo.mpr hab).image g
  obtain ⟨v, hv, hnear⟩ := exists_lt_of_csInf_lt hne
    (show sInf (g '' Ioo a b) < matchingCellEssentialRate g a b + ε by
      unfold matchingCellEssentialRate
      linarith)
  rcases hv with ⟨c, hc, rfl⟩
  refine ⟨c, hc, ?_⟩
  intro x hx
  exact (hmono ⟨hx.1, hx.2.trans hc.2⟩ hc hx.2.le).trans_lt hnear

/-- The initial near-minimum interval has positive restricted Lebesgue measure. -/
theorem matchingCellEssentialRate_near_interval_positive {g : ℝ → ℝ} {a b ε : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ioo a b)) (hε : 0 < ε) :
    ∃ c ∈ Ioo a b,
      0 < (volume.restrict (Ioo a b)).real (Ioo a c) ∧
        ∀ x ∈ Ioo a c, g x < matchingCellEssentialRate g a b + ε := by
  obtain ⟨c, hc, hnear⟩ := matchingCellEssentialRate_near_interval hab hmono hε
  refine ⟨c, hc, ?_, hnear⟩
  rw [Measure.real, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo_right hc.2.le), Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc.1.le)]
  exact sub_pos.mpr hc.1

/-- Interior monotonicity and a lower bound identify the Lebesgue essential infimum. -/
theorem matchingCell_hasAEEssentialInfimum_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ioo a b))
    (hbounded : BddBelow (g '' Ioo a b)) :
    HasAEEssentialInfimum (volume.restrict (Ioo a b)) g
      (matchingCellEssentialRate g a b) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact csInf_le hbounded (mem_image_of_mem g hx)
  · intro ε hε
    obtain ⟨c, hc, hpos, hnear⟩ :=
      matchingCellEssentialRate_near_interval_positive hab hmono hε
    exact ⟨Ioo a c, measurableSet_Ioo, hpos, fun x hx => (hnear x hx).le⟩

/-- Including the null lower endpoint does not change the essential infimum. -/
theorem matchingCell_hasAEEssentialInfimum_Ico {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ico a b)) :
    HasAEEssentialInfimum (volume.restrict (Ico a b)) g
      (matchingCellEssentialRate g a b) := by
  rw [← restrict_Ioo_eq_restrict_Ico]
  exact matchingCell_hasAEEssentialInfimum_Ioo hab
    (hmono.mono Ioo_subset_Ico_self) (matchingCell_open_image_bddBelow hab hmono)

/-- Including both null endpoints gives the same essential cell rate. -/
theorem matchingCell_hasAEEssentialInfimum_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Icc a b)) :
    HasAEEssentialInfimum (volume.restrict (Icc a b)) g
      (matchingCellEssentialRate g a b) := by
  rw [← restrict_Ico_eq_restrict_Icc]
  exact matchingCell_hasAEEssentialInfimum_Ico hab (hmono.mono Ico_subset_Icc_self)

/-- The positive-neighborhood essential-infimum interface equals the real `essInf`. -/
theorem matchingCell_essInf_eq_of_hasAEEssentialInfimum
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} {r : ℝ}
    (hess : HasAEEssentialInfimum μ g r) : essInf g μ = r := by
  have hfreq : ∀ ε > 0, ∃ᵐ x ∂μ, g x ≤ r + ε := by
    intro ε hε
    obtain ⟨s, _hs, hpos, hnear⟩ := hess.2 ε hε
    apply frequently_ae_iff.mpr
    exact ne_of_gt ((ENNReal.toReal_pos_iff.mp hpos).1.trans_le
      (measure_mono hnear))
  have hbounded : IsBoundedUnder (· ≥ ·) (ae μ) g := ⟨r, hess.1⟩
  have hcobounded : IsCoboundedUnder (· ≥ ·) (ae μ) g :=
    IsCoboundedUnder.of_frequently_le (hfreq 1 (by norm_num))
  change liminf g (ae μ) = r
  refine le_antisymm ?_ (le_liminf_of_le hcobounded hess.1)
  by_contra! hlt
  have hε : 0 < (liminf g (ae μ) - r) / 2 := by linarith
  have hupper := liminf_le_of_frequently_le (hfreq _ hε) hbounded
  linarith

/-- The real Lebesgue essential infimum on the half-open cell is the open-cell infimum. -/
theorem matchingCell_essInf_Ico {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ico a b)) :
    essInf g (volume.restrict (Ico a b)) = sInf (g '' Ioo a b) :=
  matchingCell_essInf_eq_of_hasAEEssentialInfimum
    (matchingCell_hasAEEssentialInfimum_Ico hab hmono)

/-- The real Lebesgue essential infimum is unchanged by either cell endpoint. -/
theorem matchingCell_essInf_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Icc a b)) :
    essInf g (volume.restrict (Icc a b)) = sInf (g '' Ioo a b) :=
  matchingCell_essInf_eq_of_hasAEEssentialInfimum
    (matchingCell_hasAEEssentialInfimum_Icc hab hmono)

/-- The point infimum on the literal half-open cell is attained at its left cutpoint. -/
theorem matchingCell_ordinary_infimum_Ico {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ico a b)) :
    sInf (g '' Ico a b) = g a := by
  have hmem : g a ∈ g '' Ico a b := mem_image_of_mem g ⟨le_rfl, hab⟩
  have hlower : ∀ y ∈ g '' Ico a b, g a ≤ y := by
    rintro y ⟨x, hx, rfl⟩
    exact hmono ⟨le_rfl, hab⟩ hx hx.1
  exact le_antisymm (csInf_le ⟨g a, hlower⟩ hmem) (le_csInf ⟨g a, hmem⟩ hlower)

/-- The point infimum on a closed cell is also the left-endpoint value. -/
theorem matchingCell_ordinary_infimum_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Icc a b)) :
    sInf (g '' Icc a b) = g a := by
  have hmem : g a ∈ g '' Icc a b := mem_image_of_mem g ⟨le_rfl, hab.le⟩
  have hlower : ∀ y ∈ g '' Icc a b, g a ≤ y := by
    rintro y ⟨x, hx, rfl⟩
    exact hmono ⟨le_rfl, hab.le⟩ hx hx.1
  exact le_antisymm (csInf_le ⟨g a, hlower⟩ hmem) (le_csInf ⟨g a, hmem⟩ hlower)

/-- The essential cell rate is the actual right limit of the matching function. -/
theorem matchingCellEssentialRate_right_limit {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ico a b)) :
    Tendsto g (𝓝[>] a) (𝓝 (matchingCellEssentialRate g a b)) := by
  exact MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hab)
    (hmono.mono Ioo_subset_Ico_self) (matchingCell_open_image_bddBelow hab hmono)

/-- Equality with the left-endpoint value is exactly the absence of a right jump. -/
theorem matchingCellEssentialRate_eq_left_iff_right_continuous {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ico a b)) :
    matchingCellEssentialRate g a b = g a ↔ ContinuousWithinAt g (Ioi a) a := by
  constructor
  · intro h
    change Tendsto g (𝓝[>] a) (𝓝 (g a))
    rw [← h]
    exact matchingCellEssentialRate_right_limit hab hmono
  · intro h
    exact tendsto_nhds_unique (matchingCellEssentialRate_right_limit hab hmono) h

/-- The ordinary and essential half-open infima agree precisely at right-continuous cutpoints. -/
theorem matchingCell_ordinary_eq_essential_iff_right_continuous {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ico a b)) :
    sInf (g '' Ico a b) = matchingCellEssentialRate g a b ↔
      ContinuousWithinAt g (Ioi a) a := by
  rw [matchingCell_ordinary_infimum_Ico hab hmono, eq_comm]
  exact matchingCellEssentialRate_eq_left_iff_right_continuous hab hmono

/-- Continuity within the source cell implies equality of its two infima. -/
theorem matchingCell_ordinary_eq_essential_of_cell_continuous {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hmono : MonotoneOn g (Ico a b))
    (hcont : ContinuousWithinAt g (Ico a b) a) :
    sInf (g '' Ico a b) = matchingCellEssentialRate g a b := by
  apply (matchingCell_ordinary_eq_essential_iff_right_continuous hab hmono).mpr
  have hright : ContinuousWithinAt g (Ioo a b) a := hcont.mono Ioo_subset_Ico_self
  simpa only [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hab] using hright

/-- Source-domain monotonicity is sufficient on every nondegenerate contained cell. -/
theorem sourceMatchingCell_hasAEEssentialInfimum {g : ℝ → ℝ} {a b : ℝ}
    (hg : SourceMatchingFunction g) (hab : a < b)
    (hcell : Icc a b ⊆ sourceQualityDomain) :
    HasAEEssentialInfimum (volume.restrict (Ico a b)) g
      (matchingCellEssentialRate g a b) :=
  matchingCell_hasAEEssentialInfimum_Ico hab
    (hg.1.mono (Ico_subset_Icc_self.trans hcell))

/-- Source-domain right-continuity is exactly the ordinary/essential infimum equality. -/
theorem sourceMatchingCell_ordinary_eq_essential_iff_right_continuous
    {g : ℝ → ℝ} {a b : ℝ} (hg : SourceMatchingFunction g) (hab : a < b)
    (hcell : Icc a b ⊆ sourceQualityDomain) :
    sInf (g '' Ico a b) = matchingCellEssentialRate g a b ↔
      ContinuousWithinAt g (sourceQualityDomain ∩ Ioi a) a := by
  have hmono := hg.1.mono (Ico_subset_Icc_self.trans hcell)
  rw [matchingCell_ordinary_eq_essential_iff_right_continuous hab hmono]
  constructor
  · intro h
    exact h.mono inter_subset_right
  · intro h
    have hsub : Ioo a b ⊆ sourceQualityDomain ∩ Ioi a := by
      intro x hx
      exact ⟨hcell ⟨hx.1.le, hx.2.le⟩, hx.1⟩
    have hright := h.mono hsub
    simpa only [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hab] using hright

/-- The essential cell rate inherits the source's strict positive lower bound and upper bound `1`. -/
theorem sourceMatchingCell_essential_rate_bounds {g : ℝ → ℝ} {a b : ℝ}
    (hg : SourceMatchingFunction g) (hab : a < b)
    (hcell : Icc a b ⊆ sourceQualityDomain) :
    ∃ r : ℝ, 0 < r ∧ r < matchingCellEssentialRate g a b ∧
      matchingCellEssentialRate g a b ≤ 1 := by
  have hmono := hg.1.mono (Ico_subset_Icc_self.trans hcell)
  obtain ⟨r, hr, hrlower⟩ := hg.2.2
  have hleft : g a ≤ matchingCellEssentialRate g a b := by
    apply le_csInf ((nonempty_Ioo.mpr hab).image g)
    rintro y ⟨x, hx, rfl⟩
    exact hmono ⟨le_rfl, hab⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
  refine ⟨r, hr, (hrlower a (hcell ⟨le_rfl, hab.le⟩)).trans_le hleft, ?_⟩
  exact (csInf_le (matchingCell_open_image_bddBelow hab hmono)
    (mem_image_of_mem g hx)).trans (hg.2.1 x (hcell ⟨hx.1.le, hx.2.le⟩))

/-- A positive measurable weight has a uniform positive lower bound on some positive-mass subset. -/
theorem matchingCell_positive_weight_subset
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} {w : α → ℝ}
    (hs : MeasurableSet s) (hfinite : μ s ≠ ⊤) (hpos : 0 < μ.real s)
    (hw : IntegrableOn w s μ) (hpositive : ∀ᵐ x ∂μ.restrict s, 0 < w x) :
    ∃ t : Set α, ∃ c : ℝ,
      MeasurableSet t ∧ t ⊆ s ∧ 0 < μ.real t ∧ 0 < c ∧
        ∀ᵐ x ∂μ.restrict t, c ≤ w x := by
  let ν := μ.restrict s
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfinite
  let v := hw.aestronglyMeasurable.mk w
  have hv : Measurable v := hw.aestronglyMeasurable.measurable_mk
  let U : ℕ → Set α := fun n => s ∩ {x | ((n + 1 : ℕ) : ℝ)⁻¹ ≤ v x}
  have hUmeas : ∀ n, MeasurableSet (U n) := fun n =>
    hs.inter (measurableSet_le measurable_const hv)
  have hUsubset : ∀ n, U n ⊆ s := fun _ _ hx => hx.1
  have hcover : ∀ᵐ x ∂ν, x ∈ ⋃ n, U n := by
    filter_upwards [hpositive, ae_restrict_mem hs, hw.aestronglyMeasurable.ae_eq_mk]
      with x hxpos hxs heq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hxpos
    apply mem_iUnion.mpr
    refine ⟨n, hxs, ?_⟩
    change ((n + 1 : ℕ) : ℝ)⁻¹ ≤ v x
    change w x = v x at heq
    rw [← heq]
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using hn.le
  have hcovereq : (⋃ n, U n) =ᵐ[ν] univ := by
    filter_upwards [hcover] with x hx
    exact propext ⟨fun _ => mem_univ x, fun _ => hx⟩
  have hmeasure : 0 < ν (⋃ n, U n) := by
    rw [measure_congr hcovereq]
    simpa only [ν, Measure.restrict_apply_univ] using
      (ENNReal.toReal_pos_iff.mp hpos).1
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null (ne_of_gt hmeasure)
  refine ⟨U n, ((n + 1 : ℕ) : ℝ)⁻¹, hUmeas n, hUsubset n, ?_, ?_, ?_⟩
  · have hposν : 0 < ν.real (U n) :=
      ENNReal.toReal_pos (ne_of_gt hn) (measure_ne_top ν (U n))
    simpa only [Measure.real, ν, Measure.restrict_apply (hUmeas n),
      inter_eq_left.mpr (hUsubset n)] using hposν
  · positivity
  · have heq : w =ᵐ[ν.restrict (U n)] v :=
      ae_restrict_of_ae hw.aestronglyMeasurable.ae_eq_mk
    rw [show ν.restrict (U n) = μ.restrict (U n) from
      Measure.restrict_restrict_of_subset (hUsubset n)] at heq
    filter_upwards [heq, ae_restrict_mem (hUmeas n)] with x hx hxs
    rw [hx]
    exact hxs.2

/-- A continuous transform of the two matching rates is near its endpoint value on an open rectangle. -/
theorem matchingCell_pair_near_rectangle
    {g : ℝ → ℝ} {a b c d ε : ℝ} {F : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hlo : MonotoneOn g (Ico a b)) (hhi : MonotoneOn g (Ico c d))
    (hF : ContinuousAt F (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d))
    (hε : 0 < ε) :
    ∃ u ∈ Ioo a b, ∃ v ∈ Ioo c d,
      0 < (volume.prod volume).real (Ioo a u ×ˢ Ioo c v) ∧
        ∀ q ∈ Ioo a u ×ˢ Ioo c v,
          q.1 < q.2 ∧
            F (g q.1, g q.2) <
              F (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d) + ε := by
  obtain ⟨δ, hδ, hFnear⟩ := Metric.continuousAt_iff.mp hF ε hε
  obtain ⟨u, hu, hlu⟩ := matchingCellEssentialRate_near_interval hab
    (hlo.mono Ioo_subset_Ico_self) hδ
  obtain ⟨v, hv, hhv⟩ := matchingCellEssentialRate_near_interval hcd
    (hhi.mono Ioo_subset_Ico_self) hδ
  refine ⟨u, hu, v, hv, ?_, ?_⟩
  · rw [measureReal_prod_prod, Real.volume_real_Ioo_of_le hu.1.le,
      Real.volume_real_Ioo_of_le hv.1.le]
    exact mul_pos (sub_pos.mpr hu.1) (sub_pos.mpr hv.1)
  · intro q hq
    have hloq : q.1 ∈ Ioo a b := ⟨hq.1.1, hq.1.2.trans hu.2⟩
    have hhiq : q.2 ∈ Ioo c d := ⟨hq.2.1, hq.2.2.trans hv.2⟩
    have hlowlo : matchingCellEssentialRate g a b ≤ g q.1 :=
      csInf_le (matchingCell_open_image_bddBelow hab hlo) (mem_image_of_mem g hloq)
    have hlowhi : matchingCellEssentialRate g c d ≤ g q.2 :=
      csInf_le (matchingCell_open_image_bddBelow hcd hhi) (mem_image_of_mem g hhiq)
    have hdistlo : dist (g q.1) (matchingCellEssentialRate g a b) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlowlo)]
      linarith [hlu q.1 hq.1]
    have hdisthi : dist (g q.2) (matchingCellEssentialRate g c d) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlowhi)]
      linarith [hhv q.2 hq.2]
    have hdist : dist (g q.1, g q.2)
        (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d) < δ := by
      simpa only [Prod.dist_eq, max_lt_iff] using And.intro hdistlo hdisthi
    refine ⟨(hloq.2.trans_le hsep).trans hhiq.1, ?_⟩
    have hvalue := hFnear hdist
    rw [Real.dist_eq] at hvalue
    linarith [(abs_sub_lt_iff.mp hvalue).1]

/-- A continuous coordinatewise monotone transform has the transformed essential matching rate. -/
theorem matchingCell_pair_hasAEEssentialInfimum
    {g : ℝ → ℝ} {a b c d : ℝ} {F : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hlo : MonotoneOn g (Ico a b)) (hhi : MonotoneOn g (Ico c d))
    (hF : ContinuousAt F (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d))
    (hFmono : MonotoneOn F
      (Ici (matchingCellEssentialRate g a b) ×ˢ Ici (matchingCellEssentialRate g c d))) :
    HasAEEssentialInfimum
      ((volume.prod volume).restrict (Ioo a b ×ˢ Ioo c d))
      (fun q => F (g q.1, g q.2))
      (F (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    have hloq : matchingCellEssentialRate g a b ≤ g q.1 :=
      csInf_le (matchingCell_open_image_bddBelow hab hlo) (mem_image_of_mem g hq.1)
    have hhiq : matchingCellEssentialRate g c d ≤ g q.2 :=
      csInf_le (matchingCell_open_image_bddBelow hcd hhi) (mem_image_of_mem g hq.2)
    have hbase : (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d) ∈
        Ici (matchingCellEssentialRate g a b) ×ˢ Ici (matchingCellEssentialRate g c d) := by
      simp
    have hvalue : (g q.1, g q.2) ∈
        Ici (matchingCellEssentialRate g a b) ×ˢ Ici (matchingCellEssentialRate g c d) :=
      ⟨hloq, hhiq⟩
    exact hFmono hbase hvalue ⟨hloq, hhiq⟩
  · intro ε hε
    obtain ⟨u, hu, v, hv, hpos, hnear⟩ :=
      matchingCell_pair_near_rectangle hab hcd hsep hlo hhi hF hε
    have hsubset : Ioo a u ×ˢ Ioo c v ⊆ Ioo a b ×ˢ Ioo c d :=
      prod_mono (Ioo_subset_Ioo_right hu.2.le) (Ioo_subset_Ioo_right hv.2.le)
    refine ⟨Ioo a u ×ˢ Ioo c v, measurableSet_Ioo.prod measurableSet_Ioo, ?_, ?_⟩
    · simpa only [Measure.real,
        Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo),
        inter_eq_left.mpr hsubset] using hpos
    · intro q hq
      exact (hnear q hq).2.le

/-- Off-diagonal positive integrable source weights supply weighted near-minimizers on ordered cells. -/
theorem matchingCell_pair_positive_weight_near
    {g : ℝ → ℝ} {a b c d : ℝ} {F : ℝ × ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hlo : MonotoneOn g (Ico a b)) (hhi : MonotoneOn g (Ico c d))
    (hF : ContinuousAt F (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d))
    (hw : IntegrableOn w (Ioo a b ×ˢ Ioo c d) (volume.prod volume))
    (hpositive : ∀ q ∈ Ioo a b ×ˢ Ioo c d, q.1 < q.2 → 0 < w q) :
    HasPositiveWeightNearAEEssentialInfimum
      ((volume.prod volume).restrict (Ioo a b ×ˢ Ioo c d)) w
      (fun q => F (g q.1, g q.2))
      (F (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d)) := by
  intro ε hε
  obtain ⟨u, hu, v, hv, hpos, hnear⟩ :=
    matchingCell_pair_near_rectangle hab hcd hsep hlo hhi hF hε
  let S := Ioo a u ×ˢ Ioo c v
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hsubset : S ⊆ Ioo a b ×ˢ Ioo c d :=
    prod_mono (Ioo_subset_Ioo_right hu.2.le) (Ioo_subset_Ioo_right hv.2.le)
  have hfinite : (volume.prod volume) S ≠ ⊤ := by
    dsimp [S]
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    finiteness
  have hwS : IntegrableOn w S (volume.prod volume) := hw.mono_set hsubset
  have hpositiveS : ∀ᵐ q ∂(volume.prod volume).restrict S, 0 < w q :=
    ae_restrict_of_forall_mem hS fun q hq =>
      hpositive q (hsubset hq) (hnear q hq).1
  obtain ⟨T, C, hT, hTS, hTpos, hC, hbound⟩ :=
    matchingCell_positive_weight_subset hS hfinite hpos hwS hpositiveS
  have hTD : T ⊆ Ioo a b ×ˢ Ioo c d := hTS.trans hsubset
  refine ⟨T, C, ?_, hC, ?_⟩
  · simpa only [Measure.real, Measure.restrict_apply hT,
      inter_eq_left.mpr hTD] using hTpos
  · rw [Measure.restrict_restrict_of_subset hTD]
    filter_upwards [hbound, ae_restrict_mem hT] with q hwq hq
    exact ⟨hwq, (hnear q (hTS hq)).2.le⟩

/-- Removing the null boundaries of either source cell leaves its product measure unchanged. -/
theorem matchingCell_pair_restrict_open_eq_half_open (a b c d : ℝ) :
    (volume.prod volume).restrict (Ioo a b ×ˢ Ioo c d) =
      (volume.prod volume).restrict (Ico a b ×ˢ Ico c d) :=
  Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Ico Ioo_ae_eq_Ico)

private theorem matchingCell_linearRate_regular (A B rLo rHi : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ContinuousAt (fun r : ℝ × ℝ => A * r.1 + B * r.2) (rLo, rHi) ∧
      MonotoneOn (fun r : ℝ × ℝ => A * r.1 + B * r.2) (Ici rLo ×ˢ Ici rHi) := by
  refine ⟨by fun_prop, ?_⟩
  intro x _hx y _hy hxy
  exact add_le_add (mul_le_mul_of_nonneg_left hxy.1 hA)
    (mul_le_mul_of_nonneg_left hxy.2 hB)

/-- Nonnegative linear pair rates include the deterministic-endpoint Bernoulli rate forms. -/
theorem matchingCell_pair_linearRate_hasAEEssentialInfimum
    {g : ℝ → ℝ} {a b c d A B : ℝ}
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hlo : MonotoneOn g (Ico a b)) (hhi : MonotoneOn g (Ico c d))
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    HasAEEssentialInfimum
      ((volume.prod volume).restrict (Ico a b ×ˢ Ico c d))
      (fun q => A * g q.1 + B * g q.2)
      (A * matchingCellEssentialRate g a b + B * matchingCellEssentialRate g c d) := by
  rw [← matchingCell_pair_restrict_open_eq_half_open]
  have hregular := matchingCell_linearRate_regular A B
    (matchingCellEssentialRate g a b) (matchingCellEssentialRate g c d) hA hB
  exact matchingCell_pair_hasAEEssentialInfimum hab hcd hsep hlo hhi hregular.1 hregular.2

/-- Positive off-diagonal weights also give near-minimum sets for the linear endpoint-rate forms. -/
theorem matchingCell_pair_linearRate_positive_weight_near
    {g : ℝ → ℝ} {a b c d A B : ℝ} {w : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hlo : MonotoneOn g (Ico a b)) (hhi : MonotoneOn g (Ico c d))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : IntegrableOn w (Ico a b ×ˢ Ico c d) (volume.prod volume))
    (hpositive : ∀ q ∈ Ico a b ×ˢ Ico c d, q.1 < q.2 → 0 < w q) :
    HasPositiveWeightNearAEEssentialInfimum
      ((volume.prod volume).restrict (Ico a b ×ˢ Ico c d)) w
      (fun q => A * g q.1 + B * g q.2)
      (A * matchingCellEssentialRate g a b + B * matchingCellEssentialRate g c d) := by
  rw [← matchingCell_pair_restrict_open_eq_half_open]
  have hregular := matchingCell_linearRate_regular A B
    (matchingCellEssentialRate g a b) (matchingCellEssentialRate g c d) hA hB
  have hsubset : Ioo a b ×ˢ Ioo c d ⊆ Ico a b ×ˢ Ico c d :=
    prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self
  exact matchingCell_pair_positive_weight_near hab hcd hsep hlo hhi hregular.1
    (hw.mono_set hsubset) (fun q hq hlt => hpositive q (hsubset hq) hlt)

private theorem matchingCell_source_closedBernoulliRate_regular
    {g : ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g) (hab : a < b) (hcd : c < d)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hpLo0 : 0 < pLo) (hpLo1 : pLo < 1) (hpHi0 : 0 < pHi) (hpHi1 : pHi < 1) :
    ContinuousAt (fun r : ℝ × ℝ => weightedBernoulliClosedThresholdRate r.2 r.1 pHi pLo)
      (matchingCellEssentialRate g a b, matchingCellEssentialRate g c d) ∧
      MonotoneOn (fun r : ℝ × ℝ => weightedBernoulliClosedThresholdRate r.2 r.1 pHi pLo)
        (Ici (matchingCellEssentialRate g a b) ×ˢ Ici (matchingCellEssentialRate g c d)) := by
  obtain ⟨rLo, hrLo, hrLoR, _⟩ := sourceMatchingCell_essential_rate_bounds hg hab hcellLo
  obtain ⟨rHi, hrHi, hrHiR, _⟩ := sourceMatchingCell_essential_rate_bounds hg hcd hcellHi
  have hRlo : 0 < matchingCellEssentialRate g a b := hrLo.trans hrLoR
  have hRhi : 0 < matchingCellEssentialRate g c d := hrHi.trans hrHiR
  refine ⟨?_, ?_⟩
  · exact weightedBernoulliClosedThresholdRate_continuousAt hRhi hRlo
      hpHi0 hpHi1 hpLo0 hpLo1 continuous_snd.continuousAt continuous_fst.continuousAt
      continuousAt_const continuousAt_const
  · intro x hx y hy hxy
    exact weightedBernoulliClosedThresholdRate_le_of_weights_le
      (hRhi.trans_le hx.2) (hRlo.trans_le hx.1)
      (hRhi.trans_le hy.2) (hRlo.trans_le hy.1) hxy.2 hxy.1
      hpHi0 hpHi1 hpLo0 hpLo1

/-- The actual closed Bernoulli rate transform has the two essential cell matching rates. -/
theorem sourceMatchingCell_pair_closedBernoulliRate_hasAEEssentialInfimum
    {g : ℝ → ℝ} {a b c d pLo pHi : ℝ}
    (hg : SourceMatchingFunction g) (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hpLo0 : 0 < pLo) (hpLo1 : pLo < 1) (hpHi0 : 0 < pHi) (hpHi1 : pHi < 1) :
    HasAEEssentialInfimum
      ((volume.prod volume).restrict (Ico a b ×ˢ Ico c d))
      (fun q => weightedBernoulliClosedThresholdRate (g q.2) (g q.1) pHi pLo)
      (weightedBernoulliClosedThresholdRate
        (matchingCellEssentialRate g c d) (matchingCellEssentialRate g a b) pHi pLo) := by
  rw [← matchingCell_pair_restrict_open_eq_half_open]
  have hregular := matchingCell_source_closedBernoulliRate_regular hg hab hcd
    hcellLo hcellHi hpLo0 hpLo1 hpHi0 hpHi1
  exact matchingCell_pair_hasAEEssentialInfimum hab hcd hsep
    (hg.1.mono (Ico_subset_Icc_self.trans hcellLo))
    (hg.1.mono (Ico_subset_Icc_self.trans hcellHi)) hregular.1 hregular.2

/-- Positive off-diagonal integrable weights provide the near-infimum sets for interior-bin Bernoulli rates. -/
theorem sourceMatchingCell_pair_closedBernoulliRate_positive_weight_near
    {g : ℝ → ℝ} {a b c d pLo pHi : ℝ} {w : ℝ × ℝ → ℝ}
    (hg : SourceMatchingFunction g) (hab : a < b) (hcd : c < d) (hsep : b ≤ c)
    (hcellLo : Icc a b ⊆ sourceQualityDomain) (hcellHi : Icc c d ⊆ sourceQualityDomain)
    (hpLo0 : 0 < pLo) (hpLo1 : pLo < 1) (hpHi0 : 0 < pHi) (hpHi1 : pHi < 1)
    (hw : IntegrableOn w (Ico a b ×ˢ Ico c d) (volume.prod volume))
    (hpositive : ∀ q ∈ Ico a b ×ˢ Ico c d, q.1 < q.2 → 0 < w q) :
    HasPositiveWeightNearAEEssentialInfimum
      ((volume.prod volume).restrict (Ico a b ×ˢ Ico c d)) w
      (fun q => weightedBernoulliClosedThresholdRate (g q.2) (g q.1) pHi pLo)
      (weightedBernoulliClosedThresholdRate
        (matchingCellEssentialRate g c d) (matchingCellEssentialRate g a b) pHi pLo) := by
  rw [← matchingCell_pair_restrict_open_eq_half_open]
  have hregular := matchingCell_source_closedBernoulliRate_regular hg hab hcd
    hcellLo hcellHi hpLo0 hpLo1 hpHi0 hpHi1
  have hsubset : Ioo a b ×ˢ Ioo c d ⊆ Ico a b ×ˢ Ico c d :=
    prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self
  exact matchingCell_pair_positive_weight_near hab hcd hsep
    (hg.1.mono (Ico_subset_Icc_self.trans hcellLo))
    (hg.1.mono (Ico_subset_Icc_self.trans hcellHi)) hregular.1 (hw.mono_set hsubset)
    (fun q hq hlt => hpositive q (hsubset hq) hlt)

end
end GJ19OptimalBinaryRatingSystems

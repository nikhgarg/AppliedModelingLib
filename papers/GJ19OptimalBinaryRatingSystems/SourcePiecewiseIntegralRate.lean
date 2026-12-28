import GJ19OptimalBinaryRatingSystems.VariableMatchingCellRates
import GJ19OptimalBinaryRatingSystems.SourceObjectiveRateBridge
import GJ19OptimalBinaryRatingSystems.FiniteSourcePartition
import GJ19OptimalBinaryRatingSystems.EssentialAdjacentRates
import AppliedModelingLib.Foundations.Probability.FiniteMeasurablePartition
import Mathlib.Order.Interval.Set.Union

/-!
# Actual source integrals for proper finite rating partitions

Finite strictly ordered cuts and levels describe the primitive step design.
Its cross-bin source integral decomposes almost everywhere into ordered cell
rectangles, each carrying its actual Bernoulli floor law.  The cell matching
rates used below are essential infima; no continuity at cutpoints is imposed.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set Filter AppliedModelingLib AppliedModelingLib.Probability
open scoped ENNReal Topology BigOperators Classical

/-- A proper finite source step design, specified only on its open quality cells. -/
structure SourceProperFiniteCells (N : ℕ) (β : ℝ → ℝ) where
  cut : Fin (N + 1) → ℝ
  cut_strict : StrictMono cut
  cut_zero : cut 0 = 0
  cut_last : cut (Fin.last N) = 1
  level : Fin N → ℝ
  level_strict : StrictMono level
  level_bounds : ∀ i, 0 ≤ level i ∧ level i ≤ 1
  beta_cell : ∀ i θ, θ ∈ Ioo (cut i.castSucc) (cut i.succ) → β θ = level i

/-- The canonical ordered source measure is ordinary product volume on the realized triangle. -/
theorem sourcePiecewiseOrderedMeasure_eq_volume :
    lemmaC4SourceOrderedPairMeasure =
      (volume.prod volume).restrict
        (strictUpperPairSet ∩ (sourceQualityDomain ×ˢ sourceQualityDomain)) := by
  change ((volume.restrict sourceQualityDomain).prod (volume.restrict sourceQualityDomain)).restrict
      strictUpperPairSet = _
  rw [Measure.prod_restrict, Measure.restrict_restrict isOpen_strictUpperPairSet.measurableSet]

private theorem sourcePiecewiseRawKernel_measurable
    (β g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (n : ℕ) :
    Measurable (variableMatchingSourceComplementKernel β g hβ n) := by
  exact realBinaryRatingLDPModel_twoSampleFloorPkComplementErrorProb_measurable
    (lemmaC4QualityExtension β) (lemmaC4QualityExtension g)
    (fun θ => (lemmaC4QualityExtension_probability_bounds β hβ θ).1)
    (fun θ => (lemmaC4QualityExtension_probability_bounds β hβ θ).2)
    (lemmaC4QualityExtension_monotone β hβmono).measurable
    (lemmaC4QualityExtension_monotone g hg.1).measurable n

namespace SourceProperFiniteCells

variable {N : ℕ} {β : ℝ → ℝ} (S : SourceProperFiniteCells N β)

/-- The open source cell of one finite level. -/
def cell (i : Fin N) : Set ℝ := Ioo (S.cut i.castSucc) (S.cut i.succ)

theorem cell_length_pos (i : Fin N) : S.cut i.castSucc < S.cut i.succ :=
  S.cut_strict (by simp)

theorem cut_mem (i : Fin (N + 1)) : S.cut i ∈ sourceQualityDomain := by
  constructor
  · rw [← S.cut_zero]
    exact S.cut_strict.monotone (Fin.zero_le i)
  · rw [← S.cut_last]
    exact S.cut_strict.monotone (Fin.le_last i)

theorem closed_cell_subset_source (i : Fin N) :
    Icc (S.cut i.castSucc) (S.cut i.succ) ⊆ sourceQualityDomain := by
  intro θ hθ
  exact ⟨(S.cut_mem i.castSucc).1.trans hθ.1, hθ.2.trans (S.cut_mem i.succ).2⟩

theorem cell_subset_source (i : Fin N) : S.cell i ⊆ sourceQualityDomain :=
  Ioo_subset_Icc_self.trans (S.closed_cell_subset_source i)

theorem cut_separation {i j : Fin N} (hij : i < j) : S.cut i.succ ≤ S.cut j.castSucc := by
  apply S.cut_strict.monotone
  change i.val + 1 ≤ j.val
  exact Nat.succ_le_of_lt hij

theorem cell_ordered {i j : Fin N} (hij : i < j) {x y : ℝ}
    (hx : x ∈ S.cell i) (hy : y ∈ S.cell j) : x < y :=
  (hx.2.trans_le (S.cut_separation hij)).trans hy.1

theorem cell_index_monotone {i j : Fin N} {x y : ℝ}
    (hx : x ∈ S.cell i) (hy : y ∈ S.cell j) (hxy : x ≤ y) : i ≤ j := by
  by_contra! hji
  exact not_lt_of_ge hxy (S.cell_ordered hji hy hx)

theorem cell_index_unique {i j : Fin N} {x : ℝ}
    (hi : x ∈ S.cell i) (hj : x ∈ S.cell j) : i = j :=
  le_antisymm (S.cell_index_monotone hi hj le_rfl) (S.cell_index_monotone hj hi le_rfl)

private def cutNat (n : ℕ) : ℝ := S.cut ⟨min n N, by omega⟩

private theorem cutNat_eq (n : ℕ) (hn : n ≤ N) : S.cutNat n = S.cut ⟨n, by omega⟩ := by
  simp only [cutNat, min_eq_left hn]

/-- Every interior quality off the finite cutpoint set lies in an open source cell. -/
theorem exists_cell_of_not_cut {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ i : Fin (N + 1), θ ≠ S.cut i) : ∃ i : Fin N, θ ∈ S.cell i := by
  have hcover : θ ∈ ⋃ i ∈ Finset.range N, Ioc (S.cutNat i) (S.cutNat (i + 1)) := by
    apply Ioc_subset_biUnion_Ioc N S.cutNat
    have hzero : S.cutNat 0 = 0 := by rw [S.cutNat_eq 0 (Nat.zero_le N)]; exact S.cut_zero
    have hlast : S.cutNat N = 1 := by rw [S.cutNat_eq N le_rfl]; exact S.cut_last
    rw [hzero, hlast]
    exact ⟨hθ.1, hθ.2.le⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hcover
  obtain ⟨hirange, hcell⟩ := mem_iUnion.mp hi
  have hiN : i < N := Finset.mem_range.mp hirange
  let j : Fin N := ⟨i, hiN⟩
  have hcuts : S.cutNat i = S.cut j.castSucc ∧ S.cutNat (i + 1) = S.cut j.succ := by
    constructor
    · exact S.cutNat_eq i hiN.le
    · exact S.cutNat_eq (i + 1) (Nat.succ_le_of_lt hiN)
  refine ⟨j, hcuts.1 ▸ hcell.1, ?_⟩
  have hupper : θ ≤ S.cut j.succ := hcuts.2 ▸ hcell.2
  exact lt_of_le_of_ne hupper (hne j.succ)

/-- Strictly ordered cell pairs, listed high quality first. -/
def OrderedPair (_S : SourceProperFiniteCells N β) := {p : Fin N × Fin N // p.2 < p.1}

instance : Fintype S.OrderedPair := inferInstanceAs (Fintype {p : Fin N × Fin N // p.2 < p.1})

/-- The actual open comparison rectangle of an ordered pair. -/
def rectangle (p : S.OrderedPair) : Set (ℝ × ℝ) := S.cell p.val.1 ×ˢ S.cell p.val.2

/-- Ordered open rectangles form a finite measurable partition of their union. -/
def openPairPartition : FiniteMeasurableSetPartition
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) S.OrderedPair where
  support := ⋃ p : S.OrderedPair, S.rectangle p
  pieceSet := S.rectangle
  measurable_piece := fun _ => measurableSet_Ioo.prod measurableSet_Ioo
  pairwiseDisjoint := by
    intro p q hpq
    apply disjoint_left.mpr
    intro x hp hq
    apply hpq
    apply Subtype.ext
    exact Prod.ext (S.cell_index_unique hp.1 hq.1) (S.cell_index_unique hp.2 hq.2)
  cover := rfl

/-- All proper cell-pair rectangles lie in the ordered realized source domain. -/
theorem rectangle_subset_ordered (p : S.OrderedPair) :
    S.rectangle p ⊆ strictUpperPairSet ∩ (sourceQualityDomain ×ˢ sourceQualityDomain) := by
  intro q hq
  exact ⟨S.cell_ordered p.property hq.2 hq.1,
    S.cell_subset_source p.val.1 hq.1, S.cell_subset_source p.val.2 hq.2⟩

private theorem boundary_free_ae : ∀ᵐ θ ∂volume, ∀ i : Fin (N + 1), θ ≠ S.cut i := by
  rw [ae_all_iff]
  intro i
  exact volume.ae_ne (S.cut i)

private theorem boundary_free_pair_ae :
    ∀ᵐ q : ℝ × ℝ ∂volume.prod volume,
      (∀ i : Fin (N + 1), q.1 ≠ S.cut i) ∧ (∀ i : Fin (N + 1), q.2 ≠ S.cut i) := by
  have hmeas : MeasurableSet {θ : ℝ | ∀ i : Fin (N + 1), θ ≠ S.cut i} := by
    rw [show {θ : ℝ | ∀ i : Fin (N + 1), θ ≠ S.cut i} =
      ⋂ i : Fin (N + 1), {θ : ℝ | θ ≠ S.cut i} by ext θ; simp]
    exact MeasurableSet.iInter fun i => (measurableSet_singleton (S.cut i)).compl
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (hmeas.prod hmeas)).mpr
  filter_upwards [S.boundary_free_ae] with x hx
  filter_upwards [S.boundary_free_ae] with y hy
  exact ⟨hx, hy⟩

/-- The canonical cross-bin source domain is the ordered rectangle union modulo cutpoint lines. -/
theorem cross_domain_ae_eq_partition_support :
    ({q : ℝ × ℝ | lemmaC4QualityExtension β q.1 ≠ lemmaC4QualityExtension β q.2} ∩
      (strictUpperPairSet ∩ (sourceQualityDomain ×ˢ sourceQualityDomain)) : Set (ℝ × ℝ)) =ᵐ[volume.prod volume]
        S.openPairPartition.support := by
  filter_upwards [S.boundary_free_pair_ae] with q hq
  apply propext
  constructor
  · rintro ⟨hneq, horder, hsource⟩
    have hhi : q.1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hsource.1.1 (by simpa [S.cut_zero] using (hq.1 0).symm),
        lt_of_le_of_ne hsource.1.2 (by simpa [S.cut_last] using hq.1 (Fin.last N))⟩
    have hlo : q.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hsource.2.1 (by simpa [S.cut_zero] using (hq.2 0).symm),
        lt_of_le_of_ne hsource.2.2 (by simpa [S.cut_last] using hq.2 (Fin.last N))⟩
    obtain ⟨i, hi⟩ := S.exists_cell_of_not_cut hlo hq.2
    obtain ⟨j, hj⟩ := S.exists_cell_of_not_cut hhi hq.1
    have hij_le : i ≤ j := S.cell_index_monotone hi hj horder.le
    have hij_ne : i ≠ j := by
      intro heq
      apply hneq
      rw [lemmaC4QualityExtension_eq β hsource.1, lemmaC4QualityExtension_eq β hsource.2,
        S.beta_cell j q.1 hj, S.beta_cell i q.2 hi, heq]
    have hij : i < j := lt_of_le_of_ne hij_le hij_ne
    exact mem_iUnion.mpr ⟨⟨(j, i), hij⟩, hj, hi⟩
  · intro hmem
    obtain ⟨p, hp⟩ := mem_iUnion.mp hmem
    have hsource := S.rectangle_subset_ordered p hp
    refine ⟨?_, hsource⟩
    change lemmaC4QualityExtension β q.1 ≠ lemmaC4QualityExtension β q.2
    rw [lemmaC4QualityExtension_eq β hsource.2.1, lemmaC4QualityExtension_eq β hsource.2.2,
      S.beta_cell p.val.1 q.1 hp.1, S.beta_cell p.val.2 q.2 hp.2]
    exact (S.level_strict p.property).ne'

/-- Source weight integrability restricts to every realized ordered rectangle. -/
theorem weight_integrableOn_rectangle {w : ℝ × ℝ → ℝ}
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure) (p : S.OrderedPair) :
    IntegrableOn w (S.rectangle p) (volume.prod volume) := by
  have hsource : IntegrableOn w
      (strictUpperPairSet ∩ (sourceQualityDomain ×ˢ sourceQualityDomain)) (volume.prod volume) := by
    change Integrable w ((volume.prod volume).restrict _)
    rw [← sourcePiecewiseOrderedMeasure_eq_volume]
    exact hw
  exact hsource.mono_set (S.rectangle_subset_ordered p)

/-- One component is the actual weighted source floor error on its quality rectangle. -/
def pairError (g : ℝ → ℝ)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (w : ℝ × ℝ → ℝ) (p : S.OrderedPair) (n : ℕ) : ℝ :=
  ∫ q in S.rectangle p, w q * variableMatchingSourceComplementKernel β g hβ n q
    ∂(volume.prod volume)

/-- The matching rate belonging to positive Lebesgue mass of one source cell. -/
def essentialRate (g : ℝ → ℝ) (i : Fin N) : ℝ :=
  matchingCellEssentialRate g (S.cut i.castSucc) (S.cut i.succ)

/-- The finite closed Bernoulli rate associated with one ordered cell pair. -/
def pairRate (g : ℝ → ℝ) (p : S.OrderedPair) : ℝ :=
  weightedBernoulliClosedThresholdRate (S.essentialRate g p.val.1)
    (S.essentialRate g p.val.2) (S.level p.val.1) (S.level p.val.2)

/-- Exclude only the perfectly separated deterministic `0/1` pair. -/
def NonperfectPair := {p : S.OrderedPair // S.level p.val.1 < 1 ∨ 0 < S.level p.val.2}

instance : Fintype S.NonperfectPair := inferInstanceAs
  (Fintype {p : S.OrderedPair // S.level p.val.1 < 1 ∨ 0 < S.level p.val.2})

/-- The full canonical C.4 source integral, not an assumed rectangle sum, decomposes into these cells. -/
theorem source_error_eq_sum_pairError
    (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure) (n : ℕ) :
    (∫ q, w q * lemmaC4SourceCrossErrorKernel β g hβ n q ∂lemmaC4SourceOrderedPairMeasure) =
      ∑ p : S.OrderedPair, S.pairError g hβ w p n := by
  let different : Set (ℝ × ℝ) :=
    {q | lemmaC4QualityExtension β q.1 ≠ lemmaC4QualityExtension β q.2}
  have hβmeas := (lemmaC4QualityExtension_monotone β hβmono).measurable
  have hdifferent : MeasurableSet different :=
    (measurableSet_eq_fun (hβmeas.comp measurable_fst) (hβmeas.comp measurable_snd)).compl
  have hkernel : (fun q => w q * lemmaC4SourceCrossErrorKernel β g hβ n q) =
      different.indicator (fun q => w q * variableMatchingSourceComplementKernel β g hβ n q) := by
    funext q
    by_cases heq : lemmaC4QualityExtension β q.1 = lemmaC4QualityExtension β q.2
    · simp [different, indicator, heq, lemmaC4SourceCrossErrorKernel]
    · simp [different, indicator, heq, lemmaC4SourceCrossErrorKernel,
        variableMatchingSourceComplementKernel]
  have hInt : ∀ p : S.OrderedPair, IntegrableOn
      (fun q => w q * variableMatchingSourceComplementKernel β g hβ n q)
      (S.rectangle p) (volume.prod volume) := by
    intro p
    exact integrable_weight_mul_kernel_of_integrable_weight_of_ae_kernel_between_zero_const
      ((volume.prod volume).restrict (S.rectangle p)) (S.weight_integrableOn_rectangle hw p)
      (fun k => (sourcePiecewiseRawKernel_measurable β g hβmono hβ hg k).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun q =>
        And.intro (twoSampleFloorPkComplementErrorProb_nonneg _ _ _ _ _)
          (twoSampleFloorPkComplementErrorProb_le_two _ _ _ _ _)) n
  rw [sourcePiecewiseOrderedMeasure_eq_volume, hkernel, setIntegral_indicator hdifferent]
  rw [inter_comm (strictUpperPairSet ∩ (sourceQualityDomain ×ˢ sourceQualityDomain)) different]
  rw [Measure.restrict_congr_set S.cross_domain_ae_eq_partition_support]
  exact S.openPairPartition.setIntegral_eq_sum_componentIntegral _ hInt

/-- A nonperfect rectangle's actual source error has its essential matching-rate certificate. -/
def pairError_exponentialRateCertificate
    (g : ℝ → ℝ)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (p : S.NonperfectPair) :
    ExponentialRateCertificate (S.pairError g hβ w p.val) (S.pairRate g p.val) := by
  apply variableMatchingSourceCellComplementIntegral_exponentialRateCertificate
    hg hβ (S.cell_length_pos p.val.val.2) (S.cell_length_pos p.val.val.1)
    (S.cut_separation p.val.property)
    (S.closed_cell_subset_source p.val.val.2) (S.closed_cell_subset_source p.val.val.1)
    (S.beta_cell p.val.val.2) (S.beta_cell p.val.val.1)
    (S.level_bounds p.val.val.2).1 (S.level_bounds p.val.val.1).2
    (S.level_strict p.val.property) p.property (S.weight_integrableOn_rectangle hw p.val)
  intro q hq horder
  exact hpositive q (S.cell_subset_source p.val.val.1 hq.1)
    (S.cell_subset_source p.val.val.2 hq.2) horder

/-- The only excluded deterministic pair has eventually zero actual component error. -/
theorem pairError_eventually_zero_of_perfect
    (g : ℝ → ℝ)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (p : S.OrderedPair) (hperfect : ¬ (S.level p.val.1 < 1 ∨ 0 < S.level p.val.2)) :
    ∀ᶠ n in atTop, S.pairError g hβ w p n = 0 := by
  have hhi : S.level p.val.1 = 1 :=
    le_antisymm (S.level_bounds p.val.1).2 (not_lt.mp (hperfect ∘ Or.inl))
  have hlo : S.level p.val.2 = 0 :=
    le_antisymm (not_lt.mp (hperfect ∘ Or.inr)) (S.level_bounds p.val.2).1
  have hβlo : ∀ θ ∈ S.cell p.val.2, β θ = 0 := by
    intro θ hθ
    rw [S.beta_cell p.val.2 θ hθ, hlo]
  have hβhi : ∀ θ ∈ S.cell p.val.1, β θ = 1 := by
    intro θ hθ
    rw [S.beta_cell p.val.1 θ hθ, hhi]
  have hrate := variableMatchingSourceCellComplementIntegral_perfect_infinite_rate
    (w := w) hg hβ (S.closed_cell_subset_source p.val.2) (S.closed_cell_subset_source p.val.1)
    hβlo hβhi
  cases hrate with
  | infinite hzero => exact hzero

theorem essentialRate_pos (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (i : Fin N) :
    0 < S.essentialRate g i := by
  obtain ⟨r, hr, hrR, _⟩ := sourceMatchingCell_essential_rate_bounds hg
    (S.cell_length_pos i) (S.closed_cell_subset_source i)
  exact hr.trans hrR

/-- Essential matching rates inherit source monotonicity across the finite cells. -/
theorem essentialRate_mono (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    Monotone (S.essentialRate g) := by
  intro i j hij
  by_cases heq : i = j
  · subst j
    exact le_rfl
  have hijLt : i < j := lt_of_le_of_ne hij heq
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr (S.cell_length_pos i)
  have hmonoI := hg.1.mono (Ico_subset_Icc_self.trans (S.closed_cell_subset_source i))
  have hboundI := matchingCell_open_image_bddBelow (S.cell_length_pos i) hmonoI
  have hInfLe : S.essentialRate g i ≤ g x := csInf_le hboundI (mem_image_of_mem g hx)
  apply le_csInf ((nonempty_Ioo.mpr (S.cell_length_pos j)).image g)
  rintro y ⟨θ, hθ, rfl⟩
  exact hInfLe.trans (hg.1 (S.cell_subset_source i hx) (S.cell_subset_source j hθ)
    (S.cell_ordered hijLt hx hθ).le)

/-- Every nonperfect strictly ordered cell pair has a strictly positive finite rate. -/
theorem pairRate_pos (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (p : S.NonperfectPair) :
    0 < S.pairRate g p.val := by
  have hlo0 := (S.level_bounds p.val.val.2).1
  have hhi1 := (S.level_bounds p.val.val.1).2
  have horder := S.level_strict p.val.property
  have hgHi := S.essentialRate_pos g hg p.val.val.1
  have hgLo := S.essentialRate_pos g hg p.val.val.2
  unfold pairRate
  by_cases hlo : S.level p.val.val.2 = 0
  · have hhiLt : S.level p.val.val.1 < 1 :=
      p.property.resolve_right (by simp [hlo])
    rw [hlo, weightedBernoulliClosedThresholdRate_low_zero hgHi hgLo hhiLt]
    have hhiPos : 0 < S.level p.val.val.1 := by simpa [hlo] using horder
    exact mul_pos hgHi (neg_pos.mpr (Real.log_neg (sub_pos.mpr hhiLt) (by linarith)))
  · have hloPos : 0 < S.level p.val.val.2 := lt_of_le_of_ne hlo0 (Ne.symm hlo)
    by_cases hhi : S.level p.val.val.1 = 1
    · rw [hhi, weightedBernoulliClosedThresholdRate_high_one hgHi hgLo hloPos]
      have hloLt : S.level p.val.val.2 < 1 := by simpa [hhi] using horder
      exact mul_pos hgLo (neg_pos.mpr (Real.log_neg hloPos hloLt))
    · exact weightedBernoulliClosedThresholdRate_pos_of_lt hgHi hgLo hloPos horder
        (lt_of_le_of_ne hhi1 hhi)

/-- Any nonperfect finite pair supplies a positive exact rate for the full canonical source error.
The exponent is the minimum over all nonperfect cell pairs; perfect pairs are erased only
after proving that their actual floor errors vanish uniformly. -/
theorem source_error_hasExponentialRate_of_nonperfectPair
    (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (witness : S.NonperfectPair) :
    ∃ pMin : S.NonperfectPair,
      (∀ p : S.NonperfectPair, S.pairRate g pMin.val ≤ S.pairRate g p.val) ∧
        0 < S.pairRate g pMin.val ∧
          HasExponentialRate
            (fun n => ∫ q, w q * lemmaC4SourceCrossErrorKernel β g hβ n q
              ∂lemmaC4SourceOrderedPairMeasure) (S.pairRate g pMin.val) := by
  letI : Nonempty S.NonperfectPair := ⟨witness⟩
  obtain ⟨pMin, hmin⟩ := Finite.exists_min (fun p : S.NonperfectPair => S.pairRate g p.val)
  have hsum : HasExponentialRate (fun n => ∑ p : S.OrderedPair, S.pairError g hβ w p n)
      (S.pairRate g pMin.val) := by
    have hnative := finite_weighted_sum_hasExponentialRate_of_min_component_cert_or_eventually_zero
      (p := S.pairError g hβ w) (weight := fun _ : S.OrderedPair => (1 : ℝ))
      (fun _ => by norm_num) pMin.val (by norm_num)
      (S.pairError_exponentialRateCertificate g hβ hg w hw hpositive pMin)
    apply HasExponentialRate.congr_of_forall (fun n => by simp only [one_mul])
      (hnative ?_)
    intro p
    by_cases hp : S.level p.val.1 < 1 ∨ 0 < S.level p.val.2
    · exact Or.inl ⟨S.pairRate g p, hmin ⟨p, hp⟩,
        S.pairError_exponentialRateCertificate g hβ hg w hw hpositive ⟨p, hp⟩⟩
    · exact Or.inr (S.pairError_eventually_zero_of_perfect g hβ hg w p hp)
  refine ⟨pMin, hmin, S.pairRate_pos g hg pMin, ?_⟩
  exact HasExponentialRate.congr_of_forall
    (fun n => (S.source_error_eq_sum_pairError g hβmono hβ hg w hw n).symm) hsum

/-- Three or more strictly ordered effective levels necessarily contain a nonperfect pair. -/
theorem nonperfectPair_nonempty_of_three_le (hN : 3 ≤ N) : Nonempty S.NonperfectPair := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 < i1 := by change (0 : ℕ) < 1; omega
  have h12 : i1 < i2 := by change (1 : ℕ) < 2; omega
  exact ⟨⟨⟨(i1, i0), h01⟩, Or.inl ((S.level_strict h12).trans_le (S.level_bounds i2).2)⟩⟩

/-- The actual population objective gap has the same positive minimum cell-pair rate. -/
theorem sourcePopulation_gap_hasExponentialRate_of_nonperfectPair
    (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (witness : S.NonperfectPair) :
    ∃ pMin : S.NonperfectPair,
      (∀ p : S.NonperfectPair, S.pairRate g pMin.val ≤ S.pairRate g p.val) ∧
        0 < S.pairRate g pMin.val ∧
          HasExponentialRate
            (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
              sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                (fun θ => g θ.val) w n) (S.pairRate g pMin.val) := by
  obtain ⟨pMin, hmin, hpos, hrate⟩ := S.source_error_hasExponentialRate_of_nonperfectPair
    g hβmono hβ hg w hw hpositive witness
  refine ⟨pMin, hmin, hpos, ?_⟩
  exact HasExponentialRate.congr_of_forall
    (fun n => (sourcePopulationCrossBin_gap_eq_C4_source_error β g hβmono hβ hg w hw n).symm) hrate

/-- No pair witness or rate certificate is required for a proper design with at least three levels. -/
theorem sourcePopulation_gap_hasExponentialRate_of_three_le
    (hN : 3 ≤ N) (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ pMin : S.NonperfectPair,
      (∀ p : S.NonperfectPair, S.pairRate g pMin.val ≤ S.pairRate g p.val) ∧
        0 < S.pairRate g pMin.val ∧
          HasExponentialRate
            (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
              sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                (fun θ => g θ.val) w n) (S.pairRate g pMin.val) := by
  obtain ⟨witness⟩ := S.nonperfectPair_nonempty_of_three_le hN
  exact S.sourcePopulation_gap_hasExponentialRate_of_nonperfectPair
    g hβmono hβ hg w hw hpositive witness

/-- If all ordered pairs are perfect, every actual rectangle error vanishes,
so the canonical source error has infinite extended rate. This includes
the empty ordered-pair family of a constant one-cell design. -/
theorem source_error_infinite_rate_of_no_nonperfectPair
    (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hperfect : ∀ p : S.OrderedPair, ¬ (S.level p.val.1 < 1 ∨ 0 < S.level p.val.2)) :
    HasExtendedExponentialRate
      (fun n => ∫ q, w q * lemmaC4SourceCrossErrorKernel β g hβ n q
        ∂lemmaC4SourceOrderedPairMeasure) ⊤ := by
  apply HasExtendedExponentialRate.infinite
  have hzero : ∀ᶠ n in atTop, ∀ p : S.OrderedPair, S.pairError g hβ w p n = 0 :=
    eventually_all.mpr fun p => S.pairError_eventually_zero_of_perfect g hβ hg w p (hperfect p)
  filter_upwards [hzero] with n hn
  rw [S.source_error_eq_sum_pairError g hβmono hβ hg w hw n]
  simp only [hn, Finset.sum_const_zero]

/-- Every proper finite source design has a positive extended error rate:
the minimum nonperfect rate if such a pair exists, and infinity otherwise. -/
theorem source_error_positive_extended_rate
    (S : SourceProperFiniteCells N β)
    (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ r : WithTop ℝ, (0 : WithTop ℝ) < r ∧
      HasExtendedExponentialRate
        (fun n => ∫ q, w q * lemmaC4SourceCrossErrorKernel β g hβ n q
          ∂lemmaC4SourceOrderedPairMeasure) r := by
  by_cases hpair : Nonempty S.NonperfectPair
  · obtain ⟨pMin, _hmin, hpos, hrate⟩ := S.source_error_hasExponentialRate_of_nonperfectPair
      g hβmono hβ hg w hw hpositive (Classical.choice hpair)
    refine ⟨S.pairRate g pMin.val, ?_, HasExtendedExponentialRate.finite hrate⟩
    exact_mod_cast hpos
  · refine ⟨⊤, WithTop.coe_lt_top 0, ?_⟩
    apply S.source_error_infinite_rate_of_no_nonperfectPair g hβmono hβ hg w hw
    intro p hp
    exact hpair ⟨⟨p, hp⟩⟩

/-- The actual source population objective, with the same beta, g and weight,
inherits the derived positive extended rate of the canonical error integral. -/
theorem sourcePopulation_gap_positive_extended_rate
    (S : SourceProperFiniteCells N β)
    (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ r : WithTop ℝ, (0 : WithTop ℝ) < r ∧
      HasExtendedExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n) r := by
  obtain ⟨r, hr, hrate⟩ := S.source_error_positive_extended_rate g hβmono hβ hg w hw hpositive
  refine ⟨r, hr, ?_⟩
  cases hrate with
  | finite h =>
      exact HasExtendedExponentialRate.finite (HasExponentialRate.congr_of_forall
        (fun n => (sourcePopulationCrossBin_gap_eq_C4_source_error β g hβmono hβ hg w hw n).symm) h)
  | infinite hzero =>
      apply HasExtendedExponentialRate.infinite
      filter_upwards [hzero] with n hn
      rw [sourcePopulationCrossBin_gap_eq_C4_source_error β g hβmono hβ hg w hw n]
      exact hn

/-- Actual nonperfect pairs correspond to the retained nontrivial endpoint components,
when the source design itself has the printed endpoint levels. -/
def nonperfectPairToEndpointComponent {m : ℕ}
    (S : SourceProperFiniteCells (m + 2) β) (hlevel : BinaryEndpointLevelVector S.level)
    (p : S.NonperfectPair) : theorem31OrderedNontrivialPairComponent m := by
  refine ⟨(p.val.val.2, p.val.val.1), Nat.succ_le_of_lt p.val.property, ?_⟩
  by_contra! hends
  have hloIndex : p.val.val.2 = firstLevelIndex := Fin.ext hends.1
  have hhiIndex : p.val.val.1 = lastLevelIndex := Fin.ext hends.2
  have hloLevel : S.level p.val.val.2 = 0 := by rw [hloIndex]; exact hlevel.1
  have hhiLevel : S.level p.val.val.1 = 1 := by rw [hhiIndex]; exact hlevel.2.1
  have hp := p.property
  simp only [hloLevel, hhiLevel, lt_self_iff_false, or_self] at hp

/-- Every retained endpoint component is an actual nonperfect source cell pair. -/
def endpointComponentToNonperfectPair {m : ℕ}
    (S : SourceProperFiniteCells (m + 2) β) (hlevel : BinaryEndpointLevelVector S.level)
    (p : theorem31OrderedNontrivialPairComponent m) : S.NonperfectPair := by
  refine ⟨⟨(p.val.2, p.val.1), Nat.lt_of_succ_le p.property.1⟩, ?_⟩
  rcases p.property.2 with hlo | hhi
  · exact Or.inr (BinaryEndpointLevelVector_pos_of_not_first hlevel p.val.1 hlo)
  · exact Or.inl (BinaryEndpointLevelVector_lt_one_of_not_last hlevel p.val.2 hhi)

/-- The minimum actually selected by the integrated source law is the retained
closed nonperfect-pair minimum, with the exact essential coefficient vector. -/
theorem minimum_pairRate_eq_endpointNormalized_minimum {m : ℕ}
    (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (hlevel : BinaryEndpointLevelVector S.level) (g : ℝ → ℝ)
    (pMin : S.NonperfectPair)
    (hmin : ∀ p : S.NonperfectPair, S.pairRate g pMin.val ≤ S.pairRate g p.val) :
    S.pairRate g pMin.val =
      endpointNormalizedNonperfectClosedRateMinimum hm S.level (sourceEssentialCellCoefficients S.cut g) := by
  letI : Nonempty (theorem31OrderedNontrivialPairComponent m) :=
    ⟨theorem31OrderedAdjacentPiece hm firstAdjacentIndex⟩
  let R := fun p : theorem31OrderedNontrivialPairComponent m =>
    weightedBernoulliClosedThresholdRate
      (sourceEssentialCellCoefficients S.cut g p.val.2)
      (sourceEssentialCellCoefficients S.cut g p.val.1) (S.level p.val.2) (S.level p.val.1)
  change S.pairRate g pMin.val = finiteMin R
  apply le_antisymm
  · apply le_finiteMin
    intro p
    exact hmin (S.endpointComponentToNonperfectPair hlevel p)
  · exact finiteMin_le R (S.nonperfectPairToEndpointComponent hlevel pMin)

/-- Under actual endpoint normalization, the gap of the actual variable-matching
source objective has the adjacent formula evaluated at essential cell coefficients.
No finite-horizon replacement of varying matching by cell constants is performed. -/
theorem source_endpointNormalized_population_gap_adjacent_rate {m : ℕ}
    (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (hlevel : BinaryEndpointLevelVector S.level)
    (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    0 < binaryEndpointAwareAdjacentRateObjective S.level (sourceEssentialCellCoefficients S.cut g) ∧
      HasExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n)
        (binaryEndpointAwareAdjacentRateObjective S.level (sourceEssentialCellCoefficients S.cut g)) := by
  obtain ⟨pMin, hmin, hpos, hrate⟩ := S.sourcePopulation_gap_hasExponentialRate_of_three_le
    (by omega) g hβmono hβ hg w hw hpositive
  have heq := S.minimum_pairRate_eq_endpointNormalized_minimum hm hlevel g pMin hmin
  rw [sourceEssential_nonperfect_closedRate_minimum_eq_adjacent hm
    S.cut S.cut_strict S.cut_zero S.cut_last g hg S.level hlevel] at heq
  rw [heq] at hpos hrate
  exact ⟨hpos, hrate⟩

/-- The no-nonperfect-pair regime also gives infinity for the gap of the same actual objective. -/
theorem sourcePopulation_gap_infinite_rate_of_no_nonperfectPair
    (g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hperfect : ∀ p : S.OrderedPair, ¬ (S.level p.val.1 < 1 ∨ 0 < S.level p.val.2)) :
    HasExtendedExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun θ => g θ.val) w n) ⊤ := by
  have hrate := S.source_error_infinite_rate_of_no_nonperfectPair g hβmono hβ hg w hw hperfect
  cases hrate with
  | infinite hzero =>
      apply HasExtendedExponentialRate.infinite
      filter_upwards [hzero] with n hn
      rw [sourcePopulationCrossBin_gap_eq_C4_source_error β g hβmono hβ hg w hw n]
      exact hn

end SourceProperFiniteCells

/-- The independently constructed finite-range source partition supplies every
primitive field of the proper finite-cell assembly, including its actual beta identity. -/
def FiniteSourcePartitionData.toSourceProperFiniteCells {β : ℝ → ℝ}
    (P : FiniteSourcePartitionData β)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1) :
    SourceProperFiniteCells P.M β where
  cut := P.cut
  cut_strict := P.cut_strict
  cut_zero := P.cut_zero
  cut_last := P.cut_one
  level := P.level
  level_strict := P.level_strict
  level_bounds := P.level_probability_bounds hβ
  beta_cell := P.openCell_eq

/-- Primitive finite-range monotone beta, variable source-monotone matching,
and positive integrable source weights yield a positive extended rate for the
gap of the actual source population objective. No finite partition or rate
certificate is supplied by the caller. -/
theorem finite_sourcePopulation_gap_positive_extended_rate
    (β g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ r : WithTop ℝ, (0 : WithTop ℝ) < r ∧
      HasExtendedExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n) r := by
  let P := finiteSourcePartition β hβmono hfinite
  exact (P.toSourceProperFiniteCells hβ).sourcePopulation_gap_positive_extended_rate
    g hβmono hβ hg w hw hpositive

/-- A one-effective-level source design has zero cross-bin gap, hence infinite extended rate. -/
theorem sourcePopulation_gap_infinite_rate_of_one_cell
    {β : ℝ → ℝ} (S : SourceProperFiniteCells 1 β) (g : ℝ → ℝ)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    HasExtendedExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun θ => g θ.val) w n) ⊤ := by
  apply S.sourcePopulation_gap_infinite_rate_of_no_nonperfectPair g hβmono hβ hg w hw
  intro p _hp
  have hhi := p.val.1.isLt
  have hlo := p.val.2.isLt
  have hord : p.val.2.val < p.val.1.val := p.property
  omega

/-- Two effective deterministic endpoint levels have a uniformly eventually zero actual gap. -/
theorem sourcePopulation_gap_infinite_rate_of_two_perfect_cells
    {β : ℝ → ℝ} (S : SourceProperFiniteCells 2 β)
    (hzero : S.level 0 = 0) (hone : S.level 1 = 1) (g : ℝ → ℝ)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    HasExtendedExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun θ => g θ.val) w n) ⊤ := by
  apply S.sourcePopulation_gap_infinite_rate_of_no_nonperfectPair g hβmono hβ hg w hw
  intro p hp
  have hhi := p.val.1.isLt
  have hlo := p.val.2.isLt
  have hord : p.val.2.val < p.val.1.val := p.property
  have hloIndex : p.val.2 = 0 := Fin.ext (by omega)
  have hhiIndex : p.val.1 = 1 := Fin.ext (by omega)
  simp only [hloIndex, hhiIndex, hzero, hone, lt_self_iff_false, or_self] at hp

/-- Finite range is exactly the positive extended-rate regime of the actual
source population gap. The reverse direction uses the native nonfinite
same-law zero-rate certificate, including its eventual positivity. -/
theorem sourcePopulation_gap_positive_extended_rate_iff_finite_range
    (β g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    (∃ r : WithTop ℝ, (0 : WithTop ℝ) < r ∧
      HasExtendedExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n) r) ↔ lemmaC4FiniteRangeOnIoo β 0 1 := by
  constructor
  · rintro ⟨r, hr, hrate⟩
    by_contra hnotfinite
    have C := lemmaC4_nonfinite_sourcePopulation_objective_gap_zero_rate_certificate
      β g hβmono hβ hg w hw hpositive hnotfinite
    cases hrate with
    | finite h =>
        have heq := C.has_rate.unique h
        rw [← heq] at hr
        exact (lt_irrefl (0 : WithTop ℝ)) hr
    | infinite hzero =>
        obtain ⟨n, hpos, hnzero⟩ := (C.eventually_pos.and hzero).exists
        rw [hnzero] at hpos
        exact (lt_irrefl (0 : ℝ)) hpos
  · intro hfinite
    exact finite_sourcePopulation_gap_positive_extended_rate
      β g hβmono hβ hfinite hg w hw hpositive

end
end GJ19OptimalBinaryRatingSystems

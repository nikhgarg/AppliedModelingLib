import GJ19OptimalBinaryRatingSystems.NonfiniteSourceRate
import Mathlib.Data.Finset.Sort

/-!
# Constructing the effective finite source quality partition

The input is a monotone source rating curve with finite range on `(0,1)`.
Cutpoints are obtained from suprema of its finitely many sublevel sets;
duplicate cutpoints are removed before sorting. Thus an isolated rating
value contributes no positive-length cell. The resulting open cells have
positive length and strictly ordered effective probability levels.

The partition and its almost-everywhere representation are conclusions, not
model inputs. No rate, limiting error, or large-deviation certificate is
stored in this construction. Endpoint probabilities need not equal zero or
one; the finite boundary set is discarded only after proving it null.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open scoped BigOperators

open MeasureTheory Filter Topology

/-- The right boundary of a source sublevel set. -/
def finiteSourceSublevelCut (β : ℝ → ℝ) (p : ℝ) : ℝ :=
  sSup {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) 1 ∧ β θ ≤ p}

/-- The finite set of candidate boundaries, including both quality endpoints.
Set insertion and image remove duplicate cuts, including zero-width fibers. -/
def finiteSourceCutSet (β : ℝ → ℝ) : Set ℝ :=
  insert 0 (insert 1 (finiteSourceSublevelCut β '' (β '' Set.Ioo (0 : ℝ) 1)))

theorem finiteSourceCutSet_finite (β : ℝ → ℝ)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) :
    (finiteSourceCutSet β).Finite :=
  ((hfinite.image (finiteSourceSublevelCut β)).insert 1).insert 0

private theorem sublevel_nonempty (β : ℝ → ℝ) {p : ℝ}
    (hp : p ∈ β '' Set.Ioo (0 : ℝ) 1) :
    ({θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) 1 ∧ β θ ≤ p} : Set ℝ).Nonempty := by
  obtain ⟨θ, hθ, rfl⟩ := hp
  exact ⟨θ, hθ, le_rfl⟩

private theorem sublevel_bddAbove (β : ℝ → ℝ) (p : ℝ) :
    BddAbove {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) 1 ∧ β θ ≤ p} :=
  ⟨1, fun _ hθ => hθ.1.2.le⟩

theorem finiteSourceSublevelCut_mem_sourceDomain (β : ℝ → ℝ) {p : ℝ}
    (hp : p ∈ β '' Set.Ioo (0 : ℝ) 1) :
    finiteSourceSublevelCut β p ∈ sourceQualityDomain := by
  obtain ⟨θ, hθ, hβ⟩ := sublevel_nonempty β hp
  refine ⟨hθ.1.le.trans (le_csSup (sublevel_bddAbove β p) ⟨hθ, hβ⟩), ?_⟩
  exact csSup_le (sublevel_nonempty β hp) fun _ h => h.1.2.le

theorem finiteSourceCutSet_subset_sourceDomain (β : ℝ → ℝ) :
    finiteSourceCutSet β ⊆ sourceQualityDomain := by
  intro t ht
  rcases ht with rfl | rfl | ⟨p, hp, rfl⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩
  · exact finiteSourceSublevelCut_mem_sourceDomain β hp

/-- A realized sublevel point lies to the left of its constructed boundary. -/
theorem le_finiteSourceSublevelCut (β : ℝ → ℝ) {p x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hβx : β x ≤ p) :
    x ≤ finiteSourceSublevelCut β p :=
  le_csSup (sublevel_bddAbove β p) ⟨hx, hβx⟩

/-- Monotonicity puts every point with probability strictly above the level
to the right of the constructed sublevel boundary. -/
theorem finiteSourceSublevelCut_le (β : ℝ → ℝ)
    (hmono : MonotoneOn β sourceQualityDomain) {p y : ℝ}
    (hp : p ∈ β '' Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hβy : p < β y) :
    finiteSourceSublevelCut β p ≤ y := by
  apply csSup_le (sublevel_nonempty β hp)
  intro θ hθ
  by_contra hnot
  have hyθ : y ≤ θ := (lt_of_not_ge hnot).le
  have hβ := hmono ⟨hy.1.le, hy.2.le⟩ ⟨hθ.1.1.le, hθ.1.2.le⟩ hyθ
  exact (not_le_of_gt hβy) (hβ.trans hθ.2)

/-- An interval containing no candidate boundary in its interior is a
constant-probability interval. This is the key constructor seam. -/
theorem finiteSource_constant_between_cuts (β : ℝ → ℝ)
    (hmono : MonotoneOn β sourceQualityDomain) {l u : ℝ}
    (hl : 0 ≤ l) (hu : u ≤ 1)
    (hnocut : ∀ t ∈ finiteSourceCutSet β, ¬ (l < t ∧ t < u))
    {x y : ℝ} (hx : x ∈ Set.Ioo l u) (hy : y ∈ Set.Ioo l u) : β x = β y := by
  have hxQ : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl.trans_lt hx.1, hx.2.trans_le hu⟩
  have hyQ : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl.trans_lt hy.1, hy.2.trans_le hu⟩
  suffices h : ∀ x y : ℝ, x ∈ Set.Ioo l u → y ∈ Set.Ioo l u → x ≤ y → β x = β y by
    rcases le_total x y with hxy | hyx
    · exact h x y hx hy hxy
    · exact (h y x hy hx hyx).symm
  intro x y hx hy hxy
  have hxQ : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl.trans_lt hx.1, hx.2.trans_le hu⟩
  have hyQ : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl.trans_lt hy.1, hy.2.trans_le hu⟩
  have hβle := hmono ⟨hxQ.1.le, hxQ.2.le⟩ ⟨hyQ.1.le, hyQ.2.le⟩ hxy
  by_contra hne
  have hβlt : β x < β y := lt_of_le_of_ne hβle hne
  let t := finiteSourceSublevelCut β (β x)
  have ht : t ∈ finiteSourceCutSet β := Or.inr (Or.inr ⟨β x, ⟨x, hxQ, rfl⟩, rfl⟩)
  have hxt : x ≤ t := le_finiteSourceSublevelCut β hxQ le_rfl
  have hty : t ≤ y := finiteSourceSublevelCut_le β hmono ⟨x, hxQ, rfl⟩ hyQ hβlt
  exact hnocut t ht ⟨hx.1.trans_le hxt, hty.trans_lt hy.2⟩

/-- Every candidate boundary strictly inside the source quality domain
separates strictly ordered probabilities. A singleton intermediate value
can alter the boundary value but cannot create a repeated effective level. -/
theorem finiteSource_cut_separates_levels (β : ℝ → ℝ)
    (hmono : MonotoneOn β sourceQualityDomain) {t x y : ℝ}
    (ht : t ∈ finiteSourceCutSet β)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hxt : x < t) (hty : t < y) : β x < β y := by
  have hmono_xy := hmono ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ (hxt.trans hty).le
  apply lt_of_le_of_ne hmono_xy
  intro heq
  rcases ht with rfl | rfl | ⟨p, hp, rfl⟩
  · exact (not_lt_of_ge hx.1.le) hxt
  · exact (not_lt_of_ge hy.2.le) hty
  · by_cases hxp : β x ≤ p
    · have hyp : β y ≤ p := by simpa only [← heq] using hxp
      exact not_le_of_gt hty (le_finiteSourceSublevelCut β hy hyp)
    · exact not_le_of_gt hxt (finiteSourceSublevelCut_le β hmono hp hx (lt_of_not_ge hxp))

/-- The midpoint of an open partition cell selects its realized probability. -/
def finiteSourceCellMidpoint {M : ℕ} (cut : Fin (M + 1) → ℝ) (i : Fin M) : ℝ :=
  (cut i.castSucc + cut i.succ) / 2

/-- Constructed positive-length quality cells and their effective levels.
The mathematical representation proof is part of the output; the structure
contains no error rates, limiting objectives, or LDP certificates. -/
structure FiniteSourcePartitionData (β : ℝ → ℝ) where
  M : ℕ
  M_pos : 0 < M
  cut : Fin (M + 1) → ℝ
  cut_strict : StrictMono cut
  cut_zero : cut 0 = 0
  cut_one : cut (Fin.last M) = 1
  level : Fin M → ℝ
  level_strict : StrictMono level
  openCell_eq : ∀ i : Fin M, ∀ θ ∈ Set.Ioo (cut i.castSucc) (cut i.succ), β θ = level i

/-- Primitive monotone finite-range source data construct an ordered finite
partition with strictly positive cell lengths. Midpoint probabilities retain
only effective positive-volume levels; duplicate boundary cuts are removed. -/
theorem finiteSourcePartitionData_nonempty (β : ℝ → ℝ)
    (hmono : MonotoneOn β sourceQualityDomain)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) :
    Nonempty (FiniteSourcePartitionData β) := by
  classical
  let hS := finiteSourceCutSet_finite β hfinite
  let cuts : Finset ℝ := hS.toFinset
  have hzero : (0 : ℝ) ∈ cuts := by simp [cuts, finiteSourceCutSet]
  have hone : (1 : ℝ) ∈ cuts := by simp [cuts, finiteSourceCutSet]
  have hcard_ge : 1 < cuts.card := Finset.one_lt_card.mpr ⟨0, hzero, 1, hone, by norm_num⟩
  let M := cuts.card - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hcard : cuts.card = M + 1 := by dsimp [M]; omega
  let cut : Fin (M + 1) ↪o ℝ := cuts.orderEmbOfFin hcard
  have hcut_range : Set.range cut = finiteSourceCutSet β := by
    dsimp [cut]
    rw [Finset.range_orderEmbOfFin]
    simp only [cuts, Set.Finite.coe_toFinset]
  have hcut_mem : ∀ i : Fin (M + 1), cut i ∈ finiteSourceCutSet β := by
    intro i
    rw [← hcut_range]
    exact ⟨i, rfl⟩
  have hcut_bound : ∀ i : Fin (M + 1), cut i ∈ sourceQualityDomain :=
    fun i => finiteSourceCutSet_subset_sourceDomain β (hcut_mem i)
  have hcut_zero : cut 0 = 0 := by
    have hz : (0 : ℝ) ∈ Set.range cut := by rw [hcut_range]; exact Or.inl rfl
    obtain ⟨j, hj⟩ := hz
    exact le_antisymm (hj ▸ cut.monotone (Fin.zero_le j)) (hcut_bound 0).1
  have hcut_one : cut (Fin.last M) = 1 := by
    have ho : (1 : ℝ) ∈ Set.range cut := by rw [hcut_range]; exact Or.inr (Or.inl rfl)
    obtain ⟨j, hj⟩ := ho
    exact le_antisymm (hcut_bound _).2 (hj ▸ cut.monotone (Fin.le_last j))
  have hmid_mem : ∀ i : Fin M, finiteSourceCellMidpoint cut i ∈
      Set.Ioo (cut i.castSucc) (cut i.succ) := by
    intro i
    have hcut_lt := cut.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    dsimp [finiteSourceCellMidpoint]
    constructor <;> linarith
  have hmid_quality : ∀ i : Fin M, finiteSourceCellMidpoint cut i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    exact ⟨(hcut_bound i.castSucc).1.trans_lt (hmid_mem i).1,
      (hmid_mem i).2.trans_le (hcut_bound i.succ).2⟩
  let level : Fin M → ℝ := fun i => β (finiteSourceCellMidpoint cut i)
  have hlevel_strict : StrictMono level := by
    intro i j hij
    have hindices : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      have hval : i.val < j.val := hij
      omega
    exact finiteSource_cut_separates_levels β hmono (hcut_mem i.succ)
      (hmid_quality i) (hmid_quality j) (hmid_mem i).2
      ((cut.monotone hindices).trans_lt (hmid_mem j).1)
  have hopen_cell : ∀ i : Fin M, ∀ θ ∈ Set.Ioo (cut i.castSucc) (cut i.succ), β θ = level i := by
    intro i θ hθ
    apply finiteSource_constant_between_cuts β hmono
      (hcut_bound i.castSucc).1 (hcut_bound i.succ).2 _ hθ (hmid_mem i)
    intro t ht hbetween
    rw [← hcut_range] at ht
    obtain ⟨j, rfl⟩ := ht
    have hij : i.castSucc < j := cut.lt_iff_lt.mp hbetween.1
    have hji : j < i.succ := cut.lt_iff_lt.mp hbetween.2
    have hleft : i.val < j.val := hij
    have hright : j.val < i.val + 1 := hji
    omega
  exact ⟨⟨M, hM, cut, cut.strictMono, hcut_zero, hcut_one,
    level, hlevel_strict, hopen_cell⟩⟩

/-- A canonical choice of the proved finite source partition. -/
def finiteSourcePartition (β : ℝ → ℝ)
    (hmono : MonotoneOn β sourceQualityDomain)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) : FiniteSourcePartitionData β :=
  Classical.choice (finiteSourcePartitionData_nonempty β hmono hfinite)

namespace FiniteSourcePartitionData

/-- Every constructed cut lies in the source domain, by strict ordering and
the proved endpoint identities. -/
theorem cut_mem_sourceDomain {β : ℝ → ℝ} (P : FiniteSourcePartitionData β)
    (i : Fin (P.M + 1)) : P.cut i ∈ sourceQualityDomain := by
  constructor
  · simpa only [P.cut_zero] using P.cut_strict.monotone (Fin.zero_le i)
  · simpa only [P.cut_one] using P.cut_strict.monotone (Fin.le_last i)

/-- All effective cells have strictly positive quality length. -/
theorem cell_length_pos {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (i : Fin P.M) :
    0 < P.cut i.succ - P.cut i.castSucc :=
  sub_pos.mpr (P.cut_strict Fin.castSucc_lt_succ)

/-- The constructed midpoint is strictly inside its positive-length cell. -/
theorem midpoint_mem_cell {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (i : Fin P.M) :
    finiteSourceCellMidpoint P.cut i ∈ Set.Ioo (P.cut i.castSucc) (P.cut i.succ) := by
  have hlt := P.cut_strict (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  dsimp [finiteSourceCellMidpoint]
  constructor <;> linarith

/-- Midpoints are genuine source qualities, not endpoints or synthetic
probability values. -/
theorem midpoint_mem_sourceDomain {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (i : Fin P.M) :
    finiteSourceCellMidpoint P.cut i ∈ sourceQualityDomain :=
  ⟨(P.cut_mem_sourceDomain i.castSucc).1.trans (P.midpoint_mem_cell i).1.le,
    (P.midpoint_mem_cell i).2.le.trans (P.cut_mem_sourceDomain i.succ).2⟩

/-- Source probability bounds are inherited by every effective level. The
first and last levels are not forced to zero and one. -/
theorem level_probability_bounds {β : ℝ → ℝ} (P : FiniteSourcePartitionData β)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1) (i : Fin P.M) :
    0 ≤ P.level i ∧ P.level i ≤ 1 := by
  have h := hprob _ (P.midpoint_mem_sourceDomain i)
  rwa [P.openCell_eq i _ (P.midpoint_mem_cell i)] at h

/-- Every source quality that is not one of the finitely many boundaries
lies inside an open cell. The cell index is obtained from the first cut
strictly above the quality. -/
theorem exists_open_cell_of_not_boundary {β : ℝ → ℝ} (P : FiniteSourcePartitionData β)
    {θ : ℝ} (hθ : θ ∈ sourceQualityDomain) (hboundary : θ ∉ Set.range P.cut) :
    ∃ i : Fin P.M, θ ∈ Set.Ioo (P.cut i.castSucc) (P.cut i.succ) := by
  classical
  let upperCuts : Finset (Fin (P.M + 1)) := Finset.univ.filter (fun j => θ < P.cut j)
  have hθ1 : θ < 1 := lt_of_le_of_ne hθ.2 (by
    intro heq
    exact hboundary ⟨Fin.last P.M, P.cut_one.trans heq.symm⟩)
  have hupper : upperCuts.Nonempty :=
    ⟨Fin.last P.M, by simp [upperCuts, P.cut_one, hθ1]⟩
  let j := upperCuts.min' hupper
  have hjmem : j ∈ upperCuts := upperCuts.min'_mem hupper
  have hθj : θ < P.cut j := (Finset.mem_filter.mp hjmem).2
  have hjpos : 0 < j.val := by
    by_contra hnot
    have hj0 : j = 0 := by
      apply Fin.ext
      simpa only [Fin.val_zero] using Nat.eq_zero_of_not_pos hnot
    rw [hj0, P.cut_zero] at hθj
    exact not_lt_of_ge hθ.1 hθj
  let i : Fin P.M := ⟨j.val - 1, by have hjlt := j.isLt; omega⟩
  have hsucc : i.succ = j := by apply Fin.ext; dsimp [i]; omega
  have hleft : P.cut i.castSucc ≤ θ := by
    by_contra hnot
    have hθi : θ < P.cut i.castSucc := lt_of_not_ge hnot
    have hi_upper : i.castSucc ∈ upperCuts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθi⟩
    have hj_le : j ≤ i.castSucc := upperCuts.min'_le _ hi_upper
    have hjval : j.val ≤ i.val := hj_le
    dsimp [i] at hjval
    omega
  refine ⟨i, lt_of_le_of_ne hleft ?_, by simpa only [hsucc] using hθj⟩
  intro heq
  exact hboundary ⟨i.castSucc, heq⟩

/-- The finite step curve represented by the constructed open cells.
Boundary and off-domain values are assigned zero, a convention that will be
discarded only through the proved finite-null-set argument. -/
def stepCurve {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (θ : ℝ) : ℝ :=
  if h : ∃ i : Fin P.M, θ ∈ Set.Ioo (P.cut i.castSucc) (P.cut i.succ) then
    P.level (Classical.choose h)
  else 0

theorem stepCurve_eq_source_on_cell {β : ℝ → ℝ} (P : FiniteSourcePartitionData β)
    {θ : ℝ} {i : Fin P.M} (hθ : θ ∈ Set.Ioo (P.cut i.castSucc) (P.cut i.succ)) :
    P.stepCurve θ = β θ := by
  have hex : ∃ j : Fin P.M, θ ∈ Set.Ioo (P.cut j.castSucc) (P.cut j.succ) := ⟨i, hθ⟩
  simp only [stepCurve, dif_pos hex]
  exact (P.openCell_eq _ θ (Classical.choose_spec hex)).symm

/-- The constructed step curve has finite range, independently of any
probability bounds or endpoint normalization. -/
theorem stepCurve_finiteRange {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) :
    (Set.range P.stepCurve).Finite := by
  classical
  apply ((Set.finite_range P.level).insert (0 : ℝ)).subset
  rintro p ⟨θ, rfl⟩
  unfold stepCurve
  split_ifs with h
  · exact Or.inr ⟨Classical.choose h, rfl⟩
  · exact Or.inl rfl

/-- Distinct effective open cells are disjoint. -/
theorem open_cell_index_unique {β : ℝ → ℝ} (P : FiniteSourcePartitionData β)
    {i j : Fin P.M} {θ : ℝ}
    (hi : θ ∈ Set.Ioo (P.cut i.castSucc) (P.cut i.succ))
    (hj : θ ∈ Set.Ioo (P.cut j.castSucc) (P.cut j.succ)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hindices : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_iff.mpr hij
    have hsep := P.cut_strict.monotone hindices
    linarith [hi.2, hj.1]
  · have hindices : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact Nat.succ_le_iff.mpr hji
    have hsep := P.cut_strict.monotone hindices
    linarith [hj.2, hi.1]

/-- The chosen-cell definition equals an explicit finite sum of measurable
cell indicators. Boundary values are genuinely zero in both expressions. -/
theorem stepCurve_eq_sum {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (θ : ℝ) :
    P.stepCurve θ =
      ∑ i : Fin P.M, if θ ∈ Set.Ioo (P.cut i.castSucc) (P.cut i.succ) then P.level i else 0 := by
  classical
  by_cases h : ∃ i : Fin P.M, θ ∈ Set.Ioo (P.cut i.castSucc) (P.cut i.succ)
  · rw [stepCurve, dif_pos h]
    symm
    calc
      (∑ i : Fin P.M, if θ ∈ Set.Ioo (P.cut i.castSucc) (P.cut i.succ) then P.level i else 0) =
          (if θ ∈ Set.Ioo (P.cut (Classical.choose h).castSucc) (P.cut (Classical.choose h).succ)
            then P.level (Classical.choose h) else 0) := by
        apply Finset.sum_eq_single (Classical.choose h)
        · intro i _ hi
          apply if_neg
          intro hθ
          exact hi (P.open_cell_index_unique hθ (Classical.choose_spec h))
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      _ = P.level (Classical.choose h) := if_pos (Classical.choose_spec h)
  · rw [stepCurve, dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun hi => h ⟨i, hi⟩)

/-- The constructed finite step curve is globally measurable, not merely
an almost-everywhere surrogate with an unspecified measurable version. -/
theorem stepCurve_measurable {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) :
    Measurable P.stepCurve := by
  classical
  have heq : P.stepCurve = fun θ =>
      ∑ i : Fin P.M, if θ ∈ Set.Ioo (P.cut i.castSucc) (P.cut i.succ) then P.level i else 0 :=
    funext P.stepCurve_eq_sum
  rw [heq]
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.ite measurableSet_Ioo measurable_const

/-- When the source probabilities lie in `[0,1]`, the constructed step
curve does as well, including its explicit zero boundary/off-domain values. -/
theorem stepCurve_probability_bounds {β : ℝ → ℝ} (P : FiniteSourcePartitionData β)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1) (θ : ℝ) :
    0 ≤ P.stepCurve θ ∧ P.stepCurve θ ≤ 1 := by
  classical
  unfold stepCurve
  split_ifs with h
  · exact P.level_probability_bounds hprob (Classical.choose h)
  · exact ⟨le_rfl, by norm_num⟩

/-- The only possible source representation discrepancies are in the finite
boundary set. Under Lebesgue measure that set is provably null. -/
theorem boundaries_volume_zero {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) :
    volume (Set.range P.cut) = 0 :=
  (Set.finite_range P.cut).measure_zero volume

/-- The finite boundary set is also null under the actual unit source
population law, rather than merely under an auxiliary measure. -/
theorem boundaries_population_zero {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) :
    populationQualityMeasure (Set.range P.cut) = 0 := by
  letI : NoAtoms populationQualityMeasure := by
    unfold populationQualityMeasure
    infer_instance
  exact (Set.finite_range P.cut).measure_zero populationQualityMeasure

/-- The same source curve is represented almost everywhere by the
constructed effective step curve under the actual population quality law. -/
theorem stepCurve_ae_source {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) :
    P.stepCurve =ᵐ[populationQualityMeasure] β := by
  letI : NoAtoms populationQualityMeasure := by
    unfold populationQualityMeasure
    infer_instance
  have hquality : ∀ᵐ θ ∂populationQualityMeasure, θ ∈ sourceQualityDomain :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hquality, (Set.finite_range P.cut).countable.ae_notMem populationQualityMeasure]
    with θ hθ hboundary
  obtain ⟨i, hi⟩ := P.exists_open_cell_of_not_boundary hθ hboundary
  exact P.stepCurve_eq_source_on_cell hi

/-- The equivalent Lebesgue-on-source-domain representation. Endpoint
probabilities and isolated levels are ignored only on a proved null set. -/
theorem stepCurve_ae_volume_on_source {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) :
    P.stepCurve =ᵐ[volume.restrict sourceQualityDomain] β :=
  P.stepCurve_ae_source

/-- The effective open cells are subsets of the actual source domain. -/
theorem cell_subset_sourceDomain {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (i : Fin P.M) :
    Set.Ioo (P.cut i.castSucc) (P.cut i.succ) ⊆ sourceQualityDomain := by
  intro θ hθ
  exact ⟨(P.cut_mem_sourceDomain i.castSucc).1.trans hθ.1.le,
    hθ.2.le.trans (P.cut_mem_sourceDomain i.succ).2⟩

/-- Every effective cell has its actual positive source population mass.
Thus cells are not merely nonempty formal intervals or singleton levels. -/
theorem cell_population_measure {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (i : Fin P.M) :
    populationQualityMeasure (Set.Ioo (P.cut i.castSucc) (P.cut i.succ)) =
      ENNReal.ofReal (P.cut i.succ - P.cut i.castSucc) := by
  rw [populationQualityMeasure, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (P.cell_subset_sourceDomain i), Real.volume_Ioo]

theorem cell_population_measure_pos {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (i : Fin P.M) :
    0 < populationQualityMeasure (Set.Ioo (P.cut i.castSucc) (P.cut i.succ)) := by
  rw [P.cell_population_measure i]
  exact ENNReal.ofReal_pos.mpr (P.cell_length_pos i)

/-- A natural-index cut adapter for the existing finite-cell integration
API. It is extended constantly beyond the last source cut. -/
def cutNat {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) (n : ℕ) : ℝ :=
  P.cut ⟨min n P.M, by omega⟩

theorem cutNat_eq {β : ℝ → ℝ} (P : FiniteSourcePartitionData β)
    (i : Fin (P.M + 1)) : P.cutNat i.val = P.cut i := by
  unfold cutNat
  congr 1
  apply Fin.ext
  exact min_eq_left (by have hi := i.isLt; omega)

theorem cutNat_monotone {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) :
    Monotone P.cutNat := by
  intro i j hij
  apply P.cut_strict.monotone
  exact min_le_min_right P.M hij

theorem cutNat_zero {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) : P.cutNat 0 = 0 := by
  simpa only [Fin.val_zero] using (P.cutNat_eq 0).trans P.cut_zero

theorem cutNat_last {β : ℝ → ℝ} (P : FiniteSourcePartitionData β) : P.cutNat P.M = 1 := by
  exact (P.cutNat_eq (Fin.last P.M)).trans P.cut_one

theorem cutNat_adjacent_strict {β : ℝ → ℝ} (P : FiniteSourcePartitionData β)
    (i : ℕ) (hi : i < P.M) : P.cutNat i < P.cutNat (i + 1) := by
  let j : Fin P.M := ⟨i, hi⟩
  have h := P.cut_strict (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  simpa only [← P.cutNat_eq j.castSucc, ← P.cutNat_eq j.succ, Fin.val_castSucc, Fin.val_succ, j] using h

end FiniteSourcePartitionData

/-- Source monotonicity and finite range alone yield constructed strict
cut/level data together with a proved same-curve population representation. -/
theorem finiteSourcePartition_exists_ae_representation (β : ℝ → ℝ)
    (hmono : MonotoneOn β sourceQualityDomain)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) :
    ∃ P : FiniteSourcePartitionData β, P.stepCurve =ᵐ[populationQualityMeasure] β :=
  ⟨finiteSourcePartition β hmono hfinite,
    (finiteSourcePartition β hmono hfinite).stepCurve_ae_source⟩

end

end GJ19OptimalBinaryRatingSystems

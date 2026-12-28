import GJ19OptimalBinaryRatingSystems.SourcePiecewiseIntegralRate
import Mathlib.Data.Finset.Max

/-!
# Realizing finite source designs as monotone rating curves

An ordered finite quality partition and ordered Bernoulli levels determine a
rating curve. At an interior cutpoint the right cell supplies the value; the
last level is used at quality one. The curve is continued constantly beyond
the two extreme cells, so monotonicity and probability bounds hold on all of
`ℝ`, not merely away from a finite boundary set.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set
open scoped Classical

/-- Eligible cell indices at a quality. Index zero remains eligible below
the source interval, giving the constant left continuation. -/
def sourceRatingEligibleIndices {N : ℕ} (cut : Fin (N + 1) → ℝ) (θ : ℝ) :
    Finset (Fin N) :=
  Finset.univ.filter fun i => i.val = 0 ∨ cut i.castSucc ≤ θ

theorem sourceRatingEligibleIndices_nonempty {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (θ : ℝ) :
    (sourceRatingEligibleIndices cut θ).Nonempty := by
  refine ⟨⟨0, hN⟩, ?_⟩
  simp [sourceRatingEligibleIndices]

/-- The greatest eligible lower-cut index, with right-cell boundary convention. -/
def sourceRatingCellIndex {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (θ : ℝ) : Fin N :=
  (sourceRatingEligibleIndices cut θ).max'
    (sourceRatingEligibleIndices_nonempty hN cut θ)

/-- The actual Bernoulli rating curve induced by finite source cuts and levels. -/
def sourceRatingCurve {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ) (θ : ℝ) : ℝ :=
  level (sourceRatingCellIndex hN cut θ)

theorem sourceRatingCellIndex_mem {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (θ : ℝ) :
    (sourceRatingCellIndex hN cut θ).val = 0 ∨
      cut (sourceRatingCellIndex hN cut θ).castSucc ≤ θ := by
  have h := Finset.max'_mem (sourceRatingEligibleIndices cut θ)
    (sourceRatingEligibleIndices_nonempty hN cut θ)
  simpa only [sourceRatingEligibleIndices, Finset.mem_filter, Finset.mem_univ,
    true_and] using h

theorem sourceRatingCellIndex_ge_of_lower_cut_le {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (i : Fin N) {θ : ℝ} (hi : cut i.castSucc ≤ θ) :
    i ≤ sourceRatingCellIndex hN cut θ := by
  exact Finset.le_max' (sourceRatingEligibleIndices cut θ) i
    (by simp only [sourceRatingEligibleIndices, Finset.mem_filter, Finset.mem_univ,
      true_and]; exact Or.inr hi)

/-- Increasing quality can only enlarge the eligible set. -/
theorem sourceRatingCellIndex_monotone {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) : Monotone (sourceRatingCellIndex hN cut) := by
  intro x y hxy
  apply Finset.le_max' (sourceRatingEligibleIndices cut y)
  simp only [sourceRatingEligibleIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases sourceRatingCellIndex_mem hN cut x with hz | hx
  · exact Or.inl hz
  · exact Or.inr (hx.trans hxy)

/-- Ordered levels give a globally monotone realized rating curve. -/
theorem sourceRatingCurve_monotone {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ)
    (hlevel : Monotone level) : Monotone (sourceRatingCurve hN cut level) :=
  hlevel.comp (sourceRatingCellIndex_monotone hN cut)

theorem sourceRatingCurve_monotoneOn_source {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ)
    (hlevel : Monotone level) :
    MonotoneOn (sourceRatingCurve hN cut level) sourceQualityDomain :=
  (sourceRatingCurve_monotone hN cut level hlevel).monotoneOn sourceQualityDomain

theorem sourceRatingCurve_measurable {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ)
    (hlevel : Monotone level) : Measurable (sourceRatingCurve hN cut level) :=
  (sourceRatingCurve_monotone hN cut level hlevel).measurable

theorem sourceRatingCurve_sourceQuality_measurable {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ)
    (hlevel : Monotone level) :
    Measurable (fun θ : sourceQualityDomain => sourceRatingCurve hN cut level θ.val) :=
  (sourceRatingCurve_measurable hN cut level hlevel).comp measurable_subtype_coe

/-- Every realized quality, including cutpoints and constant tails, receives
one of the supplied Bernoulli probabilities. -/
theorem sourceRatingCurve_probability_bounds {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ)
    (hlevel : ∀ i, 0 ≤ level i ∧ level i ≤ 1) (θ : ℝ) :
    0 ≤ sourceRatingCurve hN cut level θ ∧ sourceRatingCurve hN cut level θ ≤ 1 :=
  hlevel (sourceRatingCellIndex hN cut θ)

theorem sourceRatingCurve_finite_range {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ) :
    (Set.range (sourceRatingCurve hN cut level)).Finite := by
  apply (Set.finite_range level).subset
  rintro _ ⟨θ, rfl⟩
  exact ⟨sourceRatingCellIndex hN cut θ, rfl⟩

theorem sourceRatingCurve_finiteRangeOnIoo {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ) (lo hi : ℝ) :
    lemmaC4FiniteRangeOnIoo (sourceRatingCurve hN cut level) lo hi :=
  (sourceRatingCurve_finite_range hN cut level).subset (Set.image_subset_range _ _)

/-- In a left-closed, right-open cell, its lower-cut index is the greatest
eligible index. This also settles the representative at each interior cut. -/
theorem sourceRatingCellIndex_eq_on_halfOpenCell {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (i : Fin N) {θ : ℝ} (hθ : θ ∈ Ico (cut i.castSucc) (cut i.succ)) :
    sourceRatingCellIndex hN cut θ = i := by
  apply le_antisymm
  · by_contra hnot
    have hij : i < sourceRatingCellIndex hN cut θ := lt_of_not_ge hnot
    rcases sourceRatingCellIndex_mem hN cut θ with hz | hle
    · have hival := i.isLt
      have hijval : i.val < (sourceRatingCellIndex hN cut θ).val := hij
      omega
    · have hidx : i.succ ≤ (sourceRatingCellIndex hN cut θ).castSucc := by
        change i.val + 1 ≤ (sourceRatingCellIndex hN cut θ).val
        exact hij
      exact (not_le_of_gt hθ.2) ((hcut.monotone hidx).trans hle)
  · exact sourceRatingCellIndex_ge_of_lower_cut_le hN cut i hθ.1

theorem sourceRatingCurve_eq_on_halfOpenCell {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (level : Fin N → ℝ) (i : Fin N) {θ : ℝ}
    (hθ : θ ∈ Ico (cut i.castSucc) (cut i.succ)) :
    sourceRatingCurve hN cut level θ = level i := by
  rw [sourceRatingCurve, sourceRatingCellIndex_eq_on_halfOpenCell hN cut hcut i hθ]

theorem sourceRatingCurve_eq_on_openCell {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (level : Fin N → ℝ) (i : Fin N) {θ : ℝ}
    (hθ : θ ∈ Ioo (cut i.castSucc) (cut i.succ)) :
    sourceRatingCurve hN cut level θ = level i :=
  sourceRatingCurve_eq_on_halfOpenCell hN cut hcut level i ⟨hθ.1.le, hθ.2⟩

/-- Every lower cut is represented by the cell immediately to its right. -/
theorem sourceRatingCurve_eq_at_lowerCut {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (level : Fin N → ℝ) (i : Fin N) :
    sourceRatingCurve hN cut level (cut i.castSucc) = level i := by
  apply sourceRatingCurve_eq_on_halfOpenCell hN cut hcut level i
  exact ⟨le_rfl, hcut (by simp)⟩

/-- Qualities to the left of the initial cut receive the first level. -/
theorem sourceRatingCurve_eq_first_of_lt_initialCut {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (level : Fin N → ℝ) {θ : ℝ} (hθ : θ < cut 0) :
    sourceRatingCurve hN cut level θ = level ⟨0, hN⟩ := by
  have hindex : sourceRatingCellIndex hN cut θ = ⟨0, hN⟩ := by
    apply Fin.ext
    rcases sourceRatingCellIndex_mem hN cut θ with hz | hle
    · exact hz
    · have hzero : (0 : Fin (N + 1)) ≤ (sourceRatingCellIndex hN cut θ).castSucc := by
        change 0 ≤ (sourceRatingCellIndex hN cut θ).val
        omega
      exact False.elim ((not_le_of_gt hθ) ((hcut.monotone hzero).trans hle))
  rw [sourceRatingCurve, hindex]

/-- The final source level; positivity of the level count includes `N = 1`. -/
def sourceRatingLastIndex {N : ℕ} (hN : 0 < N) : Fin N := ⟨N - 1, by omega⟩

theorem sourceRatingCellIndex_eq_last_of_lowerCut_le {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) {θ : ℝ}
    (hθ : cut (sourceRatingLastIndex hN).castSucc ≤ θ) :
    sourceRatingCellIndex hN cut θ = sourceRatingLastIndex hN := by
  apply le_antisymm
  · change (sourceRatingCellIndex hN cut θ).val ≤ N - 1
    have hlt := (sourceRatingCellIndex hN cut θ).isLt
    omega
  · exact sourceRatingCellIndex_ge_of_lower_cut_le hN cut _ hθ

theorem sourceRatingCurve_eq_last_of_lowerCut_le {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ) {θ : ℝ}
    (hθ : cut (sourceRatingLastIndex hN).castSucc ≤ θ) :
    sourceRatingCurve hN cut level θ = level (sourceRatingLastIndex hN) := by
  rw [sourceRatingCurve, sourceRatingCellIndex_eq_last_of_lowerCut_le hN cut hθ]

theorem sourceRatingCurve_eq_at_zero {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut) (hzero : cut 0 = 0)
    (level : Fin N → ℝ) :
    sourceRatingCurve hN cut level 0 = level ⟨0, hN⟩ := by
  have h := sourceRatingCurve_eq_at_lowerCut hN cut hcut level ⟨0, hN⟩
  change sourceRatingCurve hN cut level (cut 0) = level ⟨0, hN⟩ at h
  rwa [hzero] at h

theorem sourceRatingCurve_eq_at_one {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (hone : cut (Fin.last N) = 1) (level : Fin N → ℝ) :
    sourceRatingCurve hN cut level 1 = level (sourceRatingLastIndex hN) := by
  apply sourceRatingCurve_eq_last_of_lowerCut_le hN cut level
  rw [← hone]
  apply hcut.monotone
  change N - 1 ≤ N
  omega

/-- A single supplied level realizes a constant curve, with no probability
endpoint restriction. -/
theorem sourceRatingCurve_one_level_constant (hN : 0 < 1)
    (cut : Fin (1 + 1) → ℝ) (level : Fin 1 → ℝ) (θ : ℝ) :
    sourceRatingCurve hN cut level θ = level 0 := by
  have hindex : sourceRatingCellIndex hN cut θ = 0 := by
    apply Fin.ext
    have hlt := (sourceRatingCellIndex hN cut θ).isLt
    change (sourceRatingCellIndex hN cut θ).val = 0
    omega
  rw [sourceRatingCurve, hindex]

theorem sourceRatingCurve_finiteStepOn_source {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (level : Fin N → ℝ) (hlevel : Monotone level) :
    lemmaC4FiniteStepOnIoo (sourceRatingCurve hN cut level) 0 1 :=
  lemmaC4FiniteStepOnIoo_of_monotone_finiteRangeOnIoo
    (sourceRatingCurve_monotone hN cut level hlevel)
    (sourceRatingCurve_finiteRangeOnIoo hN cut level 0 1)

/-- Primitive finite cuts and levels realize a proper source design. The
rating function and its open-cell identities are constructed, not premises.
Neither extreme probability is required to equal zero or one. -/
def sourceRatingCurve_finiteCells {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last N) = 1)
    (level : Fin N → ℝ) (hlevel : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1) :
    SourceProperFiniteCells N (sourceRatingCurve hN cut level) where
  cut := cut
  cut_strict := hcut
  cut_zero := hzero
  cut_last := hone
  level := level
  level_strict := hlevel
  level_bounds := hprob
  beta_cell := fun i _ hθ => sourceRatingCurve_eq_on_openCell hN cut hcut level i hθ

end

end GJ19OptimalBinaryRatingSystems

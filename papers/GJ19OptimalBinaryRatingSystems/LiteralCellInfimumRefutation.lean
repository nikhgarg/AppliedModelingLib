import GJ19OptimalBinaryRatingSystems.FourLevelOptimizerObstruction
import Mathlib.Data.EReal.Operations

/-!
# The literal ordinary-infimum population-rate claim

The quantifiers below retain the complete finite-step source domain,
including arbitrary strict bounded levels and boundary assignments. The
conclusion uses the actual Bernoulli floor-sample population gap and the
ordinary infimum on each actual level fiber. It does not replace the printed
infimum with an essential coefficient. A four-cell source instance refutes
this original rate-identification clause under the settled cross-bin reading.
The separate essential-coefficient recovery theorems are unchanged.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter AppliedModelingLib AppliedModelingLib.Probability
open scoped ENNReal Topology Classical

/-- Bernoulli KL on its full threshold domain, with genuine support infinities.
The finite branch is the literal source KL expression, including 0 log 0 = 0. -/
def literalBernoulliKL (a p : ℝ) : EReal :=
  if a ∈ Icc (0 : ℝ) 1 then
    if p = 0 then (if a = 0 then 0 else ⊤)
    else if p = 1 then (if a = 1 then 0 else ⊤)
    else (bernoulliKL a p : EReal)
  else ⊤

/-- The actual source level cell, with its actual pointwise boundary assignment. -/
def literalSourceLevelCell {N : ℕ} (β : ℝ → ℝ) (level : Fin N → ℝ)
    (i : Fin N) : Set ℝ := {θ | θ ∈ sourceQualityDomain ∧ β θ = level i}

/-- Ordinary pointwise infimum, not an essential infimum or right limit. -/
def literalOrdinaryCellCoefficient {N : ℕ} (β g : ℝ → ℝ)
    (level : Fin N → ℝ) (i : Fin N) : ℝ :=
  sInf (g '' literalSourceLevelCell β level i)

/-- The printed adjacent infimum itself. Nonadjacent index pairs contribute
infinity; this writes the finite minimum without imposing N >= 3. -/
def literalOriginalAdjacentKLRate {N : ℕ} (β g : ℝ → ℝ)
    (level : Fin N → ℝ) : EReal :=
  Finset.univ.inf fun ij : Fin N × Fin N =>
    if ij.2.val = ij.1.val + 1 then
      ⨅ a : ℝ,
        (literalOrdinaryCellCoefficient β g level ij.2 : EReal) *
            literalBernoulliKL a (level ij.2) +
          (literalOrdinaryCellCoefficient β g level ij.1 : EReal) *
            literalBernoulliKL a (level ij.1)
    else ⊤

/-- The actual floor(k*g) iid-Bernoulli cross-bin limiting-minus-finite gap. -/
def literalSourcePopulationGap (β g : ℝ → ℝ)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (w : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
    sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
      (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
      (fun θ => g θ.val) w n

/-- Existing finite-rate semantics and the existing eventually-zero infinite
boundary convention, expressed in EReal so the original KL infimum is literal. -/
def literalSourceRateIdentity (gap : ℕ → ℝ) (r : EReal) : Prop :=
  (∃ c : ℝ, HasExponentialRate gap c ∧ (c : EReal) = r) ∨
    (r = ⊤ ∧ ∀ᶠ n in atTop, gap n = 0)

namespace PaperInterface

/-- Original C.3 rate-identification clause on the complete finite-step
source domain. No endpoint normalization, smoothness, or desired rate is assumed.
The declared levels are exactly the source response range, including cutpoints.
No positive cell length or supplied partition/rate certificate is assumed. -/
def literal_source_lemmaC3_ordinary_infimum_rateSpec : Prop :=
  ∀ N : ℕ, 0 < N → ∀ β : ℝ → ℝ, ∀ level : Fin N → ℝ,
    StrictMono level → (∀ i, 0 ≤ level i ∧ level i ≤ 1) →
    MonotoneOn β sourceQualityDomain →
    ∀ hβ : (∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1),
    (∀ θ ∈ sourceQualityDomain, ∃ i : Fin N, β θ = level i) →
    (∀ i : Fin N, ∃ θ ∈ sourceQualityDomain, β θ = level i) →
    ∀ g : ℝ → ℝ, SourceMatchingFunction g →
    ∀ w : ℝ × ℝ → ℝ,
    (∫ q, w q ∂lemmaC4SourceOrderedPairMeasure) = 1 →
    (∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) →
    literalSourceRateIdentity (literalSourcePopulationGap β g hβ w)
      (literalOriginalAdjacentKLRate β g level)

/-- Equation (3)'s rate-identification clause is the same mathematical
obligation, with a distinct Spec identity for the ordinary one-to-one route. -/
def literal_source_equation3_ordinary_infimum_rateSpec : Prop :=
  literal_source_lemmaC3_ordinary_infimum_rateSpec

end PaperInterface

/-- For a source right-cell realization, the full actual level fiber contains
its lower cut and contains no quality below it. Monotone g therefore makes
its ordinary infimum exactly g at that cut, including jumps at the cut. -/
theorem literalOrdinaryCellCoefficient_sourceRatingCurve
    {N : ℕ} (hN : 0 < N) (cut : Fin (N + 1) → ℝ)
    (hcut : StrictMono cut) (hzero : cut 0 = 0) (hone : cut (Fin.last N) = 1)
    (level : Fin N → ℝ) (hlevel : StrictMono level)
    (hprob : ∀ i, 0 ≤ level i ∧ level i ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (i : Fin N) :
    literalOrdinaryCellCoefficient (sourceRatingCurve hN cut level) g level i =
      g (cut i.castSucc) := by
  let S := sourceRatingCurve_finiteCells hN cut hcut hzero hone level hlevel hprob
  have hmem : cut i.castSucc ∈ literalSourceLevelCell (sourceRatingCurve hN cut level) level i :=
    ⟨S.cut_mem i.castSucc, sourceRatingCurve_eq_at_lowerCut hN cut hcut level i⟩
  have hlower : ∀ θ ∈ literalSourceLevelCell (sourceRatingCurve hN cut level) level i,
      g (cut i.castSucc) ≤ g θ := by
    intro θ hθ
    have hidx : sourceRatingCellIndex hN cut θ = i := hlevel.injective hθ.2
    have hcutle : cut i.castSucc ≤ θ := by
      rcases sourceRatingCellIndex_mem hN cut θ with hz | hle
      · rw [hidx] at hz
        have hi0 : i.castSucc = 0 := Fin.ext hz
        rw [hi0, hzero]
        exact hθ.1.1
      · simpa [hidx] using hle
    exact hg.1 (S.cut_mem i.castSucc) hθ.1 hcutle
  have hne : (g '' literalSourceLevelCell (sourceRatingCurve hN cut level) level i).Nonempty :=
    ⟨g (cut i.castSucc), ⟨cut i.castSucc, hmem, rfl⟩⟩
  have hb : BddBelow (g '' literalSourceLevelCell (sourceRatingCurve hN cut level) level i) :=
    ⟨g (cut i.castSucc), by rintro _ ⟨θ, hθ, rfl⟩; exact hlower θ hθ⟩
  apply le_antisymm
  · exact csInf_le hb ⟨cut i.castSucc, hmem, rfl⟩
  · exact le_csInf hne (by rintro _ ⟨θ, hθ, rfl⟩; exact hlower θ hθ)

theorem literalBernoulliKL_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    literalBernoulliKL 0 p = ((-Real.log (1 - p) : ℝ) : EReal) := by
  simp [literalBernoulliKL, ne_of_gt hp0, ne_of_lt hp1, bernoulliKL, Real.log_inv]

theorem literalFourLevelUniform_actual_rate :
    HasExponentialRate
      (sourceEndpointPopulationGap fourLevelCuts fourLevelUniform fourLevelUniform_feasible
        fourLevelJump (fun _ => 2))
      (-(3 / 4 : ℝ) * Real.log (1 - fourLevelUniform 1)) := by
  have H := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 2)
    fourLevelCuts fourLevelCuts_strict (by norm_num [fourLevelCuts])
    (by norm_num [fourLevelCuts]) fourLevelUniform fourLevelUniform_feasible
    fourLevelJump fourLevelJump_source (fun _ => 2) (integrable_const 2)
    (by intros; norm_num)
  have hc : sourceEssentialCellCoefficients fourLevelCuts fourLevelJump = fourLevelEssential :=
    funext fourLevelEssential_is_source
  rw [hc, binaryEndpointAwareAdjacentRateObjective_eq_rate_of_equalizes _ _
    fourLevelUniform_essential_equalizes (0 : Fin 3)] at H
  simpa [binaryEndpointAwareAdjacentRate, fourLevelEssential, adjacentHighIndex] using H.2

theorem literalFourLevelUniform_raw_rate_le :
    literalOriginalAdjacentKLRate
      (sourceEndpointRatingCurve fourLevelCuts fourLevelUniform) fourLevelJump fourLevelUniform ≤
        ((-(1 / 4 : ℝ) * Real.log (1 - fourLevelUniform 1) : ℝ) : EReal) := by
  have hc : ∀ i : Fin 4,
      literalOrdinaryCellCoefficient
          (sourceEndpointRatingCurve fourLevelCuts fourLevelUniform)
          fourLevelJump fourLevelUniform i = fourLevelRaw i := by
    intro i
    rw [sourceEndpointRatingCurve,
      literalOrdinaryCellCoefficient_sourceRatingCurve (by norm_num) fourLevelCuts
        fourLevelCuts_strict (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
        fourLevelUniform (sourceEndpointLevels_strictMono fourLevelUniform_feasible)
        (sourceEndpointLevels_probability_bounds fourLevelUniform_feasible)
        fourLevelJump fourLevelJump_source]
    fin_cases i <;> norm_num [fourLevelCuts, fourLevelJump, fourLevelRaw]
  have h0 : fourLevelUniform 0 = 0 := fourLevelUniform_feasible.1
  have hkl := literalBernoulliKL_zero
    (BinaryEndpointLevelVector_pos_of_not_first fourLevelUniform_feasible (1 : Fin 4) (by decide))
    (BinaryEndpointLevelVector_lt_one_of_not_last fourLevelUniform_feasible (1 : Fin 4) (by decide))
  calc
    _ ≤ ⨅ a : ℝ,
        (literalOrdinaryCellCoefficient
          (sourceEndpointRatingCurve fourLevelCuts fourLevelUniform) fourLevelJump fourLevelUniform 1 : EReal) *
            literalBernoulliKL a (fourLevelUniform 1) +
        (literalOrdinaryCellCoefficient
          (sourceEndpointRatingCurve fourLevelCuts fourLevelUniform) fourLevelJump fourLevelUniform 0 : EReal) *
            literalBernoulliKL a (fourLevelUniform 0) := by
      exact (Finset.inf_le (by simp : ((0 : Fin 4), (1 : Fin 4)) ∈ Finset.univ))
    _ ≤ _ := iInf_le _ (0 : ℝ)
    _ = _ := by
      rw [hc, hc, h0, hkl]
      norm_num [literalBernoulliKL, fourLevelRaw, ← EReal.coe_mul, ← EReal.coe_neg]

/-- Direct negation of the full original source clause. Only the universal
claim is assumed; all model, normalization, law and strict-step data are
constructed from the already checked actual source instance. -/
theorem literal_source_lemmaC3_ordinary_infimum_rate_refuted :
    ¬ PaperInterface.literal_source_lemmaC3_ordinary_infimum_rateSpec := by
  intro H
  let β := sourceEndpointRatingCurve fourLevelCuts fourLevelUniform
  let S := sourceEndpointRatingCurve_finiteCells fourLevelCuts fourLevelCuts_strict
    (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts])
    fourLevelUniform fourLevelUniform_feasible
  have hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1 :=
    fun θ _ => sourceEndpointRatingCurve_probability_bounds _ _ fourLevelUniform_feasible θ
  have h := H 4 (by norm_num) β fourLevelUniform
    (sourceEndpointLevels_strictMono fourLevelUniform_feasible)
    (sourceEndpointLevels_probability_bounds fourLevelUniform_feasible)
    ((sourceEndpointRatingCurve_monotone _ _ fourLevelUniform_feasible).monotoneOn _)
    hβ (fun θ _ => ⟨sourceRatingCellIndex (by norm_num : 0 < 4) fourLevelCuts θ, rfl⟩)
    (fun i => ⟨fourLevelCuts i.castSucc, S.cut_mem i.castSucc,
      sourceRatingCurve_eq_at_lowerCut (by norm_num) fourLevelCuts fourLevelCuts_strict
        fourLevelUniform i⟩)
    fourLevelJump fourLevelJump_source (fun _ => 2) fourLevelWeight_normalized
    (by intros; norm_num)
  have hb := literalFourLevelUniform_raw_rate_le
  change literalOriginalAdjacentKLRate β fourLevelJump fourLevelUniform ≤ _ at hb
  have hp0 := BinaryEndpointLevelVector_pos_of_not_first fourLevelUniform_feasible
    (1 : Fin 4) (by decide)
  have hp1 := BinaryEndpointLevelVector_lt_one_of_not_last fourLevelUniform_feasible
    (1 : Fin 4) (by decide)
  have hlog : Real.log (1 - fourLevelUniform 1) < 0 :=
    Real.log_neg (sub_pos.mpr hp1) (by linarith)
  rcases h with ⟨c, hrate, heq⟩ | ⟨htop, _⟩
  · have hu := hrate.unique literalFourLevelUniform_actual_rate
    rw [← heq, hu] at hb
    have hr : -(3 / 4 : ℝ) * Real.log (1 - fourLevelUniform 1) ≤
        -(1 / 4 : ℝ) * Real.log (1 - fourLevelUniform 1) :=
      EReal.coe_le_coe_iff.mp hb
    linarith
  · rw [htop] at hb
    exact EReal.coe_ne_top _ (le_antisymm le_top hb)

/-- The same direct refuter at the distinct equation-(3) Spec identity. -/
theorem literal_source_equation3_ordinary_infimum_rate_refuted :
    ¬ PaperInterface.literal_source_equation3_ordinary_infimum_rateSpec :=
  literal_source_lemmaC3_ordinary_infimum_rate_refuted

end
end GJ19OptimalBinaryRatingSystems

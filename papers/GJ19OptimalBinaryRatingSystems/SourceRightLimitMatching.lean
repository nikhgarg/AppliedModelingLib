import GJ19OptimalBinaryRatingSystems.NonfiniteSourceRate
import GJ19OptimalBinaryRatingSystems.MatchingEssentialInfimum
import GJ19OptimalBinaryRatingSystems.EssentialAdjacentRates
import GJ19OptimalBinaryRatingSystems.SourceMatchingAEInvariance
import GJ19OptimalBinaryRatingSystems.SourceFiniteStepAdjacentRate
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# A right-continuous representative of source matching

For a nondecreasing matching function, changing its values to the limits from
the right changes at most countably many realized qualities. The atomless
source population therefore has the same matching function almost everywhere.
This representative retains the source bounds without an additional continuity
assumption. Its values at cell cuts express the essential matching coefficients.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

/-- Extend constantly outside the source domain, then take the right limit.
The extension also specifies the right limit at the terminal quality `1`. -/
def sourceRightLimitMatching (g : ℝ → ℝ) : ℝ → ℝ :=
  Function.rightLim (lemmaC4QualityExtension g)

private theorem rightLimitMatching_clamp_mem (θ : ℝ) :
    max 0 (min 1 θ) ∈ sourceQualityDomain :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The canonical representative is globally nondecreasing. -/
theorem sourceRightLimitMatching_monotone (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) : Monotone (sourceRightLimitMatching g) :=
  (lemmaC4QualityExtension_monotone g hg.1).rightLim

/-- Every value of the representative inherits the source upper bound. -/
theorem sourceRightLimitMatching_le_one (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) (θ : ℝ) : sourceRightLimitMatching g θ ≤ 1 := by
  have hmono := lemmaC4QualityExtension_monotone g hg.1
  exact (hmono.rightLim_le (show θ < θ + 1 by linarith)).trans
    (hg.2.1 _ (rightLimitMatching_clamp_mem (θ + 1)))

/-- The same positive uniform lower bound works for the right-limit
representative; the input matching function need not be right-continuous. -/
theorem sourceRightLimitMatching_sourceMatchingFunction (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) : SourceMatchingFunction (sourceRightLimitMatching g) := by
  obtain ⟨c, hc, hbound⟩ := hg.2.2
  have hmono := lemmaC4QualityExtension_monotone g hg.1
  refine ⟨(sourceRightLimitMatching_monotone g hg).monotoneOn _,
    fun θ _ => sourceRightLimitMatching_le_one g hg θ, c, hc, ?_⟩
  intro θ _
  exact (hbound _ (rightLimitMatching_clamp_mem θ)).trans_le (hmono.le_rightLim le_rfl)

/-- Taking the right limits supplies right-continuity, rather than assuming
it for the original matching function. -/
theorem sourceRightLimitMatching_right_continuous (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) (θ : ℝ) :
    ContinuousWithinAt (sourceRightLimitMatching g) (Ici θ) θ :=
  continuousWithinAt_rightLim_Ici
    ((lemmaC4QualityExtension_monotone g hg.1).tendsto_rightLim θ)

/-- A monotone real function differs from its right-limit representative
only at its countably many discontinuities. Restricting to the atomless source
quality population gives almost-everywhere equality with the original `g`. -/
theorem sourceRightLimitMatching_ae_eq (g : ℝ → ℝ)
    (hg : SourceMatchingFunction g) :
    sourceRightLimitMatching g =ᵐ[populationQualityMeasure] g := by
  letI : NoAtoms populationQualityMeasure := by
    change NoAtoms (volume.restrict sourceQualityDomain)
    infer_instance
  have hmono := lemmaC4QualityExtension_monotone g hg.1
  have hcont := hmono.countable_not_continuousAt.ae_notMem populationQualityMeasure
  have hmem : ∀ᵐ θ ∂populationQualityMeasure, θ ∈ sourceQualityDomain :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hcont, hmem] with θ hθ hsource
  have hcontinuous : ContinuousAt (lemmaC4QualityExtension g) θ := by
    simpa only [mem_setOf_eq, not_not] using hθ
  change Function.rightLim (lemmaC4QualityExtension g) θ = g θ
  rw [hcontinuous.continuousWithinAt.rightLim_eq, lemmaC4QualityExtension_eq g hsource]

/-- The value of the canonical representative at a cell's left cut is the
essential matching coefficient of the original function on that cell. -/
theorem sourceRightLimitMatching_eq_cell_essential
    (g : ℝ → ℝ) (hmono : MonotoneOn g sourceQualityDomain)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    sourceRightLimitMatching g a = matchingCellEssentialRate g a b := by
  let F := lemmaC4QualityExtension g
  have hF : Monotone F := lemmaC4QualityExtension_monotone g hmono
  have hlim := matchingCellEssentialRate_right_limit hab (hF.monotoneOn (Ico a b))
  have heq : F '' Ioo a b = g '' Ioo a b := by
    apply Set.image_congr
    intro x hx
    exact lemmaC4QualityExtension_eq g ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  calc
    sourceRightLimitMatching g a = matchingCellEssentialRate F a b :=
      tendsto_nhds_unique (hF.tendsto_rightLim a) hlim
    _ = matchingCellEssentialRate g a b := by
      unfold matchingCellEssentialRate
      rw [heq]

/-- The ordinary closed-cell infimum of the representative is the actual
essential coefficient; this does not identify the original value `g a`. -/
theorem sourceRightLimitMatching_ordinary_closed_infimum
    (g : ℝ → ℝ) (hmono : MonotoneOn g sourceQualityDomain)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    sInf (sourceRightLimitMatching g '' Icc a b) = matchingCellEssentialRate g a b := by
  have hF := lemmaC4QualityExtension_monotone g hmono
  change sInf (Function.rightLim (lemmaC4QualityExtension g) '' Icc a b) = _
  rw [matchingCell_ordinary_infimum_Icc hab (hF.rightLim.monotoneOn (Icc a b))]
  exact sourceRightLimitMatching_eq_cell_essential g hmono ha hab hb

/-- The source's half-open cell has the same ordinary infimum after
canonicalization, equal to the original essential coefficient. -/
theorem sourceRightLimitMatching_ordinary_halfopen_infimum
    (g : ℝ → ℝ) (hmono : MonotoneOn g sourceQualityDomain)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    sInf (sourceRightLimitMatching g '' Ico a b) = matchingCellEssentialRate g a b := by
  have hF := lemmaC4QualityExtension_monotone g hmono
  change sInf (Function.rightLim (lemmaC4QualityExtension g) '' Ico a b) = _
  rw [matchingCell_ordinary_infimum_Ico hab (hF.rightLim.monotoneOn (Ico a b))]
  exact sourceRightLimitMatching_eq_cell_essential g hmono ha hab hb

/-- Canonicalization preserves each actual cell coefficient. -/
theorem sourceRightLimitMatching_cell_essential_invariant
    (g : ℝ → ℝ) (hmono : MonotoneOn g sourceQualityDomain)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    matchingCellEssentialRate (sourceRightLimitMatching g) a b =
      matchingCellEssentialRate g a b := by
  have hF := lemmaC4QualityExtension_monotone g hmono
  have hcont : ContinuousWithinAt (sourceRightLimitMatching g) (Ioi a) a :=
    (continuousWithinAt_rightLim_Ici (hF.tendsto_rightLim a)).mono Ioi_subset_Ici_self
  change matchingCellEssentialRate (Function.rightLim (lemmaC4QualityExtension g)) a b = _
  rw [(matchingCellEssentialRate_eq_left_iff_right_continuous hab
    (hF.rightLim.monotoneOn (Ico a b))).mpr hcont]
  exact sourceRightLimitMatching_eq_cell_essential g hmono ha hab hb

/-- The source coefficient vector is literally the representative's values
at the cuts of any strict finite source partition. -/
theorem sourceEssentialCellCoefficients_eq_rightLimitMatching
    {n : ℕ} (cut : Fin (n + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last n) = 1)
    (g : ℝ → ℝ) (hmono : MonotoneOn g sourceQualityDomain) :
    sourceEssentialCellCoefficients cut g =
      fun i => sourceRightLimitMatching g (cut i.castSucc) := by
  funext i
  have hcell := sourceEssentialCell_closed_cell_subset cut hcut hzero hone i
  have hab := hcut (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have ha := (hcell ⟨le_rfl, hab.le⟩).1
  have hb := (hcell ⟨hab.le, le_rfl⟩).2
  exact (sourceRightLimitMatching_eq_cell_essential g hmono ha hab hb).symm

/-- The whole actual coefficient vector is unchanged by taking right limits. -/
theorem sourceEssentialCellCoefficients_rightLimitMatching_invariant
    {n : ℕ} (cut : Fin (n + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last n) = 1)
    (g : ℝ → ℝ) (hmono : MonotoneOn g sourceQualityDomain) :
    sourceEssentialCellCoefficients cut (sourceRightLimitMatching g) =
      sourceEssentialCellCoefficients cut g := by
  funext i
  have hcell := sourceEssentialCell_closed_cell_subset cut hcut hzero hone i
  have hab := hcut (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have ha := (hcell ⟨le_rfl, hab.le⟩).1
  have hb := (hcell ⟨hab.le, le_rfl⟩).2
  exact sourceRightLimitMatching_cell_essential_invariant g hmono ha hab hb

/-- The original matching function and its canonical representative produce
the same complete conditional empirical-score-gap law almost everywhere,
at every finite horizon. The Bernoulli curve need only satisfy its bounds. -/
theorem sourceRightLimitMatching_floorScoreGapLaw_ae_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (k : ℕ) :
    (fun q => sourcePopulationFloorScoreGapLaw β hβ0 hβ1
      (fun θ => sourceRightLimitMatching g θ.val) k q)
      =ᵐ[populationQualityMeasure.prod populationQualityMeasure]
        (fun q => sourcePopulationFloorScoreGapLaw β hβ0 hβ1 (fun θ => g θ.val) k q) :=
  sourcePopulationFloorScoreGapLaw_ae_eq_of_matching_ae_eq β hβ0 hβ1
    (sourceRightLimitMatching g) g (sourceRightLimitMatching_ae_eq g hg) k

/-- Canonicalization does not change the actual cross-bin finite welfare
objective at any horizon, for the original rating curve and weight. -/
theorem sourceRightLimitMatching_crossBinFiniteObjective_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ) (k : ℕ) :
    sourcePopulationCrossBinFiniteObjective β hβ0 hβ1
        (fun θ => sourceRightLimitMatching g θ.val) w k =
      sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k :=
  sourcePopulationCrossBinFiniteObjective_eq_of_matching_ae_eq β hβ0 hβ1
    (sourceRightLimitMatching g) g (sourceRightLimitMatching_ae_eq g hg) w k

/-- The source complement-error objective is also unchanged, including
endpoint Bernoulli laws and horizons with zero samples. -/
theorem sourceRightLimitMatching_crossBinError_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ) (k : ℕ) :
    sourcePopulationCrossBinError β hβ0 hβ1
        (fun θ => sourceRightLimitMatching g θ.val) w k =
      sourcePopulationCrossBinError β hβ0 hβ1 (fun θ => g θ.val) w k :=
  sourcePopulationCrossBinError_eq_of_matching_ae_eq β hβ0 hβ1
    (sourceRightLimitMatching g) g (sourceRightLimitMatching_ae_eq g hg) w k

/-- The actual gap to achievable welfare is exactly the same function of
time for both representatives; hence every rate assertion refers to the
same population quantity, not a pointwise replacement of raw `g` at cuts. -/
theorem sourceRightLimitMatching_crossBinGap_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ) (k : ℕ) :
    sourcePopulationCrossBinLimitingObjective β w -
        sourcePopulationCrossBinFiniteObjective β hβ0 hβ1
          (fun θ => sourceRightLimitMatching g θ.val) w k =
      sourcePopulationCrossBinLimitingObjective β w -
        sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k :=
  sourcePopulationCrossBinGap_eq_of_matching_ae_eq β hβ0 hβ1
    (sourceRightLimitMatching g) g (sourceRightLimitMatching_ae_eq g hg) w k

/-- The exact source-derived adjacent extended rate is unchanged. The
partition comes from the original rating curve, and coefficient invariance
applies in every effective-level branch, including infinite-rate endpoints. -/
theorem sourceFiniteStepAdjacentExtendedRate_rightLimitMatching_invariant
    (β g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1)
    (hgmono : MonotoneOn g sourceQualityDomain) :
    sourceFiniteStepAdjacentExtendedRate β (sourceRightLimitMatching g) hβmono hβ hfinite =
      sourceFiniteStepAdjacentExtendedRate β g hβmono hβ hfinite := by
  let P := finiteSourcePartition β hβmono hfinite
  unfold sourceFiniteStepAdjacentExtendedRate
  dsimp only
  by_cases hOne : P.M = 1
  · rw [dif_pos hOne, dif_pos hOne]
  · rw [dif_neg hOne, dif_neg hOne]
    by_cases hTwo : P.M = 2
    · rw [dif_pos hTwo, dif_pos hTwo]
      let S : SourceProperFiniteCells 2 β := hTwo ▸ P.toSourceProperFiniteCells hβ
      have hγ := sourceEssentialCellCoefficients_rightLimitMatching_invariant
        S.cut S.cut_strict S.cut_zero S.cut_last g hgmono
      change (if S.level 0 = 0 ∧ S.level 1 = 1 then ⊤ else
          (AppliedModelingLib.Probability.weightedBernoulliClosedThresholdRate
            (sourceEssentialCellCoefficients S.cut (sourceRightLimitMatching g) 1)
            (sourceEssentialCellCoefficients S.cut (sourceRightLimitMatching g) 0)
            (S.level 1) (S.level 0) : WithTop ℝ)) =
        (if S.level 0 = 0 ∧ S.level 1 = 1 then ⊤ else
          (AppliedModelingLib.Probability.weightedBernoulliClosedThresholdRate
            (sourceEssentialCellCoefficients S.cut g 1) (sourceEssentialCellCoefficients S.cut g 0)
            (S.level 1) (S.level 0) : WithTop ℝ))
      rw [hγ]
    · rw [dif_neg hTwo, dif_neg hTwo]
      let m := P.M - 2
      have hm : 0 < m := by
        dsimp only [m]
        have hpos := P.M_pos
        omega
      have hCount : P.M = m + 2 := by
        dsimp only [m]
        have hpos := P.M_pos
        omega
      let S : SourceProperFiniteCells (m + 2) β := hCount ▸ P.toSourceProperFiniteCells hβ
      have hγ := sourceEssentialCellCoefficients_rightLimitMatching_invariant
        S.cut S.cut_strict S.cut_zero S.cut_last g hgmono
      change (sourceGeneralFiniteAdjacentRateObjective hm S.level
          (sourceEssentialCellCoefficients S.cut (sourceRightLimitMatching g)) : WithTop ℝ) =
        (sourceGeneralFiniteAdjacentRateObjective hm S.level
          (sourceEssentialCellCoefficients S.cut g) : WithTop ℝ)
      rw [hγ]

end

end GJ19OptimalBinaryRatingSystems

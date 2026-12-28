import GJ19OptimalBinaryRatingSystems.FourLevelOptimizerObstruction
import GJ19OptimalBinaryRatingSystems.SourceUniformArchiveTransfer
import GJ19OptimalBinaryRatingSystems.SourcePartitionAttainment

/-!
# The archival objective for the four-cell matching jump

Within each open rating cell, the admitted matching jump is constant. Same
assigned probability therefore implies the same Bernoulli law and floor
sample count, off one null cutpoint. Equal-law sampling symmetry cancels the
same-level signed comparisons in the original all-strict-pairs objective.
The resulting finite and limiting identities transfer the ideal raw-optimizer
loss to that archival objective without changing the original matching law.
-/
namespace GJ19OptimalBinaryRatingSystems
noncomputable section
open Set MeasureTheory Filter Topology AppliedModelingLib AppliedModelingLib.Optimization
open AppliedModelingLib.Probability
open scoped Classical BigOperators

/-- The greatest eligible cut is zero exactly below the first interior cut,
including the constant left continuation of the actual curve. -/
theorem fourLevel_cell_index_zero_iff (θ : ℝ) :
    sourceRatingCellIndex (by norm_num : 0 < 4) fourLevelCuts θ = 0 ↔ θ < 1 / 4 := by
  constructor
  · intro hz
    by_contra hnot
    have hge := sourceRatingCellIndex_ge_of_lower_cut_le (by norm_num : 0 < 4)
      fourLevelCuts (1 : Fin 4) (θ := θ) (by simpa [fourLevelCuts] using not_lt.mp hnot)
    rw [hz] at hge
    norm_num at hge
  · intro hθ
    have hmem := sourceRatingCellIndex_mem (by norm_num : 0 < 4) fourLevelCuts θ
    rcases hmem with hz | hcut
    · exact Fin.ext hz
    · have heq : (sourceRatingCellIndex (by norm_num : 0 < 4) fourLevelCuts θ).val = 0 := by
        by_contra hne
        have hidx : (1 : Fin 5) ≤
            (sourceRatingCellIndex (by norm_num : 0 < 4) fourLevelCuts θ).castSucc := by
          change 1 ≤ (sourceRatingCellIndex (by norm_num : 0 < 4) fourLevelCuts θ).val
          omega
        have hquarter := (fourLevelCuts_strict.monotone hidx).trans hcut
        norm_num [fourLevelCuts] at hquarter
        linarith
      exact Fin.ext heq

/-- Strict levels make the actual first-cell characterization visible in the
assigned probability. No interior level is required to be fair. -/
theorem fourLevel_curve_zero_iff (levels : Fin (2 + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels) (θ : ℝ) :
    sourceEndpointRatingCurve fourLevelCuts levels θ = 0 ↔ θ < 1 / 4 := by
  have hfirst : levels (0 : Fin 4) = 0 := hlevels.1
  change levels (sourceRatingCellIndex _ fourLevelCuts θ) = 0 ↔ _
  rw [← hfirst, (sourceEndpointLevels_strictMono hlevels).injective.eq_iff]
  exact fourLevel_cell_index_zero_iff θ

/-- Away from the null jump point, the assigned probability determines the
ORIGINAL matching coefficient for every feasible strict four-level vector. -/
theorem fourLevelJump_eq_rating_band (levels : Fin (2 + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels) (θ : ℝ) (hne : θ ≠ 1 / 4) :
    fourLevelJump θ =
      if sourceEndpointRatingCurve fourLevelCuts levels θ = 0 then 1 / 4 else 3 / 4 := by
  by_cases hfirst : θ < 1 / 4
  · simp only [fourLevelJump, if_pos hfirst.le,
      if_pos ((fourLevel_curve_zero_iff levels hlevels θ).2 hfirst)]
  · have hgt : (1 / 4 : ℝ) < θ := lt_of_le_of_ne (not_lt.mp hfirst) (Ne.symm hne)
    rw [fourLevelJump, if_neg (not_le.mpr hgt),
      if_neg ((fourLevel_curve_zero_iff levels hlevels θ).not.mpr hfirst)]

/-- Same assigned probabilities give equal matching coefficients off the
single exceptional cutpoint. -/
theorem fourLevel_same_level_matching_rate (levels : Fin (2 + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels) (a b : ℝ)
    (ha : a ≠ 1 / 4) (hb : b ≠ 1 / 4)
    (hsame : sourceEndpointRatingCurve fourLevelCuts levels a =
      sourceEndpointRatingCurve fourLevelCuts levels b) :
    fourLevelJump a = fourLevelJump b := by
  rw [fourLevelJump_eq_rating_band levels hlevels a ha,
    fourLevelJump_eq_rating_band levels hlevels b hb, hsame]

private theorem fourLevel_archive_pair_regular_ae :
    ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      (q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain) ∧
        q.1 ≠ 1 / 4 ∧ q.2 ≠ 1 / 4 := by
  have hquality : ∀ᵐ q ∂(populationQualityMeasure.prod populationQualityMeasure),
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain := by
    change ∀ᵐ q ∂((volume.restrict sourceQualityDomain).prod
      (volume.restrict sourceQualityDomain)), q ∈ sourceQualityDomain ×ˢ sourceQualityDomain
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [ae_restrict_of_ae hquality,
    sourcePartitionAttainment_ae_avoid_cut_lines fourLevelCuts] with q hq hcut
  exact ⟨hq, by simpa [fourLevelCuts] using hcut (1 : Fin 5)⟩

/-- The existing identical-law/equal-floor-count symmetry proves zero signed
same-level comparison, including horizons with zero observations. -/
theorem fourLevel_same_level_Pk_zero
    (levels : Fin (2 + 2) → ℝ) (hlevels : BinaryEndpointLevelVector levels)
    (hi lo : sourceQualityDomain) (k : ℕ)
    (hhi : hi.val ≠ 1 / 4) (hlo : lo.val ≠ 1 / 4)
    (hsame : sourceEndpointRatingCurve fourLevelCuts levels hi.val =
      sourceEndpointRatingCurve fourLevelCuts levels lo.val) :
    twoSampleFloorPkObjectiveProb
      (binaryRatingModel
        (fun θ : sourceQualityDomain => sourceEndpointRatingCurve fourLevelCuts levels θ.val)
        (fun θ => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).1)
        (fun θ => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).2))
      (fun θ => fourLevelJump θ.val) hi lo k = 0 := by
  apply ProofBridge.binaryRatingModel_twoSampleFloorPkObjectiveProb_eq_zero_of_equal_successProb_equal_sampleRate
    _ _ _ _ hi lo k hsame
  exact fourLevel_same_level_matching_rate levels hlevels hi.val lo.val hhi hlo hsame

/-- The original archival finite objective for any strict endpoint vector at
the four primary cells, retaining all strictly ordered quality pairs. -/
def fourLevelArchivalFiniteValue (levels : Fin (2 + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels) (w : ℝ × ℝ → ℝ) (k : ℕ) : ℝ :=
  sourcePopulationAllPairsFiniteObjective
    (fun θ => sourceEndpointRatingCurve fourLevelCuts levels θ.val)
    (fun θ => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).1)
    (fun θ => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).2)
    (fun θ => fourLevelJump θ.val) w k

/-- The all-pairs limiting signed value: same-level comparisons contribute
zero. Its status as the actual limit is proved below from the finite law. -/
def fourLevelArchivalLimitingValue (levels : Fin (2 + 2) → ℝ)
    (w : ℝ × ℝ → ℝ) : ℝ :=
  let β := fun θ : sourceQualityDomain => sourceEndpointRatingCurve fourLevelCuts levels θ.val
  ∫ q, if populationSourceExtension β q.1 = populationSourceExtension β q.2
    then 0 else w q ∂lemmaC4SourceOrderedPairMeasure

/-- One law-derived identity handles every feasible level vector and every
horizon. No same-bin cancellation or population-rate certificate is an input. -/
theorem fourLevel_archival_finite_eq_cross
    (levels : Fin (2 + 2) → ℝ) (hlevels : BinaryEndpointLevelVector levels)
    (w : ℝ × ℝ → ℝ) (k : ℕ) :
    fourLevelArchivalFiniteValue levels hlevels w k =
      sourcePopulationCrossBinFiniteObjective
        (fun θ => sourceEndpointRatingCurve fourLevelCuts levels θ.val)
        (fun θ => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).1)
        (fun θ => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).2)
        (fun θ => fourLevelJump θ.val) w k := by
  let β := fun θ : sourceQualityDomain => sourceEndpointRatingCurve fourLevelCuts levels θ.val
  let hβ0 := fun θ : sourceQualityDomain => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).1
  let hβ1 := fun θ : sourceQualityDomain => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).2
  let g := fun θ : sourceQualityDomain => fourLevelJump θ.val
  have hβ : Measurable β :=
    (sourceEndpointRatingCurve_measurable fourLevelCuts levels hlevels).comp measurable_subtype_coe
  let H := {q : ℝ × ℝ | populationSourceExtension β q.1 ≠ populationSourceExtension β q.2}
  have hH : MeasurableSet H :=
    (measurableSet_eq_fun ((populationSourceExtension_measurable β hβ).comp measurable_fst)
      ((populationSourceExtension_measurable β hβ).comp measurable_snd)).compl
  have hcross : sourcePopulationCrossBinSet β = strictUpperPairSet ∩ H := by
    ext q; rfl
  let f := fun q => w q * sourcePopulationPkKernel β hβ0 hβ1 g k q
  unfold fourLevelArchivalFiniteValue sourcePopulationAllPairsFiniteObjective
    sourcePopulationCrossBinFiniteObjective
  change (∫ q in strictUpperPairSet, f q ∂(populationQualityMeasure.prod populationQualityMeasure)) =
    ∫ q in sourcePopulationCrossBinSet β, f q ∂(populationQualityMeasure.prod populationQualityMeasure)
  calc
    _ = ∫ q in strictUpperPairSet, H.indicator f q
        ∂(populationQualityMeasure.prod populationQualityMeasure) := by
      apply integral_congr_ae
      filter_upwards [fourLevel_archive_pair_regular_ae] with q hq
      by_cases hsame : populationSourceExtension β q.1 = populationSourceExtension β q.2
      · let hi : sourceQualityDomain := ⟨q.1, hq.1.1⟩
        let lo : sourceQualityDomain := ⟨q.2, hq.1.2⟩
        have hequal : β hi = β lo := (populationSourceExtension_apply β hi).symm.trans
          (hsame.trans (populationSourceExtension_apply β lo))
        have hkernel : sourcePopulationPkKernel β hβ0 hβ1 g k q = 0 := by
          have hpair := sourcePopulationPkKernel_eq_source_sampled_pair β hβ0 hβ1 g k hi lo
          simpa only [Prod.mk.eta] using hpair.trans
            (fourLevel_same_level_Pk_zero levels hlevels hi lo k hq.2.1 hq.2.2 hequal)
        simp [H, f, hsame, hkernel]
      · simp [H, hsame]
    _ = _ := by rw [setIntegral_indicator hH, hcross]

/-- The explicit all-pairs limiting value equals the same cross-bin mass;
this is an integral identity, not a change to the archival finite objective. -/
theorem fourLevel_archival_limiting_eq_cross
    (levels : Fin (2 + 2) → ℝ) (hlevels : BinaryEndpointLevelVector levels)
    (w : ℝ × ℝ → ℝ) :
    fourLevelArchivalLimitingValue levels w =
      sourcePopulationCrossBinLimitingObjective
        (fun θ => sourceEndpointRatingCurve fourLevelCuts levels θ.val) w := by
  let β := fun θ : sourceQualityDomain => sourceEndpointRatingCurve fourLevelCuts levels θ.val
  have hβ : Measurable β :=
    (sourceEndpointRatingCurve_measurable fourLevelCuts levels hlevels).comp measurable_subtype_coe
  let H := {q : ℝ × ℝ | populationSourceExtension β q.1 ≠ populationSourceExtension β q.2}
  have hH : MeasurableSet H :=
    (measurableSet_eq_fun ((populationSourceExtension_measurable β hβ).comp measurable_fst)
      ((populationSourceExtension_measurable β hβ).comp measurable_snd)).compl
  have hcross : sourcePopulationCrossBinSet β = strictUpperPairSet ∩ H := by ext q; rfl
  unfold fourLevelArchivalLimitingValue sourcePopulationCrossBinLimitingObjective
  change (∫ q in strictUpperPairSet, (if populationSourceExtension β q.1 =
      populationSourceExtension β q.2 then 0 else w q)
    ∂(populationQualityMeasure.prod populationQualityMeasure)) = _
  calc
    _ = ∫ q in strictUpperPairSet, H.indicator w q
        ∂(populationQualityMeasure.prod populationQualityMeasure) := by
      apply integral_congr_ae
      filter_upwards with q
      by_cases hsame : populationSourceExtension β q.1 = populationSourceExtension β q.2
      · simp [H, hsame]
      · simp [H, hsame]
    _ = _ := by rw [setIntegral_indicator hH, hcross]

/-- The displayed archival limiting value is the actual limit of the
unchanged finite all-pairs experiment. -/
theorem fourLevel_archival_finite_tendsto
    (levels : Fin (2 + 2) → ℝ) (hlevels : BinaryEndpointLevelVector levels)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    Tendsto (fourLevelArchivalFiniteValue levels hlevels w) atTop
      (𝓝 (fourLevelArchivalLimitingValue levels w)) := by
  have heq : fourLevelArchivalFiniteValue levels hlevels w =
      sourcePopulationCrossBinFiniteObjective
        (fun θ => sourceEndpointRatingCurve fourLevelCuts levels θ.val)
        (fun θ => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).1)
        (fun θ => (sourceEndpointRatingCurve_probability_bounds fourLevelCuts levels hlevels θ.val).2)
        (fun θ => fourLevelJump θ.val) w :=
    funext (fourLevel_archival_finite_eq_cross levels hlevels w)
  rw [heq, fourLevel_archival_limiting_eq_cross levels hlevels w]
  apply sourcePopulationCrossBinFiniteObjective_tendsto
  · intro a b hab
    exact sourceEndpointRatingCurve_monotone fourLevelCuts levels hlevels hab
  · exact sourceMatchingFunction_quality_measurable fourLevelJump fourLevelJump_source
  · intro θ
    unfold fourLevelJump
    split_ifs <;> norm_num
  · exact (show IntegrableOn w strictUpperPairSet
      (populationQualityMeasure.prod populationQualityMeasure) from hw).mono_set
        (fun _ h => h.1)

/-- Equality of complete gap sequences, derived from the two objective
identities. It holds before any rate or optimizer is chosen. -/
theorem fourLevel_archival_gap_eq_cross
    (levels : Fin (2 + 2) → ℝ) (hlevels : BinaryEndpointLevelVector levels)
    (w : ℝ × ℝ → ℝ) (k : ℕ) :
    fourLevelArchivalLimitingValue levels w - fourLevelArchivalFiniteValue levels hlevels w k =
      sourceEndpointPopulationGap fourLevelCuts levels hlevels fourLevelJump w k := by
  rw [fourLevel_archival_limiting_eq_cross levels hlevels w,
    fourLevel_archival_finite_eq_cross levels hlevels w k]
  rfl

/-- Both compared archival limits equal the same source primary value. -/
theorem fourLevel_archival_same_primary
    (levels : Fin (2 + 2) → ℝ) (hlevels : BinaryEndpointLevelVector levels) :
    fourLevelArchivalLimitingValue levels (fun _ => 2) =
      fourLevelArchivalLimitingValue fourLevelUniform (fun _ => 2) := by
  rw [fourLevel_archival_limiting_eq_cross levels hlevels,
    fourLevel_archival_limiting_eq_cross fourLevelUniform fourLevelUniform_feasible]
  exact fourLevel_same_primary levels hlevels

/-- For these actual designs, the archival limit is precisely the source
partition value already maximized by the equal-quarter primary construction. -/
theorem fourLevel_archival_limiting_eq_primary_value
    (levels : Fin (2 + 2) → ℝ) (hlevels : BinaryEndpointLevelVector levels)
    (w : ℝ × ℝ → ℝ) :
    fourLevelArchivalLimitingValue levels w = sourceWeightedPartitionValue 4 fourLevelCuts w := by
  rw [fourLevel_archival_limiting_eq_cross levels hlevels]
  let S := sourceEndpointRatingCurve_finiteCells fourLevelCuts fourLevelCuts_strict
    (by norm_num [fourLevelCuts]) (by norm_num [fourLevelCuts]) levels hlevels
  exact S.limiting_objective_eq_weighted_partition_value w

/-- Every genuine raw endpoint maximizer loses actual ARCHIVAL population
rate to the same-law, same-primary feasible uniform competitor. -/
theorem fourLevelRaw_maximizer_archival_population_rate_loss
    (levels : Fin (2 + 2) → ℝ)
    (hmax : IsMaximizerOn BinaryEndpointLevelVector
      (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) levels) :
    ∃ rRaw rCompetitor : ℝ,
      0 < rRaw ∧ rRaw < rCompetitor ∧
      HasExponentialRate
        (fun k => fourLevelArchivalLimitingValue levels (fun _ => 2) -
          fourLevelArchivalFiniteValue levels hmax.1 (fun _ => 2) k) rRaw ∧
      HasExponentialRate
        (fun k => fourLevelArchivalLimitingValue fourLevelUniform (fun _ => 2) -
          fourLevelArchivalFiniteValue fourLevelUniform fourLevelUniform_feasible (fun _ => 2) k)
        rCompetitor := by
  obtain ⟨rRaw, rCompetitor, hpos, hlt, hraw, hcomp⟩ :=
    fourLevelRaw_maximizer_population_rate_loss levels hmax
  refine ⟨rRaw, rCompetitor, hpos, hlt, ?_, ?_⟩
  · exact HasExponentialRate.congr_of_forall
      (fun k => (fourLevel_archival_gap_eq_cross levels hmax.1 (fun _ => 2) k).symm) hraw
  · exact HasExponentialRate.congr_of_forall
      (fun k => (fourLevel_archival_gap_eq_cross fourLevelUniform fourLevelUniform_feasible (fun _ => 2) k).symm) hcomp

/-- A raw-prescribed design and a strictly faster SAME-law archival
competitor exist, with equality of their actual primary limiting objectives. -/
theorem fourLevel_raw_prescription_archival_suboptimal_exists :
    ∃ levels : Fin (2 + 2) → ℝ,
      ∃ hmax : IsMaximizerOn BinaryEndpointLevelVector
        (fun t => binaryEndpointAwareAdjacentRateObjective t fourLevelRaw) levels,
      fourLevelArchivalLimitingValue levels (fun _ => 2) =
        fourLevelArchivalLimitingValue fourLevelUniform (fun _ => 2) ∧
      ∃ rRaw rCompetitor : ℝ,
        0 < rRaw ∧ rRaw < rCompetitor ∧
        HasExponentialRate
          (fun k => fourLevelArchivalLimitingValue levels (fun _ => 2) -
            fourLevelArchivalFiniteValue levels hmax.1 (fun _ => 2) k) rRaw ∧
        HasExponentialRate
          (fun k => fourLevelArchivalLimitingValue fourLevelUniform (fun _ => 2) -
            fourLevelArchivalFiniteValue fourLevelUniform fourLevelUniform_feasible (fun _ => 2) k)
          rCompetitor := by
  obtain ⟨levels, hmax⟩ := fourLevelRaw_maximizer_exists
  exact ⟨levels, hmax, fourLevel_archival_same_primary levels hmax.1,
    fourLevelRaw_maximizer_archival_population_rate_loss levels hmax⟩

end
end GJ19OptimalBinaryRatingSystems

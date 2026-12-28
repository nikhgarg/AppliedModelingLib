import GJ19OptimalBinaryRatingSystems.MainTheorems
import GJ19OptimalBinaryRatingSystems.PopulationSpearmanBridge

/-!
# The actual source cross-bin objective converges to its limiting value

Theorem 3.1's bounded-convergence step applies to the actual quality-dependent
floor-count law, without identifying a varying matching function with a cell
infimum. The source-native endpoint below permits every ordered Bernoulli
probability, including zero and one. It derives the pairwise convergence and
requires only an integrable objective weight, not a supplied LDP certificate.

This proves limiting-value convergence, not the ordinary-cell-infimum rate
formula. It uses the settled cross-bin comparison domain, not cancellation of
same-level pairs with potentially different sample counts.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability Filter MeasureTheory Topology

private theorem floorPk_tendsto_one_of_left_tail
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller) {rate : ℝ}
    (C : ExponentialRateCertificate
      (twoSampleFloorScoreGapLeftTailProb (binaryRatingModel β hβ0 hβ1) g hi lo)
      rate) (hrate : 0 < rate) :
    Tendsto (twoSampleFloorPkObjectiveProb (binaryRatingModel β hβ0 hβ1) g hi lo)
      atTop (𝓝 1) := by
  have Cerror := twoSampleFloorPkComplementError_exponentialRateCertificate_of_leftTail
    (binaryRatingModel β hβ0 hβ1) g hi lo C
  have Cgap : ExponentialRateCertificate
      (fun k => 1 - twoSampleFloorPkObjectiveProb (binaryRatingModel β hβ0 hβ1)
        g hi lo k) rate := by
    apply ExponentialRateCertificate.congr _ Cerror
    filter_upwards with k
    exact (twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb
      (binaryRatingModel β hβ0 hβ1) g hi lo k).symm
  exact Cgap.tendsto_one_of_one_sub_pos_rate hrate

/-- The actual signed floor-score comparison tends to one for every strictly
ordered Bernoulli pair, including the deterministic endpoint pair. -/
theorem binaryFloorPk_tendsto_one_of_strict_success
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller)
    (hgHi : 0 < g hi) (hgLo : 0 < g lo) (hβlt : β lo < β hi) :
    Tendsto (twoSampleFloorPkObjectiveProb (binaryRatingModel β hβ0 hβ1) g hi lo)
      atTop (𝓝 1) := by
  by_cases hlo : β lo = 0
  · by_cases hhi : β hi = 1
    · have hcountHi := AppliedModelingLib.Math.tendsto_nat_floor_mul_const_atTop hgHi
      have hcountLo := AppliedModelingLib.Math.tendsto_nat_floor_mul_const_atTop hgLo
      have hnHi := hcountHi.eventually (eventually_gt_atTop 0)
      have hnLo := hcountLo.eventually (eventually_gt_atTop 0)
      have heq : ∀ᶠ k : ℕ in atTop,
          twoSampleFloorPkObjectiveProb (binaryRatingModel β hβ0 hβ1) g hi lo k = 1 := by
        filter_upwards [hnHi, hnLo] with k hkHi hkLo
        exact realBinaryRatingLDPModel_twoSamplePkObjectiveProb_eq_one_of_one_zero
          β hβ0 hβ1 hi lo hhi hlo
          (floorSampleCount g hi k) (floorSampleCount g lo k) hkHi hkLo
      exact (tendsto_congr' heq).2 tendsto_const_nhds
    · have hpHi0 : 0 < β hi := by simpa [hlo] using hβlt
      have hpHi1 : β hi < 1 := lt_of_le_of_ne (hβ1 hi) hhi
      apply floorPk_tendsto_one_of_left_tail β hβ0 hβ1 g hi lo
        (binaryRatingModel_floorScoreGapLeftTail_exponentialRateCertificate_of_low_success_zero
          β hβ0 hβ1 g hi lo hgHi hpHi0 hpHi1 hlo)
      exact mul_pos hgHi (neg_pos.mpr (Real.log_neg (sub_pos.mpr hpHi1)
        (by linarith)))
  · have hpLo0 : 0 < β lo := lt_of_le_of_ne (hβ0 lo) (Ne.symm hlo)
    by_cases hhi : β hi = 1
    · have hpLo1 : β lo < 1 := by simpa [hhi] using hβlt
      apply floorPk_tendsto_one_of_left_tail β hβ0 hβ1 g hi lo
        (binaryRatingModel_floorScoreGapLeftTail_exponentialRateCertificate_of_high_success_one
          β hβ0 hβ1 g hi lo hgHi hgLo hhi hpLo0 hpLo1)
      exact mul_pos hgLo (neg_pos.mpr (Real.log_neg hpLo0 hpLo1))
    · have hpHi1 : β hi < 1 := lt_of_le_of_ne (hβ1 hi) hhi
      apply floorPk_tendsto_one_of_left_tail β hβ0 hβ1 g hi lo
        (binaryRatingModel_floorScoreGapLeftTail_exponentialRateCertificate_of_weighted_common_threshold_pair
          β hβ0 hβ1 g hi lo hgHi hgLo (hpLo0.trans hβlt) hpHi1 hpLo0
          (hβlt.trans hpHi1) hβlt.le)
      exact weightedBernoulliClosedThresholdRate_pos_of_lt hgHi hgLo hpLo0 hβlt hpHi1

/-- Strict quality pairs whose source-assigned rating probabilities differ. -/
def sourcePopulationCrossBinSet (β : sourceQualityDomain → ℝ) : Set (ℝ × ℝ) :=
  {q | q.2 < q.1 ∧ populationSourceExtension β q.1 ≠ populationSourceExtension β q.2}

theorem sourcePopulationCrossBinSet_measurable
    (β : sourceQualityDomain → ℝ) (hβ : Measurable β) :
    MeasurableSet (sourcePopulationCrossBinSet β) := by
  apply (measurableSet_lt measurable_snd measurable_fst).inter
  have hhi : Measurable (fun q : ℝ × ℝ => populationSourceExtension β q.1) :=
    (populationSourceExtension_measurable β hβ).comp measurable_fst
  have hlo : Measurable (fun q : ℝ × ℝ => populationSourceExtension β q.2) :=
    (populationSourceExtension_measurable β hβ).comp measurable_snd
  exact (hhi.stronglyMeasurable.measurableSet_eq_fun hlo.stronglyMeasurable).compl

/-- The actual finite-horizon cross-bin objective, with the source floor law. -/
def sourcePopulationCrossBinFiniteObjective
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : sourceQualityDomain → ℝ) (weight : ℝ × ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ q in sourcePopulationCrossBinSet β, weight q * sourcePopulationPkKernel β hβ0 hβ1 g k q
    ∂(populationQualityMeasure.prod populationQualityMeasure)

/-- Its limiting value depends on the rating partition, not on matching rates. -/
def sourcePopulationCrossBinLimitingObjective
    (β : sourceQualityDomain → ℝ) (weight : ℝ × ℝ → ℝ) : ℝ :=
  ∫ q in sourcePopulationCrossBinSet β, weight q
    ∂(populationQualityMeasure.prod populationQualityMeasure)

/-- The actual cross-bin objective error, computed from the same source
Bernoulli floor-count sampling law as the finite objective. -/
def sourcePopulationCrossBinError
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : sourceQualityDomain → ℝ) (weight : ℝ × ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ q in sourcePopulationCrossBinSet β,
    weight q * twoSampleFloorPkComplementErrorProb
      (binaryRatingModel (populationSourceExtension β)
        (populationSourceExtension_nonneg β hβ0)
        (populationSourceExtension_le_one β hβ1))
      (populationSourceExtension g) q.1 q.2 k
    ∂(populationQualityMeasure.prod populationQualityMeasure)

/-- The literal source objective gap equals the error integral of its own
sampling law. This is an identity proved from the definitions, not an input
to a source-shaped exponential-rate wrapper. -/
theorem sourcePopulationCrossBinLimitingObjective_sub_finite_eq_error
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβ : Measurable β) (g : sourceQualityDomain → ℝ) (hg : Measurable g)
    (weight : ℝ × ℝ → ℝ)
    (hw : IntegrableOn weight (sourcePopulationCrossBinSet β)
      (populationQualityMeasure.prod populationQualityMeasure)) (k : ℕ) :
    sourcePopulationCrossBinLimitingObjective β weight -
        sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 g weight k =
      sourcePopulationCrossBinError β hβ0 hβ1 g weight k := by
  let M := binaryRatingModel (populationSourceExtension β)
    (populationSourceExtension_nonneg β hβ0) (populationSourceExtension_le_one β hβ1)
  have hK := population_binaryFloorPk_measurable (populationSourceExtension β)
    (populationSourceExtension g) (populationSourceExtension_nonneg β hβ0)
    (populationSourceExtension_le_one β hβ1)
    (populationSourceExtension_measurable β hβ) (populationSourceExtension_measurable g hg) k
  have hfinite : IntegrableOn
      (fun q => weight q * sourcePopulationPkKernel β hβ0 hβ1 g k q)
      (sourcePopulationCrossBinSet β)
      (populationQualityMeasure.prod populationQualityMeasure) := by
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul hK.aestronglyMeasurable)
    filter_upwards with q
    change ‖weight q * twoSampleFloorPkObjectiveProb M
      (populationSourceExtension g) q.1 q.2 k‖ ≤ ‖weight q‖
    rw [norm_mul]
    have hb := twoSampleFloorPkObjectiveProb_abs_le_one M
      (populationSourceExtension g) q.1 q.2 k
    calc
      _ ≤ ‖weight q‖ * 1 := mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using hb) (norm_nonneg _)
      _ = _ := mul_one _
  unfold sourcePopulationCrossBinLimitingObjective sourcePopulationCrossBinFiniteObjective
    sourcePopulationCrossBinError
  rw [← integral_sub hw hfinite]
  apply integral_congr_ae
  filter_upwards with q
  rw [twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb]
  change weight q - weight q * twoSampleFloorPkObjectiveProb M
      (populationSourceExtension g) q.1 q.2 k =
    weight q * (1 - twoSampleFloorPkObjectiveProb M
      (populationSourceExtension g) q.1 q.2 k)
  ring

/-- Bounded convergence of the literal source floor law on cross-bin quality
pairs. The weight needs only integrability, and matching rates may vary within
each rating bin. No pairwise-limit or large-deviation certificate is an input. -/
theorem sourcePopulationCrossBinFiniteObjective_tendsto
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβmono : Monotone β) (g : sourceQualityDomain → ℝ)
    (hgmeas : Measurable g) (hgpos : ∀ θ, 0 < g θ)
    (weight : ℝ × ℝ → ℝ)
    (hw : IntegrableOn weight (sourcePopulationCrossBinSet β)
      (populationQualityMeasure.prod populationQualityMeasure)) :
    Tendsto (sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 g weight) atTop
      (𝓝 (sourcePopulationCrossBinLimitingObjective β weight)) := by
  classical
  let βe := populationSourceExtension β
  let ge := populationSourceExtension g
  let M := binaryRatingModel βe (populationSourceExtension_nonneg β hβ0)
    (populationSourceExtension_le_one β hβ1)
  have hset := sourcePopulationCrossBinSet_measurable β hβmono.measurable
  have hK : ∀ k, Measurable (sourcePopulationPkKernel β hβ0 hβ1 g k) := by
    intro k
    exact population_binaryFloorPk_measurable βe ge
      (populationSourceExtension_nonneg β hβ0)
      (populationSourceExtension_le_one β hβ1)
      (populationSourceExtension_measurable β hβmono.measurable)
      (populationSourceExtension_measurable g hgmeas) k
  have hqualities : ∀ᵐ q ∂(populationQualityMeasure.prod populationQualityMeasure),
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain := by
    change ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))),
        q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  unfold sourcePopulationCrossBinFiniteObjective sourcePopulationCrossBinLimitingObjective
  apply tendsto_integral_of_dominated_convergence (fun q => ‖weight q‖)
  · intro k
    exact hw.aestronglyMeasurable.mul (hK k).aestronglyMeasurable
  · exact hw.norm
  · intro k
    filter_upwards with q
    rw [norm_mul]
    have hb := twoSampleFloorPkObjectiveProb_abs_le_one M ge q.1 q.2 k
    change ‖weight q‖ * ‖twoSampleFloorPkObjectiveProb M ge q.1 q.2 k‖ ≤ ‖weight q‖
    calc
      _ ≤ ‖weight q‖ * 1 := mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using hb) (norm_nonneg _)
      _ = _ := mul_one _
  · filter_upwards [ae_restrict_of_ae hqualities, ae_restrict_mem hset] with q hq hcross
    let hi : sourceQualityDomain := ⟨q.1, hq.1⟩
    let lo : sourceQualityDomain := ⟨q.2, hq.2⟩
    have hβhi : βe q.1 = β hi := populationSourceExtension_apply β hi
    have hβlo : βe q.2 = β lo := populationSourceExtension_apply β lo
    have hghi : ge q.1 = g hi := populationSourceExtension_apply g hi
    have hglo : ge q.2 = g lo := populationSourceExtension_apply g lo
    have hβorder : β lo < β hi := by
      apply lt_of_le_of_ne (hβmono (show lo ≤ hi from hcross.1.le))
      intro heq
      have hne : βe q.1 ≠ βe q.2 := hcross.2
      apply hne
      rw [hβhi, hβlo]
      exact heq.symm
    have hp := binaryFloorPk_tendsto_one_of_strict_success βe
      (populationSourceExtension_nonneg β hβ0) (populationSourceExtension_le_one β hβ1)
      ge q.1 q.2
      (by rw [hghi]; exact hgpos hi) (by rw [hglo]; exact hgpos lo)
      (by rw [hβhi, hβlo]; exact hβorder)
    simpa only [mul_one] using tendsto_const_nhds.mul hp

/-- Theorem 3.1 Part 1 for source-monotone ratings and a source matching
function. The full actual law is used; no constant-within-bin assumption or
ordinary/essential-infimum identification is required for this limit. -/
theorem theorem31_source_matching_cross_bin_objective_tendsto
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβmono : Monotone β) (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (weight : ℝ × ℝ → ℝ)
    (hw : IntegrableOn weight (sourcePopulationCrossBinSet β)
      (populationQualityMeasure.prod populationQualityMeasure)) :
    Tendsto (sourcePopulationCrossBinFiniteObjective β hβ0 hβ1
      (fun θ => g θ.val) weight) atTop
      (𝓝 (sourcePopulationCrossBinLimitingObjective β weight)) := by
  apply sourcePopulationCrossBinFiniteObjective_tendsto β hβ0 hβ1 hβmono
    (fun θ => g θ.val) (sourceMatchingFunction_quality_measurable g hg) _ weight hw
  obtain ⟨c, hc, hbound⟩ := hg.2.2
  intro θ
  exact hc.trans (hbound θ.val θ.property)

end

end GJ19OptimalBinaryRatingSystems

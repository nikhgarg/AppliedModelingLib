import PZMH20PerformativePrediction.SourceDataSupportRERMSampling

/-!
# All-dimensional concentration at a proved uniform moment-class gate

The law-independent moment gate is fixed before the target deviation. Capping
that deviation at its strictly positive gate radius supplies the required
small-deviation inequality for every target. Existing regional effective
counts then give actual selected-shell failure budgets in each positive
Euclidean dimension, without an unresolved existential gate implication.
-/

namespace PZMH20PerformativePrediction.SourceAllDimensionalCappedSampling

open AppliedModelingLib MeasureTheory ProbabilityTheory Probability
open scoped ENNReal

/-- The existing all-dimensional effective count at the canonical capped
raw/scaled tolerance and the requested confidence allocation. -/
noncomputable def cappedCountSchedule
    (dimension cutoff : ℕ) (eta alpha gamma momentBound tailBound scaledDeviation : ℝ)
    (failureBudget radiusSchedule : ℕ → ℝ) : ℕ → ℕ := fun round =>
  pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
    tailBound
    (pOneFournierGuillinUniformCappedDeviation
      dimension eta alpha gamma momentBound scaledDeviation)
    (pOneFournierGuillinUniformCappedScaledDeviation
      dimension eta alpha gamma momentBound scaledDeviation)
    (Math.expConfidenceForHalfBudget (failureBudget round))
    (radiusSchedule round) (failureBudget round / 2)

/--
The canonical capped schedule gives an unconditional all-dimensional
selected-shell concentration bound for every law in the uniform moment class.
-/
theorem uniform_selected_shell_certificate_le
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound scaledDeviation tailBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (htailBound_pos : 0 < tailBound)
    (htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (failureBudget radiusSchedule : ℕ → ℝ)
    (hfailureBudget : ∀ round, 0 < failureBudget round) :
    ∀ round (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension))),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
        (cappedCountSchedule
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation
          failureBudget radiusSchedule round)).real
        (pOneFournierGuillinSelectedShellPartitionCertificate dimension law
          (cappedCountSchedule
            dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation
            failureBudget radiusSchedule round)
          eta (pOneFournierGuillinUniformCappedDeviation
            dimension eta alpha gamma momentBound scaledDeviation)
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff
            (cappedCountSchedule
              dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation
              failureBudget radiusSchedule round)
            law (Math.expConfidenceForHalfBudget (failureBudget round)))
          (Math.expConfidenceForHalfBudget (failureBudget round))) ≤ failureBudget round := by
  intro round law hmoment
  let confidence := Math.expConfidenceForHalfBudget (failureBudget round)
  let tolerance := failureBudget round / 2
  let cappedDeviation :=
    pOneFournierGuillinUniformCappedDeviation
      dimension eta alpha gamma momentBound scaledDeviation
  let cappedScaledDeviation :=
    pOneFournierGuillinUniformCappedScaledDeviation
      dimension eta alpha gamma momentBound scaledDeviation
  let count := pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha
    gamma tailBound cappedDeviation cappedScaledDeviation confidence (radiusSchedule round) tolerance
  have hconfidence : 0 ≤ confidence := Math.expConfidenceForHalfBudget_nonneg _
  have htolerance : 0 < tolerance := half_pos (hfailureBudget round)
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
      tailBound cappedDeviation cappedScaledDeviation confidence (radiusSchedule round) tolerance)
  letI : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp hcount
  have hcappedSpec := pOneFournierGuillinCappedScaledDeviation_spec
    (pOneFournierGuillinUniformAllShellMassGateScale
      dimension eta alpha gamma momentBound)
    (eta := eta) hscaled_pos hscaled_le_one
  have hcapped_pos : 0 < cappedScaledDeviation := by
    simpa [cappedScaledDeviation, pOneFournierGuillinUniformCappedScaledDeviation] using
      hcappedSpec.1
  have hcapped_le_one : cappedScaledDeviation ≤ 1 := by
    simpa [cappedScaledDeviation, pOneFournierGuillinUniformCappedScaledDeviation] using
      hcappedSpec.2.1
  have hcapped_gate : cappedScaledDeviation ≤
      pOneFournierGuillinHeadGateRadius eta
        (pOneFournierGuillinUniformAllShellMassGateScale
          dimension eta alpha gamma momentBound) := by
    simpa [cappedScaledDeviation, pOneFournierGuillinUniformCappedScaledDeviation] using
      hcappedSpec.2.2
  have hcapped_eq : cappedScaledDeviation =
      cappedDeviation * Real.rpow 2 (-(1 + eta)) := by
    simpa [cappedScaledDeviation, cappedDeviation,
      pOneFournierGuillinUniformCappedScaledDeviation,
      pOneFournierGuillinUniformCappedDeviation] using
      (pOneFournierGuillinCappedScaledDeviation_eq
        (pOneFournierGuillinUniformAllShellMassGateScale
          dimension eta alpha gamma momentBound)
        (eta := eta) (scaledDeviation := scaledDeviation))
  have htailActual := htailEnvelope law hmoment
  have htailActual_pos : 0 < fifthOrderExponentialRadialTailConstant law alpha gamma :=
    fifthOrderExponentialRadialTailConstant_pos law hgamma_pos
      hmoment.hasExponentialRadialMoment
  obtain ⟨hboundedRate, hheadRate, htailRate⟩ :=
    pOneFournierGuillinAllDimensionalAllShellSquareRateGates dimension cutoff heta_pos hgamma_pos
      htailBound_pos hcapped_pos halpha_gap
      (eta := eta) (alpha := alpha) (tailBound := tailBound)
      (deviation := cappedDeviation) (confidence := confidence)
      (radius := radiusSchedule round) (tolerance := tolerance)
  have hnumerator_nonneg :
      0 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        cappedScaledDeviation ^ 2 := by
    positivity
  have hboundedRateActual :
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        cappedScaledDeviation ^ 2 /
          (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) := by
    apply hboundedRate.trans
    apply div_le_div_of_nonneg_left hnumerator_nonneg
    · exact mul_pos (by norm_num) htailActual_pos
    · exact mul_le_mul_of_nonneg_left htailActual (by norm_num)
  have hcertificate :=
    pOneFournierGuillin_uniformSelectedShellPartitionCertificateEffectiveHead_le_of_uniformGateScale
      dimension cutoff (by omega) heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
      confidence hconfidence count hcount law hmoment hcapped_eq hcapped_pos hcapped_le_one
      hcapped_gate hboundedRateActual hheadRate htailRate
  have hmassActual :=
    pOneFournierGuillinAllShellMassSquareRateBudget_le_uniform_of_tail_le
      law count eta cappedDeviation cappedScaledDeviation alpha gamma tailBound hgamma_pos
      hmoment.hasExponentialRadialMoment htailBound_pos htailActual
  have hmassUniform :=
    pOneFournierGuillinAllDimensionalAllShellMassBudget_le dimension cutoff heta_pos
      (by
        have hdecay : 0 < Real.rpow 2 (-(1 + eta)) :=
          Real.rpow_pos_of_pos (by norm_num) _
        have hproduct : 0 < cappedDeviation * Real.rpow 2 (-(1 + eta)) := by
          simpa [hcapped_eq] using hcapped_pos
        exact pos_of_mul_pos_left hproduct hdecay.le)
      hcapped_pos hgamma_pos htailBound_pos htolerance
      (eta := eta) (alpha := alpha) (tailBound := tailBound)
      (confidence := confidence) (radius := radiusSchedule round)
  change (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (pOneFournierGuillinSelectedShellPartitionCertificate dimension law count eta cappedDeviation
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
        confidence) ≤ failureBudget round
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (pOneFournierGuillinSelectedShellPartitionCertificate dimension law count eta cappedDeviation
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
          confidence) ≤
        pOneFournierGuillinAllShellMassSquareRateBudget law count eta cappedDeviation
          cappedScaledDeviation alpha gamma + Real.exp (-confidence) := hcertificate
    _ ≤ pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta cappedDeviation
          cappedScaledDeviation gamma tailBound + Real.exp (-confidence) := by
      simpa [add_comm] using add_le_add_left hmassActual (Real.exp (-confidence))
    _ ≤ tolerance + Real.exp (-confidence) := by
      simpa [add_comm] using add_le_add_left hmassUniform (Real.exp (-confidence))
    _ ≤ tolerance + tolerance := by
      simpa [confidence, tolerance, add_comm] using
        add_le_add_right
          (Math.exp_neg_expConfidenceForHalfBudget_le_half (hfailureBudget round)) tolerance
    _ = failureBudget round := by
      dsimp [tolerance]
      ring

/-- Every actual scheduled batch has positive finite size. -/
theorem cappedCountSchedule_pos
    (dimension cutoff : ℕ) (eta alpha gamma momentBound tailBound scaledDeviation : ℝ)
    (failureBudget radiusSchedule : ℕ → ℝ) (round : ℕ) :
    0 < cappedCountSchedule dimension cutoff eta alpha gamma momentBound tailBound
      scaledDeviation failureBudget radiusSchedule round := by
  exact lt_of_lt_of_le zero_lt_one
    (one_le_pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
      tailBound (pOneFournierGuillinUniformCappedDeviation dimension eta alpha gamma momentBound scaledDeviation)
      (pOneFournierGuillinUniformCappedScaledDeviation dimension eta alpha gamma momentBound scaledDeviation)
      (Math.expConfidenceForHalfBudget (failureBudget round)) (radiusSchedule round)
      (failureBudget round/2))

/-- The source's inverse-square failure allocation and one common compact-head
budget specialize the same capped count. -/
noncomputable def theorem310CappedCount
    (dimension cutoff : ℕ)
    (eta alpha gamma momentBound tailBound scaledDeviation p headTolerance : ℝ) : ℕ → ℕ :=
  cappedCountSchedule dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation
    (theorem310FailureBudget p) (fun _ => headTolerance)

/-- The source batch schedule stays positive at every adaptive round. -/
theorem theorem310CappedCount_pos
    (dimension cutoff : ℕ)
    (eta alpha gamma momentBound tailBound scaledDeviation p headTolerance : ℝ) (round : ℕ) :
    0 < theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
      scaledDeviation p headTolerance round :=
  cappedCountSchedule_pos dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation
    (theorem310FailureBudget p) (fun _ => headTolerance) round

end PZMH20PerformativePrediction.SourceAllDimensionalCappedSampling

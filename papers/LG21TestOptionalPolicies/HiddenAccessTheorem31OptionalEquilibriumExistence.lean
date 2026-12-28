import LG21TestOptionalPolicies.HiddenAccessTheorem31ReportRequiredEquilibriumExistence

/-!
# A uniform reporting root for optional Gaussian testing

The scalar affine mixture crossing supplies one centered score offset.
Translating the Gaussian score law and both conditional means gives the same
reporting indifference equation at every public base. No consistency predicate
or diagnostic equilibrium carrier is used as actual PBO evidence.
-/

namespace LG21TestOptionalPolicies

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-- One scalar offset solves the literal optional no-report mixture equation
simultaneously at every public base. The offset may have either sign. -/
theorem lg21HiddenAccessOptional_exists_uniform_scoreMixtureRoot
    {Base : Type*} [MeasurableSpace Base]
    (baseMean : Base → ℝ) (hbaseMean : Measurable baseMean)
    (baseVariance noiseVariance : ℝ)
    (hbaseVariance : 0 < baseVariance) (hnoiseVariance : 0 < noiseVariance)
    (accessFraction : ℝ) (hC_nonneg : 0 ≤ accessFraction)
    (hC_lt_one : accessFraction < 1) :
    ∃ gap : ℝ, ∀ publicBase,
      lg21OptionalNoReportMixtureEstimate
        accessFraction (baseMean publicBase)
        (lg21HiddenAccessGaussianScoreLaw (baseMean publicBase)
          (baseVariance + noiseVariance) (add_pos hbaseVariance hnoiseVariance))
        (fun cutoff => lg21OptionalFullBaseNoReportValue
          baseMean hbaseMean baseVariance noiseVariance cutoff publicBase)
        (baseMean publicBase + gap) =
      lg21OptionalRawGaussianPosteriorMean baseMean hbaseMean baseVariance
        noiseVariance publicBase (baseMean publicBase + gap) := by
  let beta := gaussianSignalWeight baseVariance noiseVariance
  let gamma := gaussianSignalPriorWeight baseVariance noiseVariance
  let scoreLaw := lg21HiddenAccessGaussianScoreLaw 0
    (baseVariance + noiseVariance) (add_pos hbaseVariance hnoiseVariance)
  have hbeta : 0 < beta := gaussianSignalWeight_pos hbaseVariance hnoiseVariance
  have hweights : gamma + beta = 1 := by
    dsimp [gamma, beta, gaussianSignalPriorWeight, gaussianSignalWeight]
    field_simp [ne_of_gt (add_pos hbaseVariance hnoiseVariance)]
    ring
  obtain ⟨_witness, cutoff, hroot, _hresponse, _hshape⟩ :=
    paper_theorem3_1_report_required_affine_source_witness_of_no_take_mixture
      (Base := Unit) (fun _ => 0) (fun _ => beta) (fun _ => hbeta)
      (fun _ => accessFraction) (fun _ => 0) (fun _ => scoreLaw)
      (fun _ => hC_nonneg) (fun _ => hC_lt_one)
  let gap := cutoff ()
  have hcentered : lg21OptionalNoReportMixtureEstimate accessFraction 0 scoreLaw
      (fun value => beta * standardGaussianLowerTailMean scoreLaw value) gap =
      beta * gap := by
    simpa [gap] using hroot ()
  refine ⟨gap, ?_⟩
  intro publicBase
  let mean := baseMean publicBase
  let shiftedLaw := lg21HiddenAccessGaussianScoreLaw mean
    (baseVariance + noiseVariance) (add_pos hbaseVariance hnoiseVariance)
  have hstandardize : shiftedLaw.standardize (mean + gap) = scoreLaw.standardize gap := by
    dsimp [shiftedLaw, scoreLaw, lg21HiddenAccessGaussianScoreLaw,
      GaussianScaleLaw.standardize]
    ring
  have hcdf : standardGaussianCDFAPI.normalCDF shiftedLaw (mean + gap) =
      standardGaussianCDFAPI.normalCDF scoreLaw gap := by
    change standardGaussianCDF (shiftedLaw.standardize (mean + gap)) =
      standardGaussianCDF (scoreLaw.standardize gap)
    rw [hstandardize]
  have hlower : standardGaussianLowerTailMean shiftedLaw (mean + gap) =
      mean + standardGaussianLowerTailMean scoreLaw gap := by
    unfold standardGaussianLowerTailMean
    rw [hstandardize]
    dsimp [shiftedLaw, scoreLaw, lg21HiddenAccessGaussianScoreLaw]
    ring
  have hselected : lg21OptionalFullBaseNoReportValue
      baseMean hbaseMean baseVariance noiseVariance (mean + gap) publicBase =
      mean + beta * standardGaussianLowerTailMean scoreLaw gap := by
    rw [lg21OptionalFullBaseNoReportValue_eq_affine_standardGaussianLowerTailMean
      baseMean hbaseMean baseVariance noiseVariance hbaseVariance hnoiseVariance]
    change gamma * mean + beta * standardGaussianLowerTailMean shiftedLaw (mean + gap) = _
    rw [hlower]
    calc
      gamma * mean + beta * (mean + standardGaussianLowerTailMean scoreLaw gap) =
          (gamma + beta) * mean + beta * standardGaussianLowerTailMean scoreLaw gap := by ring
      _ = mean + beta * standardGaussianLowerTailMean scoreLaw gap := by rw [hweights]; ring
  have hdenominator : (1 - accessFraction) +
      accessFraction * standardGaussianCDFAPI.normalCDF scoreLaw gap ≠ 0 :=
    ne_of_gt (lg21OptionalNoReportMixtureEstimate_denominator_pos
      hC_nonneg hC_lt_one scoreLaw gap)
  change lg21OptionalNoReportMixtureEstimate accessFraction mean shiftedLaw
    (fun value => lg21OptionalFullBaseNoReportValue
      baseMean hbaseMean baseVariance noiseVariance value publicBase) (mean + gap) = _
  calc
    lg21OptionalNoReportMixtureEstimate accessFraction mean shiftedLaw
        (fun value => lg21OptionalFullBaseNoReportValue
          baseMean hbaseMean baseVariance noiseVariance value publicBase) (mean + gap) =
        mean + lg21OptionalNoReportMixtureEstimate accessFraction 0 scoreLaw
          (fun value => beta * standardGaussianLowerTailMean scoreLaw value) gap := by
            unfold lg21OptionalNoReportMixtureEstimate
            dsimp only
            rw [hcdf, hselected]
            field_simp [hdenominator]
            ring
    _ = mean + beta * gap := by rw [hcentered]
    _ = lg21OptionalRawGaussianPosteriorMean baseMean hbaseMean baseVariance
        noiseVariance publicBase (baseMean publicBase + gap) := by
          rw [lg21_optional_rawGaussianPosteriorMean_eq_affine]
          change mean + beta * gap = beta * (mean + gap) + gamma * mean
          calc
            mean + beta * gap = (gamma + beta) * mean + beta * gap := by rw [hweights]; ring
            _ = beta * (mean + gap) + gamma * mean := by ring


end

end LG21TestOptionalPolicies

namespace LG21TestOptionalPolicies

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- An all-taking optional-reporting literal Gaussian equilibrium exists.
Its score-stage response is pointwise, and its measurable report cutoff chooses
reporting at indifference. No local-entry stability predicate is assumed. -/
theorem lg21ContinuousGaussianPopulation_exists_optional_literalEquilibrium
    {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (hnoAccess : 0 < M.accessLaw {false})
    (testFeature : Feature) (hpriorVariance : 0 < (M.priorVariance : ℝ))
    (hnonTestNoiseVariance : ∀ feature : LG21NonTestFeature Feature testFeature,
      0 < (M.noiseVariance feature.1 : ℝ))
    (htestNoiseVariance : 0 < (M.noiseVariance testFeature : ℝ)) :
    ∃ E : LG21HiddenAccessLiteralSourceEquilibriumAE M testFeature,
      E.OptionalReportBestResponseAE ∧
      (0 < lg21ContinuousGaussianPopulationLaw M
        (lg21HiddenAccessOptionalReportEvent testFeature E.takeDecision E.reportDecision)) ∧
      (∀ skill publicBase, E.takeDecision skill publicBase = true) ∧
      ∃ threshold : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ,
        Measurable threshold ∧
        (∀ publicBase score, E.reportDecision publicBase score = true ↔
          threshold publicBase ≤ score) ∧
        (∀ publicBase, E.noReportPayoff publicBase =
          E.reportedPayoff publicBase (threshold publicBase)) := by
  letI : IsProbabilityMeasure M.accessLaw := M.accessLaw_isProbability
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor⟩ :=
    lg21ContinuousGaussianPopulation_exists_fullBaseGaussian_scoreSkill_factorization
      M haccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  letI : IsProbabilityMeasure baseLaw := hbaseLaw
  letI : IsMarkovKernel (gaussianSignalJointKernel
      baseMean hbaseMean baseVariance (M.noiseVariance testFeature : ℝ)) :=
    gaussianSignalJointKernel_isMarkov
      baseMean hbaseMean baseVariance (M.noiseVariance testFeature : ℝ)
  have hC_lt_one : (M.accessLaw {true}).toReal < 1 := by
    have hnoAccessReal := ENNReal.toReal_pos (ne_of_gt hnoAccess)
      (measure_ne_top M.accessLaw {false})
    rw [lg21HiddenAccess_accessLaw_false_toReal_eq_one_sub_true M] at hnoAccessReal
    linarith
  obtain ⟨gap, hscalarRoot⟩ := lg21HiddenAccessOptional_exists_uniform_scoreMixtureRoot
    baseMean hbaseMean baseVariance (M.noiseVariance testFeature : ℝ)
    hbaseVariance htestNoiseVariance (M.accessLaw {true}).toReal
    ENNReal.toReal_nonneg hC_lt_one
  let candidate := lg21HiddenAccessAllTakeMeanGapScoreCandidate
    baseMean hbaseMean baseVariance (M.noiseVariance testFeature : ℝ)
    (M.accessLaw {false}) (M.accessLaw {true})
    (measure_ne_top _ _) (measure_ne_top _ _) gap
  let threshold := fun publicBase => baseMean publicBase + gap
  let take := lg21HiddenAccessAllTake (Feature := Feature) testFeature
  let report := lg21HiddenAccessMeanGapReport testFeature baseMean gap
  let reported := candidate.reportedValue
  let outside := candidate.noReportValue
  have hthreshold : Measurable threshold := hbaseMean.add measurable_const
  have htakeMeasurable : Measurable (fun pair : ℝ ×
      (LG21NonTestFeature Feature testFeature → ℝ) => take pair.1 pair.2) :=
    lg21HiddenAccessAllTake_measurable testFeature
  have hroot : ∀ publicBase, outside publicBase = reported publicBase (threshold publicBase) := by
    intro publicBase
    have hformula := lg21HiddenAccessAllTakeMeanGap_scoreNormalizedKernel_mean_eq_optionalNoReportMixture
      baseMean hbaseMean baseVariance (M.noiseVariance testFeature : ℝ)
      hbaseVariance htestNoiseVariance (M.accessLaw {false}) (M.accessLaw {true})
      (lg21HiddenAccess_accessLaw_false_toReal_eq_one_sub_true M)
      (measure_ne_top _ _) (measure_ne_top _ _) gap publicBase (by infer_instance)
    have hformula' : outside publicBase = lg21OptionalNoReportMixtureEstimate
        (M.accessLaw {true}).toReal (baseMean publicBase)
        (lg21HiddenAccessGaussianScoreLaw (baseMean publicBase)
          (baseVariance + (M.noiseVariance testFeature : ℝ)) (by positivity))
        (fun cutoff => lg21OptionalFullBaseNoReportValue baseMean hbaseMean
          baseVariance (M.noiseVariance testFeature : ℝ) cutoff publicBase)
        (threshold publicBase) := by
      simpa [outside, candidate, lg21HiddenAccessAllTakeMeanGapScoreCandidate, threshold]
        using hformula
    exact hformula'.trans (hscalarRoot publicBase)
  have hreportedStrict : ∀ publicBase, StrictMono (reported publicBase) := by
    intro publicBase low high hlowHigh
    change lg21OptionalRawGaussianPosteriorMean baseMean hbaseMean baseVariance
      (M.noiseVariance testFeature : ℝ) publicBase low <
      lg21OptionalRawGaussianPosteriorMean baseMean hbaseMean baseVariance
        (M.noiseVariance testFeature : ℝ) publicBase high
    rw [lg21_optional_rawGaussianPosteriorMean_eq_affine,
      lg21_optional_rawGaussianPosteriorMean_eq_affine]
    exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left hlowHigh (gaussianSignalWeight_pos hbaseVariance htestNoiseVariance))
      (le_refl _)
  have hreportBest : ∀ publicBase,
      NoProfitableBinaryChoiceDeviation
        (fun score => report publicBase score = true)
        (reported publicBase) (fun _score => outside publicBase) := by
    intro publicBase
    apply noProfitableBinaryChoiceDeviation_of_choice_iff_payoff_le
    intro score
    rw [hroot]
    exact (lg21HiddenAccessMeanGapReport_eq_true_iff testFeature baseMean gap
      score publicBase).trans (hreportedStrict publicBase).le_iff_le.symm
  have htakeGain : ∀ skill publicBase, outside publicBase <
      lg21OptionalCandidateTestExpectedValue candidate skill publicBase := by
    intro skill publicBase
    refine lg21_optional_candidate_gaussian_pointwise_test_gain
      candidate publicBase skill (M.noiseVariance testFeature)
      (by exact_mod_cast (ne_of_gt htestNoiseVariance)) ?_ ?_
      (hreportedStrict publicBase) (threshold publicBase + 1) ?_ ?_
    · intro latentSkill
      simp [candidate]
    · intro score hreported
      exact (hreportBest publicBase).1 score hreported
    · change outside publicBase < reported publicBase (threshold publicBase + 1)
      rw [hroot]
      exact hreportedStrict publicBase (by linarith)
    · intro score hscore
      change decide (baseMean publicBase + gap ≤ score) = true
      simp only [decide_eq_true_eq]
      change threshold publicBase ≤ score
      linarith

  let rawLaw := lg21ContinuousGaussianPopulationLaw M
  letI : IsProbabilityMeasure rawLaw := lg21ContinuousGaussianPopulationLaw_isProbability M
  letI : IsFiniteMeasure rawLaw := ⟨by simp⟩
  let publicRecord := lg21HiddenAccessOptionalPublicObservation testFeature take report
  let payoff := lg21HiddenAccessOptionalPublicPayoff testFeature take report reported outside
  let reporterSet := lg21HiddenAccessPublicReporterSet (Feature := Feature) testFeature
  let reportEvent := publicRecord ⁻¹' reporterSet
  let noReportEvent := publicRecord ⁻¹' reporterSetᶜ
  have htake : Measurable (fun pair : ℝ ×
      (LG21NonTestFeature Feature testFeature → ℝ) => take pair.1 pair.2) := htakeMeasurable
  have hreport : Measurable (fun pair :
      (LG21NonTestFeature Feature testFeature → ℝ) × ℝ => report pair.1 pair.2) :=
    lg21HiddenAccessMeanGapReport_measurable testFeature baseMean hbaseMean gap
  have hpublic : Measurable publicRecord :=
    lg21HiddenAccessOptionalPublicObservation_measurable testFeature take report htake hreport
  have hreporterSet : MeasurableSet reporterSet :=
    lg21HiddenAccessPublicReporterSet_measurable testFeature
  have hreportEvent : MeasurableSet reportEvent := hreporterSet.preimage hpublic
  have hnoReportEvent : MeasurableSet noReportEvent := hreporterSet.compl.preimage hpublic
  have hreportEventEq : reportEvent = lg21HiddenAccessRawCandidateReportEvent
      testFeature take report := rfl
  have hnoReportEventEq : noReportEvent = lg21HiddenAccessRawCandidateNoReportEvent
      testFeature take report := by
    ext student
    simp [noReportEvent, publicRecord, reporterSet, lg21HiddenAccessPublicReporterSet,
      lg21HiddenAccessOptionalPublicObservation, lg21HiddenAccessRawCandidateNoReportEvent]
  have hreportPositive : 0 < rawLaw reportEvent := by
    rw [hreportEventEq]
    exact lg21HiddenAccessAllTakeMeanGap_rawCandidateReport_positive
      M haccess testFeature baseLaw baseMean hbaseMean gap baseVariance
      (M.noiseVariance testFeature : ℝ) hbaseVariance htestNoiseVariance hsourceFactor
  have hnoReportPositive : 0 < rawLaw noReportEvent := by
    rw [hnoReportEventEq]
    exact lg21HiddenAccessRawCandidate_noReport_positive_of_noAccess
      M testFeature take report hnoAccess
  let reportLaw := lg21NormalizedRestriction rawLaw reportEvent
  let noReportLaw := lg21NormalizedRestriction rawLaw noReportEvent
  letI : IsProbabilityMeasure reportLaw := lg21NormalizedRestriction_isProbability
    rawLaw reportEvent (ne_of_gt hreportPositive) (measure_ne_top _ _)
  letI : IsFiniteMeasure reportLaw := ⟨by simp⟩
  letI : IsProbabilityMeasure noReportLaw := lg21NormalizedRestriction_isProbability
    rawLaw noReportEvent (ne_of_gt hnoReportPositive) (measure_ne_top _ _)
  letI : IsFiniteMeasure noReportLaw := ⟨by simp⟩
  let base := fun student : Bool × (ℝ × (Feature → ℝ)) =>
    lg21HiddenAccessStudentBase testFeature student.2
  let baseScore := fun student : Bool × (ℝ × (Feature → ℝ)) =>
    (base student, lg21HiddenAccessStudentScore testFeature student.2)
  let skill := lg21ContinuousPopulationSkill (Feature := Feature)
  have hbase : Measurable base :=
    (lg21HiddenAccessStudentBase_measurable testFeature).comp measurable_snd
  have hbaseScore : Measurable baseScore :=
    lg21HiddenAccessBaseScoreObservation_measurable testFeature
  have hskill : Measurable skill := measurable_fst.comp measurable_snd
  have hreportMean : (fun student => reported (base student) (baseScore student).2) =ᵐ[reportLaw]
      fun student => ∫ latentSkill, latentSkill ∂
        condDistrib skill baseScore reportLaw (baseScore student) := by
    have hmapped := lg21HiddenAccessAllTakeMeanGapScoreCandidate_reportedValue_eq_condDistribMean_ae
      M haccess testFeature baseLaw baseMean hbaseMean gap baseVariance
      (M.noiseVariance testFeature : ℝ) hbaseVariance htestNoiseVariance
      hsourceFactor (measure_ne_top _ _) (measure_ne_top _ _)
    have hmapped' :
        (fun observed : (LG21NonTestFeature Feature testFeature → ℝ) × ℝ =>
          reported observed.1 observed.2) =ᵐ[
          (reportLaw.map (lg21HiddenAccessBaseScoreSkillObservation testFeature)).map
            (fun triple => (triple.1, triple.2.1))]
        fun observed => ∫ latentSkill, latentSkill ∂condDistrib
          (fun triple : (LG21NonTestFeature Feature testFeature → ℝ) × (ℝ × ℝ) =>
            triple.2.2)
          (fun triple : (LG21NonTestFeature Feature testFeature → ℝ) × (ℝ × ℝ) =>
            (triple.1, triple.2.1))
          (reportLaw.map (lg21HiddenAccessBaseScoreSkillObservation testFeature)) observed := by
      simpa [reportLaw, rawLaw, hreportEventEq, take, report, reported, candidate] using hmapped
    exact lg21_calibrated_mapped_mean_pullback reportLaw
      (lg21HiddenAccessBaseScoreSkillObservation testFeature)
      (fun triple => (triple.1, triple.2.1)) (fun triple => triple.2.2)
      (fun observed => reported observed.1 observed.2)
      (lg21HiddenAccessBaseScoreSkillObservation_measurable testFeature)
      (by fun_prop) (by fun_prop) hmapped'
  have hnoReportMean : (fun student => outside (base student)) =ᵐ[noReportLaw]
      fun student => ∫ latentSkill, latentSkill ∂
        condDistrib skill base noReportLaw (base student) := by
    have hmapped := lg21HiddenAccessAllTakeMeanGapScoreCandidate_noReportValue_eq_condDistribMean_ae
      M hnoAccess haccess testFeature baseLaw baseMean hbaseMean gap
      baseVariance (M.noiseVariance testFeature : ℝ) hsourceFactor
      (measure_ne_top _ _) (measure_ne_top _ _)
    have hmapped' : outside =ᵐ[
        (noReportLaw.map (lg21HiddenAccessBaseSkillObservation testFeature)).map Prod.fst]
        fun observed => ∫ latentSkill, latentSkill ∂condDistrib Prod.snd Prod.fst
          (noReportLaw.map (lg21HiddenAccessBaseSkillObservation testFeature)) observed := by
      simpa [noReportLaw, rawLaw, hnoReportEventEq, take, report, outside, candidate,
        lg21HiddenAccessRawCandidateNoReportBaseSkillLaw] using hmapped
    exact lg21_calibrated_mapped_mean_pullback noReportLaw
      (lg21HiddenAccessBaseSkillObservation testFeature) Prod.fst Prod.snd outside
      (lg21HiddenAccessBaseSkillObservation_measurable testFeature)
      measurable_fst measurable_snd hmapped'
  have hreportMem : ∀ᵐ student ∂reportLaw, student ∈ reportEvent :=
    Measure.ae_smul_measure (ae_restrict_mem hreportEvent) _
  have hnoReportMem : ∀ᵐ student ∂noReportLaw, student ∈ noReportEvent :=
    Measure.ae_smul_measure (ae_restrict_mem hnoReportEvent) _
  have hreportRecord : publicRecord =ᵐ[reportLaw]
      lg21HiddenAccessReporterRecordEmbedding testFeature ∘ baseScore := by
    filter_upwards [hreportMem] with student hmember
    exact lg21HiddenAccessOptionalPublicObservation_eq_reporterEmbedding_of_report
      testFeature take report student hmember
  have hnoReportRecord : publicRecord =ᵐ[noReportLaw]
      (fun publicBase => (publicBase, (false, (0 : ℝ)))) ∘ base := by
    filter_upwards [hnoReportMem] with student hmember
    have hfalse : lg21HiddenAccessOptionalObservedAction testFeature take report student = false := by
      simpa [hnoReportEventEq, lg21HiddenAccessRawCandidateNoReportEvent] using hmember
    simp [publicRecord, lg21HiddenAccessOptionalPublicObservation, hfalse, base]
  have hreportPublicMean :=
    lg21_publicMean_eq_observationMean_of_attained_record_embedding
      reportLaw baseScore publicRecord skill hbaseScore hpublic hskill
      (lg21HiddenAccessReporterRecordEmbedding testFeature)
      (lg21HiddenAccessReporterRecordDecode testFeature)
      (lg21HiddenAccessReporterRecordEmbedding_measurable testFeature)
      (lg21HiddenAccessReporterRecordDecode_measurable testFeature)
      (fun _ => rfl) hreportRecord
  have hnoReportPublicMean :=
    lg21_publicMean_eq_observationMean_of_attained_record_embedding
      noReportLaw base publicRecord skill hbase hpublic hskill
      (fun publicBase => (publicBase, (false, (0 : ℝ)))) Prod.fst
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
      measurable_fst (fun _ => rfl) hnoReportRecord
  have hreportPayoff : payoff =ᵐ[reportLaw]
      fun student => ∫ latentSkill, latentSkill ∂
        condDistrib skill publicRecord reportLaw (publicRecord student) := by
    filter_upwards [hreportMem, hreportMean, hreportPublicMean] with student hmem hmean hpublicMean
    have htrue : lg21HiddenAccessOptionalObservedAction testFeature take report student = true := hmem
    simpa [payoff, lg21HiddenAccessOptionalPublicPayoff, htrue, base, baseScore]
      using hmean.trans hpublicMean.symm
  have hnoReportPayoff : payoff =ᵐ[noReportLaw]
      fun student => ∫ latentSkill, latentSkill ∂
        condDistrib skill publicRecord noReportLaw (publicRecord student) := by
    filter_upwards [hnoReportMem, hnoReportMean, hnoReportPublicMean] with student hmem hmean hpublicMean
    have hfalse : lg21HiddenAccessOptionalObservedAction testFeature take report student = false := by
      simpa [hnoReportEventEq, lg21HiddenAccessRawCandidateNoReportEvent] using hmem
    simpa [payoff, lg21HiddenAccessOptionalPublicPayoff, hfalse, base]
      using hmean.trans hpublicMean.symm
  have hpublicPBO : LG21HiddenAccessActualPublicPBO M testFeature take report reported outside := by
    exact lg21_publicPBO_of_two_calibrated_public_branches
      rawLaw publicRecord skill payoff hpublic hskill
      (lg21ContinuousGaussianPopulation_skill_integrable M)
      reporterSet hreporterSet hreportPositive hnoReportPositive hreportPayoff hnoReportPayoff
  have hnoReportPBO : LG21HiddenAccessActualNoReportPBO M testFeature take report outside := by
    intro hpositive
    have hevent : lg21HiddenAccessOptionalNoReportEvent testFeature take report = noReportEvent := by
      rw [hnoReportEventEq]
      rfl
    have hcond := lg21HiddenAccessOptional_noReport_condExp_eq_actual_condDistrib_ae
      M testFeature take report hpositive
    have hcond' : noReportLaw[skill | MeasurableSpace.comap base inferInstance] =ᵐ[noReportLaw]
        fun student => ∫ latentSkill, latentSkill ∂
          condDistrib skill base noReportLaw (base student) := by
      simpa [lg21HiddenAccessOptionalNoReportLaw, hevent, noReportLaw, rawLaw, base, skill]
        using hcond
    simpa [lg21HiddenAccessOptionalNoReportLaw, hevent, noReportLaw, rawLaw, base, skill]
      using hnoReportMean.trans hcond'.symm
  have hreportedMeasurable : Measurable (fun pair :
      (LG21NonTestFeature Feature testFeature → ℝ) × ℝ => reported pair.1 pair.2) := by
    have hformula : (fun pair : (LG21NonTestFeature Feature testFeature → ℝ) × ℝ =>
        reported pair.1 pair.2) = fun pair =>
        gaussianSignalWeight baseVariance (M.noiseVariance testFeature : ℝ) * pair.2 +
          gaussianSignalPriorWeight baseVariance (M.noiseVariance testFeature : ℝ) *
            baseMean pair.1 := by
      funext pair
      exact lg21_optional_rawGaussianPosteriorMean_eq_affine
        baseMean hbaseMean baseVariance (M.noiseVariance testFeature : ℝ) pair.1 pair.2
    rw [hformula]
    exact (measurable_const.mul measurable_snd).add
      (measurable_const.mul (hbaseMean.comp measurable_fst))
  have houtsideMeasurable : Measurable outside := by
    rw [show outside = fun publicBase => reported publicBase (threshold publicBase) from funext hroot]
    exact hreportedMeasurable.comp (measurable_id.prodMk hthreshold)
  let source : LG21HiddenAccessLiteralSourceEquilibriumAE M testFeature :=
    { takeDecision := take
      reportDecision := report
      reportedPayoff := reported
      noReportPayoff := outside
      testLaw := candidate.testLaw
      testLaw_isProbability := candidate.testLaw_isProbability
      takeDecision_measurable := htake
      reportDecision_measurable := hreport
      reportedPayoff_measurable := hreportedMeasurable
      noReportPayoff_measurable := houtsideMeasurable
      continuationPayoff_integrable := candidate.continuationValue_integrable
      access_positive := haccess
      take_best_response := by
        intro publicBase
        constructor
        · intro latentSkill _
          exact le_of_lt (htakeGain latentSkill publicBase)
        · intro latentSkill hnotTake
          exact (hnotTake rfl).elim
      raw_test_law := by
        intro latentSkill publicBase
        simp [candidate]
      test_noise_nonzero := by exact_mod_cast (ne_of_gt htestNoiseVariance)
      public_pbo := hpublicPBO
      noReport_pbo := hnoReportPBO }
  refine ⟨source, hreportBest, hreportPositive, (fun _ _ => rfl), threshold, hthreshold, ?_, hroot⟩
  intro publicBase score
  exact lg21HiddenAccessMeanGapReport_eq_true_iff testFeature baseMean gap score publicBase


end

end LG21TestOptionalPolicies


/-!
# Actual optional-output benefit from all taking and positive reporting

The actual reporter PBO of an all-taking population is the raw Gaussian
posterior on the attained report branch. Pointwise report best response gives
weak output benefit, and Gaussian tie nullity makes a positive report population
strictly benefit on positive mass. This route has no local-entry stability
premise and does not change either candidate-admissibility predicate.
-/

namespace LG21TestOptionalPolicies

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

/-- Actual positive reporting gives strict output benefit when the access
population takes almost everywhere and follows its score-stage response. -/
theorem lg21HiddenAccessOptional_primitiveOutput_benefit_of_allTake_and_positiveReport
    {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (testFeature : Feature)
    (baseLaw : Measure (LG21NonTestFeature Feature testFeature → ℝ))
    [IsProbabilityMeasure baseLaw]
    (baseMean : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ)
    (hbaseMean : Measurable baseMean) (baseVariance : ℝ)
    (hbaseVariance : 0 < baseVariance)
    (hnoiseVariance : 0 < (M.noiseVariance testFeature : ℝ))
    (hsourceFactor :
      (lg21ContinuousGaussianPopulationLaw M).map
        (lg21HiddenAccessBaseScoreSkillObservation testFeature) =
          baseLaw ⊗ₘ gaussianSignalJointKernel
            baseMean hbaseMean baseVariance (M.noiseVariance testFeature : ℝ))
    (E : LG21HiddenAccessLiteralSourceEquilibriumAE M testFeature)
    (hreportBest : E.OptionalReportBestResponseAE)
    (hactiveNoTakeZero : lg21ContinuousGaussianPopulationLaw M E.activeNoTakeEvent = 0)
    (hreportPositive : 0 < lg21ContinuousGaussianPopulationLaw M
      (lg21HiddenAccessOptionalReportEvent testFeature E.takeDecision E.reportDecision)) :
    lg21HiddenAccessOptionalPrimitiveNoAccessOutput E ≤ᵐ[
      lg21ContinuousGaussianStudentPrimitiveLaw M]
        lg21HiddenAccessOptionalPrimitiveAccessOutput E ∧
    lg21ContinuousGaussianStudentPrimitiveLaw M
      {primitive | lg21HiddenAccessOptionalPrimitiveNoAccessOutput E primitive <
        lg21HiddenAccessOptionalPrimitiveAccessOutput E primitive} ≠ 0 := by
  have hreported := E.primitive_reportedPayoff_eq_rawGaussianPosterior_ae_on_take_report
    hactiveNoTakeZero hreportPositive baseLaw baseMean hbaseMean baseVariance
    hbaseVariance hnoiseVariance hsourceFactor
  have htie := lg21HiddenAccessOptional_rawPosteriorTie_null_on_primitive_of_sourceFactor
    M haccess testFeature baseLaw baseMean hbaseMean baseVariance hbaseVariance
    hnoiseVariance hsourceFactor E
  have hweak : ∀ primitive,
      lg21HiddenAccessOptionalPrimitiveNoAccessOutput E primitive ≤
        lg21HiddenAccessOptionalPrimitiveAccessOutput E primitive := by
    intro primitive
    dsimp [lg21HiddenAccessOptionalPrimitiveNoAccessOutput,
      lg21HiddenAccessOptionalPrimitiveAccessOutput, lg21HiddenAccessOptionalSourceOutput]
    split_ifs with htake hreport
    · exact (hreportBest _).1 _ hreport
    · exact le_rfl
    · exact le_rfl
  refine ⟨Eventually.of_forall hweak, ?_⟩
  intro hstrictZero
  have hnotStrict : ∀ᵐ primitive ∂lg21ContinuousGaussianStudentPrimitiveLaw M,
      ¬ lg21HiddenAccessOptionalPrimitiveNoAccessOutput E primitive <
        lg21HiddenAccessOptionalPrimitiveAccessOutput E primitive := by
    simpa only [ae_iff, not_not] using hstrictZero
  have hnotTie : ∀ᵐ primitive ∂lg21ContinuousGaussianStudentPrimitiveLaw M,
      lg21OptionalRawGaussianPosteriorMean baseMean hbaseMean baseVariance
          (M.noiseVariance testFeature : ℝ)
          (lg21HiddenAccessStudentBase testFeature primitive)
          (lg21HiddenAccessStudentScore testFeature primitive) ≠
        E.noReportPayoff (lg21HiddenAccessStudentBase testFeature primitive) := by
    simpa only [ae_iff, not_not] using htie
  have hnoReport : ∀ᵐ primitive ∂lg21ContinuousGaussianStudentPrimitiveLaw M,
      primitive ∉ {primitive |
        E.takeDecision primitive.1 (lg21HiddenAccessStudentBase testFeature primitive) = true ∧
        E.reportDecision (lg21HiddenAccessStudentBase testFeature primitive)
          (lg21HiddenAccessStudentScore testFeature primitive) = true} := by
    filter_upwards [hreported, hnotStrict, hnotTie] with primitive hraw hnotStrictAt hnotTieAt
    rintro ⟨htake, hreport⟩
    have hrawAt := hraw htake hreport
    have hweakAt := (hreportBest (lg21HiddenAccessStudentBase testFeature primitive)).1
      (lg21HiddenAccessStudentScore testFeature primitive) hreport
    have hne : E.noReportPayoff (lg21HiddenAccessStudentBase testFeature primitive) ≠
        E.reportedPayoff (lg21HiddenAccessStudentBase testFeature primitive)
          (lg21HiddenAccessStudentScore testFeature primitive) := by
      rw [hrawAt]
      exact Ne.symm hnotTieAt
    have hstrict := lt_of_le_of_ne hweakAt hne
    apply hnotStrictAt
    simpa [lg21HiddenAccessOptionalPrimitiveNoAccessOutput,
      lg21HiddenAccessOptionalPrimitiveAccessOutput, lg21HiddenAccessOptionalSourceOutput,
      htake, hreport] using hstrict
  have hzero : lg21ContinuousGaussianStudentPrimitiveLaw M
      {primitive |
        E.takeDecision primitive.1 (lg21HiddenAccessStudentBase testFeature primitive) = true ∧
        E.reportDecision (lg21HiddenAccessStudentBase testFeature primitive)
          (lg21HiddenAccessStudentScore testFeature primitive) = true} = 0 := by
    simpa only [not_not] using (ae_iff.mp hnoReport)
  exact (ne_of_gt (lg21HiddenAccessOptional_primitiveActualReportEvent_positive_of_raw
    E hreportPositive)) hzero

/-- A literal all-taking optional equilibrium with positive reporting fails
all three fairness notions, without an entry-stability hypothesis. -/
theorem lg21HiddenAccessOptional_not_fair_of_allTake_and_positiveReport
    {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (hnoAccess : 0 < M.accessLaw {false})
    (testFeature : Feature)
    (baseLaw : Measure (LG21NonTestFeature Feature testFeature → ℝ))
    [IsProbabilityMeasure baseLaw]
    (baseMean : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ)
    (hbaseMean : Measurable baseMean) (baseVariance : ℝ)
    (hbaseVariance : 0 < baseVariance)
    (hnoiseVariance : 0 < (M.noiseVariance testFeature : ℝ))
    (hsourceFactor :
      (lg21ContinuousGaussianPopulationLaw M).map
        (lg21HiddenAccessBaseScoreSkillObservation testFeature) =
          baseLaw ⊗ₘ gaussianSignalJointKernel
            baseMean hbaseMean baseVariance (M.noiseVariance testFeature : ℝ))
    (E : LG21HiddenAccessLiteralSourceEquilibriumAE M testFeature)
    (hreportBest : E.OptionalReportBestResponseAE)
    (hactiveNoTakeZero : lg21ContinuousGaussianPopulationLaw M E.activeNoTakeEvent = 0)
    (hreportPositive : 0 < lg21ContinuousGaussianPopulationLaw M
      (lg21HiddenAccessOptionalReportEvent testFeature E.takeDecision E.reportDecision)) :
    ¬ lg21HiddenAccessOptionalLatentSkillFairAt E ∧
    ¬ lg21HiddenAccessOptionalObservablyFairAt E baseMean hbaseMean baseVariance ∧
    ¬ lg21HiddenAccessOptionalDemographicallyFairAt E := by
  obtain ⟨hle, hstrict⟩ :=
    lg21HiddenAccessOptional_primitiveOutput_benefit_of_allTake_and_positiveReport
      M haccess testFeature baseLaw baseMean hbaseMean baseVariance hbaseVariance
      hnoiseVariance hsourceFactor E hreportBest hactiveNoTakeZero hreportPositive
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨publicBase, latentSkill, hpositive⟩ :=
      lg21HiddenAccessOptional_exists_latentStrictOutputWitness_of_primitive_strictGain
        M haccess testFeature baseLaw baseMean hbaseMean baseVariance hsourceFactor E hstrict
    intro hfair
    exact (lg21_outputLaw_ne_dirac_of_positive_strict_above
      (E.testLaw latentSkill publicBase)
      (lg21HiddenAccessOptionalSourceOutput E latentSkill publicBase)
      (lg21HiddenAccessOptionalSourceOutput_measurable E latentSkill publicBase)
      (E.noReportPayoff publicBase) hpositive) (hfair latentSkill publicBase)
  · obtain ⟨publicBase, hpositive⟩ :=
      lg21HiddenAccessOptional_exists_observableStrictOutputWitness_of_primitive_strictGain
        M haccess testFeature baseLaw baseMean hbaseMean baseVariance hsourceFactor E hstrict
    intro hfair
    exact (lg21_outputLaw_ne_dirac_of_positive_strict_above
      (gaussianSignalJointKernel baseMean hbaseMean baseVariance
        (M.noiseVariance testFeature : ℝ) publicBase)
      (fun scoreSkill => lg21HiddenAccessOptionalSourceOutput E
        scoreSkill.2 publicBase scoreSkill.1)
      ((lg21HiddenAccessOptionalSourceOutput_joint_measurable E).comp
        (measurable_const.prodMk measurable_id))
      (E.noReportPayoff publicBase) hpositive) (hfair publicBase)
  · exact lg21HiddenAccessOptional_actualDemographicOutputLaw_ne_of_ae_strict_benefit
      E hnoAccess hle hstrict


/-- The actual Gaussian optional policy has a concrete literal equilibrium
failing all three fairness notions. The witness uses all taking and a finite
report cutoff; no old or proposed local-entry stability is needed. -/
theorem lg21ContinuousGaussianPopulation_exists_optional_unfairEquilibrium
    {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (hnoAccess : 0 < M.accessLaw {false})
    (testFeature : Feature) (hpriorVariance : 0 < (M.priorVariance : ℝ))
    (hnonTestNoiseVariance : ∀ feature : LG21NonTestFeature Feature testFeature,
      0 < (M.noiseVariance feature.1 : ℝ))
    (htestNoiseVariance : 0 < (M.noiseVariance testFeature : ℝ)) :
    ∃ (baseLaw : Measure (LG21NonTestFeature Feature testFeature → ℝ))
      (baseMean : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ)
      (baseVariance : ℝ) (hbaseMean : Measurable baseMean),
      IsProbabilityMeasure baseLaw ∧ 0 < baseVariance ∧
      (lg21ContinuousGaussianPopulationLaw M).map
          (lg21HiddenAccessBaseScoreSkillObservation testFeature) =
        baseLaw ⊗ₘ gaussianSignalJointKernel baseMean hbaseMean baseVariance
          (M.noiseVariance testFeature : ℝ) ∧
      ∃ E : LG21HiddenAccessLiteralSourceEquilibriumAE M testFeature,
        E.OptionalReportBestResponseAE ∧
        (∀ skill publicBase, E.takeDecision skill publicBase = true) ∧
        ¬ lg21HiddenAccessOptionalLatentSkillFairAt E ∧
        ¬ lg21HiddenAccessOptionalObservablyFairAt E baseMean hbaseMean baseVariance ∧
        ¬ lg21HiddenAccessOptionalDemographicallyFairAt E := by
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor⟩ :=
    lg21ContinuousGaussianPopulation_exists_fullBaseGaussian_scoreSkill_factorization
      M haccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  letI : IsProbabilityMeasure baseLaw := hbaseLaw
  obtain ⟨E, hreportBest, hreportPositive, hallTake, _hthreshold⟩ :=
    lg21ContinuousGaussianPopulation_exists_optional_literalEquilibrium
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  have hactiveZero : lg21ContinuousGaussianPopulationLaw M E.activeNoTakeEvent = 0 := by
    have hevent : E.activeNoTakeEvent = ∅ := by
      ext student
      simp [LG21HiddenAccessLiteralSourceEquilibriumAE.activeNoTakeEvent,
        lg21HiddenAccessStudentTake, hallTake]
    rw [hevent, measure_empty]
  exact ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, E, hreportBest, hallTake,
    lg21HiddenAccessOptional_not_fair_of_allTake_and_positiveReport
      M haccess hnoAccess testFeature baseLaw baseMean hbaseMean baseVariance hbaseVariance
      htestNoiseVariance hsourceFactor E hreportBest hactiveZero hreportPositive⟩


end

end LG21TestOptionalPolicies

namespace LG21TestOptionalPolicies
noncomputable section
open AppliedModelingLib AppliedModelingLib.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace SourceSupplement

/-- Theorem 3.1's fairness conclusion for each hidden-access requirement
regime separately, together with a concrete equilibrium counter-witness in each
regime. The Gaussian factorization is shared. The optional witness has actual
PBOs and pointwise best responses; no optional entry-stability claim is added. -/
def theorem3_1_hidden_access_pbo_fails_all_fairness_definitionsSpec : Prop :=
  ∀ {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (hnoAccess : 0 < M.accessLaw {false})
    (testFeature : Feature) (hpriorVariance : 0 < (M.priorVariance : ℝ))
    (hnonTestNoiseVariance : ∀ feature : LG21NonTestFeature Feature testFeature,
      0 < (M.noiseVariance feature.1 : ℝ))
    (htestNoiseVariance : 0 < (M.noiseVariance testFeature : ℝ)),
    ∃ (baseLaw : Measure (LG21NonTestFeature Feature testFeature → ℝ))
      (baseMean : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ)
      (baseVariance : ℝ) (hbaseMean : Measurable baseMean),
      IsProbabilityMeasure baseLaw ∧ 0 < baseVariance ∧
      (lg21ContinuousGaussianPopulationLaw M).map
          (lg21HiddenAccessBaseScoreSkillObservation testFeature) =
        baseLaw ⊗ₘ gaussianSignalJointKernel baseMean hbaseMean baseVariance
          (M.noiseVariance testFeature : ℝ) ∧
      (∀ (optionalEquilibrium : LG21HiddenAccessLiteralSourceEquilibriumAE M testFeature)
          (hoptionalReportBest : optionalEquilibrium.OptionalReportBestResponseAE)
          (hoptionalStable : LG21HiddenAccessSourceStableAgainstLocalCandidateEntry
            optionalEquilibrium hnoAccess),
        ¬ lg21HiddenAccessOptionalLatentSkillFairAt optionalEquilibrium ∧
        ¬ lg21HiddenAccessOptionalObservablyFairAt optionalEquilibrium
          baseMean hbaseMean baseVariance ∧
        ¬ lg21HiddenAccessOptionalDemographicallyFairAt optionalEquilibrium) ∧
      (∀ (requiredEquilibrium :
          LG21HiddenAccessReportRequiredLiteralSourceEquilibriumAE M testFeature)
          (hrequiredStable : LG21ReportRequiredStableAgainstLocalTailEntry
            (M := M) (testFeature := testFeature) requiredEquilibrium.source.takeDecision),
        ¬ lg21HiddenAccessReportRequiredLatentSkillFair requiredEquilibrium ∧
        ¬ lg21HiddenAccessReportRequiredObservablyFairAt requiredEquilibrium
          baseMean hbaseMean baseVariance ∧
        ¬ lg21HiddenAccessReportRequiredDemographicallyFairAt requiredEquilibrium) ∧
      (∃ requiredWitness :
          LG21HiddenAccessReportRequiredLiteralSourceEquilibriumAE M testFeature,
        LG21ReportRequiredStableAgainstLocalTailEntry
          (M := M) (testFeature := testFeature) requiredWitness.source.takeDecision ∧
        ¬ lg21HiddenAccessReportRequiredLatentSkillFair requiredWitness ∧
        ¬ lg21HiddenAccessReportRequiredObservablyFairAt requiredWitness
          baseMean hbaseMean baseVariance ∧
        ¬ lg21HiddenAccessReportRequiredDemographicallyFairAt requiredWitness) ∧
      (∃ optionalWitness : LG21HiddenAccessLiteralSourceEquilibriumAE M testFeature,
        optionalWitness.OptionalReportBestResponseAE ∧
        (∀ skill publicBase, optionalWitness.takeDecision skill publicBase = true) ∧
        ¬ lg21HiddenAccessOptionalLatentSkillFairAt optionalWitness ∧
        ¬ lg21HiddenAccessOptionalObservablyFairAt optionalWitness
          baseMean hbaseMean baseVariance ∧
        ¬ lg21HiddenAccessOptionalDemographicallyFairAt optionalWitness)

end SourceSupplement

/-- Independent per-equilibrium unfairness in both regimes and concrete
counter-witnesses to all three universally quantified policy-fairness predicates.
The optional witness uses actual PBOs and pointwise best responses without any
old or proposed entry-stability premise. No arbitrary-equilibrium pointwise
cutoff conclusion or change to either stability predicate is asserted. -/
theorem source_hiddenAccess_actualPopulation_not_fair_with_both_equilibria :
    SourceSupplement.theorem3_1_hidden_access_pbo_fails_all_fairness_definitionsSpec := by
  unfold SourceSupplement.theorem3_1_hidden_access_pbo_fails_all_fairness_definitionsSpec
  intro Feature instFeature instDecidable M haccess hnoAccess testFeature
    hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, hoptional, hrequired⟩ :=
    source_hiddenAccess_actualPopulation_not_fair
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  letI : IsProbabilityMeasure baseLaw := hbaseLaw
  obtain ⟨requiredWitness, hrequiredStable⟩ :=
    lg21ContinuousGaussianPopulation_exists_reportRequired_literalEquilibrium
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  obtain ⟨optionalWitness, hreportBest, hreportPositive, hallTake, _hthreshold⟩ :=
    lg21ContinuousGaussianPopulation_exists_optional_literalEquilibrium
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  have hactiveZero : lg21ContinuousGaussianPopulationLaw M
      optionalWitness.activeNoTakeEvent = 0 := by
    have hevent : optionalWitness.activeNoTakeEvent = ∅ := by
      ext student
      simp [LG21HiddenAccessLiteralSourceEquilibriumAE.activeNoTakeEvent,
        lg21HiddenAccessStudentTake, hallTake]
    rw [hevent, measure_empty]
  have hoptionalUnfair := lg21HiddenAccessOptional_not_fair_of_allTake_and_positiveReport
    M haccess hnoAccess testFeature baseLaw baseMean hbaseMean baseVariance hbaseVariance
    htestNoiseVariance hsourceFactor optionalWitness hreportBest hactiveZero hreportPositive
  refine ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, hoptional, hrequired, ?_, ?_⟩
  · exact ⟨requiredWitness, hrequiredStable, hrequired requiredWitness hrequiredStable⟩
  · exact ⟨optionalWitness, hreportBest, hallTake, hoptionalUnfair⟩

end
end LG21TestOptionalPolicies

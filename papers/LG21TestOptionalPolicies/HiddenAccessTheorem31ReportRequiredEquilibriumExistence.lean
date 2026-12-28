import LG21TestOptionalPolicies.HiddenAccessTheorem31ReportRequiredLocalFibreCloseout
import LG21TestOptionalPolicies.GeneralSourceBridge

/-!
# A report-required Gaussian equilibrium and its fairness counter-witness

A finite measurable latent cutoff has positive taker mass on every positive
public-base region, so it satisfies the existing local-tail stability predicate.
The scalar raw-mixture root supplies such actions with pointwise pre-score best
responses. The later construction calibrates both attained action branches,
assembles the complete-public-record PBO, and supplies a concrete equilibrium
that fails the three fairness predicates.
-/

namespace LG21TestOptionalPolicies

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- A finite measurable latent cutoff rules out a local-tail entry whose
definition requires zero current taking on a positive public-base region. -/
theorem lg21ReportRequiredTail_stable_of_sourceGaussianFactor
    {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (testFeature : Feature)
    (baseLaw : Measure (LG21NonTestFeature Feature testFeature → ℝ))
    [IsProbabilityMeasure baseLaw]
    (baseMean : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ)
    (hbaseMean : Measurable baseMean)
    (baseVariance noiseVariance : ℝ)
    (hbaseVariance : 0 < baseVariance) (hnoiseVariance : 0 < noiseVariance)
    (threshold : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ)
    (hthreshold : Measurable threshold)
    (hsourceFactor :
      (lg21ContinuousGaussianPopulationLaw M).map
        (lg21HiddenAccessBaseScoreSkillObservation testFeature) =
          baseLaw ⊗ₘ gaussianSignalJointKernel
            baseMean hbaseMean baseVariance noiseVariance) :
    LG21ReportRequiredStableAgainstLocalTailEntry
      (M := M) (testFeature := testFeature)
      (lg21HiddenAccessConditionalMeanTailTake testFeature threshold) := by
  intro hentry
  obtain ⟨entry⟩ := hentry
  have hpositive :=
    (lg21ReportRequiredTail_localReport_and_globalRegion_positive
      entry.region entry.region_measurable entry.region_positive
      haccess baseLaw baseMean hbaseMean baseVariance noiseVariance
      hbaseVariance hnoiseVariance threshold hthreshold hsourceFactor).1
  have hevent :
      lg21ReportRequiredTailReportEvent testFeature
          (lg21HiddenAccessConditionalMeanTailTake testFeature threshold) =
        {student | student.1 = true ∧
          lg21HiddenAccessConditionalMeanTailTake testFeature threshold
            (lg21ContinuousPopulationSkill student)
            (lg21HiddenAccessStudentBase testFeature student.2) = true} := by
    ext student
    cases haccessStudent : student.1 <;>
      simp [lg21ReportRequiredTailReportEvent, lg21HiddenAccessRawCandidateReportEvent,
        lg21HiddenAccessOptionalObservedAction, lg21HiddenAccessStudentTake,
        lg21HiddenAccessStudentReport, lg21ContinuousPopulationSkill, haccessStudent]
  rw [hevent, entry.current_take_zero] at hpositive
  exact (lt_irrefl 0) hpositive

/-- The actual source Gaussian population supplies a translated finite cutoff
with measurable pre-score actions, exact weak best responses, and local-tail
stability. The outside value is the literal no-access/access-lower-tail kernel
mean; the reported value is the action-selected Gaussian posterior mean.

This is a behavioral and branch-calibration construction. The joint public PBO
identity required by `LG21HiddenAccessLiteralSourceEquilibriumAE` is separate. -/
theorem lg21ContinuousGaussianPopulation_exists_requiredTail_bestResponse_stable
    {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (hnoAccess : 0 < M.accessLaw {false})
    (testFeature : Feature) (hpriorVariance : 0 < (M.priorVariance : ℝ))
    (hnonTestNoiseVariance : ∀ feature : LG21NonTestFeature Feature testFeature,
      0 < (M.noiseVariance feature.1 : ℝ))
    (htestNoiseVariance : 0 < (M.noiseVariance testFeature : ℝ)) :
    letI : IsProbabilityMeasure M.accessLaw := M.accessLaw_isProbability
    ∃ (baseLaw : Measure (LG21NonTestFeature Feature testFeature → ℝ))
      (baseMean : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ)
      (baseVariance : ℝ) (hbaseMean : Measurable baseMean),
      letI : IsMarkovKernel
          (gaussianLocationKernel baseMean hbaseMean baseVariance.toNNReal) :=
        gaussianLocationKernel_isMarkov baseMean hbaseMean baseVariance.toNNReal
      IsProbabilityMeasure baseLaw ∧ 0 < baseVariance ∧
      (lg21ContinuousGaussianPopulationLaw M).map
          (lg21HiddenAccessBaseScoreSkillObservation testFeature) =
        baseLaw ⊗ₘ gaussianSignalJointKernel baseMean hbaseMean baseVariance
          (M.noiseVariance testFeature : ℝ) ∧
      ∃ gap : ℝ,
        let threshold := fun publicBase => baseMean publicBase + gap
        let noReportValue := fun publicBase =>
          lg21SelectedGaussianCutoffBoundaryPayoff
            (baseMean publicBase) baseVariance (M.noiseVariance testFeature : ℝ)
            (threshold publicBase)
        Measurable threshold ∧
        Measurable (fun pair : ℝ × (LG21NonTestFeature Feature testFeature → ℝ) =>
          lg21HiddenAccessConditionalMeanTailTake testFeature threshold pair.1 pair.2) ∧
        (∀ publicBase,
          noReportValue publicBase =
            lg21HiddenAccessTailCandidateNoReportValue
              (gaussianLocationKernel baseMean hbaseMean baseVariance.toNNReal)
              (M.accessLaw {false}) (M.accessLaw {true})
              (measure_ne_top _ _) (measure_ne_top _ _) threshold publicBase) ∧
        (∀ publicBase,
          NoProfitableBinaryChoiceDeviation
            (fun skill =>
              lg21HiddenAccessConditionalMeanTailTake testFeature threshold
                skill publicBase = true)
            (fun skill => ∫ score,
              lg21SelectedGaussianUpperTailReporterPBO
                (baseMean publicBase) baseVariance (M.noiseVariance testFeature : ℝ)
                (threshold publicBase) score
              ∂gaussianReal skill (M.noiseVariance testFeature))
            (fun _skill => noReportValue publicBase)) ∧
        LG21ReportRequiredStableAgainstLocalTailEntry
          (M := M) (testFeature := testFeature)
          (lg21HiddenAccessConditionalMeanTailTake testFeature threshold) := by
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor⟩ :=
    lg21ContinuousGaussianPopulation_exists_fullBaseGaussian_scoreSkill_factorization
      M haccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  letI : IsProbabilityMeasure baseLaw := hbaseLaw
  letI : IsProbabilityMeasure M.accessLaw := M.accessLaw_isProbability
  letI : IsMarkovKernel
      (gaussianLocationKernel baseMean hbaseMean baseVariance.toNNReal) :=
    gaussianLocationKernel_isMarkov baseMean hbaseMean baseVariance.toNNReal
  have hbaseVarianceNN : baseVariance.toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr hbaseVariance)
  obtain ⟨gap, hroot⟩ :=
    lg21ReportRequiredHiddenAccessMixture_exists_uniform_raw_root
      baseMean hbaseMean baseVariance.toNNReal hbaseVarianceNN
      (M.accessLaw {false}) (M.accessLaw {true})
      hnoAccess haccess (measure_ne_top _ _) (measure_ne_top _ _)
      (M.noiseVariance testFeature : ℝ) htestNoiseVariance
  let threshold := fun publicBase => baseMean publicBase + gap
  let noReportValue := fun publicBase =>
    lg21SelectedGaussianCutoffBoundaryPayoff
      (baseMean publicBase) baseVariance (M.noiseVariance testFeature : ℝ)
      (threshold publicBase)
  have hthreshold : Measurable threshold := hbaseMean.add measurable_const
  have hroot' : ∀ publicBase,
      noReportValue publicBase =
        lg21HiddenAccessTailCandidateNoReportValue
          (gaussianLocationKernel baseMean hbaseMean baseVariance.toNNReal)
          (M.accessLaw {false}) (M.accessLaw {true})
          (measure_ne_top _ _) (measure_ne_top _ _) threshold publicBase := by
    simpa [noReportValue, threshold, Real.coe_toNNReal _ (le_of_lt hbaseVariance)]
      using hroot
  refine ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, gap, hthreshold, ?_, hroot', ?_, ?_⟩
  · exact lg21HiddenAccessConditionalMeanTailTake_measurable testFeature threshold hthreshold
  · intro publicBase
    have hbest :=
      (lg21ReportRequiredSelectedUpperTailCandidate_sequentialEquilibrium_of_roots
        baseMean threshold noReportValue baseVariance (M.noiseVariance testFeature : ℝ)
        hbaseVariance htestNoiseVariance (fun _ => rfl)).1 publicBase
    simpa [lg21ReportRequiredSelectedUpperTailCandidate,
      lg21ReportRequiredSequentialTakeExpectedPayoff,
      lg21HiddenAccessConditionalMeanTailTake] using hbest
  · exact lg21ReportRequiredTail_stable_of_sourceGaussianFactor
      M haccess testFeature baseLaw baseMean hbaseMean
      baseVariance (M.noiseVariance testFeature : ℝ)
      hbaseVariance htestNoiseVariance threshold hthreshold hsourceFactor

end

end LG21TestOptionalPolicies

namespace LG21TestOptionalPolicies

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- Mapping a source law to sufficient observation/skill coordinates preserves
its calibrated conditional mean after pulling back to the primitive carrier. -/
theorem lg21_calibrated_mapped_mean_pullback
    {Omega Coordinates Observation : Type*}
    [MeasurableSpace Omega] [MeasurableSpace Coordinates] [MeasurableSpace Observation]
    (law : Measure Omega) [IsFiniteMeasure law]
    (coordinates : Omega → Coordinates) (observation : Coordinates → Observation)
    (skill : Coordinates → ℝ) (value : Observation → ℝ)
    (hcoordinates : Measurable coordinates) (hobservation : Measurable observation)
    (hskill : Measurable skill)
    (hmean : value =ᵐ[(law.map coordinates).map observation]
      fun observed => ∫ latentSkill, latentSkill ∂
        condDistrib skill observation (law.map coordinates) observed) :
    (fun omega => value (observation (coordinates omega))) =ᵐ[law]
      fun omega => ∫ latentSkill, latentSkill ∂
        condDistrib (skill ∘ coordinates) (observation ∘ coordinates) law
          (observation (coordinates omega)) := by
  have hmean' : value =ᵐ[law.map (observation ∘ coordinates)]
      fun observed => ∫ latentSkill, latentSkill ∂
        condDistrib skill observation (law.map coordinates) observed := by
    simpa only [Measure.map_map hobservation hcoordinates] using hmean
  have hmap := condDistrib_map (ν := law) (X := observation) (Y := skill)
    (f := coordinates) hobservation.aemeasurable hskill.aemeasurable
    hcoordinates.aemeasurable
  have hmeanPullback := ae_of_ae_map (hobservation.comp hcoordinates).aemeasurable hmean'
  have hmapPullback := ae_of_ae_map (hobservation.comp hcoordinates).aemeasurable hmap
  filter_upwards [hmeanPullback, hmapPullback] with omega hmeanAt hmapAt
  simp only [Function.comp_apply] at hmeanAt hmapAt
  rw [hmeanAt, hmapAt]

end

end LG21TestOptionalPolicies


/-!
# Reassembling a public conditional mean from its attained branches

Conditioning on a positive event already encoded in the public record preserves
the conditional latent law. Thus two calibrated public branches determine the
whole public conditional mean, without selecting values at null observations.
-/

namespace LG21TestOptionalPolicies

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

/-- A calibrated conditional mean on one positive public branch agrees with
the whole-population public conditional mean on that branch. -/
theorem lg21_publicMean_on_branch_of_calibrated_branch
    {Omega Public : Type*} [MeasurableSpace Omega] [MeasurableSpace Public]
    (law : Measure Omega) [IsProbabilityMeasure law] [IsFiniteMeasure law]
    (observation : Omega → Public) (skill payoff : Omega → ℝ)
    (hobservation : Measurable observation) (hskill : Measurable skill)
    (selected : Set Public) (hselected : MeasurableSet selected)
    (hpositive : 0 < law (observation ⁻¹' selected))
    (hmean :
      let selectedLaw := lg21NormalizedRestriction law (observation ⁻¹' selected)
      letI : IsProbabilityMeasure selectedLaw :=
        lg21NormalizedRestriction_isProbability law (observation ⁻¹' selected)
          (ne_of_gt hpositive) (measure_ne_top _ _)
      letI : IsFiniteMeasure selectedLaw := ⟨by simp⟩
      payoff =ᵐ[selectedLaw] fun omega => ∫ latentSkill, latentSkill ∂
        condDistrib skill observation selectedLaw (observation omega)) :
    payoff =ᵐ[law.restrict (observation ⁻¹' selected)]
      fun omega => ∫ latentSkill, latentSkill ∂
        condDistrib skill observation law (observation omega) := by
  let selectedLaw := lg21NormalizedRestriction law (observation ⁻¹' selected)
  letI : IsProbabilityMeasure selectedLaw :=
    lg21NormalizedRestriction_isProbability law (observation ⁻¹' selected)
      (ne_of_gt hpositive) (measure_ne_top _ _)
  letI : IsFiniteMeasure selectedLaw := ⟨by simp⟩
  have hinvariant := lg21_selectedObservation_condDistrib_latent_eq_raw_ae
    law observation skill hobservation hskill selected hselected hpositive
  have hinvariantPullback : ∀ᵐ omega ∂selectedLaw,
      condDistrib skill observation selectedLaw (observation omega) =
        condDistrib skill observation law (observation omega) :=
    ae_of_ae_map hobservation.aemeasurable hinvariant
  have hselectedMean : payoff =ᵐ[selectedLaw]
      fun omega => ∫ latentSkill, latentSkill ∂
        condDistrib skill observation law (observation omega) := by
    filter_upwards [hmean, hinvariantPullback] with omega hmeanAt hinvariantAt
    rw [hmeanAt, hinvariantAt]
  exact (Measure.ae_ennreal_smul_measure_iff
    (ENNReal.inv_ne_zero.mpr (measure_ne_top law (observation ⁻¹' selected)))).1
    hselectedMean

/-- Two complementary attained public branches determine the actual complete
public-record PBO. Both branch equalities remain almost everywhere. -/
theorem lg21_publicPBO_of_two_calibrated_public_branches
    {Omega Public : Type*} [MeasurableSpace Omega] [MeasurableSpace Public]
    (law : Measure Omega) [IsProbabilityMeasure law] [IsFiniteMeasure law]
    (observation : Omega → Public) (skill payoff : Omega → ℝ)
    (hobservation : Measurable observation) (hskill : Measurable skill)
    (hskillIntegrable : Integrable skill law)
    (selected : Set Public) (hselected : MeasurableSet selected)
    (hpositive : 0 < law (observation ⁻¹' selected))
    (hcomplementPositive : 0 < law (observation ⁻¹' selectedᶜ))
    (hselectedMean :
      let selectedLaw := lg21NormalizedRestriction law (observation ⁻¹' selected)
      letI : IsProbabilityMeasure selectedLaw :=
        lg21NormalizedRestriction_isProbability law (observation ⁻¹' selected)
          (ne_of_gt hpositive) (measure_ne_top _ _)
      letI : IsFiniteMeasure selectedLaw := ⟨by simp⟩
      payoff =ᵐ[selectedLaw] fun omega => ∫ latentSkill, latentSkill ∂
        condDistrib skill observation selectedLaw (observation omega))
    (hcomplementMean :
      let selectedLaw := lg21NormalizedRestriction law (observation ⁻¹' selectedᶜ)
      letI : IsProbabilityMeasure selectedLaw :=
        lg21NormalizedRestriction_isProbability law (observation ⁻¹' selectedᶜ)
          (ne_of_gt hcomplementPositive) (measure_ne_top _ _)
      letI : IsFiniteMeasure selectedLaw := ⟨by simp⟩
      payoff =ᵐ[selectedLaw] fun omega => ∫ latentSkill, latentSkill ∂
        condDistrib skill observation selectedLaw (observation omega)) :
    payoff =ᵐ[law]
      law[skill | MeasurableSpace.comap observation inferInstance] := by
  have hselectedFull := lg21_publicMean_on_branch_of_calibrated_branch
    law observation skill payoff hobservation hskill selected hselected
    hpositive hselectedMean
  have hcomplementFull := lg21_publicMean_on_branch_of_calibrated_branch
    law observation skill payoff hobservation hskill selectedᶜ hselected.compl
    hcomplementPositive hcomplementMean
  have hwhole : payoff =ᵐ[law]
      fun omega => ∫ latentSkill, latentSkill ∂
        condDistrib skill observation law (observation omega) := by
    apply ae_of_ae_restrict_of_ae_restrict_compl
      (observation ⁻¹' selected) hselectedFull
    simpa only [preimage_compl] using hcomplementFull
  exact hwhole.trans
    (condExp_ae_eq_integral_condDistrib' hobservation hskillIntegrable).symm

/-- If a public record is an attained injective encoding of an observation,
the two records have the same conditional latent mean on their actual law. -/
theorem lg21_publicMean_eq_observationMean_of_attained_record_embedding
    {Omega Observation Public : Type*}
    [MeasurableSpace Omega] [MeasurableSpace Observation] [MeasurableSpace Public]
    (law : Measure Omega) [IsProbabilityMeasure law] [IsFiniteMeasure law]
    (observation : Omega → Observation) (record : Omega → Public) (skill : Omega → ℝ)
    (hobservation : Measurable observation) (hrecord : Measurable record)
    (hskill : Measurable skill)
    (embed : Observation → Public) (decode : Public → Observation)
    (hembed : Measurable embed) (hdecode : Measurable decode)
    (hdecodeEmbed : ∀ observation, decode (embed observation) = observation)
    (hrecordEmbedding : record =ᵐ[law] embed ∘ observation) :
    (fun omega => ∫ latentSkill, latentSkill ∂
      condDistrib skill record law (record omega)) =ᵐ[law]
    fun omega => ∫ latentSkill, latentSkill ∂
      condDistrib skill observation law (observation omega) := by
  let posterior := condDistrib skill observation law
  have hfactor : law.map (fun omega => (observation omega, skill omega)) =
      law.map observation ⊗ₘ posterior :=
    (compProd_map_condDistrib hskill.aemeasurable).symm
  have hrcd := lg21_condDistrib_recordEmbedding_eq_observationKernel_ae
    law observation record skill hobservation hrecord hskill embed decode
    hembed hdecode hdecodeEmbed hrecordEmbedding posterior hfactor
  have hpullback : ∀ᵐ omega ∂law,
      condDistrib skill record law (record omega) =
        posterior.comap decode hdecode (record omega) :=
    ae_of_ae_map hrecord.aemeasurable hrcd
  filter_upwards [hpullback, hrecordEmbedding] with omega hkernel hrecordAt
  rw [hkernel]
  change (∫ latentSkill, latentSkill ∂posterior (decode (record omega))) = _
  rw [hrecordAt]
  change (∫ latentSkill, latentSkill ∂posterior
    (decode (embed (observation omega)))) = _
  rw [hdecodeEmbed]

end

end LG21TestOptionalPolicies

namespace LG21TestOptionalPolicies

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- A stable literal report-required equilibrium exists on the actual source
Gaussian population. The taking rule is a measurable translated latent tail;
all conditional-mean identities are interpreted on attained laws. -/
theorem lg21ContinuousGaussianPopulation_exists_reportRequired_literalEquilibrium
    {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (hnoAccess : 0 < M.accessLaw {false})
    (testFeature : Feature) (hpriorVariance : 0 < (M.priorVariance : ℝ))
    (hnonTestNoiseVariance : ∀ feature : LG21NonTestFeature Feature testFeature,
      0 < (M.noiseVariance feature.1 : ℝ))
    (htestNoiseVariance : 0 < (M.noiseVariance testFeature : ℝ)) :
    ∃ E : LG21HiddenAccessReportRequiredLiteralSourceEquilibriumAE M testFeature,
      LG21ReportRequiredStableAgainstLocalTailEntry
        (M := M) (testFeature := testFeature) E.source.takeDecision := by
  letI : IsProbabilityMeasure M.accessLaw := M.accessLaw_isProbability
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, gap,
    hthreshold, htakeMeasurable, hroot, hbest, hstable⟩ :=
    lg21ContinuousGaussianPopulation_exists_requiredTail_bestResponse_stable
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  letI : IsProbabilityMeasure baseLaw := hbaseLaw
  letI : IsMarkovKernel
      (gaussianLocationKernel baseMean hbaseMean baseVariance.toNNReal) :=
    gaussianLocationKernel_isMarkov baseMean hbaseMean baseVariance.toNNReal
  let threshold := fun publicBase => baseMean publicBase + gap
  let take := lg21HiddenAccessConditionalMeanTailTake testFeature threshold
  let report := fun (_ : LG21NonTestFeature Feature testFeature → ℝ) (_ : ℝ) => true
  let reported := fun publicBase score => lg21SelectedGaussianUpperTailReporterPBO
    (baseMean publicBase) baseVariance (M.noiseVariance testFeature : ℝ)
    (threshold publicBase) score
  let outside := fun publicBase => lg21SelectedGaussianCutoffBoundaryPayoff
    (baseMean publicBase) baseVariance (M.noiseVariance testFeature : ℝ)
    (threshold publicBase)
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
    measurable_const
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
    exact lg21HiddenAccessConditionalMeanTail_rawCandidateReport_positive
      M haccess testFeature baseLaw baseMean hbaseMean baseVariance
      (M.noiseVariance testFeature : ℝ) hbaseVariance htestNoiseVariance
      threshold hthreshold hsourceFactor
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
    have hmapped := lg21HiddenAccessConditionalMeanTail_reportedValue_eq_condDistribMean_ae
      M haccess testFeature baseLaw baseMean hbaseMean baseVariance
      (M.noiseVariance testFeature : ℝ) hbaseVariance htestNoiseVariance
      threshold hthreshold hsourceFactor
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
      simpa [reportLaw, rawLaw, hreportEventEq, take, report, reported] using hmapped
    exact lg21_calibrated_mapped_mean_pullback reportLaw
      (lg21HiddenAccessBaseScoreSkillObservation testFeature)
      (fun triple => (triple.1, triple.2.1)) (fun triple => triple.2.2)
      (fun observed => reported observed.1 observed.2)
      (lg21HiddenAccessBaseScoreSkillObservation_measurable testFeature)
      (by fun_prop) (by fun_prop) hmapped'
  have hnoReportMean : (fun student => outside (base student)) =ᵐ[noReportLaw]
      fun student => ∫ latentSkill, latentSkill ∂
        condDistrib skill base noReportLaw (base student) := by
    have hlatentFactor :=
      lg21ReportRequiredBaseDependentTail_fullBaseLatent_eq_gaussianLocation_of_scoreFactor
        M haccess testFeature baseLaw baseMean hbaseMean baseVariance
        (M.noiseVariance testFeature : ℝ) hsourceFactor
    have hmapped := lg21HiddenAccessConditionalMeanTail_noReportValue_eq_condDistribMean_ae
      M hnoAccess haccess testFeature baseLaw baseMean hbaseMean baseVariance.toNNReal
      hlatentFactor gap (measure_ne_top _ _) (measure_ne_top _ _)
    have hmapped' : outside =ᵐ[
        (noReportLaw.map (lg21HiddenAccessBaseSkillObservation testFeature)).map Prod.fst]
        fun observed => ∫ latentSkill, latentSkill ∂condDistrib Prod.snd Prod.fst
          (noReportLaw.map (lg21HiddenAccessBaseSkillObservation testFeature)) observed := by
      have hrootPointwise : outside = fun publicBase =>
          lg21HiddenAccessTailCandidateNoReportValue
            (gaussianLocationKernel baseMean hbaseMean baseVariance.toNNReal)
            (M.accessLaw {false}) (M.accessLaw {true})
            (measure_ne_top _ _) (measure_ne_top _ _) threshold publicBase :=
        funext hroot
      rw [hrootPointwise]
      simpa [noReportLaw, rawLaw, hnoReportEventEq, take, report,
        lg21HiddenAccessRawCandidateNoReportBaseSkillLaw, threshold] using hmapped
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
    let posterior := fun pair : (LG21NonTestFeature Feature testFeature → ℝ) × ℝ =>
      gaussianSignalWeight baseVariance (M.noiseVariance testFeature : ℝ) * pair.2 +
        gaussianSignalPriorWeight baseVariance (M.noiseVariance testFeature : ℝ) *
          baseMean pair.1
    have hposterior : Measurable posterior :=
      (measurable_const.mul measurable_snd).add
        (measurable_const.mul (hbaseMean.comp measurable_fst))
    let scale := lg21GaussianSignalPosteriorScale baseVariance (M.noiseVariance testFeature : ℝ)
    have hargument : Measurable (fun pair =>
        (threshold pair.1 - posterior pair) / scale) :=
      ((hthreshold.comp measurable_fst).sub hposterior).div_const scale
    change Measurable (fun pair => posterior pair +
      scale * standardGaussianHazard ((threshold pair.1 - posterior pair) / scale))
    exact hposterior.add
      (measurable_const.mul (standardGaussianHazard_continuous.measurable.comp hargument))
  have houtsideMeasurable : Measurable outside := by
    have hform : outside = fun publicBase => baseMean publicBase +
        lg21SelectedGaussianCutoffBoundaryPayoff 0 baseVariance
          (M.noiseVariance testFeature : ℝ) gap := by
      funext publicBase
      exact lg21SelectedGaussianCutoffBoundaryPayoff_translate
        (baseMean publicBase) baseVariance (M.noiseVariance testFeature : ℝ)
        gap hbaseVariance htestNoiseVariance
    rw [hform]
    exact hbaseMean.add measurable_const
  let source : LG21HiddenAccessLiteralSourceEquilibriumAE M testFeature :=
    { takeDecision := take
      reportDecision := report
      reportedPayoff := reported
      noReportPayoff := outside
      testLaw := fun latentSkill _ => gaussianReal latentSkill (M.noiseVariance testFeature)
      testLaw_isProbability := fun _ _ => inferInstance
      takeDecision_measurable := htake
      reportDecision_measurable := hreport
      reportedPayoff_measurable := hreportedMeasurable
      noReportPayoff_measurable := houtsideMeasurable
      continuationPayoff_integrable := by
        intro latentSkill publicBase
        simpa [report, reported] using
          (lg21SelectedGaussianUpperTailReporterPBO_integrable
            (baseMean publicBase) baseVariance (M.noiseVariance testFeature : ℝ)
            (threshold publicBase) latentSkill hbaseVariance htestNoiseVariance)
      access_positive := haccess
      take_best_response := by simpa [take, report, reported, outside] using hbest
      raw_test_law := fun _ _ => rfl
      test_noise_nonzero := by exact_mod_cast (ne_of_gt htestNoiseVariance)
      public_pbo := hpublicPBO
      noReport_pbo := hnoReportPBO }
  exact ⟨⟨source, fun _ _ => rfl⟩, hstable⟩


/-- On the actual Gaussian population, a concrete stable report-required
equilibrium fails all three fairness notions. It is therefore a counter-witness
to each corresponding universally quantified policy-fairness predicate. -/
theorem lg21ContinuousGaussianPopulation_exists_reportRequired_unfairEquilibrium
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
      ∃ E : LG21HiddenAccessReportRequiredLiteralSourceEquilibriumAE M testFeature,
        LG21ReportRequiredStableAgainstLocalTailEntry
          (M := M) (testFeature := testFeature) E.source.takeDecision ∧
        ¬ lg21HiddenAccessReportRequiredLatentSkillFair E ∧
        ¬ lg21HiddenAccessReportRequiredObservablyFairAt E
          baseMean hbaseMean baseVariance ∧
        ¬ lg21HiddenAccessReportRequiredDemographicallyFairAt E := by
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, _hoptional, hrequired⟩ :=
    source_hiddenAccess_actualPopulation_not_fair
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  obtain ⟨E, hstable⟩ :=
    lg21ContinuousGaussianPopulation_exists_reportRequired_literalEquilibrium
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  exact ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, E, hstable, hrequired E hstable⟩


end

end LG21TestOptionalPolicies

namespace LG21TestOptionalPolicies
noncomputable section
open AppliedModelingLib AppliedModelingLib.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-- Independent per-equilibrium unfairness for both regimes, together with an
actual report-required counter-witness to the universal fairness predicates.
The optional regime retains its separate equilibrium-existence boundary. -/
theorem source_hiddenAccess_actualPopulation_not_fair_with_required_equilibrium :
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
        ¬ lg21HiddenAccessReportRequiredDemographicallyFairAt requiredWitness) := by
  intro Feature instFeature instDecidable M haccess hnoAccess testFeature
    hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, hoptional, hrequired⟩ :=
    source_hiddenAccess_actualPopulation_not_fair
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  obtain ⟨requiredWitness, hstable⟩ :=
    lg21ContinuousGaussianPopulation_exists_reportRequired_literalEquilibrium
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  exact ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, hoptional, hrequired,
    requiredWitness, hstable, hrequired requiredWitness hstable⟩

end
end LG21TestOptionalPolicies

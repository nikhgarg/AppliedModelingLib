import LG21TestOptionalPolicies.ProofInterface
import LG21TestOptionalPolicies.HiddenAccessTheorem31OptionalEquilibriumExistence
import LG21TestOptionalPolicies.Definition1EquilibriumRepair

/-!
# Theorem 3.1 on the Gaussian population

The factorization and posterior parameters are constructed from the population.
The timing statements retain their respective stability hypotheses. The optional
equilibrium witness has pointwise best responses and makes no stability claim.
-/

namespace LG21TestOptionalPolicies

noncomputable section

open AppliedModelingLib
open AppliedModelingLib.Probability
open MeasureTheory
open ProbabilityTheory

namespace SourceSupplement

/--
The optional-reporting branch of Theorem 3.1 on the actual Gaussian source
population. Taking is evaluated before the score and reporting afterward.
The explicit local-candidate stability refinement and attained-branch best
responses yield all-taking and the finite posterior reporting cutoff almost
everywhere, with positive access-withholding mass. The Gaussian factorization
and posterior parameters are constructed from the same source population.
-/
def theorem3_1_optional_reporting_source_timedSpec : Prop :=
  ∀ {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (hnoAccess : 0 < M.accessLaw {false})
    (testFeature : Feature) (hpriorVariance : 0 < (M.priorVariance : ℝ))
    (hnonTestNoiseVariance : ∀ feature : LG21NonTestFeature Feature testFeature,
      0 < (M.noiseVariance feature.1 : ℝ))
    (htestNoiseVariance : 0 < (M.noiseVariance testFeature : ℝ))
    (E : LG21HiddenAccessLiteralSourceEquilibriumAE M testFeature)
    (hreportBest : E.OptionalReportBestResponseAE)
    (hstable : LG21HiddenAccessSourceStableAgainstLocalCandidateEntry E hnoAccess),
    ∃ (baseLaw : Measure (LG21NonTestFeature Feature testFeature → ℝ))
      (baseMean : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ)
      (baseVariance : ℝ) (hbaseMean : Measurable baseMean),
      IsProbabilityMeasure baseLaw ∧ 0 < baseVariance ∧
      (lg21ContinuousGaussianPopulationLaw M).map
          (lg21HiddenAccessBaseScoreSkillObservation testFeature) =
        baseLaw ⊗ₘ gaussianSignalJointKernel baseMean hbaseMean baseVariance
          (M.noiseVariance testFeature : ℝ) ∧
      lg21ContinuousGaussianPopulationLaw M E.activeNoTakeEvent = 0 ∧
      (∀ᵐ publicScore ∂lg21HiddenAccessAccessBaseScoreLaw M testFeature,
        E.reportDecision publicScore.1 publicScore.2 =
          decide (affineCutoff
            (gaussianSignalPriorWeight baseVariance
              (M.noiseVariance testFeature : ℝ) * baseMean publicScore.1)
            (gaussianSignalWeight baseVariance
              (M.noiseVariance testFeature : ℝ))
            (E.noReportPayoff publicScore.1) ≤ publicScore.2)) ∧
      0 < lg21ContinuousGaussianPopulationLaw M
        (lg21HiddenAccessAccessNoReportEvent testFeature E.reportDecision)

/--
The report-required branch of Theorem 3.1 on the actual Gaussian source
population. Under the explicit local-tail stability refinement, the pre-score
taking action has a finite skill cutoff almost everywhere in the original
base and conditional skill laws. Positive access/no-take mass is strategic
withholding, not the automatic contribution of students without access.
The Gaussian factorization and posterior parameters are constructed.
-/
def theorem3_1_report_required_source_timedSpec : Prop :=
  ∀ {Feature : Type*} [Fintype Feature] [DecidableEq Feature]
    (M : LG21ContinuousGaussianPopulation Feature)
    (haccess : 0 < M.accessLaw {true}) (hnoAccess : 0 < M.accessLaw {false})
    (testFeature : Feature) (hpriorVariance : 0 < (M.priorVariance : ℝ))
    (hnonTestNoiseVariance : ∀ feature : LG21NonTestFeature Feature testFeature,
      0 < (M.noiseVariance feature.1 : ℝ))
    (htestNoiseVariance : 0 < (M.noiseVariance testFeature : ℝ))
    (E : LG21HiddenAccessReportRequiredLiteralSourceEquilibriumAE M testFeature)
    (hstable : LG21ReportRequiredStableAgainstLocalTailEntry
      (M := M) (testFeature := testFeature) E.source.takeDecision),
    ∃ (baseLaw : Measure (LG21NonTestFeature Feature testFeature → ℝ))
      (baseMean : (LG21NonTestFeature Feature testFeature → ℝ) → ℝ)
      (baseVariance : ℝ) (hbaseMean : Measurable baseMean),
      IsProbabilityMeasure baseLaw ∧ 0 < baseVariance ∧
      (lg21ContinuousGaussianPopulationLaw M).map
          (lg21HiddenAccessBaseScoreSkillObservation testFeature) =
        baseLaw ⊗ₘ gaussianSignalJointKernel baseMean hbaseMean baseVariance
          (M.noiseVariance testFeature : ℝ) ∧
      (∀ᵐ publicBase ∂baseLaw,
        ∃ cutoff : ℝ,
          ∀ᵐ latentSkill ∂gaussianLocationKernel
              baseMean hbaseMean baseVariance.toNNReal publicBase,
            E.source.takeDecision latentSkill publicBase =
              decide (cutoff ≤ latentSkill)) ∧
      0 < lg21ContinuousGaussianPopulationLaw M E.source.activeNoTakeEvent

theorem theorem3_1_optional_reporting_source_timed_proof :
    theorem3_1_optional_reporting_source_timedSpec := by
  intro Feature instFintype instDecidableEq M haccess hnoAccess testFeature
    hpriorVariance hnonTestNoiseVariance htestNoiseVariance E hreportBest hstable
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor⟩ :=
    lg21ContinuousGaussianPopulation_exists_fullBaseGaussian_scoreSkill_factorization
      M haccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  letI : IsProbabilityMeasure baseLaw := hbaseLaw
  exact ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor,
    lg21HiddenAccess_optional_sourceCloseout_of_literalSourceStability
      M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance
      htestNoiseVariance baseLaw baseMean hbaseMean baseVariance hbaseVariance
      hsourceFactor E hreportBest hstable⟩

theorem theorem3_1_report_required_source_timed_proof :
    theorem3_1_report_required_source_timedSpec := by
  intro Feature instFintype instDecidableEq M haccess hnoAccess testFeature
    hpriorVariance hnonTestNoiseVariance htestNoiseVariance E hstable
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor⟩ :=
    lg21ContinuousGaussianPopulation_exists_fullBaseGaussian_scoreSkill_factorization
      M haccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  letI : IsProbabilityMeasure baseLaw := hbaseLaw
  refine ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, ?_, ?_⟩
  · exact E.exists_finite_takeCutoff_ae_of_localTailStability hnoAccess hstable
      hpriorVariance hnonTestNoiseVariance htestNoiseVariance baseLaw baseMean
      hbaseMean baseVariance hbaseVariance hsourceFactor
  · exact E.activeNoTake_positive_of_sourceGaussianFactor hnoAccess baseLaw
      baseMean hbaseMean baseVariance hbaseVariance htestNoiseVariance hsourceFactor

theorem theorem3_1_hidden_access_pbo_fails_all_fairness_definitions_proof :
    theorem3_1_hidden_access_pbo_fails_all_fairness_definitionsSpec :=
  @source_hiddenAccess_actualPopulation_not_fair_with_both_equilibria

/--
The material requirement-policy scope statement as a policy-indexed family.
Each constructor exposes the checked results for that requirement regime;
quantifying over `policy` records the advertised across-regime scope instead
of presenting an unindexed finite checklist.
-/
def requirement_policy_scope_generalizationSpec : Prop :=
  ∀ policy : LG21RequirementPolicy,
    match policy with
    | .noRequirements =>
        theorem3_1_optional_reporting_source_timedSpec.{0} ∧
          PaperInterface.theorem3_2_optional_reporting_clarified_modelSpec.{0} ∧
          PaperInterface.lemma4_1_observed_access_strategy_proofness_source_coreSpec.{0} ∧
          PaperInterface.proposition4_2_all_observed_access_requirement_protocols_source_coreSpec.{0} ∧
          PaperInterface.proposition4_3_each_requirement_protocol_has_unfair_pbo_equilibriumSpec.{0} ∧
          PaperInterface.theorem4_4_all_observed_access_requirement_protocols_source_coreSpec.{0, 0, 0}
    | .reportRequiredConditionalTaking =>
        theorem3_1_report_required_source_timedSpec.{0} ∧
          PaperInterface.theorem3_2_report_required_clarified_modelSpec.{0} ∧
          PaperInterface.lemma4_1_observed_access_strategy_proofness_source_coreSpec.{0} ∧
          PaperInterface.proposition4_2_all_observed_access_requirement_protocols_source_coreSpec.{0} ∧
          PaperInterface.proposition4_3_each_requirement_protocol_has_unfair_pbo_equilibriumSpec.{0} ∧
          PaperInterface.theorem4_4_all_observed_access_requirement_protocols_source_coreSpec.{0, 0, 0}
    | .reportRequiredGivenAccess =>
        PaperInterface.lemma4_1_observed_access_strategy_proofness_source_coreSpec.{0} ∧
          PaperInterface.proposition4_2_all_observed_access_requirement_protocols_source_coreSpec.{0} ∧
          PaperInterface.proposition4_3_each_requirement_protocol_has_unfair_pbo_equilibriumSpec.{0} ∧
          PaperInterface.theorem4_4_all_observed_access_requirement_protocols_source_coreSpec.{0, 0, 0}

theorem requirement_policy_scope_generalization_proof :
    requirement_policy_scope_generalizationSpec := by
  intro policy
  cases policy with
  | noRequirements =>
      exact ⟨theorem3_1_optional_reporting_source_timed_proof,
        PaperInterface.theorem3_2_optional_reporting_clarified_model,
        PaperInterface.lemma4_1_observed_access_strategy_proofness_source_core,
        PaperInterface.proposition4_2_all_observed_access_requirement_protocols_source_core,
        PaperInterface.proposition4_3_each_requirement_protocol_has_unfair_pbo_equilibrium,
        PaperInterface.theorem4_4_all_observed_access_requirement_protocols_source_core⟩
  | reportRequiredConditionalTaking =>
      exact ⟨theorem3_1_report_required_source_timed_proof,
        PaperInterface.theorem3_2_report_required_clarified_model,
        PaperInterface.lemma4_1_observed_access_strategy_proofness_source_core,
        PaperInterface.proposition4_2_all_observed_access_requirement_protocols_source_core,
        PaperInterface.proposition4_3_each_requirement_protocol_has_unfair_pbo_equilibrium,
        PaperInterface.theorem4_4_all_observed_access_requirement_protocols_source_core⟩
  | reportRequiredGivenAccess =>
      exact ⟨PaperInterface.lemma4_1_observed_access_strategy_proofness_source_core,
        PaperInterface.proposition4_2_all_observed_access_requirement_protocols_source_core,
        PaperInterface.proposition4_3_each_requirement_protocol_has_unfair_pbo_equilibrium,
        PaperInterface.theorem4_4_all_observed_access_requirement_protocols_source_core⟩

end SourceSupplement

end

end LG21TestOptionalPolicies

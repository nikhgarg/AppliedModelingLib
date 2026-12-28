import LG21TestOptionalPolicies.HiddenAccessTheorem31RawCandidateActions
import LG21TestOptionalPolicies.HiddenAccessTheorem31LiteralOutputLawBridge
import LG21TestOptionalPolicies.HiddenAccessTheorem31ReportRequiredFairnessCloseout

/-!
# Actual-population fairness assembly for Theorem 3.1

The raw Gaussian source population already has a proved full-base score/skill
factorization. This module constructs that factorization and composes the
existing actual-output-law fairness endpoints, rather than asking the caller
to supply a factorization or a fairness-law discrepancy.

The explicit local-candidate stability refinements remain the governing
operational equilibrium scope. They are not consequences of the bare source
Definition 1. Positive Gaussian variances, positive access/no-access mass and
the optional score-stage best response also remain visible. The observable
fairness predicates use the same Gaussian conditional law whose exact raw
population factorization is returned with the conclusion.
-/

namespace LG21TestOptionalPolicies

noncomputable section
open AppliedModelingLib AppliedModelingLib.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-- Each requirement regime fails the three fairness notions on the same
actual Gaussian population. The population law and its posterior parameters
are constructed before either regime's equilibrium is supplied. Each conclusion
uses only its own equilibrium and stability hypotheses. -/
theorem source_hiddenAccess_actualPopulation_not_fair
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
        ¬ lg21HiddenAccessReportRequiredDemographicallyFairAt requiredEquilibrium) := by
  obtain ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor⟩ :=
    lg21ContinuousGaussianPopulation_exists_fullBaseGaussian_scoreSkill_factorization
      M haccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
  letI : IsProbabilityMeasure baseLaw := hbaseLaw
  refine ⟨baseLaw, baseMean, baseVariance, hbaseMean,
    hbaseLaw, hbaseVariance, hsourceFactor, ?_, ?_⟩
  · intro optionalEquilibrium hoptionalReportBest hoptionalStable
    exact ⟨
      lg21HiddenAccessOptionalLiteralOutputLawSurface_not_latentSkillFairAt_of_literalSourceStability
        M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
        baseLaw baseMean hbaseMean baseVariance hbaseVariance hsourceFactor
        optionalEquilibrium hoptionalReportBest hoptionalStable,
      lg21HiddenAccessOptionalLiteralOutputLawSurface_not_observablyFairAt_of_literalSourceStability
        M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
        baseLaw baseMean hbaseMean baseVariance hbaseVariance hsourceFactor
        optionalEquilibrium hoptionalReportBest hoptionalStable,
      lg21HiddenAccessOptionalLiteralOutputLawSurface_not_demographicallyFairAt_of_literalSourceStability
        M haccess hnoAccess testFeature hpriorVariance hnonTestNoiseVariance htestNoiseVariance
        baseLaw baseMean hbaseMean baseVariance hbaseVariance hsourceFactor
        optionalEquilibrium hoptionalReportBest hoptionalStable⟩
  · intro requiredEquilibrium hrequiredStable
    exact ⟨
      lg21HiddenAccessReportRequiredLiteralOutputLawSurface_not_latentSkillFairAt_of_sourceGaussianFactor
        requiredEquilibrium hnoAccess hrequiredStable hpriorVariance hnonTestNoiseVariance
        htestNoiseVariance baseLaw baseMean hbaseMean baseVariance hbaseVariance hsourceFactor,
      lg21HiddenAccessReportRequiredLiteralOutputLawSurface_not_observablyFairAt_of_sourceGaussianFactor
        requiredEquilibrium hnoAccess hrequiredStable hpriorVariance hnonTestNoiseVariance
        htestNoiseVariance baseLaw baseMean hbaseMean baseVariance hbaseVariance hsourceFactor,
      lg21HiddenAccessReportRequiredLiteralOutputLawSurface_not_demographicallyFairAt_of_sourceGaussianFactor
        requiredEquilibrium hnoAccess hrequiredStable hpriorVariance hnonTestNoiseVariance
        htestNoiseVariance baseLaw baseMean hbaseMean baseVariance hbaseVariance hsourceFactor⟩

end
end LG21TestOptionalPolicies

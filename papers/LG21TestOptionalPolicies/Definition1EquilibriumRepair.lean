import LG21TestOptionalPolicies.SequentialEquilibrium

/-!
# Definition 1 finite-PBO boundary for LG21

The paper's Definition 1 holds the school's estimation function fixed when an
individual compares feasible actions.  On a branch that the equilibrium never
reaches, conditional expectation supplies no finite value by itself.  This
module records the exact finite-payoff obstruction behind the voluntary
Section 4 repair: a positive-slope Gaussian reported-score payoff together
with a finite no-report payoff cannot support an all-report static Definition
1 equilibrium.  Likewise, a finite pre-score cutoff cannot support all
taking in the report-required protocol.

These are boundary theorems, not replacements for the paper's voluntary
claims.  The selected positive-mass candidate model used elsewhere recalibrates
PBOs under the candidate's action distribution; this static source-equilibrium
model does not quantify over that reassessment.
-/

namespace LG21TestOptionalPolicies

noncomputable section

open AppliedModelingLib
open AppliedModelingLib.Probability
open MeasureTheory
open ProbabilityTheory

/--
At a fixed public-feature fibre, any static Definition 1 optional-reporting
equilibrium with a finite no-report payoff and the nondegenerate Gaussian PBO
reported payoff has a score at which withholding is chosen.  Thus a finite
off-path completion cannot by itself prove the optional branch of Lemma 4.1.
-/
theorem lg21_definition1_optional_finitePBO_has_withholder
    {Feature Skill Base : Type*} [Fintype Feature] [DecidableEq Feature]
    [Nonempty Skill]
    (M : GaussianOffsetSignalFamily Feature) (theta : Feature → ℝ) (k : Feature)
    (takeDecision : Skill → Base → Bool)
    (reportDecision : Base → ℝ → Bool)
    (noReportEstimate : ℝ) {estimationConsistent : Prop}
    (hEq :
      lg21SourceEquilibrium
        (lg21OptionalReportingSourceEquilibriumData
          takeDecision reportDecision
          (fun score : ℝ => M.posteriorMean (Function.update theta k score))
          noReportEstimate estimationConsistent))
    (base : Base) :
    ∃ score : ℝ, reportDecision base score = false := by
  let skill : Skill := Classical.choice inferInstance
  rcases
      (paper_theorem3_1_optional_reporting_gaussian_best_response_nontrivial
        M theta k
        (lg21NoProfitableBinaryChoiceDeviation_of_optional_reporting_source_model
          hEq skill base)).2 with
    ⟨score, hnotReport⟩
  cases hdecision : reportDecision base score
  · exact ⟨score, hdecision⟩
  · exact False.elim (hnotReport hdecision)

/--
The fully specified finite-PBO optional-reporting surface has no static
Definition 1 equilibrium with all reporting.  This rules out repairing Lemma
4.1 by selecting a finite real value for its unused no-report branch.
-/
theorem lg21_definition1_optional_allReport_finitePBO_not_equilibrium
    {Feature Skill Base : Type*} [Fintype Feature] [DecidableEq Feature]
    [Nonempty Skill] [Nonempty Base]
    (C : GaussianLowerTailMeanCertificate)
    (M : GaussianOffsetSignalFamily Feature) (theta : Feature → ℝ) (k : Feature)
    (scoreLaw : GaussianScaleLaw)
    (takeDecision : Skill → Base → Bool)
    {reportingBase threshold : ℝ} {estimationConsistent : Prop} :
    ¬ lg21SourceEquilibrium
      (lg21FullySpecifiedOptionalReportingSourceEquilibriumData
        C M theta k scoreLaw takeDecision
        reportingBase threshold estimationConsistent) := by
  intro hEq
  let skill : Skill := Classical.choice inferInstance
  let base : Base := Classical.choice inferInstance
  rcases paper_gaussian_posteriorMean_update_exists_below M theta k threshold with
    ⟨score, hscore⟩
  let info : LG21AccessStudentInfo Skill Base ℝ :=
    { skill := skill, base := base, test := score }
  have haction :=
    paper_lemma4_1_optional_reporting_chosen_action_take_and_report_of_fully_specified_source_model
      C M theta k scoreLaw takeDecision hEq info
  have hreport := congrArg LG21AccessAction.reportsScore haction
  change
    (if threshold ≤ M.posteriorMean (Function.update theta k score) then
      true
    else
      false) = true at hreport
  simp [not_le_of_gt hscore] at hreport

/--
The report-required-after-taking analogue: a finite lower skill cutoff leaves
a low-skill type that does not take the test.  It therefore cannot be the
all-taking equilibrium asserted by the voluntary branch of Lemma 4.1 under a
finite static PBO completion.
-/
theorem lg21_definition1_reportRequired_allTake_finitePBO_not_equilibrium
    {Base Test : Type*} [Nonempty Base] [Nonempty Test]
    (C : GaussianLowerTailMeanCertificate)
    (api : StandardGaussianCDFAPI) (skillLaw : GaussianScaleLaw)
    (reportDecision : Base → Test → Bool)
    {qBar testScale : ℝ} (htestScale : 0 < testScale)
    {estimationConsistent : Prop} :
    ¬ lg21SourceEquilibrium
      (lg21FullySpecifiedReportRequiredSourceEquilibriumData
        C api skillLaw reportDecision qBar testScale htestScale
        estimationConsistent) := by
  intro hEq
  let base : Base := Classical.choice inferInstance
  let test : Test := Classical.choice inferInstance
  let info : LG21AccessStudentInfo ℝ Base Test :=
    { skill := qBar - 1, base := base, test := test }
  have haction :=
    paper_lemma4_1_report_required_chosen_action_take_and_report_of_fully_specified_source_model
      C api skillLaw reportDecision htestScale hEq info
  have htake := congrArg LG21AccessAction.takesTest haction
  change (if qBar ≤ qBar - 1 then true else false) = true at htake
  norm_num at htake

end

end LG21TestOptionalPolicies

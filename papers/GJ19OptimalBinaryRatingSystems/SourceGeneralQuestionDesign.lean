import GJ19OptimalBinaryRatingSystems.SourceDefinitions
import AppliedModelingLib.Foundations.Probability.FiniteSimplex
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Section 4 question design over probability laws

A question is drawn from a probability law on a measurable question space.
Its induced response is the expectation of the conditional response function.
Equation (5) still sums over the finite set of representative items.

The feasible laws require integrable empirical response sections, so the
objective never compares undefined expectations. Measurable response functions
with values in `[0,1]` make every probability law feasible. No optimizer is
selected and no existence or solver theorem is asserted.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory AppliedModelingLib
open scoped BigOperators

variable {Y : Type*} [MeasurableSpace Y]

/-- The positive-response probability averaged over the law of the question. -/
def sourceQuestionLawResponse (response : Y → ℝ) (law : ProbabilityMeasure Y) : ℝ :=
  ∫ y, response y ∂(law : Measure Y)

/-- Integrability of every empirical response section under the chosen question law. -/
def SourceQuestionLawFeasible {Representative : Type*}
    (ψHat : Representative → Y → ℝ) (law : ProbabilityMeasure Y) : Prop :=
  ∀ i, Integrable (ψHat i) (law : Measure Y)

/-- The same finite-representative discrepancy as equation (5), using question-law expectations. -/
def sourceGeneralQuestionDesignL1Objective
    {Representative : Type*} [Fintype Representative]
    (quality : Representative → ℝ) (β : ℝ → ℝ)
    (ψHat : Representative → Y → ℝ) (law : ProbabilityMeasure Y) : ℝ :=
  ∑ i : Representative, |β (quality i) - sourceQuestionLawResponse (ψHat i) law|

/-- Minimize the empirical discrepancy over probability laws with defined response expectations. -/
def SourceGeneralQuestionDesignSolution
    {Representative : Type*} [Fintype Representative]
    (quality : Representative → ℝ) (β : ℝ → ℝ)
    (ψHat : Representative → Y → ℝ) (law : ProbabilityMeasure Y) : Prop :=
  AppliedModelingLib.Optimization.IsMinimizerOn
    (SourceQuestionLawFeasible ψHat)
    (sourceGeneralQuestionDesignL1Objective quality β ψHat) law

/-- A measurable conditional probability is integrable under every probability law. -/
theorem sourceQuestionLawResponse_integrable (response : Y → ℝ)
    (hresponse : Measurable response) (hzero : ∀ y, 0 ≤ response y)
    (hone : ∀ y, response y ≤ 1) (law : ProbabilityMeasure Y) :
    Integrable response (law : Measure Y) := by
  exact Integrable.of_mem_Icc 0 1 hresponse.aemeasurable
    (Filter.Eventually.of_forall fun y => ⟨hzero y, hone y⟩)

/-- Averaging conditional probabilities produces another probability. -/
theorem sourceQuestionLawResponse_mem_Icc (response : Y → ℝ)
    (hresponse : Measurable response) (hzero : ∀ y, 0 ≤ response y)
    (hone : ∀ y, response y ≤ 1) (law : ProbabilityMeasure Y) :
    sourceQuestionLawResponse response law ∈ Set.Icc (0 : ℝ) 1 := by
  have hint := sourceQuestionLawResponse_integrable response hresponse hzero hone law
  constructor
  · exact integral_nonneg hzero
  · unfold sourceQuestionLawResponse
    calc
      (∫ y, response y ∂(law : Measure Y)) ≤ ∫ _y : Y, (1 : ℝ) ∂(law : Measure Y) :=
        integral_mono hint (integrable_const 1) hone
      _ = 1 := by simp

/-- For measurable empirical probabilities, the feasible law domain is all probability laws. -/
theorem sourceQuestionLawFeasible_of_probability_responses
    {Representative : Type*} (ψHat : Representative → Y → ℝ)
    (hψ : ∀ i, Measurable (ψHat i))
    (hzero : ∀ i y, 0 ≤ ψHat i y) (hone : ∀ i y, ψHat i y ≤ 1)
    (law : ProbabilityMeasure Y) : SourceQuestionLawFeasible ψHat law := by
  intro i
  exact sourceQuestionLawResponse_integrable (ψHat i) (hψ i) (hzero i) (hone i) law

/-- Probability-valued measurable data introduce no additional restriction on competing laws. -/
theorem sourceGeneralQuestionDesignSolution_iff_forall_probability_law
    {Representative : Type*} [Fintype Representative]
    (quality : Representative → ℝ) (β : ℝ → ℝ)
    (ψHat : Representative → Y → ℝ) (hψ : ∀ i, Measurable (ψHat i))
    (hzero : ∀ i y, 0 ≤ ψHat i y) (hone : ∀ i y, ψHat i y ≤ 1)
    (law : ProbabilityMeasure Y) :
    SourceGeneralQuestionDesignSolution quality β ψHat law ↔
      ∀ other : ProbabilityMeasure Y,
        sourceGeneralQuestionDesignL1Objective quality β ψHat law ≤
          sourceGeneralQuestionDesignL1Objective quality β ψHat other := by
  constructor
  · intro hmin other
    exact hmin.2 other
      (sourceQuestionLawFeasible_of_probability_responses ψHat hψ hzero hone other)
  · intro hmin
    exact ⟨sourceQuestionLawFeasible_of_probability_responses ψHat hψ hzero hone law,
      fun other _ => hmin other⟩

/-- The continuum threshold questions in Section 4's footnote have defined expectations. -/
theorem sourceQuestionLawFeasible_threshold {Representative : Type*}
    (quality : Representative → ℝ) (law : ProbabilityMeasure sourceQualityDomain) :
    SourceQuestionLawFeasible
      (fun i (y : sourceQualityDomain) => if y.val ≤ quality i then (1 : ℝ) else 0) law := by
  apply sourceQuestionLawFeasible_of_probability_responses
  · intro i
    exact measurable_const.ite
      (measurableSet_le measurable_subtype_coe measurable_const) measurable_const
  · intro i y
    split_ifs <;> norm_num
  · intro i y
    split_ifs <;> norm_num

section FiniteQuestions

variable [Fintype Y] [MeasurableSingletonClass Y]

/-- A source finite frequency vector induces its actual probability measure on questions. -/
def sourceFiniteQuestionLaw (H : Y → ℝ) (hH : SourceQuestionDistribution H) :
    ProbabilityMeasure Y := by
  classical
  exact ⟨(stdSimplexToPMF ⟨H, hH⟩).toMeasure, inferInstance⟩

/-- The finite real atom masses of a probability law on questions. -/
def sourceQuestionLawWeights (law : ProbabilityMeasure Y) (y : Y) : ℝ :=
  ((law : Measure Y).toPMF y).toReal

/-- Every law on a finite discrete question space gives a feasible source frequency vector. -/
theorem sourceQuestionLawWeights_distribution (law : ProbabilityMeasure Y) :
    SourceQuestionDistribution (sourceQuestionLawWeights law) := by
  classical
  exact (pmfToStdSimplex (law : Measure Y).toPMF).property

/-- Passing from finite frequencies to a law and back preserves every frequency. -/
theorem sourceQuestionLawWeights_finite (H : Y → ℝ) (hH : SourceQuestionDistribution H) :
    sourceQuestionLawWeights (sourceFiniteQuestionLaw H hH) = H := by
  classical
  funext y
  change (((stdSimplexToPMF ⟨H, hH⟩).toMeasure).toPMF y).toReal = H y
  rw [PMF.toMeasure_toPMF]
  exact stdSimplexToPMF_apply_toReal ⟨H, hH⟩ y

/-- Every finite question law is recovered from its source frequency vector. -/
theorem sourceFiniteQuestionLaw_weights (law : ProbabilityMeasure Y) :
    sourceFiniteQuestionLaw (sourceQuestionLawWeights law)
      (sourceQuestionLawWeights_distribution law) = law := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  change (stdSimplexToPMF (pmfToStdSimplex (law : Measure Y).toPMF)).toMeasure =
    (law : Measure Y)
  rw [stdSimplexToPMF_pmfToStdSimplex, Measure.toPMF_toMeasure]

/-- The general response expectation specializes to the literal finite weighted sum. -/
theorem sourceQuestionLawResponse_finite (response : Y → ℝ)
    (H : Y → ℝ) (hH : SourceQuestionDistribution H) :
    sourceQuestionLawResponse response (sourceFiniteQuestionLaw H hH) =
      ∑ y : Y, response y * H y := by
  classical
  change (∫ y, response y ∂(stdSimplexToPMF ⟨H, hH⟩).toMeasure) = _
  rw [PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [stdSimplexToPMF_apply_toReal]
  simp only [smul_eq_mul]
  exact mul_comm _ _

/-- Section 4's true induced binary response is the finite-law expectation. -/
theorem sourceQuestionLawResponse_finite_eq_induced (ψ : ℝ → Y → ℝ)
    (H : Y → ℝ) (hH : SourceQuestionDistribution H) (θ : ℝ) :
    sourceQuestionLawResponse (ψ θ) (sourceFiniteQuestionLaw H hH) =
      sourceInducedBinaryResponse ψ H θ := by
  exact sourceQuestionLawResponse_finite (ψ θ) H hH

/-- Every finite response table is integrable under every finite question law. -/
theorem sourceQuestionLawFeasible_finite {Representative : Type*}
    (ψHat : Representative → Y → ℝ) (law : ProbabilityMeasure Y) :
    SourceQuestionLawFeasible ψHat law := by
  intro i
  exact Integrable.of_finite

/-- The general objective specializes exactly to the existing finite equation-(5) objective. -/
theorem sourceGeneralQuestionDesignL1Objective_finite
    {Representative : Type*} [Fintype Representative]
    (quality : Representative → ℝ) (β : ℝ → ℝ)
    (ψHat : Representative → Y → ℝ) (H : Y → ℝ)
    (hH : SourceQuestionDistribution H) :
    sourceGeneralQuestionDesignL1Objective quality β ψHat (sourceFiniteQuestionLaw H hH) =
      sourceQuestionDesignL1Objective quality β ψHat H := by
  unfold sourceGeneralQuestionDesignL1Objective sourceQuestionDesignL1Objective
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceQuestionLawResponse_finite]

/-- Finite question-law minimization and the source frequency-vector minimization are equivalent. -/
theorem sourceGeneralQuestionDesignSolution_finite_iff
    {Representative : Type*} [Fintype Representative]
    (quality : Representative → ℝ) (β : ℝ → ℝ)
    (ψHat : Representative → Y → ℝ) (H : Y → ℝ)
    (hH : SourceQuestionDistribution H) :
    SourceGeneralQuestionDesignSolution quality β ψHat (sourceFiniteQuestionLaw H hH) ↔
      SourceQuestionDesignSolution quality β ψHat H := by
  constructor
  · intro hmin
    refine ⟨hH, ?_⟩
    intro other hother
    have hle := hmin.2 (sourceFiniteQuestionLaw other hother)
      (sourceQuestionLawFeasible_finite ψHat (sourceFiniteQuestionLaw other hother))
    simpa only [sourceGeneralQuestionDesignL1Objective_finite] using hle
  · intro hmin
    refine ⟨sourceQuestionLawFeasible_finite ψHat (sourceFiniteQuestionLaw H hH), ?_⟩
    intro other _
    have hcost : sourceGeneralQuestionDesignL1Objective quality β ψHat other =
        sourceQuestionDesignL1Objective quality β ψHat (sourceQuestionLawWeights other) := by
      simpa only [sourceFiniteQuestionLaw_weights] using
        sourceGeneralQuestionDesignL1Objective_finite quality β ψHat
          (sourceQuestionLawWeights other) (sourceQuestionLawWeights_distribution other)
    rw [sourceGeneralQuestionDesignL1Objective_finite, hcost]
    exact hmin.2 (sourceQuestionLawWeights other) (sourceQuestionLawWeights_distribution other)

end FiniteQuestions

end
end GJ19OptimalBinaryRatingSystems

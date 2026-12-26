import PZMH20PerformativePrediction.DomainEmpiricalGradientPerturbation
import PZMH20PerformativePrediction.LogarithmicBurnIn

/-!
# Sampled gradient trajectories on the feasible parameter domain

The actual projected sample update is compared with the existing on-domain
population update. No loss or gradient regularity is required outside the
parameter domain. The empirical transport budget and its probability are
separate from the deterministic contraction argument.
-/

namespace PZMH20PerformativePrediction.DomainRelative

open AppliedModelingLib MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

variable {Parameter Data : Type*}
variable [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
variable [CompleteSpace Parameter] [FiniteDimensional ℝ Parameter]
variable [MeasurableSpace Data] [MetricSpace Data] [OpensMeasurableSpace Data]
variable [SecondCountableTopology Data]

/-- The source RGD factor, with its original step and sensitivity regime. -/
noncomputable def sourceRGDFactor (smoothness : NNReal) (modulus sensitivity stepSize : ℝ) : ℝ :=
  1 - stepSize * (modulus * (smoothness : ℝ) / (modulus + (smoothness : ℝ)) -
    sensitivity * ((3 / 2) * stepSize * (smoothness : ℝ) ^ 2 + (smoothness : ℝ)))

/-- A genuine empirical-W₁ budget gives the source two-phase trajectory
bound for the actual sample-average projected update on the domain. The
population contraction is derived from on-domain A1/A2 and sensitivity. -/
theorem sampled_rgd_enters_and_stays_on
    {domain : Set Parameter} (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hnonempty : domain.Nonempty)
    (hclosed : IsClosed domain) (hconvex : Convex ℝ domain) {smoothness : NNReal}
    (hsmoothness : 0 < (smoothness : ℝ))
    (hparameter : ∀ datum first second,
      ‖gradient datum first - gradient datum second‖ ≤
        (smoothness : ℝ) * ‖(first : Parameter) - (second : Parameter)‖)
    (hdata : ∀ first second parameter,
      ‖gradient first parameter - gradient second parameter‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure Data))
    {sensitivity modulus : ℝ} (hsensitivity : 0 ≤ sensitivity)
    (hsensitive : model.IsWassersteinSensitive sensitivity)
    (hmodulus : 0 < modulus)
    (hstrong : model.IsPointwiseGradientStronglyConvex gradient modulus)
    (stepSize : ℝ) (hstepSize : 0 < stepSize)
    (hstepSize_le : stepSize ≤ 2 / (modulus + (smoothness : ℝ)))
    (hsensitivity_small : sensitivity < modulus /
      ((modulus + (smoothness : ℝ)) * (1 + (3 / 2) * stepSize * (smoothness : ℝ))))
    (sampleCount : ℕ → ℕ) (hcount : ∀ round, 0 < sampleCount round)
    (sample : ∀ round, Fin (sampleCount round) → Data)
    (iterate : ℕ → domain)
    (hempirical : ∀ round, iterate (round + 1) =
      sampledUpdateOn gradient hnonempty hclosed hconvex stepSize
        (sample round) (iterate round))
    (stable : domain) (hstable : model.IsPerformativelyStable stable)
    {outerContraction budget radius : ℝ}
    (houter : sourceRGDFactor smoothness modulus sensitivity stepSize ≤ outerContraction)
    (houter_lt_one : outerContraction < 1)
    (hbudget : 0 ≤ budget) (hradius : 0 < radius)
    (herror_outer : stepSize * (smoothness : ℝ) * budget ≤
      (outerContraction - sourceRGDFactor smoothness modulus sensitivity stepSize) * radius)
    (herror_absorbed : stepSize * (smoothness : ℝ) * budget ≤
      (1 - sourceRGDFactor smoothness modulus sensitivity stepSize) * radius)
    (hWasserstein : ∀ round, ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos (hcount round) (sample round))
      (model.dataLaw (iterate round)) ≤ ENNReal.ofReal budget)
    (entryIteration : ℕ)
    (hentry : Real.log (dist (iterate 0) stable / radius) / (1 - outerContraction) ≤
      (entryIteration : ℝ)) :
    ∀ iteration, entryIteration ≤ iteration → dist (iterate iteration) stable ≤ radius := by
  have hfactor := DomainGradient.rgd_source_factor_bounds hsmoothness hmodulus
    hsensitivity hstepSize hstepSize_le hsensitivity_small
  have hnonneg : 0 ≤ sourceRGDFactor smoothness modulus sensitivity stepSize := hfactor.1.1
  have hpopulation := (rgd_converges_on model gradient hnonempty hclosed hconvex
    hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong stepSize
    hstepSize hstepSize_le hsensitivity_small (iterate 0)).1
  have hfixed : rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize stable = stable :=
    (rgd_fixedPoint_iff_stable_on model gradient hnonempty hclosed hconvex
      smoothness.coe_nonneg hmodulus.le hstrong hparameter stepSize hstepSize stable
      (hintegrable stable stable)).mpr hstable
  apply Optimization.affine_recurrence_enters_and_stays hnonneg houter
    herror_outer herror_absorbed
  · intro round
    have hperturb := dist_sampledUpdateOn_rgdUpdateOn_le_of_wassersteinOne
      model gradient hnonempty hclosed hconvex stepSize hstepSize.le smoothness
      (hcount round) (sample round) (iterate round) (fun first second => hdata first second _)
      (hintegrable _ _) hbudget
      (hWasserstein round)
    have hcontract : dist (rgdUpdateOn model gradient hnonempty hclosed hconvex
        stepSize (iterate round)) stable ≤
      sourceRGDFactor smoothness modulus sensitivity stepSize * dist (iterate round) stable := by
      simpa only [hfixed, sourceRGDFactor] using hpopulation (iterate round) stable
    calc
      dist (iterate (round + 1)) stable ≤
          dist (iterate (round + 1))
            (rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize (iterate round)) +
          dist (rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize (iterate round))
            stable := dist_triangle _ _ _
      _ ≤ stepSize * (smoothness : ℝ) * budget +
          sourceRGDFactor smoothness modulus sensitivity stepSize * dist (iterate round) stable := by
        rw [hempirical round]
        exact add_le_add hperturb hcontract
      _ = sourceRGDFactor smoothness modulus sensitivity stepSize * dist (iterate round) stable +
          stepSize * (smoothness : ℝ) * budget := add_comm _ _
  · exact pow_mul_le_of_log_div_one_sub_le (hnonneg.trans houter) houter_lt_one
      dist_nonneg hradius hentry

/-- Both the stable point and a finite entry time are obtained from the
source assumptions. A transport budget below half the contraction gap
controls every subsequent actual sample iterate. -/
theorem exists_stable_entry_for_sampled_rgd_on
    {domain : Set Parameter} (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hnonempty : domain.Nonempty)
    (hclosed : IsClosed domain) (hconvex : Convex ℝ domain) {smoothness : NNReal}
    (hsmoothness : 0 < (smoothness : ℝ))
    (hparameter : ∀ datum first second,
      ‖gradient datum first - gradient datum second‖ ≤
        (smoothness : ℝ) * ‖(first : Parameter) - (second : Parameter)‖)
    (hdata : ∀ first second parameter,
      ‖gradient first parameter - gradient second parameter‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure Data))
    {sensitivity modulus : ℝ} (hsensitivity : 0 ≤ sensitivity)
    (hsensitive : model.IsWassersteinSensitive sensitivity)
    (hmodulus : 0 < modulus)
    (hstrong : model.IsPointwiseGradientStronglyConvex gradient modulus)
    (stepSize : ℝ) (hstepSize : 0 < stepSize)
    (hstepSize_le : stepSize ≤ 2 / (modulus + (smoothness : ℝ)))
    (hsensitivity_small : sensitivity < modulus /
      ((modulus + (smoothness : ℝ)) * (1 + (3 / 2) * stepSize * (smoothness : ℝ))))
    (sampleCount : ℕ → ℕ) (hcount : ∀ round, 0 < sampleCount round)
    (sample : ∀ round, Fin (sampleCount round) → Data)
    (iterate : ℕ → domain)
    (hempirical : ∀ round, iterate (round + 1) =
      sampledUpdateOn gradient hnonempty hclosed hconvex stepSize
        (sample round) (iterate round))
    {budget radius : ℝ} (hbudget : 0 ≤ budget) (hradius : 0 < radius)
    (herror : stepSize * (smoothness : ℝ) * budget ≤
      ((1 - sourceRGDFactor smoothness modulus sensitivity stepSize) / 2) * radius)
    (hWasserstein : ∀ round, ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos (hcount round) (sample round))
      (model.dataLaw (iterate round)) ≤ ENNReal.ofReal budget) :
    ∃ stable : domain, model.IsPerformativelyStable stable ∧
      ∃ entryIteration : ℕ, ∀ iteration, entryIteration ≤ iteration →
        dist (iterate iteration) stable ≤ radius := by
  have hfactor := DomainGradient.rgd_source_factor_bounds hsmoothness hmodulus
    hsensitivity hstepSize hstepSize_le hsensitivity_small
  rcases (rgd_converges_on model gradient hnonempty hclosed hconvex hparameter hdata
    hintegrable hsensitivity hsensitive hmodulus hstrong stepSize hstepSize hstepSize_le
    hsensitivity_small (iterate 0)).2 with ⟨stable, hstable, _⟩
  let outer := (sourceRGDFactor smoothness modulus sensitivity stepSize + 1) / 2
  have hfactor_lt : sourceRGDFactor smoothness modulus sensitivity stepSize < 1 := hfactor.1.2
  have houter : sourceRGDFactor smoothness modulus sensitivity stepSize ≤ outer := by
    dsimp [outer]
    linarith
  have houter_lt : outer < 1 := by dsimp [outer]; linarith
  have herror_outer : stepSize * (smoothness : ℝ) * budget ≤
      (outer - sourceRGDFactor smoothness modulus sensitivity stepSize) * radius := by
    convert herror using 1; ring
  have herror_absorbed : stepSize * (smoothness : ℝ) * budget ≤
      (1 - sourceRGDFactor smoothness modulus sensitivity stepSize) * radius := by
    nlinarith
  let entry : ℕ := ⌈Real.log (dist (iterate 0) stable / radius) / (1 - outer)⌉₊
  refine ⟨stable, hstable, entry, ?_⟩
  exact sampled_rgd_enters_and_stays_on model gradient hnonempty hclosed hconvex
    hsmoothness hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong
    stepSize hstepSize hstepSize_le hsensitivity_small sampleCount hcount sample iterate
    hempirical stable hstable houter houter_lt hbudget hradius herror_outer herror_absorbed
    hWasserstein entry (Nat.le_ceil _)

end PZMH20PerformativePrediction.DomainRelative

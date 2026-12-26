import PZMH20PerformativePrediction.SourceDataSupportRGD
import PZMH20PerformativePrediction.SourceDataSupportEmpiricalGradient
import PZMH20PerformativePrediction.DomainEmpiricalRGDTrajectory

/-!
# Empirical RGD trajectories under source-support regularity

The sample update is the actual finite-average projected step. Population
contraction and its stable point follow from A1/A2 only on the union of induced
data supports. Observations in that union and their actual Wasserstein error
then give a common entry time without imposing regularity at unused data.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportEmpiricalRGDTrajectory

open AppliedModelingLib MeasureTheory ProbabilityTheory DomainRelative
open SourceDataSupportTransport SourceDataSupportExpectedRisk SourceDataSupportRGD
open SourceDataSupportEmpiricalGradient
open scoped InnerProductSpace ENNReal

variable {Parameter Data : Type*}
variable [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
variable [CompleteSpace Parameter] [FiniteDimensional ℝ Parameter]
variable [MeasurableSpace Data] [MetricSpace Data] [OpensMeasurableSpace Data]
variable [SecondCountableTopology Data]

/-- A genuine empirical-W₁ budget gives the source two-phase trajectory
bound for the actual sample-average projected update on the domain. The
population contraction is derived from on-domain A1/A2 and sensitivity. -/
theorem sampled_rgd_enters_and_stays
    {domain : Set Parameter} (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hnonempty : domain.Nonempty)
    (hclosed : IsClosed domain) (hconvex : Convex ℝ domain) {smoothness : NNReal}
    (hsmoothness : 0 < (smoothness : ℝ))
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second,
      ‖gradient datum first - gradient datum second‖ ≤
        (smoothness : ℝ) * ‖(first : Parameter) - (second : Parameter)‖)
    (hdata : ∀ first ∈ inducedDataSupport model.dataLaw,
      ∀ second ∈ inducedDataSupport model.dataLaw, ∀ parameter,
      ‖gradient first parameter - gradient second parameter‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure Data))
    {sensitivity modulus : ℝ} (hsensitivity : 0 ≤ sensitivity)
    (hsensitive : model.IsWassersteinSensitive sensitivity)
    (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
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
    (hsample : ∀ round index, sample round index ∈ inducedDataSupport model.dataLaw)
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
  have hpopulation := (source_rgd_converges model gradient hnonempty hclosed hconvex
    hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong stepSize
    hstepSize hstepSize_le hsensitivity_small (iterate 0)).1
  have hfixed : rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize stable = stable :=
    (source_rgd_fixedPoint_iff_stable model gradient hnonempty hclosed hconvex
      smoothness.coe_nonneg hmodulus.le hstrong hparameter stepSize hstepSize stable
      (hintegrable stable stable)).mpr hstable
  apply Optimization.affine_recurrence_enters_and_stays hnonneg houter
    herror_outer herror_absorbed
  · intro round
    have hperturb := dist_sampledUpdateOn_rgdUpdateOn_le_on_set
      model gradient hnonempty hclosed hconvex stepSize hstepSize.le smoothness
      (hcount round) (sample round) (iterate round) (hsample round)
      (ae_mem_inducedDataSupport model.dataLaw (iterate round))
      (fun first hfirst second hsecond => hdata first hfirst second hsecond _)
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
source assumptions before any sample trajectory is chosen. The explicit
transport budget controls every subsequent actual sample iterate. -/
theorem exists_stable_common_entry
    {domain : Set Parameter} (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hnonempty : domain.Nonempty)
    (hclosed : IsClosed domain) (hconvex : Convex ℝ domain) {smoothness : NNReal}
    (hsmoothness : 0 < (smoothness : ℝ))
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second,
      ‖gradient datum first - gradient datum second‖ ≤
        (smoothness : ℝ) * ‖(first : Parameter) - (second : Parameter)‖)
    (hdata : ∀ first ∈ inducedDataSupport model.dataLaw,
      ∀ second ∈ inducedDataSupport model.dataLaw, ∀ parameter,
      ‖gradient first parameter - gradient second parameter‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure Data))
    {sensitivity modulus : ℝ} (hsensitivity : 0 ≤ sensitivity)
    (hsensitive : model.IsWassersteinSensitive sensitivity)
    (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (stepSize : ℝ) (hstepSize : 0 < stepSize)
    (hstepSize_le : stepSize ≤ 2 / (modulus + (smoothness : ℝ)))
    (hsensitivity_small : sensitivity < modulus /
      ((modulus + (smoothness : ℝ)) * (1 + (3 / 2) * stepSize * (smoothness : ℝ))))
    (sampleCount : ℕ → ℕ) (hcount : ∀ round, 0 < sampleCount round)
    (initial : domain)
    {outerContraction budget radius : ℝ}
    (houter : sourceRGDFactor smoothness modulus sensitivity stepSize ≤ outerContraction)
    (houter_lt_one : outerContraction < 1)
    (hbudget : 0 ≤ budget) (hradius : 0 < radius)
    (herror_outer : stepSize * (smoothness : ℝ) * budget ≤
      (outerContraction - sourceRGDFactor smoothness modulus sensitivity stepSize) * radius)
    (herror_absorbed : stepSize * (smoothness : ℝ) * budget ≤
      (1 - sourceRGDFactor smoothness modulus sensitivity stepSize) * radius) :
    ∃ stable : domain, model.IsPerformativelyStable stable ∧
      (∀ other, model.IsPerformativelyStable other → other = stable) ∧
      ∃ entryIteration : ℕ,
        ∀ (sample : ∀ round, Fin (sampleCount round) → Data) (iterate : ℕ → domain),
        iterate 0 = initial →
        (∀ round, iterate (round + 1) = sampledUpdateOn gradient hnonempty hclosed hconvex
          stepSize (sample round) (iterate round)) →
        (∀ round index, sample round index ∈ inducedDataSupport model.dataLaw) →
        (∀ round, ProbabilityCoupling.wassersteinOne
          (empiricalSampleProbabilityMeasureOfPos (hcount round) (sample round))
          (model.dataLaw (iterate round)) ≤ ENNReal.ofReal budget) →
        ∀ iteration, entryIteration ≤ iteration → dist (iterate iteration) stable ≤ radius := by
  have hfactor := DomainGradient.rgd_source_factor_bounds hsmoothness hmodulus
    hsensitivity hstepSize hstepSize_le hsensitivity_small
  rcases (source_rgd_converges model gradient hnonempty hclosed hconvex hparameter hdata
    hintegrable hsensitivity hsensitive hmodulus hstrong stepSize hstepSize hstepSize_le
    hsensitivity_small initial).2 with ⟨stable, hstable, hunique, _⟩
  let entry : ℕ := ⌈Real.log (dist initial stable / radius) / (1 - outerContraction)⌉₊
  refine ⟨stable, hstable, hunique, entry, ?_⟩
  intro sample iterate hinitial hempirical hsample hWasserstein
  exact sampled_rgd_enters_and_stays model gradient hnonempty hclosed hconvex
    hsmoothness hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong
    stepSize hstepSize hstepSize_le hsensitivity_small sampleCount hcount sample iterate
    hempirical stable hstable houter houter_lt_one hbudget hradius herror_outer herror_absorbed
    hsample hWasserstein entry (by rw [hinitial]; exact Nat.le_ceil _)

end PZMH20PerformativePrediction.SourceDataSupportEmpiricalRGDTrajectory

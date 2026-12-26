import PZMH20PerformativePrediction.DomainEmpiricalRGDSampling
import PZMH20PerformativePrediction.A147NumericalCore

/-! # Numerical Budget -/

namespace PZMH20PerformativePrediction.A147NumericalBudget

/-- Existing strict source-RGD hypotheses supply a finite-cutoff transport
package whose displayed error fits the contraction margin. -/
theorem exists_source_rgd_transport_package_of_source_conditions
    (dimension : ℕ) (hdimension : 0 < dimension)
    {smoothness : NNReal} {modulus sensitivity stepSize tailBound radius : ℝ}
    (hsmoothness : 0 < (smoothness : ℝ)) (hmodulus : 0 < modulus)
    (hsensitivity : 0 ≤ sensitivity) (hstepSize : 0 < stepSize)
    (hstepSize_le : stepSize ≤ 2 / (modulus + (smoothness : ℝ)))
    (hsensitivity_small : sensitivity < modulus /
      ((modulus + (smoothness : ℝ)) * (1 + (3 / 2) * stepSize * (smoothness : ℝ))))
    (hradius : 0 < radius) :
    ∃ (cutoff : ℕ) (deviation headTolerance budget : ℝ),
      0 < deviation ∧ 0 < headTolerance ∧ 0 < budget ∧
        stepSize * (smoothness : ℝ) * budget ≤
          ((1 - DomainRelative.sourceRGDFactor smoothness modulus sensitivity stepSize) / 2) * radius ∧
        Real.sqrt dimension * deviation + (2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) + headTolerance ≤ budget := by
  have hfactor := DomainGradient.rgd_source_factor_bounds hsmoothness hmodulus hsensitivity
    hstepSize hstepSize_le hsensitivity_small
  exact A147NumericalCore.exists_transport_package dimension hdimension
    (DomainRelative.sourceRGDFactor smoothness modulus sensitivity stepSize) stepSize smoothness tailBound radius
    hfactor.1.2 hstepSize hsmoothness hradius

theorem exists_source_rgd_transport_package_with_scaled_deviation_of_source_conditions
    (dimension : ℕ) (hdimension : 0 < dimension) (eta : ℝ) (heta : 0 ≤ eta)
    {smoothness : NNReal} {modulus sensitivity stepSize tailBound radius : ℝ}
    (hsmoothness : 0 < (smoothness : ℝ)) (hmodulus : 0 < modulus)
    (hsensitivity : 0 ≤ sensitivity) (hstepSize : 0 < stepSize)
    (hstepSize_le : stepSize ≤ 2 / (modulus + (smoothness : ℝ)))
    (hsensitivity_small : sensitivity < modulus /
      ((modulus + (smoothness : ℝ)) * (1 + (3 / 2) * stepSize * (smoothness : ℝ))))
    (hradius : 0 < radius) :
    ∃ (cutoff : ℕ) (deviation scaledDeviation headTolerance budget : ℝ),
      0 < deviation ∧ deviation ≤ 1 ∧
        scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) ∧
        0 < scaledDeviation ∧ scaledDeviation ≤ 1 ∧
        0 < headTolerance ∧ 0 < budget ∧
        stepSize * (smoothness : ℝ) * budget ≤
          ((1 - DomainRelative.sourceRGDFactor smoothness modulus sensitivity stepSize) / 2) * radius ∧
        Real.sqrt dimension * deviation + (2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) + headTolerance ≤ budget := by
  have hfactor := DomainGradient.rgd_source_factor_bounds hsmoothness hmodulus hsensitivity
    hstepSize hstepSize_le hsensitivity_small
  exact A147NumericalCore.exists_transport_package_with_scaled_deviation
    dimension hdimension eta heta
    (DomainRelative.sourceRGDFactor smoothness modulus sensitivity stepSize)
    stepSize smoothness tailBound radius hfactor.1.2 hstepSize hsmoothness hradius

end PZMH20PerformativePrediction.A147NumericalBudget

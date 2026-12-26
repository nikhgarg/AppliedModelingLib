import PZMH20PerformativePrediction.A147NumericalBudget
import PZMH20PerformativePrediction.A147AllDimensionalCappedSourceSupport

/-! # All Dimensional Capped Numerical -/

namespace PZMH20PerformativePrediction.A147AllDimensionalCappedNumerical

open AppliedModelingLib MeasureTheory ProbabilityTheory
open SourceDataSupportTransport SourceDataSupportExpectedRisk
open SourceAllDimensionalCappedSampling
open scoped InnerProductSpace ENNReal

variable {Parameter : Type*} [NormedAddCommGroup Parameter]
    [InnerProductSpace ℝ Parameter] [CompleteSpace Parameter]
    [FiniteDimensional ℝ Parameter] [MeasurableSpace Parameter]

/-- Strict source-RGD conditions choose the numerical witnesses before
adaptive deployment, and the canonical all-dimensional capped schedule removes
the caller-facing numerical and small-deviation gate premises. -/
theorem exists_stable_entry_high_probability_all_dimensional_capped_numerical_budget
    (dimension : ℕ) (alpha gamma momentBound : ℝ)
    {domain : Set Parameter}
    (model : MeasurePerformativeModelOn Parameter (EuclideanSpace ℝ (Fin dimension)) domain)
    (sampling : MeasurePerformativeSamplingKernel (DomainRelative.domainSamplingModel model))
    (gradient : EuclideanSpace ℝ (Fin dimension) → domain → Parameter)
    (hnonempty : domain.Nonempty) (hclosed : IsClosed domain) (hconvex : Convex ℝ domain)
    {smoothness : NNReal} (hsmoothness : 0 < (smoothness : ℝ))
    (hparameter : ∀ datum ∈ SourceDataSupportTransport.inducedDataSupport model.dataLaw,
      ∀ first second,
      ‖gradient datum first - gradient datum second‖ ≤
        (smoothness : ℝ) * ‖(first : Parameter) - (second : Parameter)‖)
    (hdata : ∀ first ∈ SourceDataSupportTransport.inducedDataSupport model.dataLaw,
      ∀ second ∈ SourceDataSupportTransport.inducedDataSupport model.dataLaw, ∀ parameter,
      ‖gradient first parameter - gradient second parameter‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure _))
    {sensitivity modulus stepSize eta tailBound p radius : ℝ}
    (hsensitivity : 0 ≤ sensitivity) (hsensitive : model.IsWassersteinSensitive sensitivity)
    (hmodulus : 0 < modulus)
    (hstrong : SourceDataSupportExpectedRisk.IsSourceGradientStronglyConvex model gradient modulus)
    (hstepSize : 0 < stepSize)
    (hstepSize_le : stepSize ≤ 2 / (modulus + (smoothness : ℝ)))
    (hsensitivity_small : sensitivity < modulus /
      ((modulus + (smoothness : ℝ)) * (1 + (3 / 2) * stepSize * (smoothness : ℝ))))
    (hdimension : 0 < dimension) (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma) (halpha_gap : 1 + eta < alpha)
    (htail_pos : 0 < tailBound)
    (htail_eq : tailBound = (Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound)
    (hp : 0 < p) (hradius : 0 < radius) :
    ∃ (cutoff : ℕ) (deviation scaledDeviation headTolerance budget : ℝ),
      0 < deviation ∧ deviation ≤ 1 ∧
      scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) ∧
      0 < scaledDeviation ∧ scaledDeviation ≤ 1 ∧
      0 < headTolerance ∧ 0 < budget ∧
      stepSize * (smoothness : ℝ) * budget ≤
        ((1 - DomainRelative.sourceRGDFactor smoothness modulus sensitivity stepSize) / 2) * radius ∧
      Real.sqrt dimension * deviation + (2 * Real.sqrt dimension) *
        ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) + headTolerance ≤ budget ∧
      let countSchedule := theorem310CappedCount
        dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance
      ∀
      (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin (countSchedule t))
        (EuclideanSpace ℝ (Fin dimension)) round → domain)
      (hmeasurable : ∀ round, Measurable (deployed round))
      (hupdate : ∀ round history batch,
        deployed (round + 1) (heterogeneousBatchTraceSnoc history batch) =
          DomainRelative.sampledUpdateOn gradient hnonempty hclosed hconvex stepSize batch
            (deployed round history))
      (hmoment : ∀ round history, Probability.HasBoundedExponentialRadialMoment
        (model.dataLaw (deployed round history)) alpha gamma momentBound)
      (hevent : ∀ round, MeasurableSet
        (heterogeneousBatchTraceBadEventPair (fun t => Fin (countSchedule t))
          (pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent
            dimension cutoff eta
            (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound
              scaledDeviation)
            (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p) countSchedule
            (measurePerformativeDeployedLaw (DomainRelative.domainSamplingModel model)
              (fun t => Fin (countSchedule t)) deployed)) round)),
        ∃ stable : domain, model.IsPerformativelyStable stable ∧
          (∀ other, model.IsPerformativelyStable other → other = stable) ∧
          ∀ entry : ℕ,
            Real.log (dist (deployed 0 (fun round => Fin.elim0 round)) stable / radius) /
              (1 - (DomainRelative.sourceRGDFactor smoothness modulus sensitivity stepSize + 1) / 2) ≤
                (entry : ℝ) →
            1 - p ≤
            (measurePerformativeHeterogeneousBatchTraceInfiniteLaw
              (DomainRelative.domainSamplingModel model) sampling countSchedule deployed hmeasurable).real
              {trace | ∀ round, entry ≤ round →
                dist (deployed round (heterogeneousBatchTraceOfInfiniteTrace round trace)) stable ≤
                  radius} := by
  obtain ⟨cutoff, deviation, scaledDeviation, headTolerance, budget, hdeviation,
    hdeviation_le_one, hscaled, hscaled_pos, hscaled_le_one, hhead, hbudget, herror,
    htransport⟩ :=
    A147NumericalBudget.exists_source_rgd_transport_package_with_scaled_deviation_of_source_conditions
      dimension hdimension eta heta_pos.le (tailBound := tailBound) hsmoothness hmodulus
      hsensitivity hstepSize hstepSize_le hsensitivity_small hradius
  have hfactor := DomainGradient.rgd_source_factor_bounds hsmoothness hmodulus hsensitivity
    hstepSize hstepSize_le hsensitivity_small
  let factor := DomainRelative.sourceRGDFactor smoothness modulus sensitivity stepSize
  let outer := (factor + 1) / 2
  have hnonneg : 0 ≤ factor := hfactor.1.1
  have hfactor_lt : factor < 1 := hfactor.1.2
  have houter : factor ≤ outer := by
    dsimp [outer]
    linarith
  have houter_lt : outer < 1 := by
    dsimp [outer]
    linarith
  have herror_outer : stepSize * (smoothness : ℝ) * budget ≤ (outer - factor) * radius := by
    convert herror using 1 <;> dsimp [outer, factor] <;> ring
  have herror_absorbed : stepSize * (smoothness : ℝ) * budget ≤ (1 - factor) * radius := by
    change _ ≤ ((1 - factor) / 2) * radius at herror
    nlinarith
  refine ⟨cutoff, deviation, scaledDeviation, headTolerance, budget, hdeviation,
    hdeviation_le_one, hscaled, hscaled_pos, hscaled_le_one, hhead, hbudget, herror,
    htransport, ?_⟩
  dsimp only
  intro deployed hmeasurable hupdate hmoment hevent
  have htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      Probability.HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        Probability.fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound := by
    intro law hmomentLaw
    rw [htail_eq]
    exact Probability.fifthOrderExponentialRadialTailConstant_le_of_boundedExponentialRadialMoment
      law hgamma_pos.le hmomentLaw
  exact PZMH20PerformativePrediction.A147AllDimensionalCappedSourceSupport.exists_stable_entry_high_probability_all_dimensional_capped_schedule
    dimension cutoff hdimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap hscaled
    hscaled_pos hscaled_le_one htail_pos htailEnvelope p headTolerance hp hhead htail_eq model
    sampling gradient hnonempty hclosed hconvex hsmoothness hparameter hdata hintegrable hsensitivity
    hsensitive hmodulus hstrong stepSize hstepSize hstepSize_le hsensitivity_small deployed hmeasurable
    hupdate hbudget.le hradius houter houter_lt herror_outer herror_absorbed htransport hmoment hevent

end PZMH20PerformativePrediction.A147AllDimensionalCappedNumerical

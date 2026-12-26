import PZMH20PerformativePrediction.SourceDataSupportRERMConvergence
import PZMH20PerformativePrediction.SourceDataSupportEmpiricalRGDSampling

/-!
# Empirical retraining on the actual adaptive sampling law

The selected-shell concentration bound and a derived measurable probability-one
support event apply to the same conditionally iid infinite batch trace. Exact
population retraining supplies the unique stable point. Actual empirical
minimization and supported loss-increment transport yield one entry time fixed
before sampling, without population-gradient integrability or off-support
regularity. The capped supercritical schedule and its numerical and moment
hypotheses remain explicit.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportRERMSampling

open AppliedModelingLib MeasureTheory ProbabilityTheory DomainRelative
open SourceDataSupportTransport SourceDataSupportExpectedRisk
open SourceDataSupportRERMConvergence SourceDataSupportRRM SourceAdaptiveDataSupport
open scoped InnerProductSpace ENNReal

variable {Parameter : Type*} [NormedAddCommGroup Parameter]
    [InnerProductSpace ℝ Parameter] [CompleteSpace Parameter]
    [FiniteDimensional ℝ Parameter] [MeasurableSpace Parameter]

/-- The capped supercritical schedule yields a common high-probability entry
and retention bound for the actual domain-valued empirical RRM trajectory.
The selected-shell measurability, uniform moments and numerical error budgets
are explicit; population stability and contraction are derived from the
source smoothness, convexity and sensitivity assumptions. -/
theorem exists_stable_entry_high_probability_supercritical_schedule
    (dimension cutoff : ℕ) (hdimension : 2 < dimension)
    {eta alpha gamma momentBound deviation scaledDeviation tailBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma) (halpha_gap : 1 + eta < alpha)
    (hscaled : scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)))
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (htailBound_pos : 0 < tailBound)
    (htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      Probability.HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        Probability.fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (p headTolerance : ℝ) (hp : 0 < p) (hheadTolerance : 0 < headTolerance)
    (htailBound_moment : tailBound = (Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound)
    {domain : Set Parameter}
    (model : MeasurePerformativeModelOn Parameter (EuclideanSpace ℝ (Fin dimension)) domain)
    (sampling : MeasurePerformativeSamplingKernel (domainSamplingModel model))
    (gradient : EuclideanSpace ℝ (Fin dimension) → domain → Parameter)
    (hclosed : IsClosed domain) (hconvex : Convex ℝ domain)
    {smoothness : NNReal} (hsmoothness : 0 < (smoothness : ℝ))
    (_hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second,
      ‖gradient datum first - gradient datum second‖ ≤
        (smoothness : ℝ) * ‖(first : Parameter) - (second : Parameter)‖)
    (hdata : ∀ first ∈ inducedDataSupport model.dataLaw,
      ∀ second ∈ inducedDataSupport model.dataLaw, ∀ parameter,
      ‖gradient first parameter - gradient second parameter‖ ≤
        (smoothness : ℝ) * dist first second)
    {sensitivity modulus : ℝ} (hsensitivity : 0 ≤ sensitivity)
    (hsensitive : model.IsWassersteinSensitive sensitivity) (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hsensitivity_small : sensitivity < modulus/(2*(smoothness : ℝ)))
    (populationUpdate : domain → domain)
    (hpopulation : ∀ parameter candidate,
      model.decoupledPerformativeRisk parameter (populationUpdate parameter) ≤
        model.decoupledPerformativeRisk parameter candidate)
    (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin ((pOneFournierGuillinTheorem310SupercriticalCappedConcreteCountSchedule
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance) t))
      (EuclideanSpace ℝ (Fin dimension)) round → domain)
    (hmeasurable : ∀ round, Measurable (deployed round))
    (hupdate : ∀ round history batch candidate,
      (∑ index, model.loss (batch index)
        (deployed (round+1) (heterogeneousBatchTraceSnoc history batch))) ≤
          ∑ index, model.loss (batch index) candidate)
    {budget radius : ℝ} (hbudget : 0 ≤ budget) (hradius : 0 < radius)
    (herror_budget : budget ≤ sensitivity*radius)
    (htransport_budget : Real.sqrt dimension * deviation + (2 * Real.sqrt dimension) *
      ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) + headTolerance ≤ budget)
    (hmoment : ∀ round history, Probability.HasBoundedExponentialRadialMoment
      (model.dataLaw (deployed round history)) alpha gamma momentBound)
    (hevent : ∀ round, MeasurableSet
      (heterogeneousBatchTraceBadEventPair (fun t => Fin ((pOneFournierGuillinTheorem310SupercriticalCappedConcreteCountSchedule
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance) t))
        (pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent dimension cutoff
          eta (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound scaledDeviation) (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p) (pOneFournierGuillinTheorem310SupercriticalCappedConcreteCountSchedule
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance)
          (measurePerformativeDeployedLaw (domainSamplingModel model)
            (fun t => Fin ((pOneFournierGuillinTheorem310SupercriticalCappedConcreteCountSchedule
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance) t)) deployed)) round)) :
    ∃ stable : domain, model.IsPerformativelyStable stable ∧
      (∀ other, model.IsPerformativelyStable other → other = stable) ∧
      ∃ entry : ℕ, 1 - p ≤
        (measurePerformativeHeterogeneousBatchTraceInfiniteLaw (domainSamplingModel model)
          sampling (pOneFournierGuillinTheorem310SupercriticalCappedConcreteCountSchedule
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance) deployed hmeasurable).real
          {trace | ∀ round, entry ≤ round →
            dist (deployed round (heterogeneousBatchTraceOfInfiniteTrace round trace)) stable ≤
              radius} := by
  classical
  let count := pOneFournierGuillinTheorem310SupercriticalCappedConcreteCountSchedule
    dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance
  let confidence := pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p
  let capped := pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma
    momentBound scaledDeviation
  have hcount : ∀ round, 0 < count round :=
    pOneFournierGuillinTheorem310SupercriticalCappedConcreteCountSchedule_pos
      dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance
  let law := measurePerformativeDeployedLaw (domainSamplingModel model)
    (fun round => Fin (count round)) deployed
  let bad := pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent
    dimension cutoff eta capped confidence count law
  let traceLaw := measurePerformativeHeterogeneousBatchTraceInfiniteLaw
    (domainSamplingModel model) sampling count deployed hmeasurable
  let empty : HeterogeneousBatchTrace (fun round => Fin (count round))
    (EuclideanSpace ℝ (Fin dimension)) 0 := fun round => Fin.elim0 round
  let initial := deployed 0 empty
  have hfactorHalf :=
    AppliedModelingLib.Optimization.contraction_ratio_nonneg_lt_half_of_lt_modulus_div_two_smoothness
      hsensitivity hsmoothness hmodulus hsensitivity_small
  obtain ⟨stable,hstable,hunique,_hconverges,_hgeometric,_hlogarithmic⟩ :=
    source_rrm_converges model gradient hclosed hconvex smoothness hmodulus hsensitivity
      hstrong hdata hsensitive populationUpdate hpopulation (by linarith [hfactorHalf.2]) initial
  obtain ⟨entry,hentry⟩ := exists_nat_ge
    (Real.log (dist (initial : Parameter) (stable : Parameter)/radius)/
      (1-2*(sensitivity*(smoothness : ℝ)/modulus)))
  refine ⟨stable, hstable, hunique, entry, ?_⟩
  change 1 - p ≤ traceLaw.real _
  letI : IsProbabilityMeasure traceLaw := by
    dsimp only [traceLaw, measurePerformativeHeterogeneousBatchTraceInfiniteLaw]
    infer_instance
  obtain ⟨supportEvent, hsupportMeas, hsupportOne, hsupport⟩ :=
    exists_measurable_full_support_trace_subset (domainSamplingModel model) sampling count
      deployed hmeasurable
  have hsupportAE : ∀ᵐ trace ∂traceLaw, trace ∈ supportEvent :=
    (mem_ae_iff_prob_eq_one hsupportMeas).mpr hsupportOne
  have hsupportNull : traceLaw supportEventᶜ = 0 := by
    simpa only [ae_iff] using hsupportAE
  let badUnion := ⋃ round, adaptiveFreshHeterogeneousInfiniteTraceBadEvent
    (fun t => Fin (count t)) bad round
  have hbadMeas : MeasurableSet badUnion := MeasurableSet.iUnion (fun round =>
    measurableSet_adaptiveFreshHeterogeneousInfiniteTraceBadEvent_of_pair
      (fun t => Fin (count t)) bad round (hevent round))
  have hbadBound : traceLaw.real badUnion ≤ p :=
    measureReal_pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent_le_supercriticalCappedConcreteSchedule
      dimension cutoff hdimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
      hscaled_pos hscaled_le_one htailBound_pos htailEnvelope p headTolerance hp
      (domainSamplingModel model) sampling deployed hmeasurable hmoment hevent
  apply one_sub_le_measureReal_of_measureReal_bad_le traceLaw
    (bad := badUnion ∪ supportEventᶜ)
  · exact hbadMeas.union hsupportMeas.compl
  · calc
      traceLaw.real (badUnion ∪ supportEventᶜ) ≤
          traceLaw.real badUnion + traceLaw.real supportEventᶜ := measureReal_union_le _ _
      _ ≤ p := by simpa only [measureReal_def, hsupportNull, ENNReal.toReal_zero, add_zero]
          using hbadBound
  · intro trace hgoodAll
    have hgood : trace ∉ badUnion := fun h => hgoodAll (Or.inl h)
    have hsupported : trace ∈ supportEvent := by
      by_contra h
      exact hgoodAll (Or.inr h)
    let iterate := fun round => deployed round (heterogeneousBatchTraceOfInfiniteTrace round trace)
    have hzero : iterate 0 = initial := by
      apply congrArg (deployed 0)
      funext round
      exact Fin.elim0 round
    have hempirical : ∀ round, ∀ candidate : domain,
        (count round : ℝ)⁻¹ * ∑ index, model.loss (trace (round+1) index) (iterate (round+1)) ≤
          (count round : ℝ)⁻¹ * ∑ index, model.loss (trace (round+1) index) candidate := by
      intro round candidate
      have hmin := hupdate round (heterogeneousBatchTraceOfInfiniteTrace round trace)
        (trace (round+1)) candidate
      rw [← heterogeneousBatchTraceOfInfiniteTrace_succ] at hmin
      exact mul_le_mul_of_nonneg_left hmin (by positivity)
    have halpha : 1 ≤ alpha := by linarith
    have hcapped : 0 ≤ capped :=
      Probability.pOneFournierGuillinCappedDeviation_nonneg
        (Probability.pOneFournierGuillinUniformAllShellMassGateScale
          dimension eta alpha gamma momentBound) hscaled_pos.le
    have hWasserstein : ∀ round, ProbabilityCoupling.wassersteinOne
        (empiricalSampleProbabilityMeasureOfPos (hcount round) (trace (round + 1)))
        (model.dataLaw (iterate round)) ≤ ENNReal.ofReal budget := by
      intro round
      have hnot : ¬ bad round (heterogeneousBatchTraceOfInfiniteTrace round trace)
          (trace (round + 1)) := by
        intro hbad
        exact hgood (Set.mem_iUnion.mpr ⟨round, hbad⟩)
      have hhead := selectedShellGeometricCompactHeadBudget_le_supercriticalCappedConcreteSchedule
        dimension cutoff hdimension (eta := eta) (scaledDeviation := scaledDeviation)
        (tailBound := tailBound) (p := p) (headTolerance := headTolerance) halpha hgamma_pos
        (model.dataLaw (iterate round)) (hmoment round _) round
      have hcertificate :=
        empiricalWassersteinOne_le_of_not_pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificate
          dimension cutoff eta alpha gamma momentBound capped confidence count hcount law
          round _ _ (by omega) (Math.expConfidenceForHalfBudget_nonneg _) heta_pos hcapped
          halpha hgamma_pos (hmoment round _).hasExponentialRadialMoment hhead hnot
      exact hcertificate.trans
        (pOneFournierGuillinAdaptiveEuclideanWassersteinOneThreshold_le_supercriticalCappedConcreteSchedule
          dimension cutoff hdimension hscaled hscaled_pos hgamma_pos htailBound_moment
          htailEnvelope hheadTolerance htransport_budget law hmoment round _)
    have hentryTrace : Real.log (dist (iterate 0 : Parameter) (stable : Parameter)/radius)/
        (1-2*(sensitivity*(smoothness : ℝ)/modulus)) ≤ (entry : ℝ) := by
      rw [hzero]
      exact hentry
    apply source_rerm_enters_and_stays model gradient hconvex smoothness hsmoothness
      hmodulus hsensitivity hsensitivity_small hradius hstrong hdata hsensitive count hcount
      (fun round => trace (round+1)) iterate stable hstable hempirical
      (hsupport trace hsupported) ?_ entry hentryTrace
    intro round
    exact (hWasserstein round).trans (ENNReal.ofReal_le_ofReal herror_budget)

end PZMH20PerformativePrediction.SourceDataSupportRERMSampling

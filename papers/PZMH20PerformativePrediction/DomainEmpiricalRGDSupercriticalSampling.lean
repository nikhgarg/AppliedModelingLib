import PZMH20PerformativePrediction.DomainEmpiricalRGDSampling

/-!
# Supercritical conditional-iid sampled gradient descent on the parameter domain

The capped Fournier--Guillin selected-shell certificate controls the actual
adaptive batch trace on the feasible parameter subtype. Its complement gives
the empirical Wasserstein bound used by the domain projected-gradient update.
The stable population point and a common entry time are fixed before sampling;
no law or derivative outside the parameter domain is required.
-/

namespace PZMH20PerformativePrediction.DomainRelative

open AppliedModelingLib MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

variable {Parameter : Type*} [NormedAddCommGroup Parameter]
    [InnerProductSpace ℝ Parameter] [CompleteSpace Parameter]
    [FiniteDimensional ℝ Parameter] [MeasurableSpace Parameter]

/-- The capped supercritical schedule yields a common high-probability entry
and retention bound for the actual domain-valued sampled RGD trajectory.
The selected-shell measurability, uniform moments and numerical error budgets
are explicit; population stability and contraction are derived from the
source smoothness, convexity and sensitivity assumptions. -/
theorem exists_stable_entry_high_probability_sampled_rgd_on_supercritical_schedule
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
    (hnonempty : domain.Nonempty) (hclosed : IsClosed domain) (hconvex : Convex ℝ domain)
    {smoothness : NNReal} (hsmoothness : 0 < (smoothness : ℝ))
    (hparameter : ∀ datum first second,
      ‖gradient datum first - gradient datum second‖ ≤
        (smoothness : ℝ) * ‖(first : Parameter) - (second : Parameter)‖)
    (hdata : ∀ first second parameter,
      ‖gradient first parameter - gradient second parameter‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure _))
    {sensitivity modulus : ℝ} (hsensitivity : 0 ≤ sensitivity)
    (hsensitive : model.IsWassersteinSensitive sensitivity) (hmodulus : 0 < modulus)
    (hstrong : model.IsPointwiseGradientStronglyConvex gradient modulus)
    (stepSize : ℝ) (hstepSize : 0 < stepSize)
    (hstepSize_le : stepSize ≤ 2 / (modulus + (smoothness : ℝ)))
    (hsensitivity_small : sensitivity < modulus /
      ((modulus + (smoothness : ℝ)) * (1 + (3 / 2) * stepSize * (smoothness : ℝ))))
    (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin ((pOneFournierGuillinTheorem310SupercriticalCappedConcreteCountSchedule
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance) t))
      (EuclideanSpace ℝ (Fin dimension)) round → domain)
    (hmeasurable : ∀ round, Measurable (deployed round))
    (hupdate : ∀ round history batch,
      deployed (round + 1) (heterogeneousBatchTraceSnoc history batch) =
        sampledUpdateOn gradient hnonempty hclosed hconvex stepSize batch (deployed round history))
    {budget radius outer : ℝ} (hbudget : 0 ≤ budget) (hradius : 0 < radius)
    (houter : sourceRGDFactor smoothness modulus sensitivity stepSize ≤ outer)
    (houter_lt : outer < 1)
    (herror_outer : stepSize * (smoothness : ℝ) * budget ≤
      (outer - sourceRGDFactor smoothness modulus sensitivity stepSize) * radius)
    (herror_absorbed : stepSize * (smoothness : ℝ) * budget ≤
      (1 - sourceRGDFactor smoothness modulus sensitivity stepSize) * radius)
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
  obtain ⟨stable, hstable, hunique, _⟩ := (rgd_converges_on model gradient hnonempty hclosed
    hconvex hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong stepSize
      hstepSize hstepSize_le hsensitivity_small initial).2
  let entry : ℕ := ⌈Real.log (dist initial stable / radius) / (1 - outer)⌉₊
  refine ⟨stable, hstable, hunique, entry, ?_⟩
  change 1 - p ≤ traceLaw.real _
  letI : IsProbabilityMeasure traceLaw := by
    dsimp only [traceLaw, measurePerformativeHeterogeneousBatchTraceInfiniteLaw]
    infer_instance
  apply one_sub_le_measureReal_of_measureReal_bad_le traceLaw
    (bad := ⋃ round, adaptiveFreshHeterogeneousInfiniteTraceBadEvent
      (fun t => Fin (count t)) bad round)
  · exact MeasurableSet.iUnion (fun round =>
      measurableSet_adaptiveFreshHeterogeneousInfiniteTraceBadEvent_of_pair
        (fun t => Fin (count t)) bad round (hevent round))
  · exact measureReal_pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent_le_supercriticalCappedConcreteSchedule
      dimension cutoff hdimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
      hscaled_pos hscaled_le_one htailBound_pos htailEnvelope p headTolerance hp
      (domainSamplingModel model) sampling deployed hmeasurable hmoment hevent
  · intro trace hgood
    let iterate := fun round => deployed round (heterogeneousBatchTraceOfInfiniteTrace round trace)
    have hzero : iterate 0 = initial := by
      apply congrArg (deployed 0)
      funext round
      exact Fin.elim0 round
    have hempirical : ∀ round, iterate (round + 1) = sampledUpdateOn gradient hnonempty
        hclosed hconvex stepSize (trace (round + 1)) (iterate round) := by
      intro round
      dsimp only [iterate]
      rw [heterogeneousBatchTraceOfInfiniteTrace_succ]
      exact hupdate round _ _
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
    exact sampled_rgd_enters_and_stays_on model gradient hnonempty hclosed hconvex hsmoothness
      hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong stepSize hstepSize
      hstepSize_le hsensitivity_small count hcount (fun round => trace (round + 1))
      iterate hempirical stable hstable houter houter_lt hbudget hradius herror_outer
      herror_absorbed hWasserstein entry (by rw [hzero]; exact Nat.le_ceil _)

end PZMH20PerformativePrediction.DomainRelative

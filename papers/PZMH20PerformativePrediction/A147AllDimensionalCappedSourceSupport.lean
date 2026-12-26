import PZMH20PerformativePrediction.SourceDataSupportEmpiricalRGDTrajectory
import PZMH20PerformativePrediction.SourceDataSupportRERMAllDimensionalSampling

/-! # All Dimensional Capped Source Support -/

namespace PZMH20PerformativePrediction.A147AllDimensionalCappedSourceSupport

open AppliedModelingLib MeasureTheory ProbabilityTheory DomainRelative
open SourceDataSupportTransport SourceDataSupportExpectedRisk
open SourceDataSupportEmpiricalRGDTrajectory SourceAdaptiveDataSupport
open SourceAllDimensionalCappedSampling
open scoped InnerProductSpace ENNReal

variable {Parameter : Type*} [NormedAddCommGroup Parameter]
    [InnerProductSpace ℝ Parameter] [CompleteSpace Parameter]
    [FiniteDimensional ℝ Parameter] [MeasurableSpace Parameter]

/-- For each fixed adaptive deployment, the canonical all-dimensional capped
schedule yields a common high-probability entry and retention bound across its
sampled source-support RGD realizations. The moment cap, count, and numerical
budget are parameters of this bridge. -/
theorem exists_stable_entry_high_probability_all_dimensional_capped_schedule
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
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
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second,
      ‖gradient datum first - gradient datum second‖ ≤
        (smoothness : ℝ) * ‖(first : Parameter) - (second : Parameter)‖)
    (hdata : ∀ first ∈ inducedDataSupport model.dataLaw,
      ∀ second ∈ inducedDataSupport model.dataLaw, ∀ parameter,
      ‖gradient first parameter - gradient second parameter‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure _))
    {sensitivity modulus : ℝ} (hsensitivity : 0 ≤ sensitivity)
    (hsensitive : model.IsWassersteinSensitive sensitivity) (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (stepSize : ℝ) (hstepSize : 0 < stepSize)
    (hstepSize_le : stepSize ≤ 2 / (modulus + (smoothness : ℝ)))
    (hsensitivity_small : sensitivity < modulus /
      ((modulus + (smoothness : ℝ)) * (1 + (3 / 2) * stepSize * (smoothness : ℝ))))
    (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin ((theorem310CappedCount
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
      (heterogeneousBatchTraceBadEventPair
        (fun t => Fin ((theorem310CappedCount dimension cutoff eta alpha gamma momentBound
          tailBound scaledDeviation p headTolerance) t))
        (pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent dimension cutoff
          eta (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound
            scaledDeviation)
          (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p)
          (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
            scaledDeviation p headTolerance)
          (measurePerformativeDeployedLaw (domainSamplingModel model)
            (fun t => Fin ((theorem310CappedCount dimension cutoff eta alpha gamma momentBound
              tailBound scaledDeviation p headTolerance) t)) deployed)) round)) :
    ∃ stable : domain, model.IsPerformativelyStable stable ∧
      (∀ other, model.IsPerformativelyStable other → other = stable) ∧
      ∀ entry : ℕ,
        Real.log (dist (deployed 0 (fun round => Fin.elim0 round)) stable / radius) /
          (1 - outer) ≤ (entry : ℝ) →
        1 - p ≤
        (measurePerformativeHeterogeneousBatchTraceInfiniteLaw (domainSamplingModel model)
          sampling (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
            scaledDeviation p headTolerance) deployed hmeasurable).real
          {trace | ∀ round, entry ≤ round →
            dist (deployed round (heterogeneousBatchTraceOfInfiniteTrace round trace)) stable ≤
              radius} := by
  classical
  let count := theorem310CappedCount
    dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance
  let confidence := pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p
  let capped := pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma
    momentBound scaledDeviation
  have hcount : ∀ round, 0 < count round :=
    theorem310CappedCount_pos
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
  obtain ⟨stable, hstable, hunique, _, _⟩ :=
    exists_stable_common_entry model gradient hnonempty hclosed hconvex hsmoothness
      hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong stepSize hstepSize
      hstepSize_le hsensitivity_small count hcount initial houter houter_lt hbudget hradius
      herror_outer herror_absorbed
  refine ⟨stable, hstable, hunique, ?_⟩
  intro entry hentry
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
    SourceDataSupportRERMAllDimensionalSampling.all_round_bad_event_le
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
      have hhead := Probability.selectedShellGeometricCompactHeadBudget_le_headSchedule_byDimension_of_boundedMoment
        dimension cutoff (count round) hdimension (model.dataLaw (iterate round))
        (confidence := confidence round) (hcount round)
        (Math.expConfidenceForHalfBudget_nonneg _) halpha hgamma_pos (hmoment round _)
      have hcertificate :=
        empiricalWassersteinOne_le_of_not_pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificate
          dimension cutoff eta alpha gamma momentBound capped confidence count hcount law
          round _ _ (by omega) (Math.expConfidenceForHalfBudget_nonneg _) heta_pos hcapped
          halpha hgamma_pos (hmoment round _).hasExponentialRadialMoment hhead hnot
      have hcap_le : capped ≤ deviation := by
        simpa [capped, pOneFournierGuillinTheorem310CappedDeviation] using
          (Probability.pOneFournierGuillinCappedDeviation_le
            (Probability.pOneFournierGuillinUniformAllShellMassGateScale
              dimension eta alpha gamma momentBound) hscaled)
      have hcappedBudget : Real.sqrt dimension * capped + (2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) + headTolerance ≤ budget := by
        calc
          _ ≤ Real.sqrt dimension * deviation + (2 * Real.sqrt dimension) *
              ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) + headTolerance := by gcongr
          _ ≤ budget := htransport_budget
      have hthreshold :=
        pOneFournierGuillinAdaptiveEuclideanWassersteinOneThreshold_le_allDimensionalConcreteSchedule
          dimension cutoff hdimension hcapped hgamma_pos htailBound_moment
          htailEnvelope hheadTolerance hcappedBudget law hmoment round
          (heterogeneousBatchTraceOfInfiniteTrace round trace)
      exact hcertificate.trans hthreshold
    apply sampled_rgd_enters_and_stays model gradient hnonempty hclosed hconvex
      hsmoothness hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong
      stepSize hstepSize hstepSize_le hsensitivity_small count hcount
      (fun round => trace (round + 1)) iterate hempirical stable hstable
      houter houter_lt hbudget hradius herror_outer herror_absorbed
      (hsupport trace hsupported) hWasserstein entry
    simpa only [hzero, initial, empty] using hentry

end PZMH20PerformativePrediction.A147AllDimensionalCappedSourceSupport

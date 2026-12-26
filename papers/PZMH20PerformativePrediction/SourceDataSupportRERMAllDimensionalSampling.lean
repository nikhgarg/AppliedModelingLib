import PZMH20PerformativePrediction.SourceAllDimensionalCappedSampling

/-!
# Supported empirical retraining in every positive Euclidean dimension

A proved law-independent moment gate and capped tolerance supply unconditional
selected-shell concentration. The actual conditionally iid trace and its
probability-one data-support event then yield a common entry and retention
bound for source-domain empirical minimizers. Regional count regimes are kept
explicit; the critical-dimensional selector is conservative.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportRERMAllDimensionalSampling

open AppliedModelingLib MeasureTheory ProbabilityTheory DomainRelative
open SourceDataSupportTransport SourceDataSupportExpectedRisk
open SourceDataSupportRERMConvergence SourceDataSupportRRM SourceAdaptiveDataSupport
open SourceAllDimensionalCappedSampling
open scoped InnerProductSpace ENNReal

/-- All conditional iid certificate failures share the actual adaptive law;
their inverse-square allocation sums to the requested failure probability. -/
theorem all_round_bad_event_le
    {Parameter : Type*} [MeasurableSpace Parameter]
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound scaledDeviation tailBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (htailBound_pos : 0 < tailBound)
    (htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      Probability.HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        Probability.fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (p headTolerance : ℝ) (hp : 0 < p)
    (model : MeasurePerformativeModel Parameter (EuclideanSpace ℝ (Fin dimension)))
    (sampling : MeasurePerformativeSamplingKernel model)
    (deployedOfHistory : ∀ iteration,
      HeterogeneousBatchTrace
        (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
          tailBound scaledDeviation p headTolerance round))
        (EuclideanSpace ℝ (Fin dimension)) iteration → Parameter)
    (hmeasurableDeployed : ∀ iteration, Measurable (deployedOfHistory iteration))
    (hmoment : ∀ iteration history,
      Probability.HasBoundedExponentialRadialMoment
        (model.dataLaw (deployedOfHistory iteration history)) alpha gamma momentBound)
    (hevent : ∀ iteration, MeasurableSet
      (heterogeneousBatchTraceBadEventPair
        (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
          tailBound scaledDeviation p headTolerance round))
        (pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent
          dimension cutoff eta
          (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound scaledDeviation)
          (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p)
          (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
            scaledDeviation p headTolerance)
          (measurePerformativeDeployedLaw model
            (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
              tailBound scaledDeviation p headTolerance round))
            deployedOfHistory)) iteration)) :
    (measurePerformativeHeterogeneousBatchTraceInfiniteLaw model sampling
      (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
        scaledDeviation p headTolerance)
      deployedOfHistory hmeasurableDeployed).real
      (⋃ iteration,
        adaptiveFreshHeterogeneousInfiniteTraceBadEvent
          (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
            tailBound scaledDeviation p headTolerance round))
          (pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent
            dimension cutoff eta
            (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound scaledDeviation)
            (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p)
            (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
              scaledDeviation p headTolerance)
            (measurePerformativeDeployedLaw model
              (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
                tailBound scaledDeviation p headTolerance round))
              deployedOfHistory)) iteration) ≤ p := by
  have hbudget_pos : ∀ round, 0 < theorem310FailureBudget p round := by
    intro round
    unfold theorem310FailureBudget
    positivity
  have hallRound : ∀ (kernel : (iteration : ℕ) →
        Kernel
          ((i : Finset.Iic iteration) →
            HeterogeneousBatchTraceCoordinate
              (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma
                momentBound tailBound scaledDeviation p headTolerance round))
              (EuclideanSpace ℝ (Fin dimension)) i.1)
          (HeterogeneousBatchTraceCoordinate
            (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
              tailBound scaledDeviation p headTolerance round))
            (EuclideanSpace ℝ (Fin dimension)) (iteration + 1)))
      [∀ iteration, IsMarkovKernel (kernel iteration)]
      (law : ∀ iteration,
        HeterogeneousBatchTrace
          (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
            tailBound scaledDeviation p headTolerance round))
          (EuclideanSpace ℝ (Fin dimension)) iteration →
          ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension))),
      (∀ iteration history,
        Probability.HasBoundedExponentialRadialMoment (law iteration history)
          alpha gamma momentBound) →
      (∀ iteration historyPrefix,
        kernel iteration historyPrefix =
          Probability.finiteIIDSampleLaw
            (law iteration (heterogeneousBatchTraceOfPrefix iteration historyPrefix) :
              Measure (EuclideanSpace ℝ (Fin dimension)))
            (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
              scaledDeviation p headTolerance iteration)) →
      (∀ iteration, MeasurableSet
        (heterogeneousBatchTraceBadEventPair
          (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
            tailBound scaledDeviation p headTolerance round))
          (pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent
            dimension cutoff eta
            (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound scaledDeviation)
            (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p)
            (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
              scaledDeviation p headTolerance)
            law) iteration)) →
      (heterogeneousBatchTraceInfiniteLaw
        (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
          tailBound scaledDeviation p headTolerance round)) kernel).real
        (⋃ iteration,
          adaptiveFreshHeterogeneousInfiniteTraceBadEvent
            (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
              tailBound scaledDeviation p headTolerance round))
            (pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent
              dimension cutoff eta
              (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound scaledDeviation)
              (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p)
              (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
                scaledDeviation p headTolerance)
              law) iteration) ≤ p := by
    intro kernel _ law hmoment' hkernel hevent'
    apply measureReal_iUnion_heterogeneousBatchTraceBadEvent_le_theorem310Budget
      (fun round => Fin (theorem310CappedCount dimension cutoff eta alpha gamma momentBound
        tailBound scaledDeviation p headTolerance round)) kernel
      (pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent
        dimension cutoff eta
        (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound scaledDeviation)
        (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p)
        (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
          scaledDeviation p headTolerance) law)
      p hp.le hevent'
    intro iteration historyPrefix
    let count := theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
      scaledDeviation p headTolerance iteration
    have hcount : 0 < count := theorem310CappedCount_pos dimension cutoff eta alpha gamma
      momentBound tailBound scaledDeviation p headTolerance iteration
    letI : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp hcount
    rw [hkernel iteration historyPrefix]
    letI : IsProbabilityMeasure
        (Probability.finiteIIDSampleLaw
          (law iteration (heterogeneousBatchTraceOfPrefix iteration historyPrefix) :
            Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
      dsimp [Probability.finiteIIDSampleLaw]
      infer_instance
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal]
    · change (Probability.finiteIIDSampleLaw
          (law iteration (heterogeneousBatchTraceOfPrefix iteration historyPrefix) :
            Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          {batch |
            pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent
              dimension cutoff eta
              (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound scaledDeviation)
              (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p)
              (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
                scaledDeviation p headTolerance) law iteration
              (heterogeneousBatchTraceOfPrefix iteration historyPrefix) batch} ≤
          theorem310FailureBudget p iteration
      simpa [count, pOneFournierGuillinTheorem310CappedDeviation, theorem310CappedCount,
        pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent,
        pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule] using
        (uniform_selected_shell_certificate_le
          dimension cutoff hdimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
          hscaled_pos hscaled_le_one htailBound_pos htailEnvelope
          (theorem310FailureBudget p) (fun _ => headTolerance) hbudget_pos iteration
          (law iteration (heterogeneousBatchTraceOfPrefix iteration historyPrefix))
          (hmoment' iteration (heterogeneousBatchTraceOfPrefix iteration historyPrefix)))
    · exact (hbudget_pos iteration).le
  simpa [measurePerformativeHeterogeneousBatchTraceInfiniteLaw] using
    (measureReal_iUnion_pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent_le_of_allRoundCertificate
      dimension cutoff eta alpha gamma momentBound
      (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound scaledDeviation)
      model sampling (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p)
      (theorem310CappedCount dimension cutoff eta alpha gamma momentBound tailBound
        scaledDeviation p headTolerance)
      (theorem310CappedCount_pos dimension cutoff eta alpha gamma momentBound tailBound
        scaledDeviation p headTolerance)
      deployedOfHistory hmeasurableDeployed hmoment hevent hallRound)

variable {Parameter : Type*} [NormedAddCommGroup Parameter]
    [InnerProductSpace ℝ Parameter] [CompleteSpace Parameter]
    [FiniteDimensional ℝ Parameter] [MeasurableSpace Parameter]

/-- The capped all-dimensional schedule yields a common high-probability entry
and retention bound for the actual domain-valued empirical RRM trajectory.
The selected-shell measurability, uniform moments and numerical error budgets
are explicit; population stability and contraction are derived from the
source smoothness, convexity and sensitivity assumptions. -/
theorem exists_stable_entry_high_probability_all_dimensional_schedule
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
    (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin ((theorem310CappedCount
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
      (heterogeneousBatchTraceBadEventPair (fun t => Fin ((theorem310CappedCount
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance) t))
        (pOneFournierGuillinAdaptiveEuclideanSelectedShellPartitionCertificateBadEvent dimension cutoff
          eta (pOneFournierGuillinTheorem310CappedDeviation dimension eta alpha gamma momentBound scaledDeviation) (pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p) (theorem310CappedCount
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance)
          (measurePerformativeDeployedLaw (domainSamplingModel model)
            (fun t => Fin ((theorem310CappedCount
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance) t)) deployed)) round)) :
    ∃ stable : domain, model.IsPerformativelyStable stable ∧
      (∀ other, model.IsPerformativelyStable other → other = stable) ∧
      ∃ entry : ℕ, 1 - p ≤
        (measurePerformativeHeterogeneousBatchTraceInfiniteLaw (domainSamplingModel model)
          sampling (theorem310CappedCount
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation p headTolerance) deployed hmeasurable).real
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
    all_round_bad_event_le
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
      have hhead := Probability.selectedShellGeometricCompactHeadBudget_le_headSchedule_byDimension_of_boundedMoment
        dimension cutoff (count round) hdimension (model.dataLaw (iterate round))
        (confidence := confidence round) (hcount round)
        (Math.expConfidenceForHalfBudget_nonneg _) halpha hgamma_pos
        (hmoment round _)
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
          ((32/15 : ℝ) * tailBound/(16 : ℝ)^cutoff) + headTolerance ≤ budget := by
        calc
          _ ≤ Real.sqrt dimension * deviation + (2 * Real.sqrt dimension) *
              ((32/15 : ℝ) * tailBound/(16 : ℝ)^cutoff) + headTolerance := by gcongr
          _ ≤ budget := htransport_budget
      have hthreshold :=
        pOneFournierGuillinAdaptiveEuclideanWassersteinOneThreshold_le_allDimensionalConcreteSchedule
          dimension cutoff hdimension hcapped hgamma_pos htailBound_moment
          htailEnvelope hheadTolerance hcappedBudget law hmoment round
          (heterogeneousBatchTraceOfInfiniteTrace round trace)
      exact hcertificate.trans hthreshold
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

end PZMH20PerformativePrediction.SourceDataSupportRERMAllDimensionalSampling

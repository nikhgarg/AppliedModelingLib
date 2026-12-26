import PZMH20PerformativePrediction.DomainEmpiricalRGDTrajectory
import PZMH20PerformativePrediction.EmpiricalRRMAllDimensionalRecovery

/-!
# Adaptive sampled gradient descent on the parameter domain

Sampling uses the feasible subtype itself as the parameter carrier. A
measurable one-observation realization generates the ordinary conditionally
iid infinite batch trace, with each law evaluated at that trace's actual
deployment. The population stable point and a common finite entry time are
selected before the random trace. The derived domain contraction and actual
sample-average projected update apply on the complement of the proved raw
empirical-Wasserstein failure union.
-/

namespace PZMH20PerformativePrediction.DomainRelative

open AppliedModelingLib MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

/-- The sampling model has the feasible subtype as its entire parameter
space. No law, loss or derivative is extended outside the domain. -/
def domainSamplingModel {Parameter Data : Type*} [MeasurableSpace Data]
    {domain : Set Parameter} (model : MeasurePerformativeModelOn Parameter Data domain) :
    MeasurePerformativeModel domain Data where
  dataLaw := model.dataLaw
  loss := model.loss
  loss_integrable := model.loss_integrable

variable {Parameter : Type*} [NormedAddCommGroup Parameter]
    [InnerProductSpace ℝ Parameter] [CompleteSpace Parameter]
    [FiniteDimensional ℝ Parameter] [MeasurableSpace Parameter]

/-- Source-domain sampled RGD has one population stable point and one
deterministic entry time with high probability under its actual adaptive
sampling law. Only the roundwise concentration and raw-event measurability
remain statistical premises; contraction and the safe conclusion are derived. -/
theorem exists_stable_entry_high_probability_sampled_rgd_on
    (dimension cutoff : ℕ) (alpha gamma momentBound deviation : ℝ)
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
    (confidence : ℕ → ℝ) (countSchedule : ℕ → ℕ)
    (hcount : ∀ round, 0 < countSchedule round)
    (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin (countSchedule t))
      (EuclideanSpace ℝ (Fin dimension)) round → domain)
    (hmeasurable : ∀ round, Measurable (deployed round))
    (hupdate : ∀ round history batch,
      deployed (round + 1) (heterogeneousBatchTraceSnoc history batch) =
        sampledUpdateOn gradient hnonempty hclosed hconvex stepSize batch (deployed round history))
    {budget radius p : ℝ} (hbudget : 0 ≤ budget) (hradius : 0 < radius) (hp : 0 ≤ p)
    (herror : stepSize * (smoothness : ℝ) * budget ≤
      ((1 - sourceRGDFactor smoothness modulus sensitivity stepSize) / 2) * radius)
    (hevent : ∀ round, MeasurableSet
      (heterogeneousBatchTraceBadEventPair (fun t => Fin (countSchedule t))
        (pOneFournierGuillinAdaptiveEuclideanWassersteinOneBadEvent dimension cutoff
          alpha gamma momentBound deviation confidence countSchedule hcount
          (measurePerformativeDeployedLaw (domainSamplingModel model)
            (fun t => Fin (countSchedule t)) deployed)) round))
    (hfiniteIID : ∀ round history,
      (Probability.finiteIIDSampleLaw (model.dataLaw (deployed round history) : Measure _)
        (countSchedule round)).real {batch |
          pOneFournierGuillinAdaptiveEuclideanWassersteinOneBadEvent dimension cutoff
            alpha gamma momentBound deviation confidence countSchedule hcount
            (measurePerformativeDeployedLaw (domainSamplingModel model)
              (fun t => Fin (countSchedule t)) deployed) round history batch} ≤
        theorem310FailureBudget p round)
    (hthreshold : ∀ round history,
      pOneFournierGuillinAdaptiveEuclideanWassersteinOneThreshold dimension cutoff
        alpha gamma momentBound deviation confidence countSchedule
        (measurePerformativeDeployedLaw (domainSamplingModel model)
          (fun t => Fin (countSchedule t)) deployed) round history ≤ ENNReal.ofReal budget) :
    ∃ stable : domain, model.IsPerformativelyStable stable ∧
      (∀ other, model.IsPerformativelyStable other → other = stable) ∧
      ∃ entry : ℕ, 1 - p ≤
        (measurePerformativeHeterogeneousBatchTraceInfiniteLaw (domainSamplingModel model)
          sampling countSchedule deployed hmeasurable).real
          {trace | ∀ round, entry ≤ round →
            dist (deployed round (heterogeneousBatchTraceOfInfiniteTrace round trace)) stable ≤
              radius} := by
  classical
  let empty : HeterogeneousBatchTrace (fun t => Fin (countSchedule t))
      (EuclideanSpace ℝ (Fin dimension)) 0 := fun round => Fin.elim0 round
  let initial := deployed 0 empty
  obtain ⟨stable, hstable, hunique, _⟩ := (rgd_converges_on model gradient hnonempty hclosed
    hconvex hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong stepSize
      hstepSize hstepSize_le hsensitivity_small initial).2
  let factor := sourceRGDFactor smoothness modulus sensitivity stepSize
  let outer := (factor + 1) / 2
  have hfactor := DomainGradient.rgd_source_factor_bounds hsmoothness hmodulus hsensitivity
    hstepSize hstepSize_le hsensitivity_small
  have hnonneg : 0 ≤ factor := hfactor.1.1
  have hfactor_lt : factor < 1 := hfactor.1.2
  have houter : factor ≤ outer := by dsimp [outer]; linarith
  have houter_lt : outer < 1 := by dsimp [outer]; linarith
  have herror_outer : stepSize * (smoothness : ℝ) * budget ≤ (outer - factor) * radius := by
    convert herror using 1 <;> dsimp [outer, factor] <;> ring
  have herror_absorbed : stepSize * (smoothness : ℝ) * budget ≤ (1 - factor) * radius := by
    change _ ≤ ((1 - factor) / 2) * radius at herror
    nlinarith
  let entry : ℕ := ⌈Real.log (dist initial stable / radius) / (1 - outer)⌉₊
  refine ⟨stable, hstable, hunique, entry, ?_⟩
  let law := measurePerformativeDeployedLaw (domainSamplingModel model)
    (fun t => Fin (countSchedule t)) deployed
  let oneKernel : (round : ℕ) → Kernel
      ((i : Finset.Iic round) → HeterogeneousBatchTraceCoordinate
        (fun t => Fin (countSchedule t)) (EuclideanSpace ℝ (Fin dimension)) i.1)
      (EuclideanSpace ℝ (Fin dimension)) :=
    fun round => heterogeneousBatchTraceOneObservationKernel
      (fun t => Fin (countSchedule t)) sampling.kernel deployed round (hmeasurable round)
  have oneKernelMarkov : ∀ round, IsMarkovKernel (oneKernel round) := by
    intro round
    dsimp only [oneKernel]
    letI : IsMarkovKernel sampling.kernel := sampling.isMarkov
    exact heterogeneousBatchTraceOneObservationKernel_isMarkov
      (fun t => Fin (countSchedule t)) sampling.kernel deployed round (hmeasurable round)
  let batchKernel : (round : ℕ) → Kernel
      ((i : Finset.Iic round) → HeterogeneousBatchTraceCoordinate
        (fun t => Fin (countSchedule t)) (EuclideanSpace ℝ (Fin dimension)) i.1)
      (HeterogeneousBatchTraceCoordinate (fun t => Fin (countSchedule t))
        (EuclideanSpace ℝ (Fin dimension)) (round + 1)) :=
    fun round => Probability.finiteIIDBatchKernel (countSchedule round) (oneKernel round)
  have batchKernelMarkov : ∀ round, IsMarkovKernel (batchKernel round) := by
    intro round
    dsimp only [batchKernel]
    letI : IsMarkovKernel (oneKernel round) := oneKernelMarkov round
    exact Probability.finiteIIDBatchKernel_isMarkov (countSchedule round) (oneKernel round)
  letI : ∀ round, IsMarkovKernel (batchKernel round) := batchKernelMarkov
  let bad := pOneFournierGuillinAdaptiveEuclideanWassersteinOneBadEvent dimension cutoff
    alpha gamma momentBound deviation confidence countSchedule hcount law
  change 1 - p ≤ (heterogeneousBatchTraceInfiniteLaw (fun t => Fin (countSchedule t))
    batchKernel).real _
  apply one_sub_le_measureReal_heterogeneousBatchTraceInfinite_safe_of_iUnionBad_le
    (fun t => Fin (countSchedule t)) batchKernel bad p hevent
  · simpa only [batchKernel, bad, law] using
      measureReal_iUnion_pOneFournierGuillinAdaptiveEuclideanWassersteinOneBadEvent_le_theorem310Budget_of_oneKernel
        dimension cutoff alpha gamma momentBound deviation confidence countSchedule hcount p hp
        oneKernel oneKernelMarkov law
        (fun round historyPrefix => by
          dsimp only [oneKernel, law, measurePerformativeDeployedLaw]
          rw [heterogeneousBatchTraceOneObservationKernel_apply]
          exact sampling.apply_eq_dataLaw _) hevent hfiniteIID
  · intro trace hgoodTrace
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
    have hWasserstein : ∀ round, ProbabilityCoupling.wassersteinOne
        (empiricalSampleProbabilityMeasureOfPos (hcount round) (trace (round + 1)))
        (model.dataLaw (iterate round)) ≤ ENNReal.ofReal budget := by
      intro round
      have hnot : ¬ bad round (heterogeneousBatchTraceOfInfiniteTrace round trace)
          (trace (round + 1)) := by
        intro hbad
        exact hgoodTrace (Set.mem_iUnion.mpr ⟨round, hbad⟩)
      exact empiricalWassersteinOne_le_of_not_pOneFournierGuillinAdaptiveEuclideanBadEvent
        dimension cutoff alpha gamma momentBound deviation confidence countSchedule hcount law
        round _ _ (hthreshold round _) hnot
    exact sampled_rgd_enters_and_stays_on model gradient hnonempty hclosed hconvex hsmoothness
      hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong stepSize hstepSize
      hstepSize_le hsensitivity_small countSchedule hcount (fun round => trace (round + 1))
      iterate hempirical stable hstable houter houter_lt hbudget hradius herror_outer
      herror_absorbed hWasserstein entry (by rw [hzero]; exact Nat.le_ceil _)

/-- The actual all-dimensional Fournier--Guillin count schedule discharges
both finite-iid concentration and transport-threshold premises on the domain.
The moment, shell-gate and numerical budget conditions remain explicit. -/
theorem exists_stable_entry_high_probability_sampled_rgd_on_concrete_schedule
    (dimension cutoff : ℕ) (alpha gamma momentBound deviation : ℝ)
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
    (hdimension : 0 < dimension)
    (eta scaledDeviation tailBound p headTolerance : ℝ)
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hscaled : scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)))
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (htail_pos : 0 < tailBound)
    (htail_eq : tailBound = (Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound)
    (hp : 0 < p) (hhead : 0 < headTolerance)
    {budget radius : ℝ} (hbudget : 0 ≤ budget) (hradius : 0 < radius)
    (herror : stepSize * (smoothness : ℝ) * budget ≤
      ((1 - sourceRGDFactor smoothness modulus sensitivity stepSize) / 2) * radius)
    (htransport : Real.sqrt dimension * deviation + (2 * Real.sqrt dimension) *
      ((32 / 15 : ℝ) * tailBound / (16 : ℝ) ^ cutoff) + headTolerance ≤ budget) :
    let confidence := pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p
    let countSchedule := pOneFournierGuillinTheorem310AllDimensionalConstantHeadCountSchedule
      dimension cutoff eta alpha gamma tailBound deviation scaledDeviation p headTolerance
    let hcount := pOneFournierGuillinTheorem310AllDimensionalConstantHeadCountSchedule_pos
      dimension cutoff eta alpha gamma tailBound deviation scaledDeviation p headTolerance
    ∀
    (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin (countSchedule t))
      (EuclideanSpace ℝ (Fin dimension)) round → domain)
    (hmeasurable : ∀ round, Measurable (deployed round))
    (hupdate : ∀ round history batch,
      deployed (round + 1) (heterogeneousBatchTraceSnoc history batch) =
        sampledUpdateOn gradient hnonempty hclosed hconvex stepSize batch (deployed round history))
    (hmoment : ∀ round history, Probability.HasBoundedExponentialRadialMoment
      (model.dataLaw (deployed round history)) alpha gamma momentBound)
    (hevent : ∀ round, MeasurableSet
      (heterogeneousBatchTraceBadEventPair (fun t => Fin (countSchedule t))
        (pOneFournierGuillinAdaptiveEuclideanWassersteinOneBadEvent dimension cutoff
          alpha gamma momentBound deviation confidence countSchedule hcount
          (measurePerformativeDeployedLaw (domainSamplingModel model)
            (fun t => Fin (countSchedule t)) deployed)) round)),
      ∃ gateScale : ℕ,
        scaledDeviation ≤ Probability.pOneFournierGuillinHeadGateRadius eta gateScale →
    ∃ stable : domain, model.IsPerformativelyStable stable ∧
      (∀ other, model.IsPerformativelyStable other → other = stable) ∧
      ∃ entry : ℕ, 1 - p ≤
        (measurePerformativeHeterogeneousBatchTraceInfiniteLaw (domainSamplingModel model)
          sampling countSchedule deployed hmeasurable).real
          {trace | ∀ round, entry ≤ round →
            dist (deployed round (heterogeneousBatchTraceOfInfiniteTrace round trace)) stable ≤
              radius} := by
  dsimp only
  intro deployed hmeasurable hupdate hmoment hevent
  let countSchedule := pOneFournierGuillinTheorem310AllDimensionalConstantHeadCountSchedule
    dimension cutoff eta alpha gamma tailBound deviation scaledDeviation p headTolerance
  let confidence := pOneFournierGuillinTheorem310SupercriticalConfidenceSchedule p
  let hcount := pOneFournierGuillinTheorem310AllDimensionalConstantHeadCountSchedule_pos
    dimension cutoff eta alpha gamma tailBound deviation scaledDeviation p headTolerance
  let law := measurePerformativeDeployedLaw (domainSamplingModel model)
    (fun t => Fin (countSchedule t)) deployed
  have htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      Probability.HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        Probability.fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound := by
    intro law hmomentLaw
    rw [htail_eq]
    exact Probability.fifthOrderExponentialRadialTailConstant_le_of_boundedExponentialRadialMoment
      law hgamma_pos.le hmomentLaw
  obtain ⟨gateScale, hpremises⟩ :=
    EmpiricalRRMAllDimensionalRecovery.exists_pOneFournierGuillinAdaptiveEuclideanWassersteinOnePremises_allDimensionalConcreteSchedule
      dimension cutoff hdimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap hscaled
      hscaled_pos hscaled_le_one htail_pos htailEnvelope p headTolerance hp hhead htail_eq
      htransport law (by simpa [law, measurePerformativeDeployedLaw, domainSamplingModel] using hmoment)
  refine ⟨gateScale, fun hgate => ?_⟩
  obtain ⟨hfiniteIID, hthreshold⟩ := hpremises hgate
  exact exists_stable_entry_high_probability_sampled_rgd_on dimension cutoff alpha gamma
    momentBound deviation model sampling gradient hnonempty hclosed hconvex hsmoothness
    hparameter hdata hintegrable hsensitivity hsensitive hmodulus hstrong stepSize hstepSize
    hstepSize_le hsensitivity_small confidence countSchedule hcount deployed hmeasurable hupdate
    hbudget hradius hp.le herror hevent hfiniteIID hthreshold

end PZMH20PerformativePrediction.DomainRelative

import PZMH20PerformativePrediction.DomainEmpiricalRGDSampling
import PZMH20PerformativePrediction.SourceDataSupportTransport

/-!
# Support of every observation on the adaptive sampling trace

A countable basis makes the graph of a measurable kernel's topological support
measurable. Finite conditionally iid batches therefore stay in their selected
law's support almost surely, simultaneously over all adaptive times. The
result gives a measurable full-probability subset of the event that all data
belong to the source union of induced supports, without requiring that union
to be measurable.
-/

namespace PZMH20PerformativePrediction.SourceAdaptiveDataSupport

open AppliedModelingLib MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology

variable {State Data : Type*} [MeasurableSpace State] [MeasurableSpace Data]
    [PseudoMetricSpace Data] [SecondCountableTopology Data] [OpensMeasurableSpace Data]

/-- The graph of the complement of a kernel's support is a countable union
of measurable basis rectangles. No continuity of the kernel is required. -/
theorem measurableSet_notMem_kernel_support (kernel : Kernel State Data) :
    MeasurableSet {pair : State × Data | pair.2 ∉ (kernel pair.1).support} := by
  have hgraph : {pair : State × Data | pair.2 ∉ (kernel pair.1).support} =
      ⋃ U : countableBasis Data, {state | kernel state U.1 = 0} ×ˢ U.1 := by
    ext pair
    constructor
    · intro h
      obtain ⟨U, ⟨hU, hmem⟩, hzero⟩ :=
        ((isBasis_countableBasis Data).nhds_hasBasis.notMem_measureSupport).mp h
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hzero, hmem⟩
    · intro h
      obtain ⟨U, hzero, hmem⟩ := Set.mem_iUnion.mp h
      exact ((isBasis_countableBasis Data).nhds_hasBasis.notMem_measureSupport).mpr
        ⟨U.1, ⟨U.2, hmem⟩, hzero⟩
  rw [hgraph]
  apply MeasurableSet.iUnion
  intro U
  exact (measurableSet_eq_fun
    (kernel.measurable_coe (isOpen_of_mem_countableBasis U.2).measurableSet)
    measurable_const).prod (isOpen_of_mem_countableBasis U.2).measurableSet

/-- The support graph itself is measurable under the same hypotheses. -/
theorem measurableSet_mem_kernel_support (kernel : Kernel State Data) :
    MeasurableSet {pair : State × Data | pair.2 ∈ (kernel pair.1).support} := by
  simpa only [Set.compl_setOf, not_not] using
    (measurableSet_notMem_kernel_support kernel).compl

/-- Every coordinate of a finite iid sample belongs to the marginal law's
support almost surely; this includes an empty batch without a positivity input. -/
theorem ae_finiteIID_mem_support (law : Measure Data) [IsProbabilityMeasure law]
    (count : ℕ) :
    ∀ᵐ batch ∂Probability.finiteIIDSampleLaw law count, ∀ i, batch i ∈ law.support := by
  apply ae_all_iff.mpr
  intro i
  have hmap : Measure.map (fun batch : Fin count → Data => batch i)
      (Probability.finiteIIDSampleLaw law count) = law :=
    Probability.map_finiteIIDSampleCoordinate law count i
  apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
  rw [hmap]
  exact law.support_mem_ae

/-- All realized observations at all times lie in the support of their own
history-selected law. The predicate refers to the actual infinite batch trace. -/
def adaptiveSampleSupportEvent
    (model : MeasurePerformativeModel State Data) (count : ℕ → ℕ)
    (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin (count t)) Data round → State) :
    Set ((i : ℕ) → HeterogeneousBatchTraceCoordinate (fun t => Fin (count t)) Data i) :=
  {trace | ∀ round i, trace (round + 1) i ∈
    (model.dataLaw (deployed round (heterogeneousBatchTraceOfInfiniteTrace round trace)) :
      Measure Data).support}

/-- The actual adaptive trace has a measurable full-probability event on
which every batch coordinate lies in its deployed population support. -/
theorem measurable_ae_adaptive_sample_support
    (model : MeasurePerformativeModel State Data)
    (sampling : MeasurePerformativeSamplingKernel model) (count : ℕ → ℕ)
    (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin (count t)) Data round → State)
    (hmeasurable : ∀ round, Measurable (deployed round)) :
    MeasurableSet (adaptiveSampleSupportEvent model count deployed) ∧
      ∀ᵐ trace ∂measurePerformativeHeterogeneousBatchTraceInfiniteLaw model sampling count
        deployed hmeasurable, trace ∈ adaptiveSampleSupportEvent model count deployed := by
  classical
  let bad := fun round (history : HeterogeneousBatchTrace (fun t => Fin (count t)) Data round)
      (batch : Fin (count round) → Data) =>
    ∃ i, batch i ∉ (model.dataLaw (deployed round history) : Measure Data).support
  have hevent : ∀ round, MeasurableSet
      (heterogeneousBatchTraceBadEventPair (fun t => Fin (count t)) bad round) := by
    intro round
    have heq : heterogeneousBatchTraceBadEventPair (fun t => Fin (count t)) bad round =
        ⋃ i : Fin (count round), {pair | pair.2 i ∉
          (sampling.kernel (deployed round (heterogeneousBatchTraceOfPrefix round pair.1))).support} := by
      ext pair
      simp only [heterogeneousBatchTraceBadEventPair, bad, Set.mem_setOf_eq, Set.mem_iUnion]
      rw [sampling.apply_eq_dataLaw]
    rw [heq]
    apply MeasurableSet.iUnion
    intro i
    have hmap : Measurable (fun pair :
        ((j : Finset.Iic round) → HeterogeneousBatchTraceCoordinate
          (fun t => Fin (count t)) Data j.1) × (Fin (count round) → Data) =>
        (deployed round (heterogeneousBatchTraceOfPrefix round pair.1), pair.2 i)) :=
      ((hmeasurable round).comp
        ((measurable_heterogeneousBatchTraceOfPrefix round).comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (measurableSet_notMem_kernel_support sampling.kernel).preimage hmap
  let oneKernel : (round : ℕ) → Kernel
      ((i : Finset.Iic round) → HeterogeneousBatchTraceCoordinate
        (fun t => Fin (count t)) Data i.1) Data :=
    fun round => heterogeneousBatchTraceOneObservationKernel
      (fun t => Fin (count t)) sampling.kernel deployed round (hmeasurable round)
  have oneKernelMarkov : ∀ round, IsMarkovKernel (oneKernel round) := by
    intro round
    dsimp only [oneKernel]
    letI : IsMarkovKernel sampling.kernel := sampling.isMarkov
    exact heterogeneousBatchTraceOneObservationKernel_isMarkov
      (fun t => Fin (count t)) sampling.kernel deployed round (hmeasurable round)
  let batchKernel : (round : ℕ) → Kernel
      ((i : Finset.Iic round) → HeterogeneousBatchTraceCoordinate
        (fun t => Fin (count t)) Data i.1)
      (HeterogeneousBatchTraceCoordinate (fun t => Fin (count t)) Data (round + 1)) :=
    fun round => Probability.finiteIIDBatchKernel (count round) (oneKernel round)
  have batchKernelMarkov : ∀ round, IsMarkovKernel (batchKernel round) := by
    intro round
    dsimp only [batchKernel]
    letI : IsMarkovKernel (oneKernel round) := oneKernelMarkov round
    exact Probability.finiteIIDBatchKernel_isMarkov (count round) (oneKernel round)
  letI : ∀ round, IsMarkovKernel (batchKernel round) := batchKernelMarkov
  let traceLaw := heterogeneousBatchTraceInfiniteLaw (fun t => Fin (count t)) batchKernel
  let badUnion := ⋃ round, adaptiveFreshHeterogeneousInfiniteTraceBadEvent
    (fun t => Fin (count t)) bad round
  have hbadMeas : MeasurableSet badUnion :=
    MeasurableSet.iUnion (fun round =>
      measurableSet_adaptiveFreshHeterogeneousInfiniteTraceBadEvent_of_pair
        (fun t => Fin (count t)) bad round (hevent round))
  have hbadZero : traceLaw badUnion = 0 := by
    apply measure_iUnion_null
    intro round
    apply le_antisymm ?_ (zero_le _)
    apply measure_heterogeneousBatchTraceInfiniteBadEvent_le
      (fun t => Fin (count t)) batchKernel bad round 0 (hevent round)
    intro historyPrefix
    dsimp only [batchKernel]
    letI : IsMarkovKernel (oneKernel round) := oneKernelMarkov round
    erw [Probability.finiteIIDBatchKernel_apply_eq_finiteIIDSampleLaw
      (count round) (oneKernel round) historyPrefix]
    dsimp only [oneKernel]
    rw [heterogeneousBatchTraceOneObservationKernel_apply, sampling.apply_eq_dataLaw]
    have hsupport := ae_finiteIID_mem_support
      (model.dataLaw (deployed round (heterogeneousBatchTraceOfPrefix round historyPrefix)) :
        Measure Data) (count round)
    exact le_of_eq (by simpa only [ae_iff, not_forall, bad] using hsupport)
  have hgood : adaptiveSampleSupportEvent model count deployed = badUnionᶜ := by
    ext trace
    simp only [adaptiveSampleSupportEvent, badUnion,
      adaptiveFreshHeterogeneousInfiniteTraceBadEvent, bad, Set.mem_setOf_eq,
      Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_not]
  refine ⟨hgood.symm ▸ hbadMeas.compl, ?_⟩
  change ∀ᵐ trace ∂traceLaw, trace ∈ adaptiveSampleSupportEvent model count deployed
  apply ae_iff.mpr
  change traceLaw (adaptiveSampleSupportEvent model count deployed)ᶜ = 0
  rw [hgood, compl_compl]
  exact hbadZero

section SourceUnion

/-- A measurable full-probability subset carries every sampled datum in
the source union of induced supports, even if that union is not measurable. -/
theorem exists_measurable_full_support_trace_subset
    (model : MeasurePerformativeModel State Data)
    (sampling : MeasurePerformativeSamplingKernel model) (count : ℕ → ℕ)
    (deployed : ∀ round, HeterogeneousBatchTrace (fun t => Fin (count t)) Data round → State)
    (hmeasurable : ∀ round, Measurable (deployed round)) :
    ∃ event : Set ((i : ℕ) → HeterogeneousBatchTraceCoordinate
        (fun t => Fin (count t)) Data i),
      MeasurableSet event ∧
      (measurePerformativeHeterogeneousBatchTraceInfiniteLaw model sampling count deployed
        hmeasurable) event = 1 ∧
      ∀ trace ∈ event, ∀ round i,
        trace (round + 1) i ∈ SourceDataSupportTransport.inducedDataSupport model.dataLaw := by
  let event := adaptiveSampleSupportEvent model count deployed
  obtain ⟨hmeas, hae⟩ := measurable_ae_adaptive_sample_support model sampling count deployed
    hmeasurable
  letI : IsProbabilityMeasure
      (measurePerformativeHeterogeneousBatchTraceInfiniteLaw model sampling count deployed
        hmeasurable) := by
    dsimp only [measurePerformativeHeterogeneousBatchTraceInfiniteLaw]
    infer_instance
  refine ⟨event, hmeas, (mem_ae_iff_prob_eq_one hmeas).mp hae, ?_⟩
  intro trace htrace round i
  exact Set.mem_iUnion.mpr ⟨deployed round (heterogeneousBatchTraceOfInfiniteTrace round trace),
    htrace round i⟩

end SourceUnion
end PZMH20PerformativePrediction.SourceAdaptiveDataSupport

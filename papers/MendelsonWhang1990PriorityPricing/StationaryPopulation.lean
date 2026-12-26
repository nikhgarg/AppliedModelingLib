import MendelsonWhang1990PriorityPricing.MainTheorems

/-!
# Stationary class populations from arrival and completion epochs

A class population counts its actual labelled arrivals that have arrived but
not completed. Each departure is the arrival epoch plus the canonical response
of that same customer in the recentered stationary priority queue. Campbell
transport and physical-time stationarity identify the expected count with the
arrival rate times the selected customer's mean sojourn time.
-/

namespace MendelsonWhang1990PriorityPricing

open MeasureTheory ProbabilityTheory
open AppliedModelingLib.Queueing
open scoped ENNReal

noncomputable section

/-- One selected customer contributes one job throughout its residence
interval, including service and excluding the departure epoch. -/
def stationaryClassResidence
    {n : ℕ} (meanService : Fin n → ℝ) (i : Fin n) :
    MulticlassStationaryPoissonWorkClassTaggedSample (Fin n) i → ℝ → ℝ≥0∞ :=
  fun z elapsed => if 0 ≤ elapsed ∧
    elapsed < stationaryPriorityClassTaggedResponseTime meanService i z then 1 else 0

theorem measurable_stationaryClassResidence
    {n : ℕ} (meanService : Fin n → ℝ) (i : Fin n) :
    Measurable (Function.uncurry (stationaryClassResidence meanService i)) := by
  apply Measurable.ite
  · exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd
        ((measurable_stationaryPriorityClassTaggedResponseTime meanService i).comp
          measurable_fst))
  · exact measurable_const
  · exact measurable_const

/-- The class count in the stationary class-split input coordinates: sum one
over every original arrival whose residence interval contains physical time. -/
def stationaryClassPopulationOnSplit
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n)
    (x : StationaryPoissonWorkPath ×
      ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath)) (time : ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, stationaryClassResidence meanService i
    ((multiclassStationaryPoissonWorkClassCampbellCertificate
      arrivalRate harrivalRate i).recenterAt x k)
    (time - (multiclassStationaryPoissonWorkClassCampbellCertificate
      arrivalRate harrivalRate i).baseArrivals x k)

theorem measurable_uncurry_stationaryClassPopulationOnSplit
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n) :
    Measurable (fun p : ℝ × (StationaryPoissonWorkPath ×
      ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath)) =>
      stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i p.2 p.1) := by
  apply Measurable.ennreal_tsum
  intro k
  let H := multiclassStationaryPoissonWorkClassCampbellCertificate
    arrivalRate harrivalRate i
  exact (measurable_stationaryClassResidence meanService i).comp
    (((H.recenterAt_measurable k).comp measurable_snd).prodMk
      (measurable_fst.sub ((H.baseArrivals_measurable k).comp measurable_snd)))

/-- A counted customer has literally arrived and not yet departed. -/
theorem stationaryClassPopulationOnSplit_eq_arrival_departure_count
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n)
    (x : StationaryPoissonWorkPath ×
      ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath)) (time : ℝ) :
    stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i x time =
      ∑' k : ℤ, if
        (multiclassStationaryPoissonWorkClassCampbellCertificate
          arrivalRate harrivalRate i).baseArrivals x k ≤ time ∧
        time < (multiclassStationaryPoissonWorkClassCampbellCertificate
          arrivalRate harrivalRate i).baseArrivals x k +
          stationaryPriorityClassTaggedResponseTime meanService i
            ((multiclassStationaryPoissonWorkClassCampbellCertificate
              arrivalRate harrivalRate i).recenterAt x k)
        then (1 : ℝ≥0∞) else 0 := by
  apply tsum_congr
  intro k
  unfold stationaryClassResidence
  congr 1
  apply propext
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Translation changes the physical observation time and restores the
original arrival label; it does not change any customer's response. -/
theorem stationaryClassPopulationOnSplit_shift
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n)
    (x : StationaryPoissonWorkPath ×
      ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath)) (time : ℝ) :
    stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i
      ((AppliedModelingLib.Probability.Palm.targetPassiveProductBaseLaw
        (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkShiftInvariantLaw
          (harrivalRate i))
        (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)).shift time x) 0 =
      stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i x time := by
  let c : ℤ := AppliedModelingLib.Probability.PoissonProcess.suspensionCrossingIndexPastClosed
    time x.1.1.1
  calc
    _ = ∑' k : ℤ, stationaryClassResidence meanService i
        ((multiclassStationaryPoissonWorkClassCampbellCertificate
          arrivalRate harrivalRate i).recenterAt x (c + k))
        (time - (multiclassStationaryPoissonWorkClassCampbellCertificate
          arrivalRate harrivalRate i).baseArrivals x (c + k)) := by
      apply tsum_congr
      intro k
      rw [multiclassStationaryPoissonWorkClassCampbellRecenter_flow_restore,
        multiclassStationaryPoissonWorkClassCampbellBaseArrival_flow_restore]
      congr 1
      ring
    _ = _ := (Equiv.addLeft c).tsum_eq (fun k : ℤ =>
      stationaryClassResidence meanService i
        ((multiclassStationaryPoissonWorkClassCampbellCertificate
          arrivalRate harrivalRate i).recenterAt x k)
        (time - (multiclassStationaryPoissonWorkClassCampbellCertificate
          arrivalRate harrivalRate i).baseArrivals x k))

/-- The time integral of one job's residence indicator is its response
duration (and zero on a nonpositive exceptional version). -/
theorem lintegral_stationaryClassResidence
    {n : ℕ} (meanService : Fin n → ℝ) (i : Fin n)
    (z : MulticlassStationaryPoissonWorkClassTaggedSample (Fin n) i) :
    (∫⁻ elapsed : ℝ, stationaryClassResidence meanService i z elapsed) =
      ENNReal.ofReal (stationaryPriorityClassTaggedResponseTime meanService i z) := by
  have hfun : stationaryClassResidence meanService i z =
      (Set.Ico 0 (stationaryPriorityClassTaggedResponseTime meanService i z)).indicator
        (fun _ => (1 : ℝ≥0∞)) := by
    funext elapsed
    simp only [stationaryClassResidence, Set.indicator, Set.mem_Ico]
  rw [hfun, lintegral_indicator measurableSet_Ico]
  simp [Real.volume_Ico]

/-- Expected customer occupation over one unit of physical time, derived
from the actual class Campbell certificate and residence indicators. -/
theorem stationaryClassResidence_unit_occupation
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n) :
    AppliedModelingLib.Probability.Palm.arrivalTimeCampbellCoverage
      (multiclassStationaryPoissonWorkClassCampbellCertificate arrivalRate harrivalRate i)
      (stationaryClassResidence meanService i) (Set.Ico 0 1) =
      ENNReal.ofReal (arrivalRate i) *
        (∫⁻ z, ENNReal.ofReal (stationaryPriorityClassTaggedResponseTime meanService i z) ∂
          stationaryPriorityClassTaggedPalmMeasure arrivalRate harrivalRate i) := by
  let P := stationaryPriorityClassTaggedPalmMeasure arrivalRate harrivalRate i
  letI : IsProbabilityMeasure P := by
    dsimp [P, stationaryPriorityClassTaggedPalmMeasure]
    exact (AppliedModelingLib.Probability.Palm.targetPassiveTaggedArrivalAtZero
      (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkTaggedArrivalAtZero
        (harrivalRate i))
      (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)).isProbability
  have hfinite : ∀ elapsed : ℝ,
      (∫⁻ z, stationaryClassResidence meanService i z elapsed ∂P) ≠ ∞ := by
    intro elapsed
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂P := lintegral_mono fun z => by
        unfold stationaryClassResidence
        split <;> simp
      _ = 1 := by simp
      _ < ∞ := ENNReal.one_lt_top
  have hfull := fun elapsed =>
    arrivalTimeCampbellIntensity_multiclassStationaryPoissonWorkClass_eq_rate_smul_volume
      arrivalRate harrivalRate i (fun z => stationaryClassResidence meanService i z elapsed)
      ((measurable_stationaryClassResidence meanService i).comp
        (measurable_id.prodMk measurable_const)) (hfinite elapsed)
  have h := AppliedModelingLib.Probability.Palm.arrivalTimeCampbellCoverage_Ico_eq_rate_mul_lintegral
    (multiclassStationaryPoissonWorkClassCampbellCertificate arrivalRate harrivalRate i)
    (stationaryClassResidence meanService i) (measurable_stationaryClassResidence meanService i)
    (ENNReal.ofReal (arrivalRate i)) hfull 0 1
  have hprod : (∫⁻ p, stationaryClassResidence meanService i p.1 p.2 ∂
      (P.prod MeasureTheory.volume)) =
      ∫⁻ z, ENNReal.ofReal (stationaryPriorityClassTaggedResponseTime meanService i z) ∂P := by
    change (∫⁻ p, Function.uncurry (stationaryClassResidence meanService i) p ∂
      (P.prod MeasureTheory.volume)) = _
    rw [lintegral_prod _ (measurable_stationaryClassResidence meanService i).aemeasurable]
    change (∫⁻ z, ∫⁻ elapsed, stationaryClassResidence meanService i z elapsed ∂
      MeasureTheory.volume ∂P) = _
    simp only [lintegral_stationaryClassResidence]
  simp only [sub_zero, ENNReal.ofReal_one, mul_one] at h
  change _ = ENNReal.ofReal (arrivalRate i) *
    (∫⁻ p, stationaryClassResidence meanService i p.1 p.2 ∂(P.prod MeasureTheory.volume)) at h
  rw [hprod] at h
  exact h

/-- The expected count is independent of the physical observation time.
This follows from the literal marked-input flow and a bijective restoration
of its integer arrival labels. -/
theorem lintegral_stationaryClassPopulationOnSplit_time
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n) (time : ℝ) :
    (∫⁻ x, stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i x time ∂
      (AppliedModelingLib.Probability.Palm.targetPassiveProductBaseLaw
        (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkShiftInvariantLaw
          (harrivalRate i))
        (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)).Pbase) =
    ∫⁻ x, stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i x 0 ∂
      (AppliedModelingLib.Probability.Palm.targetPassiveProductBaseLaw
        (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkShiftInvariantLaw
          (harrivalRate i))
        (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)).Pbase := by
  let base := AppliedModelingLib.Probability.Palm.targetPassiveProductBaseLaw
    (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkShiftInvariantLaw
      (harrivalRate i))
    (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)
  have hm : Measurable (fun x : StationaryPoissonWorkPath ×
      ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath) =>
      stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i x 0) :=
    (measurable_uncurry_stationaryClassPopulationOnSplit
      arrivalRate meanService harrivalRate i).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ x, stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i
        (base.shift time x) 0 ∂base.Pbase := by
      apply lintegral_congr
      intro x
      exact (stationaryClassPopulationOnSplit_shift
        arrivalRate meanService harrivalRate i x time).symm
    _ = _ := (base.shift_preserving time).lintegral_comp hm

/-- Little's occupation identity for the actual class arrival/departure
count. The population is the count defined above, not a rate-times-wait
definition; the equality follows by counting occupation in a unit interval. -/
theorem lintegral_stationaryClassPopulationOnSplit_eq_rate_mul_response
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n) :
    (∫⁻ x, stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i x 0 ∂
      (AppliedModelingLib.Probability.Palm.targetPassiveProductBaseLaw
        (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkShiftInvariantLaw
          (harrivalRate i))
        (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)).Pbase) =
      ENNReal.ofReal (arrivalRate i) *
        (∫⁻ z, ENNReal.ofReal (stationaryPriorityClassTaggedResponseTime meanService i z) ∂
          stationaryPriorityClassTaggedPalmMeasure arrivalRate harrivalRate i) := by
  let base := AppliedModelingLib.Probability.Palm.targetPassiveProductBaseLaw
    (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkShiftInvariantLaw
      (harrivalRate i))
    (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)
  let H := multiclassStationaryPoissonWorkClassCampbellCertificate arrivalRate harrivalRate i
  let E := ∫⁻ x, stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i x 0 ∂base.Pbase
  let g := stationaryClassResidence meanService i
  let K := fun (k : ℤ) (p : ℝ × (StationaryPoissonWorkPath ×
    ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath))) =>
      if p.1 ∈ Set.Ico (0 : ℝ) 1 then g (H.recenterAt p.2 k) (p.1 - H.baseArrivals p.2 k)
      else 0
  have hK : ∀ k : ℤ, Measurable (K k) := by
    intro k
    apply Measurable.ite (measurableSet_Ico.preimage measurable_fst)
    · exact (measurable_stationaryClassResidence meanService i).comp
        (((H.recenterAt_measurable k).comp measurable_snd).prodMk
          (measurable_fst.sub ((H.baseArrivals_measurable k).comp measurable_snd)))
    · exact measurable_const
  let G := fun p : ℝ × (StationaryPoissonWorkPath ×
    ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath)) =>
      if p.1 ∈ Set.Ico (0 : ℝ) 1 then
        stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i p.2 p.1
      else 0
  have hG : Measurable G := Measurable.ite (measurableSet_Ico.preimage measurable_fst)
    (measurable_uncurry_stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i)
    measurable_const
  letI : IsProbabilityMeasure base.Pbase := base.isProbability
  have hoccupation : AppliedModelingLib.Probability.Palm.arrivalTimeCampbellCoverage
      H g (Set.Ico (0 : ℝ) 1) = E := by
    calc
      _ = ∑' k : ℤ, ∫⁻ p, K k p ∂(MeasureTheory.volume.prod base.Pbase) :=
        AppliedModelingLib.Probability.Palm.arrivalTimeCampbellCoverage_Ico_eq_tsum_physicalTime
          H g (measurable_stationaryClassResidence meanService i) 0 1
      _ = ∫⁻ p, ∑' k : ℤ, K k p ∂(MeasureTheory.volume.prod base.Pbase) :=
        (lintegral_tsum fun k => (hK k).aemeasurable).symm
      _ = ∫⁻ p, G p ∂(MeasureTheory.volume.prod base.Pbase) := by
        apply lintegral_congr
        intro p
        by_cases hp : p.1 ∈ Set.Ico (0 : ℝ) 1
        · simp only [K, G, hp, if_true, g, stationaryClassPopulationOnSplit, H]
        · simp only [K, G, hp, if_false, tsum_zero]
      _ = ∫⁻ time : ℝ, ∫⁻ x, G (time, x) ∂base.Pbase :=
        lintegral_prod G hG.aemeasurable
      _ = ∫⁻ time : ℝ, (Set.Ico (0 : ℝ) 1).indicator (fun _ => E) time := by
        apply lintegral_congr
        intro time
        by_cases ht : time ∈ Set.Ico (0 : ℝ) 1
        · simp only [G, ht, if_true, Set.indicator_of_mem ht]
          exact lintegral_stationaryClassPopulationOnSplit_time
            arrivalRate meanService harrivalRate i time
        · simp only [G, ht, if_false, lintegral_zero, Set.indicator_of_notMem ht]
      _ = E := by
        rw [lintegral_indicator measurableSet_Ico]
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico,
          sub_zero, ENNReal.ofReal_one, mul_one]
  calc
    _ = AppliedModelingLib.Probability.Palm.arrivalTimeCampbellCoverage H g (Set.Ico 0 1) :=
      hoccupation.symm
    _ = _ := stationaryClassResidence_unit_occupation arrivalRate meanService harrivalRate i

/-- Class population on the original multiclass stationary marked input.
The class-split coordinates only distinguish the selected class; they do not
change its law or the physical arrival/departure count. -/
def stationaryClassJobPopulation
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n)
    (omega : Fin n → StationaryPoissonWorkPath) : ℝ≥0∞ :=
  stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i
    (multiclassStationaryPoissonWorkClassSplit i omega) 0

theorem measurable_stationaryClassJobPopulation
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n) :
    Measurable (stationaryClassJobPopulation arrivalRate meanService harrivalRate i) := by
  exact (measurable_uncurry_stationaryClassPopulationOnSplit
    arrivalRate meanService harrivalRate i).comp
      (measurable_const.prodMk (measurable_multiclassStationaryPoissonWorkClassSplit i))

/-- The mean actual class job count is the source arrival rate times the
source mean sojourn expression. Finiteness and nonnegativity of the actual
selected response are derived from the positive, strictly stable queue. -/
theorem lintegral_stationaryClassJobPopulation_eq_priorityPopulation
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j)
    (hmeanService : ∀ j, 0 < meanService j)
    (hstable : ∑ j, arrivalRate j * meanService j < 1) (i : Fin n) :
    (∫⁻ omega, stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega ∂
      AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
        arrivalRate) = ENNReal.ofReal (priorityPopulation arrivalRate meanService i) := by
  have hresponse : Integrable (stationaryPriorityClassTaggedResponseTime meanService i)
      (stationaryPriorityClassTaggedPalmMeasure arrivalRate harrivalRate i) :=
    integrable_stationaryPriorityClassTaggedResponseTime_of_totalStable
      arrivalRate meanService harrivalRate hmeanService hstable i
  have hnonneg : ∀ᵐ z ∂stationaryPriorityClassTaggedPalmMeasure arrivalRate harrivalRate i,
      0 ≤ stationaryPriorityClassTaggedResponseTime meanService i z := by
    filter_upwards [ae_nonneg_stationaryPriorityClassTaggedQueueWait
      arrivalRate meanService harrivalRate hmeanService hstable i,
      ae_all_stationaryPriorityClassTaggedWorkRequirementAt_positive
        arrivalRate meanService harrivalRate hmeanService i] with z hwait hservice
    have hs : 0 < stationaryPriorityClassTaggedWorkRequirement meanService i z := by
      simpa [stationaryPriorityClassTaggedWorkRequirement_eq_fullCoordinate] using hservice i 0
    unfold stationaryPriorityClassTaggedQueueWait at hwait
    change (0 : ℝ) ≤ stationaryPriorityClassTaggedResponseTime meanService i z
    linarith
  have hmean : (∫⁻ z, ENNReal.ofReal
      (stationaryPriorityClassTaggedResponseTime meanService i z) ∂
        stationaryPriorityClassTaggedPalmMeasure arrivalRate harrivalRate i) =
      ENNReal.ofReal (prioritySojournTime arrivalRate meanService i) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hresponse hnonneg]
    rw [stationaryPriorityClassTaggedExpectedResponse_eq_prioritySojournTime
      arrivalRate meanService harrivalRate hmeanService hstable i]
  have hm : Measurable (fun x : StationaryPoissonWorkPath ×
      ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath) =>
      stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i x 0) :=
    (measurable_uncurry_stationaryClassPopulationOnSplit
      arrivalRate meanService harrivalRate i).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ x, stationaryClassPopulationOnSplit arrivalRate meanService harrivalRate i x 0 ∂
        (AppliedModelingLib.Probability.Palm.targetPassiveProductBaseLaw
          (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkShiftInvariantLaw
            (harrivalRate i))
          (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)).Pbase :=
      (measurePreserving_multiclassStationaryPoissonWorkClassSplit
        arrivalRate harrivalRate i).lintegral_comp hm
    _ = _ := by
      rw [lintegral_stationaryClassPopulationOnSplit_eq_rate_mul_response,
        hmean, ← ENNReal.ofReal_mul (harrivalRate i).le]
      rfl

/-- The actual class count is almost surely finite and has the source
population as its ordinary real expectation, rather than just an identity
between possibly undefined real integrals. -/
theorem stationaryClassJobPopulation_finite_integrable_mean
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j)
    (hmeanService : ∀ j, 0 < meanService j)
    (hstable : ∑ j, arrivalRate j * meanService j < 1) (i : Fin n) :
    (∀ᵐ omega ∂AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
      arrivalRate, stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega < ∞) ∧
    Integrable (fun omega =>
      (stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega).toReal)
      (AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
        arrivalRate) ∧
    (∫ omega, (stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega).toReal ∂
      AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
        arrivalRate) = priorityPopulation arrivalRate meanService i := by
  have hm := measurable_stationaryClassJobPopulation arrivalRate meanService harrivalRate i
  have hmean := lintegral_stationaryClassJobPopulation_eq_priorityPopulation
    arrivalRate meanService harrivalRate hmeanService hstable i
  have hfinite : (∫⁻ omega,
      stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega ∂
        AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
          arrivalRate) ≠ ∞ := by rw [hmean]; exact ENNReal.ofReal_ne_top
  have hae := ae_lt_top hm hfinite
  have hnonneg : 0 ≤ priorityPopulation arrivalRate meanService i := by
    unfold priorityPopulation
    apply mul_nonneg (harrivalRate i).le
    rw [← stationaryPriorityClassTaggedExpectedResponse_eq_prioritySojournTime
      arrivalRate meanService harrivalRate hmeanService hstable i]
    apply integral_nonneg_of_ae
    filter_upwards [ae_nonneg_stationaryPriorityClassTaggedQueueWait
      arrivalRate meanService harrivalRate hmeanService hstable i,
      ae_all_stationaryPriorityClassTaggedWorkRequirementAt_positive
        arrivalRate meanService harrivalRate hmeanService i] with z hwait hservice
    have hs : 0 < stationaryPriorityClassTaggedWorkRequirement meanService i z := by
      simpa [stationaryPriorityClassTaggedWorkRequirement_eq_fullCoordinate] using hservice i 0
    unfold stationaryPriorityClassTaggedQueueWait at hwait
    change (0 : ℝ) ≤ stationaryPriorityClassTaggedResponseTime meanService i z
    linarith
  refine ⟨hae, integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfinite, ?_⟩
  rw [integral_toReal hm.aemeasurable hae, hmean, ENNReal.toReal_ofReal hnonneg]

/-- The actual stationary mean job count divided by its positive class
arrival rate is the source sojourn expression in Appendix (A-1). -/
theorem stationaryClassJobPopulation_mean_div_rate_eq_sojourn
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j)
    (hmeanService : ∀ j, 0 < meanService j)
    (hstable : ∑ j, arrivalRate j * meanService j < 1) (i : Fin n) :
    (∫ omega, (stationaryClassJobPopulation arrivalRate meanService harrivalRate i omega).toReal ∂
      AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
        arrivalRate) / arrivalRate i = prioritySojournTime arrivalRate meanService i := by
  rw [(stationaryClassJobPopulation_finite_integrable_mean
    arrivalRate meanService harrivalRate hmeanService hstable i).2.2]
  exact priorityPopulation_div_arrivalRate_eq_prioritySojournTime
    arrivalRate meanService i (harrivalRate i)

/-- A selected customer has a positive, literal completion duration once
all sufficiently remote finite queue replays give that same completion. -/
def stationaryClassCompletionCarrier
    {n : ℕ} (meanService : Fin n → ℝ) (i : Fin n) :
    Set (MulticlassStationaryPoissonWorkClassTaggedSample (Fin n) i) :=
  {z | 0 < stationaryPriorityClassTaggedResponseTime meanService i z ∧
    ∃ threshold : ℕ, ∀ horizon : ℕ, threshold ≤ horizon →
      (stationaryPriorityClassTaggedFiniteReplayPostArrivalResponseTime meanService i z
        (horizon : ℝ) (horizon : ℝ)).getD 0 =
          stationaryPriorityClassTaggedResponseTime meanService i z}

theorem measurableSet_stationaryClassCompletionCarrier
    {n : ℕ} (meanService : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (stationaryClassCompletionCarrier meanService i) := by
  have hset : stationaryClassCompletionCarrier meanService i =
      {z | 0 < stationaryPriorityClassTaggedResponseTime meanService i z} ∩
      ⋃ threshold : ℕ, ⋂ horizon : ℕ, ⋂ (_ : threshold ≤ horizon),
        {z | (stationaryPriorityClassTaggedFiniteReplayPostArrivalResponseTime
          meanService i z (horizon : ℝ) (horizon : ℝ)).getD 0 =
            stationaryPriorityClassTaggedResponseTime meanService i z} := by
    ext z
    simp only [stationaryClassCompletionCarrier, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_iInter]
  rw [hset]
  apply (measurableSet_lt measurable_const
    (measurable_stationaryPriorityClassTaggedResponseTime meanService i)).inter
  apply MeasurableSet.iUnion
  intro threshold
  apply MeasurableSet.iInter
  intro horizon
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_eq_fun
    (measurable_stationaryPriorityClassTaggedFiniteReplayPostArrivalResponseTime_getD
      meanService i (horizon : ℝ) (horizon : ℝ))
    (measurable_stationaryPriorityClassTaggedResponseTime meanService i)

/-- Positive service and strict stability give actual completion semantics
under the selected Palm law, without an additional response certificate. -/
theorem ae_mem_stationaryClassCompletionCarrier
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j)
    (hmeanService : ∀ j, 0 < meanService j)
    (hstable : ∑ j, arrivalRate j * meanService j < 1) (i : Fin n) :
    ∀ᵐ z ∂stationaryPriorityClassTaggedPalmMeasure arrivalRate harrivalRate i,
      z ∈ stationaryClassCompletionCarrier meanService i := by
  filter_upwards [ae_eventually_stationaryPriorityClassTaggedFiniteReplayPostArrivalResponseTime_getD_eq
    arrivalRate meanService harrivalRate hmeanService hstable i,
    ae_nonneg_stationaryPriorityClassTaggedQueueWait
      arrivalRate meanService harrivalRate hmeanService hstable i,
    ae_all_stationaryPriorityClassTaggedWorkRequirementAt_positive
      arrivalRate meanService harrivalRate hmeanService i] with z hreplay hwait hservice
  refine ⟨?_, Filter.eventually_atTop.1 hreplay⟩
  have hs : 0 < stationaryPriorityClassTaggedWorkRequirement meanService i z := by
    simpa [stationaryPriorityClassTaggedWorkRequirement_eq_fullCoordinate] using hservice i 0
  unfold stationaryPriorityClassTaggedQueueWait at hwait
  linarith

/-- On the completion carrier, the observations are genuine completed jobs,
not the zero default of an absent completion ledger entry. -/
theorem mem_stationaryClassCompletionCarrier_eventually_completed
    {n : ℕ} (meanService : Fin n → ℝ) (i : Fin n)
    (z : MulticlassStationaryPoissonWorkClassTaggedSample (Fin n) i)
    (hz : z ∈ stationaryClassCompletionCarrier meanService i) :
    ∀ᶠ horizon : ℕ in Filter.atTop,
      stationaryPriorityClassTaggedFiniteReplayPostArrivalResponseTime meanService i z
        (horizon : ℝ) (horizon : ℝ) =
          some (stationaryPriorityClassTaggedResponseTime meanService i z) := by
  rcases hz with ⟨hpositive, threshold, hthreshold⟩
  apply Filter.eventually_atTop.2
  refine ⟨threshold, ?_⟩
  intro horizon hhorizon
  have h := hthreshold horizon hhorizon
  cases hobs : stationaryPriorityClassTaggedFiniteReplayPostArrivalResponseTime meanService i z
      (horizon : ℝ) (horizon : ℝ) with
  | none => simp only [hobs, Option.getD_none] at h; linarith
  | some value => simpa only [hobs, Option.getD_some] using congrArg some h

/-- A Borel full-Palm property holds at every original class arrival almost
surely. The exceptional labelled arrivals have zero Campbell intensity on
the entire physical line; no independent arrival-wise assumption is used. -/
theorem ae_forall_stationaryClassRecenter_mem_of_palm_ae
    {n : ℕ} (arrivalRate : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j) (i : Fin n)
    (s : Set (MulticlassStationaryPoissonWorkClassTaggedSample (Fin n) i))
    (hs : MeasurableSet s)
    (hfull : ∀ᵐ z ∂stationaryPriorityClassTaggedPalmMeasure arrivalRate harrivalRate i,
      z ∈ s) :
    ∀ᵐ x ∂(AppliedModelingLib.Probability.Palm.targetPassiveProductBaseLaw
      (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkShiftInvariantLaw
        (harrivalRate i))
      (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)).Pbase,
      ∀ k : ℤ, (multiclassStationaryPoissonWorkClassCampbellCertificate
        arrivalRate harrivalRate i).recenterAt x k ∈ s := by
  classical
  let H := multiclassStationaryPoissonWorkClassCampbellCertificate arrivalRate harrivalRate i
  let base := AppliedModelingLib.Probability.Palm.targetPassiveProductBaseLaw
    (AppliedModelingLib.Probability.Queueing.stationaryPoissonWorkShiftInvariantLaw
      (harrivalRate i))
    (multiclassStationaryPoissonWorkRestLaw arrivalRate harrivalRate i)
  let f : MulticlassStationaryPoissonWorkClassTaggedSample (Fin n) i → ℝ≥0∞ :=
    fun z => if z ∈ s then 0 else 1
  have hf : Measurable f := Measurable.ite hs measurable_const measurable_const
  have hz : (∫⁻ z, f z ∂stationaryPriorityClassTaggedPalmMeasure
      arrivalRate harrivalRate i) = 0 := by
    apply (lintegral_eq_zero_iff hf).2
    filter_upwards [hfull] with z hzs
    simp [f, hzs]
  have hfinite : (∫⁻ z, f z ∂stationaryPriorityClassTaggedPalmMeasure
      arrivalRate harrivalRate i) ≠ ∞ := by rw [hz]; exact ENNReal.zero_ne_top
  have hintensity := arrivalTimeCampbellIntensity_multiclassStationaryPoissonWorkClass_eq_rate_smul_volume
    arrivalRate harrivalRate i f hf hfinite
  change AppliedModelingLib.Probability.Palm.arrivalTimeCampbellIntensity H f =
    (ENNReal.ofReal (arrivalRate i) *
      (∫⁻ z, f z ∂stationaryPriorityClassTaggedPalmMeasure arrivalRate harrivalRate i)) •
        (MeasureTheory.volume : Measure ℝ) at hintensity
  rw [hz, mul_zero, zero_smul] at hintensity
  let bad := fun x : StationaryPoissonWorkPath ×
    ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath) => ∑' k : ℤ, f (H.recenterAt x k)
  have hbad : Measurable bad := by
    apply Measurable.ennreal_tsum
    intro k
    exact hf.comp (H.recenterAt_measurable k)
  have hbadIntegral : (∫⁻ x, bad x ∂base.Pbase) = 0 := by
    have h := AppliedModelingLib.Probability.Palm.arrivalTimeCampbellIntensity_apply_eq_lintegral_tsum
      H f hf Set.univ MeasurableSet.univ
    rw [hintensity] at h
    simpa [AppliedModelingLib.Probability.Palm.arrivalTimeCampbellSetWeightedSummand,
      bad] using h.symm
  have hae := (lintegral_eq_zero_iff hbad).1 hbadIntegral
  filter_upwards [hae] with x hx
  intro k
  by_contra hnot
  change ¬ H.recenterAt x k ∈ s at hnot
  change bad x = 0 at hx
  have hle : f (H.recenterAt x k) ≤ bad x := ENNReal.le_tsum k
  have hfvalue : f (H.recenterAt x k) = 1 := if_neg hnot
  rw [hfvalue, hx] at hle
  exact (not_le_of_gt zero_lt_one) hle

/-- Almost every original stationary input has genuine finite-replay
completion semantics at every arrival of the selected class. Consequently
the population count above uses actual customer departures. -/
theorem ae_forall_stationaryClass_arrival_eventually_completed
    {n : ℕ} (arrivalRate meanService : Fin n → ℝ)
    (harrivalRate : ∀ j, 0 < arrivalRate j)
    (hmeanService : ∀ j, 0 < meanService j)
    (hstable : ∑ j, arrivalRate j * meanService j < 1) (i : Fin n) :
    ∀ᵐ omega ∂AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
      arrivalRate, ∀ k : ℤ,
      ∀ᶠ horizon : ℕ in Filter.atTop,
        stationaryPriorityClassTaggedFiniteReplayPostArrivalResponseTime meanService i
          ((multiclassStationaryPoissonWorkClassCampbellCertificate
            arrivalRate harrivalRate i).recenterAt
              (multiclassStationaryPoissonWorkClassSplit i omega) k)
          (horizon : ℝ) (horizon : ℝ) =
            some (stationaryPriorityClassTaggedResponseTime meanService i
              ((multiclassStationaryPoissonWorkClassCampbellCertificate
                arrivalRate harrivalRate i).recenterAt
                  (multiclassStationaryPoissonWorkClassSplit i omega) k)) := by
  let H := multiclassStationaryPoissonWorkClassCampbellCertificate arrivalRate harrivalRate i
  let good : Set (StationaryPoissonWorkPath ×
      ({j : Fin n // j ≠ i} → StationaryPoissonWorkPath)) :=
    {x | ∀ k : ℤ, H.recenterAt x k ∈ stationaryClassCompletionCarrier meanService i}
  have hgood : MeasurableSet good := by
    have heq : good = ⋂ k : ℤ, (H.recenterAt · k) ⁻¹'
        stationaryClassCompletionCarrier meanService i := by ext x; simp [good]
    rw [heq]
    exact MeasurableSet.iInter fun k =>
      (measurableSet_stationaryClassCompletionCarrier meanService i).preimage
        (H.recenterAt_measurable k)
  have hbase := ae_forall_stationaryClassRecenter_mem_of_palm_ae
    arrivalRate harrivalRate i (stationaryClassCompletionCarrier meanService i)
    (measurableSet_stationaryClassCompletionCarrier meanService i)
    (ae_mem_stationaryClassCompletionCarrier arrivalRate meanService harrivalRate
      hmeanService hstable i)
  let mp := measurePreserving_multiclassStationaryPoissonWorkClassSplit
    arrivalRate harrivalRate i
  have hmap : ∀ᵐ x ∂Measure.map (multiclassStationaryPoissonWorkClassSplitEquiv i)
      (AppliedModelingLib.Probability.PoissonProcess.multiclassStationaryPoissonWorkMeasure
        arrivalRate), x ∈ good := by rw [mp.map_eq]; exact hbase
  have horiginal := (ae_map_iff mp.measurable.aemeasurable hgood).1 hmap
  filter_upwards [horiginal] with omega homega
  intro k
  exact mem_stationaryClassCompletionCarrier_eventually_completed
    meanService i _ (homega k)

end
end MendelsonWhang1990PriorityPricing

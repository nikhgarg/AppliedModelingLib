import GN21DriverSurgePricing.SourcePayoutMomentBoundary

/-!
# Nonnegative unbounded payouts on the actual source calendar

Bounded price clips use the same chronological accepted-trip histories.
Their finite-moment earnings limits can therefore give lower bounds for a
nonintegrable nonnegative payout without imposing a moment on that payout.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace GN21DriverSurgePricing.SourceInfinitePayoutEarnings
open CalendarHistoryEarnings SourcePayoutMomentBoundary

/-- A globally nonnegative payout bounded by the natural clipping level. -/
def clippedPayout (w : PricingFunction) (n : ℕ) (tau : ℝ) : ℝ :=
  min (max (w tau) 0) n

theorem clippedPayout_integrable (mu : Measure TripLength) [IsFiniteMeasure mu]
    {w : PricingFunction} (hw : Measurable w) (n : ℕ) :
    Integrable (clippedPayout w n) mu := by
  apply Integrable.of_bound
    ((hw.max measurable_const).min measurable_const).aestronglyMeasurable (n : ℝ)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg n))]
    exact min_le_right _ _

private theorem clippedPayout_tendsto (w : PricingFunction) (x : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (clippedPayout w n x)) atTop
      (𝓝 (ENNReal.ofReal (w x))) := by
  have hlarge : ∀ᶠ n : ℕ in atTop, max (w x) 0 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  apply tendsto_const_nhds.congr'
  filter_upwards [hlarge] with n hn
  dsimp [clippedPayout]
  rw [min_eq_left hn]
  by_cases hx : 0 ≤ w x
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx)]
    simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]

/-- If a nonnegative measurable payout lacks an integrable first moment,
the finite means of its bounded nonnegative clips are unbounded. -/
theorem clippedPayout_integrals_unbounded (mu : Measure TripLength) [IsFiniteMeasure mu]
    {w : PricingFunction} (hw : Measurable w) (hnonneg : 0 ≤ᵐ[mu] w)
    (hnot : ¬ Integrable w mu) :
    ∀ B : ℝ, ∃ n : ℕ, B < ∫ tau, clippedPayout w n tau ∂mu := by
  have htop : (∫⁻ x, ENNReal.ofReal (w x) ∂mu) = ⊤ := by
    by_contra h
    exact hnot ((lintegral_ofReal_ne_top_iff_integrable
      hw.aestronglyMeasurable hnonneg).mp h)
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (μ := mu) (f := fun n x => ENNReal.ofReal (clippedPayout w n x))
    (fun n => (((hw.max measurable_const).min measurable_const).ennreal_ofReal).aemeasurable)
    (ae_of_all _ fun x n m hnm => ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (Nat.cast_le.mpr hnm)))
    (ae_of_all _ (clippedPayout_tendsto w))
  rw [htop] at hlim
  intro B
  by_contra h
  push Not at h
  have hb : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (clippedPayout w n x) ∂mu) ≤ ENNReal.ofReal B := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (clippedPayout_integrable mu hw n)
      (ae_of_all _ fun x => le_min (le_max_right _ _) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (h n)
  have hle := le_of_tendsto' hlim hb
  exact (not_le_of_gt (ENNReal.ofReal_lt_top : ENNReal.ofReal B < ⊤)) hle

private theorem historyAcceptedEarning_mono_of_valid
    (v w : Fin 2 → PricingFunction)
    (hvw : ∀ state tau, 0 ≤ tau → v state tau ≤ w state tau)
    (hs : List History) (hvalid : ∀ h ∈ hs, validRecord h) (t : ℝ) :
    historyAcceptedEarning v hs t ≤ historyAcceptedEarning w hs t := by
  induction hs generalizing t with
  | nil => exact le_rfl
  | cons h hs ih =>
    have hh := hvalid h (by simp)
    have ht := ih (fun z hz => hvalid z (by simp [hz])) (t-recordTime h)
    apply add_le_add ?_ ht
    rcases h with ⟨state,h⟩
    cases h with
    | inl elapsed => exact le_rfl
    | inr z =>
      dsimp [acceptedReward]
      split_ifs
      · exact hvw state z.2.2 hh.2
      · exact le_rfl

/-- Price comparisons hold on the very same accepted-request histories,
including all unfinished trips and their source acceptance-time payments. -/
theorem calendarEarning_mono_of_valid (v w : Fin 2 → PricingFunction)
    (hvw : ∀ state tau, 0 ≤ tau → v state tau ≤ w state tau)
    (cycles : ℕ → List History) (hvalid : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (t : ℝ) : calendarEarning v cycles t ≤ calendarEarning w cycles t := by
  exact historyAcceptedEarning_mono_of_valid v w hvw _
    (historyPrefix_valid cycles hvalid _) t

/-- Bounded nonnegative price clips are below the original nonnegative payout
on one common full-measure event of actual chronological histories. -/
theorem ae_clipped_calendarEarning_le
    (muI muJ : Measure TripLength) [IsProbabilityMeasure muI] [IsProbabilityMeasure muJ]
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (haI : 0 < arrivalI) (haJ : 0 < arrivalJ)
    (hsIJ : 0 < switchIJ) (hsJI : 0 < switchJI)
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hp : ∀ state, MeasurableSet (policy state)) (hsub : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state, 0 < singleStateTripMass (gn21CycleMarkLaw muI muJ state) acceptAllPolicy)
    (w : Fin 2 → PricingFunction) (hw : ∀ state tau, 0 ≤ tau → 0 ≤ w state tau) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure muI muJ arrivalI arrivalJ switchIJ switchJI,
      ∀ (n : ℕ) (t : ℝ),
        nullableCalendarEarning muI muJ initial (fun state => clippedPayout (w state) n) policy seed t ≤
          nullableCalendarEarning muI muJ initial w policy seed t := by
  filter_upwards [ae_nullableCycleHistories_valid muI muJ arrivalI arrivalJ switchIJ switchJI
    haI haJ hsIJ hsJI initial policy hp hsub hcarrier] with seed hvalid
  intro n t
  apply calendarEarning_mono_of_valid _ _ ?_ _ hvalid t
  intro state tau htau
  exact (min_le_left _ _).trans_eq (max_eq_left (hw state tau htau))

/-- Linear non-surge payout and the source-admissible oscillatory payout in
the second state. This pair does not assert an optimal-policy or surge comparison. -/
def linearAndOscillatingPrices (state : Fin 2) : PricingFunction :=
  if state = 0 then fun tau => tau else oscillatingPayout

private theorem example_prices_measurable (state : Fin 2) :
    Measurable (linearAndOscillatingPrices state) := by
  unfold linearAndOscillatingPrices
  split_ifs
  · exact measurable_id
  · exact oscillatingPayout_continuous.measurable

private theorem example_prices_nonneg (state : Fin 2) (tau : ℝ) (htau : 0 ≤ tau) :
    0 ≤ linearAndOscillatingPrices state tau := by
  unfold linearAndOscillatingPrices
  split_ifs
  · exact htau
  · rcases eq_or_lt_of_le htau with h | h
    · subst tau
      simp [oscillatingPayout]
    · exact (oscillatingPayout_pos h).le

private theorem momentTripLaw_restrict_positive :
    momentTripLaw.restrict acceptAllPolicy = momentTripLaw := by
  have hz : momentTripLaw (Iic 0) = 0 :=
    (AppliedModelingLib.Probability.Exponential.Model.mk 1 (by norm_num)).measure_Iic_zero
  have hae : ∀ᵐ x ∂momentTripLaw, x ∈ Ioi (0 : ℝ) := by
    simpa only [← compl_Iic] using (measure_eq_zero_iff_ae_notMem.mp hz)
  exact Measure.restrict_eq_self_of_ae_mem hae

private theorem example_carrier (state : Fin 2) :
    0 < singleStateTripMass (gn21CycleMarkLaw momentTripLaw momentTripLaw state) acceptAllPolicy := by
  fin_cases state <;> norm_num [gn21CycleMarkLaw,singleStateTripMass,momentTripLaw_source_domain.1]

private theorem clipped_aggregate_rate (n : ℕ) :
    gn21MeasuredAggregateRewardPrimitives momentTripLaw momentTripLaw 1 1 1 1
      (clippedPayout (linearAndOscillatingPrices 0) n)
      (clippedPayout (linearAndOscillatingPrices 1) n) acceptAllPolicy acceptAllPolicy =
      ((∫ tau, clippedPayout (fun x => x) n tau ∂momentTripLaw) +
        ∫ tau, clippedPayout oscillatingPayout n tau ∂momentTripLaw)/4 := by
  have hQ := gn21ExitWeightIntegral_pos_of_switch_pos momentTripLaw 1 1 1 acceptAllPolicy
    (by norm_num) (by norm_num) (by norm_num) measurableSet_Ioi Subset.rfl
  unfold gn21MeasuredAggregateRewardPrimitives gn21AggregateDynamicReward
    gn21ScaledStateTime gn21ScaledStateEarning singleStateTripTime singleStateTripPayment
  simp only [momentTripLaw_restrict_positive,momentTripLaw_source_domain.2.2,one_mul,
    linearAndOscillatingPrices,if_true,if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  field_simp [ne_of_gt hQ]
  <;> ring

/-- Every bounded clipping has its derived finite-moment earnings limit on
the actual source calendar, from either initial state. -/
theorem ae_clipped_exponential_calendar_rate (initial : Fin 2) (n : ℕ) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure momentTripLaw momentTripLaw 1 1 1 1,
      Tendsto (fun t : ℝ => nullableCalendarEarning momentTripLaw momentTripLaw initial
        (fun state => clippedPayout (linearAndOscillatingPrices state) n)
        (fun _ => acceptAllPolicy) seed t/t) atTop
      (𝓝 (((∫ tau, clippedPayout (fun x => x) n tau ∂momentTripLaw) +
        ∫ tau, clippedPayout oscillatingPayout n tau ∂momentTripLaw)/4)) := by
  have h := InitialStateRewardBridge.ae_calendar_lifetime_rate_eq_aggregate
    momentTripLaw momentTripLaw 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    initial (fun state => clippedPayout (linearAndOscillatingPrices state) n)
    (fun _ => acceptAllPolicy) (fun _ => measurableSet_Ioi) (fun _ => Subset.rfl)
    example_carrier
    (fun state => ((example_prices_measurable state).max measurable_const).min measurable_const)
    (fun state => by fin_cases state <;> exact momentTripLaw_source_domain.2.1)
    (fun state => by
      have hi : IntegrableOn (clippedPayout (linearAndOscillatingPrices state) n)
          acceptAllPolicy momentTripLaw :=
        (clippedPayout_integrable momentTripLaw (example_prices_measurable state) n).integrableOn
      fin_cases state <;> exact hi)
  filter_upwards [h] with seed hs
  simpa only [clipped_aggregate_rate] using hs.1

/-- For the actual exponential trip law and acceptance-time histories, the
source-admissible nonintegrable payout produces a rate diverging to positive
infinity. The proof uses only bounded clips and their finite calendar limits. -/
theorem ae_exponential_calendar_rate_atTop (initial : Fin 2) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure momentTripLaw momentTripLaw 1 1 1 1,
      Tendsto (fun t : ℝ => nullableCalendarEarning momentTripLaw momentTripLaw initial
        linearAndOscillatingPrices (fun _ => acceptAllPolicy) seed t/t) atTop atTop := by
  have hnonneg : 0 ≤ᵐ[momentTripLaw] oscillatingPayout := by
    have hz : momentTripLaw (Iic 0) = 0 :=
      (AppliedModelingLib.Probability.Exponential.Model.mk 1 (by norm_num)).measure_Iic_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
    exact (oscillatingPayout_pos (lt_of_not_ge hx)).le
  have hnot : ¬ Integrable oscillatingPayout momentTripLaw :=
    fun hi => oscillatingPayout_not_integrable hi.integrableOn
  have hunbounded : ∀ B : ℝ, ∃ n : ℕ,
      B < ((∫ tau, clippedPayout (fun x => x) n tau ∂momentTripLaw) +
        ∫ tau, clippedPayout oscillatingPayout n tau ∂momentTripLaw)/4 := by
    intro B
    obtain ⟨n,hn⟩ := clippedPayout_integrals_unbounded momentTripLaw
      oscillatingPayout_continuous.measurable hnonneg hnot (4*B)
    have hlinear : 0 ≤ ∫ tau, clippedPayout (fun x => x) n tau ∂momentTripLaw :=
      integral_nonneg fun x => le_min (le_max_right _ _) (Nat.cast_nonneg n)
    exact ⟨n,by linarith⟩
  have hall := eventually_countable_forall.mpr (ae_clipped_exponential_calendar_rate initial)
  have hmono := ae_clipped_calendarEarning_le momentTripLaw momentTripLaw 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) initial
    (fun _ => acceptAllPolicy) (fun _ => measurableSet_Ioi) (fun _ => Subset.rfl)
    example_carrier linearAndOscillatingPrices example_prices_nonneg
  filter_upwards [hall,hmono] with seed hs hm
  apply tendsto_atTop.2
  intro B
  obtain ⟨n,hn⟩ := hunbounded B
  have he := (hs n).eventually (lt_mem_nhds hn)
  filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with t ht hpos
  exact ht.le.trans (div_le_div_of_nonneg_right (hm n t) hpos.le)

/-- Infinite earnings are recorded by the extended-real source liminf,
separately from the totalized real-valued liminf used in finite-moment APIs. -/
theorem ae_exponential_calendar_EReal_liminf_top (initial : Fin 2) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure momentTripLaw momentTripLaw 1 1 1 1,
      Filter.liminf (fun t : ℝ =>
        ((nullableCalendarEarning momentTripLaw momentTripLaw initial
          linearAndOscillatingPrices (fun _ => acceptAllPolicy) seed t/t : ℝ) : EReal)) atTop = ⊤ := by
  filter_upwards [ae_exponential_calendar_rate_atTop initial] with seed hs
  exact (EReal.tendsto_coe_nhds_top_iff.mpr hs).liminf_eq

end GN21DriverSurgePricing.SourceInfinitePayoutEarnings

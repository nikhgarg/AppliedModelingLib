import GN21DriverSurgePricing.SourceInfinitePayoutEarnings
import GN21DriverSurgePricing.DomainBridge
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Strict surge for the original linear and oscillatory payouts

The bounded open policy accepts original state-two payouts, with finite
payment and time means. It beats the uniform upper bound for every feasible
linear state-one policy, including null acceptance. These are the expected
state reward rates of the existing source-domain predicate; no actual
all-real single-state calendar limit is asserted here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace GN21DriverSurgePricing.SourceOriginalPriceStrictSurge
open SourcePayoutMomentBoundary SourceInfinitePayoutEarnings

/-- A bounded open acceptance set for the original state-two payout. -/
def boundedOriginalPolicy : TripPolicy := Ioo 0 (2*Real.pi)

theorem boundedOriginalPolicy_feasible :
    boundedOriginalPolicy ⊆ acceptAllPolicy ∧ IsOpen boundedOriginalPolicy := by
  exact ⟨fun _ hx => hx.1,isOpen_Ioo⟩

/-- Both original policy moments follow from the actual exponential law
and continuity of the original payout on a compact interval. -/
theorem boundedOriginalPolicy_moments :
    IntegrableOn (fun tau : TripLength => tau) boundedOriginalPolicy momentTripLaw ∧
      IntegrableOn oscillatingPayout boundedOriginalPolicy momentTripLaw := by
  refine ⟨momentTripLaw_source_domain.2.1.mono_set boundedOriginalPolicy_feasible.1,?_⟩
  exact (oscillatingPayout_continuous.integrableOn_Icc
    (μ := momentTripLaw) (a := 0) (b := 2*Real.pi)).mono_set Ioo_subset_Icc_self

private theorem oscillatory_component_integral :
    (∫ tau in boundedOriginalPolicy, Real.exp tau*(1-Real.cos tau) ∂momentTripLaw) =
      2*Real.pi := by
  change (∫ tau in boundedOriginalPolicy, Real.exp tau*(1-Real.cos tau)
    ∂volume.withDensity (gammaPDF 1 1)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (f := gammaPDF 1 1)
    (s := boundedOriginalPolicy)
    (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 1))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
    (fun tau => Real.exp tau*(1-Real.cos tau)) measurableSet_Ioo]
  have heq : (∫ tau in boundedOriginalPolicy,
      (gammaPDF 1 1 tau).toReal • (Real.exp tau*(1-Real.cos tau))) =
      ∫ tau in boundedOriginalPolicy, (1-Real.cos tau) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro tau htau
    change (exponentialPDF 1 tau).toReal * (Real.exp tau*(1-Real.cos tau)) = _
    rw [exponentialPDF_of_nonneg htau.1.le,ENNReal.toReal_ofReal (by positivity)]
    simp only [one_mul]
    rw [← mul_assoc,← Real.exp_add]
    simp
  rw [heq]
  change (∫ tau in Ioo (0 : ℝ) (2*Real.pi), (1-Real.cos tau)) = _
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*Real.pi),
    intervalIntegral.integral_sub intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_cos]
  simp

/-- Density cancellation leaves one complete oscillation of `1-cos`.
The payout is the original price, with no clipping or replacement. -/
theorem boundedOriginalPolicy_payment_eq_time_add_two_pi :
    singleStateTripPayment momentTripLaw oscillatingPayout boundedOriginalPolicy =
      singleStateTripTime momentTripLaw boundedOriginalPolicy + 2*Real.pi := by
  have hcomp : IntegrableOn (fun tau : ℝ => Real.exp tau*(1-Real.cos tau))
      boundedOriginalPolicy momentTripLaw := by
    have hc : Continuous (fun tau : ℝ => Real.exp tau*(1-Real.cos tau)) := by fun_prop
    exact (hc.integrableOn_Icc (μ := momentTripLaw) (a := 0) (b := 2*Real.pi)).mono_set
      Ioo_subset_Icc_self
  unfold singleStateTripPayment oscillatingPayout
  rw [integral_add boundedOriginalPolicy_moments.1 hcomp,oscillatory_component_integral]
  rfl

private theorem positive_restriction :
    momentTripLaw.restrict acceptAllPolicy = momentTripLaw := by
  have hz : momentTripLaw (Iic 0) = 0 :=
    (AppliedModelingLib.Probability.Exponential.Model.mk 1 (by norm_num)).measure_Iic_zero
  have hae : ∀ᵐ x ∂momentTripLaw, x ∈ Ioi (0 : ℝ) := by
    simpa only [← compl_Iic] using (measure_eq_zero_iff_ae_notMem.mp hz)
  exact Measure.restrict_eq_self_of_ae_mem hae

theorem boundedOriginalPolicy_time_le_one :
    singleStateTripTime momentTripLaw boundedOriginalPolicy ≤ 1 := by
  have h := singleStateTripTime_le_acceptAll_of_subset momentTripLaw boundedOriginalPolicy
    momentTripLaw_source_domain.2.1 boundedOriginalPolicy_feasible.1
  simpa only [singleStateTripTime,positive_restriction,momentTripLaw_source_domain.2.2] using h

theorem boundedOriginalPolicy_mass_pos :
    0 < singleStateTripMass momentTripLaw boundedOriginalPolicy := by
  have hn := singleStateTripMass_nonneg momentTripLaw boundedOriginalPolicy
  have ht := singleStateTripTime_nonneg_of_subset_acceptAll momentTripLaw boundedOriginalPolicy
    measurableSet_Ioo boundedOriginalPolicy_feasible.1
  by_contra h
  have hz : singleStateTripMass momentTripLaw boundedOriginalPolicy = 0 :=
    le_antisymm (le_of_not_gt h) hn
  have hm := measure_zero_of_singleStateTripMass_eq_zero_of_ne_top hz (measure_ne_top _ _)
  have hp := singleStateTripPayment_eq_zero_of_measure_zero momentTripLaw oscillatingPayout
    boundedOriginalPolicy hm
  rw [boundedOriginalPolicy_payment_eq_time_add_two_pi] at hp
  have hpi := Real.pi_pos
  linarith

/-- A finite expected-rate witness to strict surge, using the bounded open
policy with the unmodified original oscillatory payout. -/
theorem boundedOriginalPolicy_rate_gt_one :
    1 < gn21MeasuredStateRewardRate momentTripLaw 1 oscillatingPayout boundedOriginalPolicy := by
  have hm := boundedOriginalPolicy_mass_pos
  rw [gn21MeasuredStateRewardRate_eq_scaled_primitives momentTripLaw 1 oscillatingPayout
    boundedOriginalPolicy (ne_of_gt hm) (by simpa using ne_of_gt hm)]
  simp only [gn21ScaledStateEarning,gn21ScaledStateTime,one_mul]
  have ht := singleStateTripTime_nonneg_of_subset_acceptAll momentTripLaw boundedOriginalPolicy
    measurableSet_Ioo boundedOriginalPolicy_feasible.1
  apply (lt_div_iff₀ (by linarith : 0 < 1+singleStateTripTime momentTripLaw boundedOriginalPolicy)).2
  rw [boundedOriginalPolicy_payment_eq_time_add_two_pi]
  have hpi := Real.pi_gt_three
  linarith

/-- Every feasible measurable linear-price policy has rate at most one.
A zero-mass acceptance set is handled by its zero payment, without dividing
by a null normalized conditional moment. -/
theorem linear_policy_rate_le_one (policy : TripPolicy)
    (hp : MeasurableSet policy) (hsub : policy ⊆ acceptAllPolicy) :
    gn21MeasuredStateRewardRate momentTripLaw 1 (fun tau => tau) policy ≤ 1 := by
  by_cases hm : singleStateTripMass momentTripLaw policy = 0
  · have hz := measure_zero_of_singleStateTripMass_eq_zero_of_ne_top hm (measure_ne_top _ _)
    have hpay := singleStateTripPayment_eq_zero_of_measure_zero momentTripLaw (fun tau => tau) policy hz
    rw [gn21MeasuredStateRewardRate_eq_zero_of_payment_zero _ _ _ _ hpay]
    norm_num
  · have hmpos : 0 < singleStateTripMass momentTripLaw policy :=
      lt_of_le_of_ne (singleStateTripMass_nonneg _ _) (Ne.symm hm)
    exact gn21MeasuredStateRewardRate_le_of_pointwise_payment_le_rate momentTripLaw 1
      (fun tau => tau) policy 1 (by norm_num) hp hsub hmpos
      (momentTripLaw_source_domain.2.1.mono_set hsub)
      (momentTripLaw_source_domain.2.1.mono_set hsub) (by norm_num) (by intro tau htau; simp)

/-- The same original prices as the infinite-calendar example satisfy the
existing expected-rate source strict-surge predicate. The witness accepts
original prices on a bounded open set; it is not an optimal-policy premise. -/
theorem original_prices_strict_surge :
    gn21SourceSurgeStateDominance (fun _ => momentTripLaw) (fun _ => 1)
      linearAndOscillatingPrices := by
  refine ⟨boundedOriginalPolicy,boundedOriginalPolicy_feasible.1,
    boundedOriginalPolicy_feasible.2,?_⟩
  intro policy hsub hopen
  simpa [linearAndOscillatingPrices] using
    (linear_policy_rate_le_one policy hopen.measurableSet hsub).trans_lt
      boundedOriginalPolicy_rate_gt_one

end GN21DriverSurgePricing.SourceOriginalPriceStrictSurge

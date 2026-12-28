import GN21DriverSurgePricing.SourcePayoutGrowthBridge
import AppliedModelingLib.Foundations.Probability.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The moment boundary of the source price assumptions

A continuous positive payout can have a finite upper asymptotic ratio liminf
without a finite payment moment, even for an atomless positive trip law with
finite mean. The example concerns integrability, not a calendar earnings limit.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace GN21DriverSurgePricing.SourcePayoutMomentBoundary

/-- A positive linear payment plus nonnegative oscillatory exponential peaks. -/
def oscillatingPayout (tau : ℝ) : ℝ :=
  tau + Real.exp tau * (1-Real.cos tau)

/-- The trip distribution is the rate-one exponential probability law. -/
def momentTripLaw : Measure TripLength := expMeasure 1

instance : IsProbabilityMeasure momentTripLaw :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance : NoAtoms momentTripLaw := by
  change NoAtoms (volume.withDensity (gammaPDF 1 1))
  infer_instance

theorem oscillatingPayout_continuous : Continuous oscillatingPayout := by
  unfold oscillatingPayout
  fun_prop

theorem oscillatingPayout_pos {tau : ℝ} (htau : 0 < tau) :
    0 < oscillatingPayout tau := by
  have hcos := Real.cos_le_one tau
  have hexp := Real.exp_pos tau
  dsimp [oscillatingPayout]
  nlinarith

/-- The price meets the printed upper liminf bound, using the arbitrarily large
lengths at which the oscillatory term vanishes. -/
theorem oscillatingPayout_source_growth :
    Filter.liminf (fun tau : ℝ => ((oscillatingPayout tau/tau : ℝ) : EReal)) atTop ≤ 1 := by
  apply Filter.liminf_le_of_frequently_le'
  rw [frequently_atTop]
  intro a
  obtain ⟨n,hn⟩ := exists_nat_gt (max a 1 / (2*Real.pi))
  have hp : 0 < 2*Real.pi := by positivity
  have ht : max a 1 < (n : ℝ)*(2*Real.pi) := (div_lt_iff₀ hp).mp hn
  have hpos : 0 < (n : ℝ)*(2*Real.pi) := lt_trans (by simp) ht
  refine ⟨(n : ℝ)*(2*Real.pi),(le_max_left a 1).trans ht.le,?_⟩
  simp [oscillatingPayout,Real.cos_nat_mul_two_pi,ne_of_gt hpos]

private theorem not_integrable_one_sub_cos :
    ¬ IntegrableOn (fun x : ℝ => 1-Real.cos x) (Ioi 0) volume := by
  intro hint
  let J := ∫ x in Ioi (0 : ℝ), (1-Real.cos x)
  let T := |J|+2
  have hT : 0 < T := by dsimp [T]; positivity
  have hmono : (∫ x in Ioc (0 : ℝ) T, (1-Real.cos x)) ≤ J :=
    setIntegral_mono_set hint (ae_of_all _ fun x => sub_nonneg.mpr (Real.cos_le_one x))
      (ae_of_all _ fun _ hx => hx.1)
  have heq : (∫ x in Ioc (0 : ℝ) T, (1-Real.cos x)) = T-Real.sin T := by
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_sub (intervalIntegrable_const)
        (Real.continuous_cos.intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_cos]
    simp
  rw [heq] at hmono
  have hsin := Real.sin_le_one T
  have hJ := le_abs_self J
  dsimp [T] at hmono
  linarith

/-- All trips are strictly positive, the law is atomless, and its first moment
is finite (indeed, one). These are properties of the actual trip law. -/
theorem momentTripLaw_source_domain :
    momentTripLaw acceptAllPolicy = 1 ∧
      IntegrableOn (fun tau : TripLength => tau) acceptAllPolicy momentTripLaw ∧
      (∫ tau, tau ∂momentTripLaw) = 1 := by
  let M : AppliedModelingLib.Probability.Exponential.Model := ⟨1,by norm_num⟩
  have hz : momentTripLaw (Iic 0) = 0 := M.measure_Iic_zero
  have hm : momentTripLaw acceptAllPolicy = 1 := by
    change momentTripLaw (Ioi 0) = 1
    rw [← compl_Iic,measure_compl measurableSet_Iic (measure_ne_top _ _),hz]
    simp
  refine ⟨hm,?_,?_⟩
  · exact (AppliedModelingLib.Probability.integrable_id_expMeasure (by norm_num : (0 : ℝ)<1)).integrableOn
  · simpa [momentTripLaw] using AppliedModelingLib.Probability.integral_id_expMeasure
      (by norm_num : (0 : ℝ)<1)

/-- The printed continuity and upper liminf price conditions do not yield
payment integrability, even with strictly positive payouts, atomless positive
trips and a finite primitive first moment. -/
theorem oscillatingPayout_not_integrable :
    ¬ IntegrableOn oscillatingPayout acceptAllPolicy momentTripLaw := by
  intro hint
  have hz : momentTripLaw (Iic 0) = 0 :=
    (AppliedModelingLib.Probability.Exponential.Model.mk 1 (by norm_num)).measure_Iic_zero
  have hae : ∀ᵐ x ∂momentTripLaw, x ∈ Ioi (0 : ℝ) := by
    simpa only [← compl_Iic] using (measure_eq_zero_iff_ae_notMem.mp hz)
  have hrestrict : momentTripLaw.restrict acceptAllPolicy = momentTripLaw :=
    Measure.restrict_eq_self_of_ae_mem hae
  have hw : Integrable oscillatingPayout momentTripLaw := by
    simpa only [IntegrableOn,hrestrict] using hint
  have ht : Integrable (fun x : ℝ => x) momentTripLaw :=
    AppliedModelingLib.Probability.integrable_id_expMeasure (by norm_num : (0 : ℝ)<1)
  have hosc : Integrable (fun x : ℝ => Real.exp x*(1-Real.cos x)) momentTripLaw := by
    refine (hw.sub ht).congr (ae_of_all _ fun x => ?_)
    change (x+Real.exp x*(1-Real.cos x))-x = Real.exp x*(1-Real.cos x)
    ring
  have hweighted := (integrable_withDensity_iff (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 1))
    (ae_of_all volume fun _ => ENNReal.ofReal_lt_top)).mp hosc
  apply not_integrable_one_sub_cos
  refine hweighted.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change Real.exp x*(1-Real.cos x)*(exponentialPDF 1 x).toReal = 1-Real.cos x
  rw [exponentialPDF_of_nonneg hx.le,ENNReal.toReal_ofReal (by positivity)]
  simp only [one_mul]
  rw [mul_right_comm,← Real.exp_add]
  simp

/-- A full-domain witness to the missing payment-moment implication; it does
not assert any failure of an extended-real lifetime-earnings statement. -/
theorem source_price_conditions_do_not_imply_payment_integrability :
    ∃ (mu : Measure TripLength) (w : PricingFunction),
      IsProbabilityMeasure mu ∧ NoAtoms mu ∧ mu acceptAllPolicy = 1 ∧
      IntegrableOn (fun tau : TripLength => tau) acceptAllPolicy mu ∧
      (∫ tau, tau ∂mu) = 1 ∧ Continuous w ∧
      (∀ tau : ℝ, 0 < tau → 0 < w tau) ∧
      (∃ c : ℝ, Filter.liminf (fun tau : ℝ => ((w tau/tau : ℝ) : EReal)) atTop ≤ (c : EReal)) ∧
      ¬ IntegrableOn w acceptAllPolicy mu := by
  exact ⟨momentTripLaw,oscillatingPayout,inferInstance,inferInstance,
    momentTripLaw_source_domain.1,momentTripLaw_source_domain.2.1,
    momentTripLaw_source_domain.2.2,oscillatingPayout_continuous,
    fun _ h => oscillatingPayout_pos h,⟨1,oscillatingPayout_source_growth⟩,
    oscillatingPayout_not_integrable⟩

end GN21DriverSurgePricing.SourcePayoutMomentBoundary

import GN21DriverSurgePricing.StructuredCalendarPricing

/-!
# Source growth and moments of structured payouts

A uniform upper bound on the payment-to-length ratio implies the source's
extended-real liminf condition. For structured CTMC prices, primitive trip
first moments also give time and payment moments for every feasible policy.
-/

namespace GN21DriverSurgePricing.SourcePayoutGrowthBridge

noncomputable section

open MeasureTheory Filter StructuredCalendarPricing

/-- A linear upper bound on positive lengths bounds the extended-real
asymptotic payment-to-length liminf by the same finite constant. -/
theorem payout_ratio_liminf_le_of_linear_bound
    (w : PricingFunction) (c : ℝ)
    (hbound : ∀ τ : ℝ, 0 < τ → w τ / τ ≤ c) :
    Filter.liminf (fun τ : ℝ => ((w τ / τ : ℝ) : EReal)) atTop ≤ (c : EReal) := by
  have heventually : ∀ᶠ τ : ℝ in atTop, ((w τ / τ : ℝ) : EReal) ≤ (c : EReal) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun τ hτ => EReal.coe_le_coe (hbound τ hτ)
  exact Filter.liminf_le_of_frequently_le' heventually.frequently

/-- Regular prices satisfy the printed finite upper liminf condition. -/
theorem regularPrice_source_growth
    (w : PricingFunction) (hw : regularPrice w) :
    ∃ c : ℝ,
      Filter.liminf (fun τ : ℝ => ((w τ / τ : ℝ) : EReal)) atTop ≤ (c : EReal) := by
  obtain ⟨c, hc⟩ := hw.2
  exact ⟨c, payout_ratio_liminf_le_of_linear_bound w c hc⟩

/-- Constructed structured payouts satisfy continuity and the source growth
condition. Their policy time and payment moments follow from the accept-all
trip first moment, including signed coefficients and null acceptance. -/
theorem structured_price_source_conditions_and_policy_moments
    (μ : Measure TripLength) (m z switchIJ switchJI : ℝ)
    (hswitchIJ : 0 < switchIJ) (hsum : 0 < switchIJ + switchJI)
    (ht_all : IntegrableOn (fun τ : TripLength => τ) acceptAllPolicy μ)
    (σ : TripPolicy) (hσ : MeasurableSet σ) (hsubset : σ ⊆ acceptAllPolicy) :
    Continuous (ctmcStructuredSurgePrice m z switchIJ switchJI) ∧
      (∃ c : ℝ, Filter.liminf
        (fun τ : ℝ => ((ctmcStructuredSurgePrice m z switchIJ switchJI τ / τ : ℝ) : EReal))
        atTop ≤ (c : EReal)) ∧
      IntegrableOn (fun τ : TripLength => τ) σ μ ∧
      IntegrableOn (ctmcStructuredSurgePrice m z switchIJ switchJI) σ μ := by
  have hregular := ctmcStructuredSurgePrice_regular m z switchIJ switchJI hswitchIJ hsum
  exact ⟨hregular.1,
    regularPrice_source_growth _ hregular,
    ht_all.mono_set hsubset,
    structured_price_integrable_of_acceptAll_first_moment μ m z switchIJ switchJI
      hswitchIJ hsum ht_all σ hσ hsubset⟩

end

end GN21DriverSurgePricing.SourcePayoutGrowthBridge

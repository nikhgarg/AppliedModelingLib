import GN21DriverSurgePricing.SurgePolicyComparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Initial-cutoff construction for structured surge pricing

With the surge policy fixed at accept-all, a continuation value determines
the non-surge trips worth accepting. A scalar balance equation selects the
average earning rate and hence that continuation value from the source
trip moments. The positive-response policy is then an initial interval.
-/

namespace GN21DriverSurgePricing.SourceCutoffConstruction

noncomputable section

open MeasureTheory Filter
open scoped Topology

/-- Continuation-value difference when the surge accept-all state rate is
`R2` and the candidate overall earning rate is `g`. -/
def cutoffContinuation (R2 T2 Q2 g : ℝ) : ℝ := (R2 - g) * T2 / Q2

/-- Non-surge continuation-adjusted payment under multiplicative pricing. -/
def cutoffNetPayment (m R2 T2 Q2 switch12 switch21 g τ : ℝ) : ℝ :=
  (m - g) * τ + cutoffContinuation R2 T2 Q2 g * gn21SwitchProb switch12 switch21 τ

/-- The non-surge scalar balance residual after accepting exactly trips with
positive continuation-adjusted payment. -/
def cutoffBalanceResidual
    (μ : Measure ℝ) (arrival m R2 T2 Q2 switch12 switch21 g : ℝ) : ℝ :=
  g - switch12 * cutoffContinuation R2 T2 Q2 g -
    arrival * ∫ τ in acceptAllPolicy,
      max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g τ) 0 ∂μ

/-- Source trip-time integrability supplies integrability of every candidate
net payment and its positive part. -/
theorem integrableOn_cutoffNetPayment
    (μ : Measure ℝ) (m R2 T2 Q2 switch12 switch21 g : ℝ)
    (hswitch : 0 < switch12) (hsum : 0 < switch12 + switch21)
    (ht : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ) :
    IntegrableOn (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g) acceptAllPolicy μ := by
  have hq := integrableOn_gn21SwitchProb_of_time_integrable μ switch12 switch21
    acceptAllPolicy hswitch.le hsum (fun _ h => h) measurableSet_acceptAllPolicy ht
  exact (ht.const_mul (m - g)).add (hq.const_mul (cutoffContinuation R2 T2 Q2 g))

/-- A uniform first-moment envelope controls the positive-response integral
throughout the candidate earning-rate interval. -/
theorem cutoff_positive_part_le_time_envelope
    (m R2 T2 Q2 switch12 switch21 g τ : ℝ)
    (hm : 0 ≤ m) (hR2 : 0 < R2) (hT2 : 0 < T2) (hQ2 : 0 < Q2)
    (hswitch : 0 < switch12) (hsum : 0 < switch12 + switch21)
    (hg : g ∈ Set.Icc 0 R2) (hτ : 0 < τ) :
    max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g τ) 0 ≤
      (m + (R2 * T2 / Q2) * switch12) * τ := by
  have hq := paper_lemma2_switch_probability_nonneg switch12 switch21 τ hswitch.le hsum hτ.le
  have hq_upper := (paper_remark4_switch_probability_lt_rate_mul_time
    switch12 switch21 τ hswitch hsum hτ).le
  have hv0 : 0 ≤ R2 * T2 / Q2 := (div_pos (mul_pos hR2 hT2) hQ2).le
  have hv_le : cutoffContinuation R2 T2 Q2 g ≤ R2 * T2 / Q2 := by
    unfold cutoffContinuation
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self _ hg.1) hT2.le) hQ2.le
  have hterm1 := mul_le_mul_of_nonneg_right (sub_le_self m hg.1) hτ.le
  have hterm2 := mul_le_mul_of_nonneg_right hv_le hq
  have hterm3 := mul_le_mul_of_nonneg_left hq_upper hv0
  apply max_le
  · unfold cutoffNetPayment
    nlinarith only [hterm1, hterm2, hterm3]
  · exact mul_nonneg (add_nonneg hm (mul_nonneg hv0 hswitch.le)) hτ.le

/-- Dominated convergence gives continuity of the source positive-response
integral on the candidate earning-rate interval. -/
theorem continuousOn_cutoff_positive_part_integral
    (μ : Measure ℝ) (m R2 T2 Q2 switch12 switch21 : ℝ)
    (hm : 0 ≤ m) (hR2 : 0 < R2) (hT2 : 0 < T2) (hQ2 : 0 < Q2)
    (hswitch : 0 < switch12) (hsum : 0 < switch12 + switch21)
    (ht : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ) :
    ContinuousOn (fun g : ℝ => ∫ τ in acceptAllPolicy,
      max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g τ) 0 ∂μ) (Set.Icc 0 R2) := by
  intro g _hg
  let bound := fun τ : ℝ => (m + (R2 * T2 / Q2) * switch12) * τ
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact Filter.Eventually.of_forall (fun g' =>
      (integrableOn_cutoffNetPayment μ m R2 T2 Q2 switch12 switch21 g'
        hswitch hsum ht).pos_part.aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with g' hg'
    apply (ae_restrict_iff' measurableSet_acceptAllPolicy).2
    exact Filter.Eventually.of_forall (fun τ hτ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact cutoff_positive_part_le_time_envelope m R2 T2 Q2 switch12 switch21 g' τ
        hm hR2 hT2 hQ2 hswitch hsum hg' hτ)
  · exact ht.const_mul _
  · exact Filter.Eventually.of_forall (fun τ => by
      have hcont : Continuous (fun g' : ℝ =>
          max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g' τ) 0) := by
        unfold cutoffNetPayment cutoffContinuation
        fun_prop
      exact hcont.continuousAt.tendsto.mono_left inf_le_left)

/-- Source moments and endpoint signs construct a genuine scalar root.
The multiplier is below the target surge state rate; no optimizer or root
existence is supplied as a premise. -/
theorem exists_cutoff_balance_root
    (μ : Measure ℝ) (arrival m R2 T2 Q2 switch12 switch21 : ℝ)
    (harrival : 0 ≤ arrival) (hm : 0 ≤ m) (hmR2 : m < R2)
    (hR2 : 0 < R2) (hT2 : 0 < T2) (hQ2 : 0 < Q2)
    (hswitch : 0 < switch12) (hsum : 0 < switch12 + switch21)
    (ht : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ) :
    ∃ g : ℝ, 0 < g ∧ g < R2 ∧
      g = switch12 * cutoffContinuation R2 T2 Q2 g +
        arrival * ∫ τ in acceptAllPolicy,
          max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g τ) 0 ∂μ := by
  let F := cutoffBalanceResidual μ arrival m R2 T2 Q2 switch12 switch21
  have hv_cont : Continuous (cutoffContinuation R2 T2 Q2) := by
    unfold cutoffContinuation
    fun_prop
  have hint := continuousOn_cutoff_positive_part_integral μ m R2 T2 Q2 switch12 switch21
    hm hR2 hT2 hQ2 hswitch hsum ht
  have hF : ContinuousOn F (Set.Icc 0 R2) :=
    (continuousOn_id.sub (hv_cont.continuousOn.const_mul switch12)).sub (hint.const_mul arrival)
  have hF0 : F 0 < 0 := by
    have hv0 : 0 < cutoffContinuation R2 T2 Q2 0 := by
      simpa only [cutoffContinuation, sub_zero] using div_pos (mul_pos hR2 hT2) hQ2
    have hint0 : 0 ≤ ∫ τ in acceptAllPolicy,
        max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 0 τ) 0 ∂μ :=
      setIntegral_nonneg measurableSet_acceptAllPolicy (fun _ _ => le_max_right _ _)
    have hscaled := mul_nonneg harrival hint0
    have hswitch_v := mul_pos hswitch hv0
    dsimp [F, cutoffBalanceResidual]
    linarith
  have hFR2 : 0 < F R2 := by
    have hzero : (∫ τ in acceptAllPolicy,
        max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 R2 τ) 0 ∂μ) = 0 := by
      have heq : (fun τ : ℝ => max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 R2 τ) 0)
          =ᵐ[μ.restrict acceptAllPolicy] (fun _ => (0 : ℝ)) := by
        apply (ae_restrict_iff' measurableSet_acceptAllPolicy).2
        exact Filter.Eventually.of_forall (fun τ hτ => by
          simp only [cutoffNetPayment, cutoffContinuation, sub_self, zero_mul, zero_div,
            add_zero]
          exact max_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmR2.le) hτ.le))
      rw [integral_congr_ae heq, integral_zero]
    dsimp [F, cutoffBalanceResidual]
    rw [hzero]
    simpa [cutoffContinuation] using hR2
  rcases intermediate_value_Icc hR2.le hF ⟨hF0.le, hFR2.le⟩ with ⟨g, hg, hFg⟩
  have hg_pos : 0 < g := by
    by_contra hnot
    have heq : g = 0 := le_antisymm (le_of_not_gt hnot) hg.1
    rw [heq] at hFg
    linarith
  have hg_R2 : g < R2 := by
    by_contra hnot
    have heq : g = R2 := le_antisymm hg.2 (le_of_not_gt hnot)
    rw [heq] at hFg
    linarith
  refine ⟨g, hg_pos, hg_R2, ?_⟩
  dsimp [F, cutoffBalanceResidual] at hFg
  linarith

/-- A positive continuation coefficient makes the positive-response policy
an initial interval, allowing both the empty and accept-all endpoints. -/
theorem positiveResponsePolicy_initial_interval
    (h v switch12 switch21 : ℝ) (hv : 0 < v)
    (hswitch12 : 0 < switch12) (hswitch21 : 0 < switch21) :
    lemma5PositiveResponsePolicy (fun τ : ℝ => h * τ + v * gn21SwitchProb switch12 switch21 τ) =
        acceptAllPolicy ∨
      ∃ t : ℝ, 0 ≤ t ∧
        lemma5PositiveResponsePolicy (fun τ : ℝ => h * τ + v * gn21SwitchProb switch12 switch21 τ) =
          Set.Ioo 0 t := by
  have hsum : 0 < switch12 + switch21 := add_pos hswitch12 hswitch21
  let net := fun τ : ℝ => h * τ + v * gn21SwitchProb switch12 switch21 τ
  let p := fun τ : ℝ => h + v * (gn21SwitchProb switch12 switch21 τ / τ)
  have hnet_eq : ∀ τ : ℝ, τ ≠ 0 → net τ = τ * p τ := by
    intro τ hτ
    dsimp [net, p]
    field_simp [hτ]
  have hanti : StrictAntiOn p (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hq := paper_remark1_switch_probability_per_time_strictAntiOn
      switch12 switch21 hswitch12 hsum hx hy hxy
    simpa only [p, add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hq hv) h
  by_cases hh : 0 ≤ h
  · left
    ext τ
    constructor
    · exact fun hτ => hτ.1
    · intro hτ
      have hq := paper_lemma2_switch_probability_pos switch12 switch21 τ hswitch12 hsum hτ
      exact ⟨hτ, add_pos_of_nonneg_of_pos (mul_nonneg hh hτ.le) (mul_pos hv hq)⟩
  · have hh_neg : h < 0 := lt_of_not_ge hh
    by_cases hnear : h + v * switch12 ≤ 0
    · right
      refine ⟨0, le_rfl, ?_⟩
      ext τ
      constructor
      · intro hτ
        have hq := paper_remark4_switch_probability_lt_rate_mul_time
          switch12 switch21 τ hswitch12 hsum hτ.1
        have hq_scaled := mul_lt_mul_of_pos_left hq hv
        have hnear_scaled := mul_nonpos_of_nonpos_of_nonneg hnear hτ.1.le
        have hnet_neg : net τ < 0 := by
          dsimp [net]
          nlinarith only [hq_scaled, hnear_scaled]
        exact False.elim ((not_lt_of_ge hnet_neg.le) hτ.2)
      · intro hτ
        exact False.elim ((not_lt_of_ge hτ.1.le) hτ.2)
    · have hnear_pos : 0 < h + v * switch12 := lt_of_not_ge hnear
      let b := v / (-h) + 1
      have hminus : 0 < -h := neg_pos.mpr hh_neg
      have hb : 0 < b := by dsimp [b]; positivity
      have hb_eq : (-h) * b = v + (-h) := by
        dsimp [b]
        field_simp [hminus.ne', hh_neg.ne]
        ring
      have hv_lt : v < (-h) * b := by rw [hb_eq]; linarith
      have hq_b := paper_lemma2_switch_probability_le_one switch12 switch21 b
        hswitch12.le hswitch21.le hsum hb.le
      have hnet_b : net b < 0 := by
        have hmul := mul_le_mul_of_nonneg_left hq_b hv.le
        dsimp [net]
        nlinarith only [hmul, hv_lt]
      have hp_b : p b < 0 := by
        rw [hnet_eq b hb.ne'] at hnet_b
        exact neg_of_mul_neg_left (by simpa only [mul_comm] using hnet_b) hb.le
      have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_mono 0 (by intro x hx; simpa using hx.ne')
      have hlim : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (h + v * switch12)) :=
        (tendsto_const_nhds.add
          (tendsto_const_nhds.mul
            (paper_remark3_switch_probability_per_time_tendsto_at_zero
              switch12 switch21 hsum.ne'))).mono_left hfilter
      have hpos_event : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), 0 < p τ :=
        (tendsto_order.1 hlim).1 0 hnear_pos
      have hsmall_event : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), τ < b :=
        (eventually_lt_nhds hb).filter_mono inf_le_left
      have hex : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ < b ∧ 0 < p τ := by
        filter_upwards [self_mem_nhdsWithin, hsmall_event, hpos_event] with τ hτ hsmall hpos
        exact ⟨hτ, hsmall, hpos⟩
      rcases hex.exists with ⟨a, ha, hab, hp_a⟩
      have hcont : ContinuousOn p (Set.Icc a b) :=
        continuousOn_const.add
          (continuousOn_const.mul
            ((continuous_gn21SwitchProb switch12 switch21).continuousOn.div
              continuousOn_id (fun τ hτ => (lt_of_lt_of_le ha hτ.1).ne')))
      rcases intermediate_value_Icc' hab.le hcont ⟨hp_b.le, hp_a.le⟩ with ⟨t, ht, hpt⟩
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      have hpositive : ∀ τ : ℝ, 0 < τ → (0 < p τ ↔ τ < t) := by
        intro τ hτ
        constructor
        · intro hp
          by_contra hnot
          have hle : t ≤ τ := le_of_not_gt hnot
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [← heq, hpt] at hp
            exact lt_irrefl 0 hp
          · have hless := hanti ht_pos hτ hlt
            rw [hpt] at hless
            exact (not_lt_of_ge hless.le) hp
        · intro hlt
          have hless := hanti hτ ht_pos hlt
          rwa [hpt] at hless
      right
      refine ⟨t, ht_pos.le, ?_⟩
      ext τ
      constructor
      · intro hτ
        have hnet_pos : 0 < net τ := hτ.2
        rw [hnet_eq τ hτ.1.ne'] at hnet_pos
        exact ⟨hτ.1, (hpositive τ hτ.1).1 (pos_of_mul_pos_right hnet_pos hτ.1.le)⟩
      · intro hτ
        refine ⟨hτ.1, ?_⟩
        change 0 < net τ
        rw [hnet_eq τ hτ.1.ne']
        exact mul_pos hτ.1 ((hpositive τ hτ.1).2 hτ.2)

/-- The scalar root constructs an open feasible positive-response policy
with the initial-cutoff form required by the source. -/
theorem exists_cutoff_balance_root_and_initial_policy
    (μ : Measure ℝ) (arrival m R2 T2 Q2 switch12 switch21 : ℝ)
    (harrival : 0 ≤ arrival) (hm : 0 ≤ m) (hmR2 : m < R2)
    (hR2 : 0 < R2) (hT2 : 0 < T2) (hQ2 : 0 < Q2)
    (hswitch12 : 0 < switch12) (hswitch21 : 0 < switch21)
    (ht : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ) :
    ∃ g : ℝ, 0 < g ∧ g < R2 ∧
      g = switch12 * cutoffContinuation R2 T2 Q2 g +
        arrival * ∫ τ in acceptAllPolicy,
          max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g τ) 0 ∂μ ∧
      let σ := lemma5PositiveResponsePolicy (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g)
      IsOpen σ ∧ MeasurableSet σ ∧ σ ⊆ acceptAllPolicy ∧
        (σ = acceptAllPolicy ∨ ∃ t : ℝ, 0 ≤ t ∧ σ = Set.Ioo 0 t) := by
  have hsum : 0 < switch12 + switch21 := add_pos hswitch12 hswitch21
  rcases exists_cutoff_balance_root μ arrival m R2 T2 Q2 switch12 switch21
      harrival hm hmR2 hR2 hT2 hQ2 hswitch12 hsum ht with ⟨g, hg, hgR2, hbalance⟩
  have hv : 0 < cutoffContinuation R2 T2 Q2 g :=
    div_pos (mul_pos (sub_pos.mpr hgR2) hT2) hQ2
  have hcont : Continuous (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g) := by
    unfold cutoffNetPayment
    exact (continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_gn21SwitchProb switch12 switch21))
  have hopen : IsOpen (lemma5PositiveResponsePolicy (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g)) :=
    isOpen_Ioi.inter (isOpen_Ioi.preimage hcont)
  exact ⟨g, hg, hgR2, hbalance, hopen, hopen.measurableSet,
    lemma5PositiveResponsePolicy_subset_acceptAll _,
    positiveResponsePolicy_initial_interval (m - g) (cutoffContinuation R2 T2 Q2 g)
      switch12 switch21 hv hswitch12 hswitch21⟩

/-- Accepting exactly positive-response trips integrates the positive part
of the response over all feasible trip lengths. -/
theorem integral_positiveResponsePolicy_eq_positive_part
    (μ : Measure ℝ) (response : ℝ → ℝ) (hresponse : Measurable response) :
    (∫ τ in lemma5PositiveResponsePolicy response, response τ ∂μ) =
      ∫ τ in acceptAllPolicy, max (response τ) 0 ∂μ := by
  let P := lemma5PositiveResponsePolicy response
  have hP_meas : MeasurableSet P := measurableSet_lemma5PositiveResponsePolicy response hresponse
  have hP_subset : P ⊆ acceptAllPolicy := lemma5PositiveResponsePolicy_subset_acceptAll response
  calc
    (∫ τ in P, response τ ∂μ) = ∫ τ in acceptAllPolicy, P.indicator response τ ∂μ := by
      rw [integral_indicator hP_meas, Measure.restrict_restrict_of_subset hP_subset]
    _ = ∫ τ in acceptAllPolicy, max (response τ) 0 ∂μ := by
      apply integral_congr_ae
      apply (ae_restrict_iff' measurableSet_acceptAllPolicy).2
      exact Filter.Eventually.of_forall (fun τ hτ => by
        by_cases hpos : 0 < response τ
        · have hmem : τ ∈ P := ⟨hτ, hpos⟩
          rw [Set.indicator_of_mem hmem]
          change response τ = max (response τ) 0
          exact (max_eq_left hpos.le).symm
        · have hnot : τ ∉ P := fun hmem => hpos hmem.2
          rw [Set.indicator_of_notMem hnot]
          change 0 = max (response τ) 0
          exact (max_eq_right (le_of_not_gt hpos)).symm)

/-- The actual scaled residual of a multiplicative non-surge price is the
integrated continuation-adjusted payment plus its idle-state balance. -/
theorem nonsurge_continuationResidual_eq_integral
    (μ : Measure ℝ) (arrival m R2 T2 Q2 switch12 switch21 g : ℝ) (σ : Set ℝ)
    (ht : IntegrableOn (fun τ : ℝ => τ) σ μ)
    (hq : IntegrableOn (fun τ : ℝ => gn21SwitchProb switch12 switch21 τ) σ μ) :
    SurgePolicyComparison.continuationResidual μ arrival switch12 switch21
        (ctmcStructuredSurgePrice m 0 switch12 switch21) σ g (cutoffContinuation R2 T2 Q2 g) =
      -g + switch12 * cutoffContinuation R2 T2 Q2 g +
        arrival * ∫ τ in σ, cutoffNetPayment m R2 T2 Q2 switch12 switch21 g τ ∂μ := by
  have hint : (∫ τ in σ, cutoffNetPayment m R2 T2 Q2 switch12 switch21 g τ ∂μ) =
      (m - g) * (∫ τ in σ, τ ∂μ) +
        cutoffContinuation R2 T2 Q2 g * (∫ τ in σ, gn21SwitchProb switch12 switch21 τ ∂μ) := by
    unfold cutoffNetPayment
    have hadd := integral_add (μ := μ.restrict σ)
      (ht.const_mul (m - g)) (hq.const_mul (cutoffContinuation R2 T2 Q2 g))
    rw [hadd, integral_const_mul, integral_const_mul]
  unfold SurgePolicyComparison.continuationResidual
  rw [paper_remark2_structured_scaled_earning_algebra μ arrival m 0 switch12 switch21 σ ht hq]
  rw [hint]
  unfold gn21ScaledStateTime singleStateTripTime gn21ExitWeightIntegral
  ring

/-- A constructed balance root makes its positive-response policy have zero
residual and every feasible measurable deviation have nonpositive residual. -/
theorem cutoff_root_residual_optimality
    (μ : Measure ℝ) (arrival m R2 T2 Q2 switch12 switch21 g : ℝ)
    (harrival : 0 ≤ arrival) (hswitch : 0 < switch12) (hsum : 0 < switch12 + switch21)
    (ht_all : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μ)
    (hbalance : g = switch12 * cutoffContinuation R2 T2 Q2 g +
      arrival * ∫ τ in acceptAllPolicy, max (cutoffNetPayment m R2 T2 Q2 switch12 switch21 g τ) 0 ∂μ) :
    let response := cutoffNetPayment m R2 T2 Q2 switch12 switch21 g
    let σstar := lemma5PositiveResponsePolicy response
    let w := ctmcStructuredSurgePrice m 0 switch12 switch21
    SurgePolicyComparison.continuationResidual μ arrival switch12 switch21 w σstar g
        (cutoffContinuation R2 T2 Q2 g) = 0 ∧
      ∀ σ : Set ℝ, MeasurableSet σ → σ ⊆ acceptAllPolicy →
        SurgePolicyComparison.continuationResidual μ arrival switch12 switch21 w σ g
          (cutoffContinuation R2 T2 Q2 g) ≤ 0 := by
  let response := cutoffNetPayment m R2 T2 Q2 switch12 switch21 g
  let σstar := lemma5PositiveResponsePolicy response
  let w := ctmcStructuredSurgePrice m 0 switch12 switch21
  have hcont : Continuous response := by
    unfold response cutoffNetPayment
    exact (continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_gn21SwitchProb switch12 switch21))
  have hresponse_int := integrableOn_cutoffNetPayment μ m R2 T2 Q2 switch12 switch21 g
    hswitch hsum ht_all
  have hq_all := integrableOn_gn21SwitchProb_of_time_integrable μ switch12 switch21
    acceptAllPolicy hswitch.le hsum (fun _ h => h) measurableSet_acceptAllPolicy ht_all
  have hstar_subset : σstar ⊆ acceptAllPolicy := lemma5PositiveResponsePolicy_subset_acceptAll response
  have hstar_int := integral_positiveResponsePolicy_eq_positive_part μ response hcont.measurable
  have hstar_residual : SurgePolicyComparison.continuationResidual μ arrival switch12 switch21
      w σstar g (cutoffContinuation R2 T2 Q2 g) = 0 := by
    rw [nonsurge_continuationResidual_eq_integral μ arrival m R2 T2 Q2 switch12 switch21 g σstar
      (ht_all.mono_set hstar_subset) (hq_all.mono_set hstar_subset)]
    rw [hstar_int]
    linarith only [hbalance]
  refine ⟨hstar_residual, ?_⟩
  intro σ hσ_meas hσ_subset
  have hint := lemma5MarginalSetReward_le_positiveResponsePolicy μ response σ hcont.measurable
    hresponse_int hσ_meas hσ_subset
  have hscaled := mul_le_mul_of_nonneg_left hint harrival
  rw [nonsurge_continuationResidual_eq_integral μ arrival m R2 T2 Q2 switch12 switch21 g σ
    (ht_all.mono_set hσ_subset) (hq_all.mono_set hσ_subset)]
  unfold lemma5MarginalSetReward at hscaled
  rw [hstar_int] at hscaled
  linarith only [hbalance, hscaled]

/-- Nonpositive state residuals bound the actual measured aggregate reward.
The continuation terms cancel after weighting by the opposite exit weight. -/
theorem aggregate_reward_le_of_continuation_residuals_nonpos
    (μI μJ : Measure ℝ) (arrivalI arrivalJ switchIJ switchJI g v : ℝ)
    (wI wJ : ℝ → ℝ) (σI σJ : Set ℝ)
    (harrivalI : 0 ≤ arrivalI) (harrivalJ : 0 ≤ arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hσI_meas : MeasurableSet σI) (hσI_subset : σI ⊆ acceptAllPolicy)
    (hσJ_meas : MeasurableSet σJ) (hσJ_subset : σJ ⊆ acceptAllPolicy)
    (hresI : SurgePolicyComparison.continuationResidual μI arrivalI switchIJ switchJI wI σI g v ≤ 0)
    (hresJ : SurgePolicyComparison.continuationResidual μJ arrivalJ switchJI switchIJ wJ σJ g (-v) ≤ 0) :
    gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ ≤ g := by
  let QI := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI
  let QJ := gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ
  let TI := gn21ScaledStateTime μI arrivalI σI
  let TJ := gn21ScaledStateTime μJ arrivalJ σJ
  let WI := gn21ScaledStateEarning μI arrivalI wI σI
  let WJ := gn21ScaledStateEarning μJ arrivalJ wJ σJ
  have hQI : 0 < QI := gn21ExitWeightIntegral_pos_of_switch_pos μI arrivalI switchIJ switchJI σI
    harrivalI hswitchIJ (add_pos hswitchIJ hswitchJI) hσI_meas hσI_subset
  have hQJ : 0 < QJ := gn21ExitWeightIntegral_pos_of_switch_pos μJ arrivalJ switchJI switchIJ σJ
    harrivalJ hswitchJI (add_pos hswitchJI hswitchIJ) hσJ_meas hσJ_subset
  have hTI : 0 < TI := gn21ScaledStateTime_pos_of_nonneg μI arrivalI σI harrivalI hσI_meas hσI_subset
  have hTJ : 0 < TJ := gn21ScaledStateTime_pos_of_nonneg μJ arrivalJ σJ harrivalJ hσJ_meas hσJ_subset
  have hden := gn21AggregateDenominator_pos_of_pos QI QJ TI TJ hQI hQJ hTI hTJ
  have hidentity : QI * WJ + QJ * WI - g * (QI * TJ + QJ * TI) =
      QJ * SurgePolicyComparison.continuationResidual μI arrivalI switchIJ switchJI wI σI g v +
        QI * SurgePolicyComparison.continuationResidual μJ arrivalJ switchJI switchIJ wJ σJ g (-v) := by
    dsimp [QI, QJ, TI, TJ, WI, WJ, SurgePolicyComparison.continuationResidual]
    ring
  have hleft := mul_nonpos_of_nonneg_of_nonpos hQJ.le hresI
  have hright := mul_nonpos_of_nonneg_of_nonpos hQI.le hresJ
  change (QI * WJ + QJ * WI) / (QI * TJ + QJ * TI) ≤ g
  apply (div_le_iff₀ hden).2
  linarith only [hidentity, hleft, hright]

/-- Zero state residuals identify the actual measured aggregate reward with
the common earning rate. -/
theorem aggregate_reward_eq_of_continuation_residuals_zero
    (μI μJ : Measure ℝ) (arrivalI arrivalJ switchIJ switchJI g v : ℝ)
    (wI wJ : ℝ → ℝ) (σI σJ : Set ℝ)
    (harrivalI : 0 ≤ arrivalI) (harrivalJ : 0 ≤ arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hσI_meas : MeasurableSet σI) (hσI_subset : σI ⊆ acceptAllPolicy)
    (hσJ_meas : MeasurableSet σJ) (hσJ_subset : σJ ⊆ acceptAllPolicy)
    (hresI : SurgePolicyComparison.continuationResidual μI arrivalI switchIJ switchJI wI σI g v = 0)
    (hresJ : SurgePolicyComparison.continuationResidual μJ arrivalJ switchJI switchIJ wJ σJ g (-v) = 0) :
    gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ = g := by
  have hQI := gn21ExitWeightIntegral_pos_of_switch_pos μI arrivalI switchIJ switchJI σI
    harrivalI hswitchIJ (add_pos hswitchIJ hswitchJI) hσI_meas hσI_subset
  have hQJ := gn21ExitWeightIntegral_pos_of_switch_pos μJ arrivalJ switchJI switchIJ σJ
    harrivalJ hswitchJI (add_pos hswitchJI hswitchIJ) hσJ_meas hσJ_subset
  have hTI := gn21ScaledStateTime_pos_of_nonneg μI arrivalI σI harrivalI hσI_meas hσI_subset
  have hTJ := gn21ScaledStateTime_pos_of_nonneg μJ arrivalJ σJ harrivalJ hσJ_meas hσJ_subset
  have hden := gn21AggregateDenominator_pos_of_pos _ _ _ _ hQI hQJ hTI hTJ
  unfold SurgePolicyComparison.continuationResidual at hresI hresJ
  have hWI : gn21ScaledStateEarning μI arrivalI wI σI =
      g * gn21ScaledStateTime μI arrivalI σI -
        v * gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI := by linarith only [hresI]
  have hWJ : gn21ScaledStateEarning μJ arrivalJ wJ σJ =
      g * gn21ScaledStateTime μJ arrivalJ σJ +
        v * gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ := by nlinarith only [hresJ]
  unfold gn21MeasuredAggregateRewardPrimitives gn21AggregateDynamicReward
  rw [hWI, hWJ]
  field_simp [hden.ne']
  ring

/-- When the non-surge multiplier is below the prescribed surge state rate,
one fixed structured price pair has a globally optimal open initial-cutoff
policy in non-surge and the accept-all policy in surge. The construction
attains the actual prescribed surge accept-all state earning rate. -/
theorem exists_fixed_prices_with_initial_nonsurge_optimum
    (μI μJ : Measure ℝ) [IsFiniteMeasure μJ]
    (arrivalI arrivalJ switchIJ switchJI m R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hm : 0 ≤ m) (hmR2 : m < R2) (hR2 : 0 < R2)
    (htI : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μJ)
    (hmassJ : 0 < μJ acceptAllPolicy) :
    ∃ m2 z2 : ℝ, ∃ σstar : Set ℝ,
      0 ≤ m2 ∧ 0 ≤ z2 ∧ IsOpen σstar ∧ MeasurableSet σstar ∧ σstar ⊆ acceptAllPolicy ∧
      (σstar = acceptAllPolicy ∨ ∃ t : ℝ, 0 ≤ t ∧ σstar = Set.Ioo 0 t) ∧
      gn21MeasuredStateRewardRate μJ arrivalJ
        (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy = R2 ∧
      ∀ σI σJ : Set ℝ, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        MeasurableSet σJ → σJ ⊆ acceptAllPolicy →
        gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          (ctmcStructuredSurgePrice m 0 switchIJ switchJI)
          (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) σI σJ ≤
        gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          (ctmcStructuredSurgePrice m 0 switchIJ switchJI)
          (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) σstar acceptAllPolicy := by
  let T2 := gn21ScaledStateTime μJ arrivalJ acceptAllPolicy
  let Q2 := gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy
  have hsum : 0 < switchIJ + switchJI := add_pos hswitchIJ hswitchJI
  have hsumJ : 0 < switchJI + switchIJ := add_pos hswitchJI hswitchIJ
  have hqJ := integrableOn_gn21SwitchProb_of_time_integrable μJ switchJI switchIJ
    acceptAllPolicy hswitchJI.le hsumJ (fun _ h => h) measurableSet_acceptAllPolicy htJ
  have hQ2 : switchJI < Q2 := paper_remark4_exit_weight_gt_switch_of_positive_measure
    μJ arrivalJ switchJI switchIJ acceptAllPolicy harrivalJ hswitchJI hsumJ
    measurableSet_acceptAllPolicy (fun _ h => h) hqJ hmassJ
  have hgapJ : 0 ≤ switchJI * T2 - Q2 := by
    rw [paper_remark4_scaled_time_minus_exit_weight_eq_integral μJ arrivalJ switchJI switchIJ
      acceptAllPolicy htJ hqJ]
    exact paper_remark4_scaled_time_minus_exit_weight_nonneg μJ arrivalJ switchJI switchIJ
      acceptAllPolicy harrivalJ.le hswitchJI.le hsumJ measurableSet_acceptAllPolicy (fun _ h => h)
  have hT2 : 1 < T2 := by
    have hprod : 0 < switchJI * (T2 - 1) := by nlinarith only [hgapJ, hQ2]
    exact sub_pos.mp (pos_of_mul_pos_right hprod hswitchJI.le)
  have hT2_pos : 0 < T2 := lt_trans zero_lt_one hT2
  have hQ2_pos : 0 < Q2 := lt_trans hswitchJI hQ2
  rcases exists_cutoff_balance_root_and_initial_policy μI arrivalI m R2 T2 Q2 switchIJ switchJI
      harrivalI.le hm hmR2 hR2 hT2_pos hQ2_pos hswitchIJ hswitchJI htI with
    ⟨g, hg, hgR2, hbalance, hopen, hstar_meas, hstar_subset, hshape⟩
  let v := cutoffContinuation R2 T2 Q2 g
  let σstar := lemma5PositiveResponsePolicy (cutoffNetPayment m R2 T2 Q2 switchIJ switchJI g)
  let m2 := (R2 * T2 - v * (Q2 - switchJI)) / (T2 - 1)
  let wI := ctmcStructuredSurgePrice m 0 switchIJ switchJI
  let wJ := ctmcStructuredSurgePrice m2 v switchJI switchIJ
  have hv : 0 < v := div_pos (mul_pos (sub_pos.mpr hgR2) hT2_pos) hQ2_pos
  have hstateJ : R2 * T2 - g * T2 - v * Q2 = 0 := by
    dsimp [v, cutoffContinuation]
    field_simp [hQ2_pos.ne']
    ring
  have haccountJ : m2 * (T2 - 1) + v * (Q2 - switchJI) = R2 * T2 := by
    dsimp [m2]
    rw [div_mul_cancel₀ _ (sub_pos.mpr hT2).ne']
    ring
  have hm2 : g < m2 := by
    have heq : (m2 - g) * (T2 - 1) = g + v * switchJI := by
      nlinarith only [haccountJ, hstateJ]
    have hprod : 0 < (m2 - g) * (T2 - 1) := by
      rw [heq]
      exact add_pos hg (mul_pos hv hswitchJI)
    exact sub_pos.mp (pos_of_mul_pos_left hprod (sub_pos.mpr hT2).le)
  have hWJ : gn21ScaledStateEarning μJ arrivalJ wJ acceptAllPolicy = R2 * T2 := by
    rw [paper_remark2_structured_scaled_earning_algebra μJ arrivalJ m2 v switchJI switchIJ
      acceptAllPolicy htJ hqJ]
    exact haccountJ
  have hzeroJ : SurgePolicyComparison.continuationResidual μJ arrivalJ switchJI switchIJ
      wJ acceptAllPolicy g (-v) = 0 := by
    unfold SurgePolicyComparison.continuationResidual
    rw [hWJ]
    simpa only [neg_mul, sub_eq_add_neg] using hstateJ
  have hnetJ : ∀ τ : ℝ, 0 < τ →
      0 < SurgePolicyComparison.continuationNetPayment wJ g (-v) switchJI switchIJ τ := by
    intro τ hτ
    have heq : SurgePolicyComparison.continuationNetPayment wJ g (-v) switchJI switchIJ τ =
        (m2 - g) * τ := by
      unfold wJ SurgePolicyComparison.continuationNetPayment ctmcStructuredSurgePrice structuredSurgePrice
      ring
    rw [heq]
    exact mul_pos (sub_pos.mpr hm2) hτ
  have hresI := cutoff_root_residual_optimality μI arrivalI m R2 T2 Q2 switchIJ switchJI g
    harrivalI.le hswitchIJ hsum htI hbalance
  have hmassJ_real := singleStateTripMass_pos_of_measure_ne_zero_ne_top μJ acceptAllPolicy
    hmassJ.ne' (measure_ne_top μJ acceptAllPolicy)
  have hrateJ : gn21MeasuredStateRewardRate μJ arrivalJ wJ acceptAllPolicy = R2 := by
    rw [gn21MeasuredStateRewardRate_eq_scaled_primitives μJ arrivalJ wJ acceptAllPolicy
      hmassJ_real.ne' (mul_pos harrivalJ hmassJ_real).ne', hWJ]
    exact mul_div_cancel_right₀ _ hT2_pos.ne'
  have hwJ := integrableOn_ctmcStructuredSurgePrice μJ m2 v switchJI switchIJ acceptAllPolicy htJ hqJ
  have hcandidate : gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
      wI wJ σstar acceptAllPolicy = g :=
    aggregate_reward_eq_of_continuation_residuals_zero μI μJ arrivalI arrivalJ switchIJ switchJI
      g v wI wJ σstar acceptAllPolicy harrivalI.le harrivalJ.le hswitchIJ hswitchJI
      hstar_meas hstar_subset measurableSet_acceptAllPolicy (fun _ h => h) hresI.1 hzeroJ
  refine ⟨m2, v, σstar, (lt_trans hg hm2).le, hv.le, hopen, hstar_meas, hstar_subset, hshape, hrateJ, ?_⟩
  intro σI σJ hσI_meas hσI_subset hσJ_meas hσJ_subset
  have hresJ := SurgePolicyComparison.continuationResidual_nonpos_and_strict_of_net_pos
    μJ arrivalJ switchJI switchIJ g (-v) wJ σJ harrivalJ hσJ_meas hσJ_subset
    htJ hqJ hwJ hzeroJ hnetJ
  change gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI wI wJ σI σJ ≤ _
  rw [hcandidate]
  exact aggregate_reward_le_of_continuation_residuals_nonpos μI μJ arrivalI arrivalJ switchIJ switchJI
    g v wI wJ σI σJ harrivalI.le harrivalJ.le hswitchIJ hswitchJI hσI_meas hσI_subset
    hσJ_meas hσJ_subset (hresI.2 σI hσI_meas hσI_subset) hresJ.1

/-- Outside the fully incentive-compatible ratio range, the source's
multiplicative non-surge multiplier is strictly below the surge state rate. -/
theorem multiplicative_multiplier_lt_target_of_ratio_le_C
    (rho R2 T1 T2 Q1 Q2 switch12 : ℝ)
    (hR2 : 0 < R2) (hT1 : 1 < T1) (hT2 : 0 < T2)
    (hQ1 : switch12 < Q1) (hQ2 : 0 < Q2) (hswitch : 0 < switch12)
    (hgap : 0 ≤ switch12 * T1 - Q1)
    (hrho : rho ≤ theorem3FeasibilityThresholdC T1 T2 Q1 Q2 switch12) :
    ((rho * R2) * T1) / (T1 - 1) < R2 := by
  let D := theorem3FeasibilityDenominator T1 T2 Q1 Q2 switch12
  let N := theorem3FeasibilityNumerator T1 T2 Q1 Q2 switch12
  have hT1_pos : 0 < T1 := lt_trans zero_lt_one hT1
  have hA : 0 < T2 * switch12 + Q2 := add_pos (mul_pos hT2 hswitch) hQ2
  have hD : 0 < D := by
    unfold D theorem3FeasibilityDenominator
    exact add_pos_of_nonneg_of_pos (mul_nonneg hQ2.le hgap) (mul_pos hswitch hA)
  have hND : 0 < N - D := by
    have heq : N - D = (Q1 - switch12) * (T2 * switch12 + Q2) := by
      unfold N D theorem3FeasibilityNumerator theorem3FeasibilityDenominator
      ring
    rw [heq]
    exact mul_pos (sub_pos.mpr hQ1) hA
  have hdiv : 1 / T1 < N / (T1 * D) := by
    apply (div_lt_div_iff₀ hT1_pos (mul_pos hT1_pos hD)).2
    nlinarith only [mul_pos hT1_pos hND]
  have hC : theorem3FeasibilityThresholdC T1 T2 Q1 Q2 switch12 < (T1 - 1) / T1 := by
    have hrhs : (T1 - 1) / T1 = 1 - 1 / T1 := by
      field_simp [hT1_pos.ne']
    rw [hrhs]
    change 1 - N / (T1 * D) < 1 - 1 / T1
    linarith only [hdiv]
  have hmul : rho * T1 < T1 - 1 :=
    (lt_div_iff₀ hT1_pos).mp (lt_of_le_of_lt hrho hC)
  apply (div_lt_iff₀ (sub_pos.mpr hT1)).2
  have hscaled := mul_lt_mul_of_pos_left hmul hR2
  nlinarith only [hscaled]

/-- Every feasible multiplicative-price policy has a state earning rate no
larger than its multiplier, including zero-acceptance policies. -/
theorem multiplicative_current_state_rate_le_multiplier
    (μ : Measure ℝ) [IsFiniteMeasure μ] (arrival m switchIJ switchJI : ℝ) (σ : Set ℝ)
    (harrival : 0 < arrival) (hm : 0 ≤ m) (hswitch : 0 < switchIJ)
    (hsum : 0 < switchIJ + switchJI)
    (hσ_meas : MeasurableSet σ) (hσ_subset : σ ⊆ acceptAllPolicy)
    (ht : IntegrableOn (fun τ : ℝ => τ) σ μ) :
    gn21MeasuredStateRewardRate μ arrival (ctmcStructuredSurgePrice m 0 switchIJ switchJI) σ ≤ m := by
  have hq := integrableOn_gn21SwitchProb_of_time_integrable μ switchIJ switchJI σ
    hswitch.le hsum hσ_subset hσ_meas ht
  have hT := gn21ScaledStateTime_pos_of_nonneg μ arrival σ harrival.le hσ_meas hσ_subset
  have hW := paper_remark2_structured_scaled_earning_algebra μ arrival m 0 switchIJ switchJI σ ht hq
  simp only [zero_mul, add_zero] at hW
  have hrate := gn21ScaledStateEarning_eq_reward_mul_scaled_time_of_measuredStateRewardRate_endpoint
    μ arrival (gn21MeasuredStateRewardRate μ arrival (ctmcStructuredSurgePrice m 0 switchIJ switchJI) σ)
    (ctmcStructuredSurgePrice m 0 switchIJ switchJI) σ harrival hσ_meas hσ_subset rfl
  have hbound : gn21MeasuredStateRewardRate μ arrival (ctmcStructuredSurgePrice m 0 switchIJ switchJI) σ *
      gn21ScaledStateTime μ arrival σ ≤ m * gn21ScaledStateTime μ arrival σ := by
    nlinarith only [hW, hrate, hm]
  exact le_of_mul_le_mul_right hbound hT

/-- The first clause of Theorem 3 outside the fully incentive-compatible
ratio range: fixed prices attain both prescribed accept-all state rates and
have an open initial-cutoff non-surge policy and accept-all surge policy
globally maximizing the native measured aggregate reward. -/
theorem theorem3_initial_cutoff_prices_exist_of_ratio_le_C
    (μI μJ : Measure ℝ) [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (arrivalI arrivalJ switchIJ switchJI R1 R2 : ℝ)
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (hR1 : 0 ≤ R1) (hR1R2 : R1 < R2)
    (htI : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μI)
    (htJ : IntegrableOn (fun τ : ℝ => τ) acceptAllPolicy μJ)
    (hmassI : 0 < μI acceptAllPolicy) (hmassJ : 0 < μJ acceptAllPolicy)
    (hratio : R1 / R2 ≤ theorem3FeasibilityThresholdC
      (gn21ScaledStateTime μI arrivalI acceptAllPolicy)
      (gn21ScaledStateTime μJ arrivalJ acceptAllPolicy)
      (gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy)
      (gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy) switchIJ) :
    ∃ m1 m2 z2 : ℝ, ∃ σstar : Set ℝ,
      0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ z2 ∧ IsOpen σstar ∧ MeasurableSet σstar ∧ σstar ⊆ acceptAllPolicy ∧
      (σstar = acceptAllPolicy ∨ ∃ t : ℝ, 0 ≤ t ∧ σstar = Set.Ioo 0 t) ∧
      gn21MeasuredStateRewardRate μI arrivalI
        (ctmcStructuredSurgePrice m1 0 switchIJ switchJI) acceptAllPolicy = R1 ∧
      gn21MeasuredStateRewardRate μJ arrivalJ
        (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) acceptAllPolicy = R2 ∧
      (∀ σI : Set ℝ, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        gn21MeasuredStateRewardRate μI arrivalI
          (ctmcStructuredSurgePrice m1 0 switchIJ switchJI) σI < R2) ∧
      ∀ σI σJ : Set ℝ, MeasurableSet σI → σI ⊆ acceptAllPolicy →
        MeasurableSet σJ → σJ ⊆ acceptAllPolicy →
        gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          (ctmcStructuredSurgePrice m1 0 switchIJ switchJI)
          (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) σI σJ ≤
        gn21MeasuredAggregateRewardPrimitives μI μJ arrivalI arrivalJ switchIJ switchJI
          (ctmcStructuredSurgePrice m1 0 switchIJ switchJI)
          (ctmcStructuredSurgePrice m2 z2 switchJI switchIJ) σstar acceptAllPolicy := by
  let T1 := gn21ScaledStateTime μI arrivalI acceptAllPolicy
  let T2 := gn21ScaledStateTime μJ arrivalJ acceptAllPolicy
  let Q1 := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI acceptAllPolicy
  let Q2 := gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ acceptAllPolicy
  let m1 := R1 * T1 / (T1 - 1)
  have hR2 : 0 < R2 := lt_of_le_of_lt hR1 hR1R2
  have hsum : 0 < switchIJ + switchJI := add_pos hswitchIJ hswitchJI
  have hsumJ : 0 < switchJI + switchIJ := add_pos hswitchJI hswitchIJ
  have hqI := integrableOn_gn21SwitchProb_of_time_integrable μI switchIJ switchJI
    acceptAllPolicy hswitchIJ.le hsum (fun _ h => h) measurableSet_acceptAllPolicy htI
  have hQ1 : switchIJ < Q1 := paper_remark4_exit_weight_gt_switch_of_positive_measure
    μI arrivalI switchIJ switchJI acceptAllPolicy harrivalI hswitchIJ hsum
    measurableSet_acceptAllPolicy (fun _ h => h) hqI hmassI
  have hgapI : 0 ≤ switchIJ * T1 - Q1 := by
    rw [paper_remark4_scaled_time_minus_exit_weight_eq_integral μI arrivalI switchIJ switchJI
      acceptAllPolicy htI hqI]
    exact paper_remark4_scaled_time_minus_exit_weight_nonneg μI arrivalI switchIJ switchJI
      acceptAllPolicy harrivalI.le hswitchIJ.le hsum measurableSet_acceptAllPolicy (fun _ h => h)
  have hT1 : 1 < T1 := by
    have hprod : 0 < switchIJ * (T1 - 1) := by nlinarith only [hgapI, hQ1]
    exact sub_pos.mp (pos_of_mul_pos_right hprod hswitchIJ.le)
  have hT1_pos : 0 < T1 := lt_trans zero_lt_one hT1
  have hT2_pos : 0 < T2 := gn21ScaledStateTime_pos_of_nonneg μJ arrivalJ acceptAllPolicy
    harrivalJ.le measurableSet_acceptAllPolicy (fun _ h => h)
  have hQ2_pos : 0 < Q2 := gn21ExitWeightIntegral_pos_of_switch_pos μJ arrivalJ switchJI switchIJ
    acceptAllPolicy harrivalJ.le hswitchJI hsumJ measurableSet_acceptAllPolicy (fun _ h => h)
  have hm1 : 0 ≤ m1 := div_nonneg (mul_nonneg hR1 hT1_pos.le) (sub_pos.mpr hT1).le
  have hm1R2 : m1 < R2 := by
    have hbound := multiplicative_multiplier_lt_target_of_ratio_le_C (R1 / R2) R2 T1 T2 Q1 Q2
      switchIJ hR2 hT1 hT2_pos hQ1 hQ2_pos hswitchIJ hgapI hratio
    simpa only [div_mul_cancel₀ R1 hR2.ne'] using hbound
  rcases exists_fixed_prices_with_initial_nonsurge_optimum μI μJ arrivalI arrivalJ switchIJ switchJI
      m1 R2 harrivalI harrivalJ hswitchIJ hswitchJI hm1 hm1R2 hR2 htI htJ hmassJ with
    ⟨m2, z2, σstar, hm2, hz2, hopen, hstar_meas, hstar_subset, hshape, hrateJ, hcomparison⟩
  have hWI : gn21ScaledStateEarning μI arrivalI (ctmcStructuredSurgePrice m1 0 switchIJ switchJI)
      acceptAllPolicy = R1 * T1 := by
    rw [paper_remark2_structured_scaled_earning_algebra μI arrivalI m1 0 switchIJ switchJI
      acceptAllPolicy htI hqI]
    simp only [zero_mul, add_zero]
    exact div_mul_cancel₀ _ (sub_pos.mpr hT1).ne'
  have hmassI_real := singleStateTripMass_pos_of_measure_ne_zero_ne_top μI acceptAllPolicy
    hmassI.ne' (measure_ne_top μI acceptAllPolicy)
  have hrateI : gn21MeasuredStateRewardRate μI arrivalI (ctmcStructuredSurgePrice m1 0 switchIJ switchJI)
      acceptAllPolicy = R1 := by
    rw [gn21MeasuredStateRewardRate_eq_scaled_primitives μI arrivalI
      (ctmcStructuredSurgePrice m1 0 switchIJ switchJI) acceptAllPolicy
      hmassI_real.ne' (mul_pos harrivalI hmassI_real).ne', hWI]
    exact mul_div_cancel_right₀ _ hT1_pos.ne'
  exact ⟨m1, m2, z2, σstar, hm1, hm2, hz2, hopen, hstar_meas, hstar_subset, hshape,
    hrateI, hrateJ,
    (fun σI hσI_meas hσI_subset => lt_of_le_of_lt
      (multiplicative_current_state_rate_le_multiplier μI arrivalI m1 switchIJ switchJI σI
        harrivalI hm1 hswitchIJ hsum hσI_meas hσI_subset (htI.mono_set hσI_subset)) hm1R2),
    hcomparison⟩

end

end GN21DriverSurgePricing.SourceCutoffConstruction

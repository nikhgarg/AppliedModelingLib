import AppliedModelingLib.Foundations.Probability.RenewalReward
import AppliedModelingLib.Foundations.Probability.IndependentPairLaw
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Real-time interpolation of signed renewal reward

An integrable cycle's gross absolute payments control the unfinished-cycle
error even when net payments are signed. The empirical means of cycle time,
net reward, and gross payments supply both the boundary-time reward limit
and the negligible unfinished-cycle terms.
-/

namespace GN21DriverSurgePricing.CalendarTimeRewardBridge

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open AppliedModelingLib.Probability
open scoped Function Topology

/-- Sum of the first `n` cycle observations. -/
def cyclePrefix (X : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, X i

theorem cyclePrefix_zero (X : ℕ → ℝ) : cyclePrefix X 0 = 0 := by
  simp [cyclePrefix]

theorem cyclePrefix_succ (X : ℕ → ℝ) (n : ℕ) :
    cyclePrefix X (n + 1) = cyclePrefix X n + X n := by
  exact Finset.sum_range_succ X n

/-- Finite convergence of prefix empirical means makes the next observation
negligible relative to the number of completed cycles. -/
theorem cycle_term_div_nat_tendsto_zero_of_empirical_mean
    (X : ℕ → ℝ) (mean : ℝ)
    (hmean : Tendsto (fun n : ℕ => cyclePrefix X n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (fun n : ℕ => X n / (n : ℝ)) atTop (𝓝 0) := by
  have hsucc_mean := hmean.comp (tendsto_add_atTop_nat 1)
  have hsucc_ratio : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_neg_cancel_right] using
      (tendsto_natCast_div_add_atTop (-1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlimit : Tendsto (fun n : ℕ =>
      (cyclePrefix X (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - cyclePrefix X n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_one, sub_self] using (hsucc_mean.mul hsucc_ratio).sub hmean
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hsucc_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [cyclePrefix_succ]
  field_simp [hn_ne, hsucc_ne]; ring

/-- Nonnegative cycle lengths make elapsed cycle-boundary times monotone. -/
theorem monotone_cyclePrefix_of_nonneg (time : ℕ → ℝ) (htime : ∀ n, 0 ≤ time n) :
    Monotone (cyclePrefix time) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cyclePrefix_succ]
  exact le_add_of_nonneg_right (htime n)

/-- A completed-cycle index bracketed by cumulative cycle times goes to
infinity as the real calendar time goes to infinity. -/
theorem completed_index_tendsto_atTop_of_brackets
    (time : ℕ → ℝ) (index : ℝ → ℕ)
    (htime : ∀ n, 0 ≤ time n)
    (hbracket : ∀ t : ℝ, 0 ≤ t →
      cyclePrefix time (index t) ≤ t ∧ t < cyclePrefix time (index t + 1)) :
    Tendsto index atTop atTop := by
  have hmono := monotone_cyclePrefix_of_nonneg time htime
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (max 0 (cyclePrefix time k))] with t ht
  have ht_nonneg : 0 ≤ t := le_trans (le_max_left _ _) ht
  have ht_boundary : cyclePrefix time k ≤ t := le_trans (le_max_right _ _) ht
  by_contra hnot
  have hindex : index t < k := lt_of_not_ge hnot
  have hnext : index t + 1 ≤ k := by omega
  exact (not_lt_of_ge ht_boundary)
    (lt_of_lt_of_le (hbracket t ht_nonneg).2 (hmono hnext))

/-- Calendar interpolation from finite cycle empirical means and an actual
unfinished-cycle absolute-payment bound. No sign condition on net reward or
on calendar earnings is required. -/
theorem calendar_reward_tendsto_of_cycle_empirical_means
    (time reward gross : ℕ → ℝ) (earnings : ℝ → ℝ) (index : ℝ → ℕ)
    (meanTime meanReward meanGross : ℝ)
    (htime : ∀ n, 0 ≤ time n)
    (hbracket : ∀ t : ℝ, 0 ≤ t →
      cyclePrefix time (index t) ≤ t ∧ t < cyclePrefix time (index t + 1))
    (hpartial : ∀ t : ℝ, 0 ≤ t →
      |earnings t - cyclePrefix reward (index t)| ≤ gross (index t))
    (htime_mean : Tendsto (fun n : ℕ => cyclePrefix time n / (n : ℝ)) atTop (𝓝 meanTime))
    (hreward_mean : Tendsto (fun n : ℕ => cyclePrefix reward n / (n : ℝ)) atTop (𝓝 meanReward))
    (hgross_mean : Tendsto (fun n : ℕ => cyclePrefix gross n / (n : ℝ)) atTop (𝓝 meanGross))
    (hmeanTime : 0 < meanTime) :
    Tendsto (fun t : ℝ => earnings t / t) atTop (𝓝 (meanReward / meanTime)) := by
  have hindex := completed_index_tendsto_atTop_of_brackets time index htime hbracket
  have hindex_pos : ∀ᶠ t : ℝ in atTop, 1 ≤ index t := hindex.eventually (eventually_ge_atTop 1)
  have hcalendar_pos : ∀ᶠ t : ℝ in atTop, 0 ≤ t := eventually_ge_atTop 0
  have htime_term := (cycle_term_div_nat_tendsto_zero_of_empirical_mean time meanTime htime_mean).comp hindex
  have hgross_term := (cycle_term_div_nat_tendsto_zero_of_empirical_mean gross meanGross hgross_mean).comp hindex
  have htime_lower := htime_mean.comp hindex
  have htime_upper : Tendsto
      (fun t : ℝ => cyclePrefix time (index t + 1) / (index t : ℝ)) atTop (𝓝 meanTime) := by
    have h := htime_lower.add htime_term
    simpa only [Function.comp_apply, add_zero, ← add_div, ← cyclePrefix_succ] using h
  have htime_calendar : Tendsto (fun t : ℝ => t / (index t : ℝ)) atTop (𝓝 meanTime) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' htime_lower htime_upper
    · filter_upwards [hcalendar_pos] with t ht
      exact div_le_div_of_nonneg_right (hbracket t ht).1 (Nat.cast_nonneg _)
    · filter_upwards [hcalendar_pos] with t ht
      exact div_le_div_of_nonneg_right (hbracket t ht).2.le (Nat.cast_nonneg _)
  have hreward_cycle := hreward_mean.comp hindex
  have hreward_lower : Tendsto
      (fun t : ℝ => cyclePrefix reward (index t) / (index t : ℝ) - gross (index t) / (index t : ℝ))
      atTop (𝓝 meanReward) := by
    simpa only [sub_zero] using hreward_cycle.sub hgross_term
  have hreward_upper : Tendsto
      (fun t : ℝ => cyclePrefix reward (index t) / (index t : ℝ) + gross (index t) / (index t : ℝ))
      atTop (𝓝 meanReward) := by
    simpa only [add_zero] using hreward_cycle.add hgross_term
  have hreward_calendar : Tendsto (fun t : ℝ => earnings t / (index t : ℝ)) atTop (𝓝 meanReward) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hreward_lower hreward_upper
    · filter_upwards [hcalendar_pos] with t ht
      have hbound := (abs_le.mp (hpartial t ht)).1
      have hle : cyclePrefix reward (index t) - gross (index t) ≤ earnings t := by linarith
      simpa only [sub_div] using div_le_div_of_nonneg_right hle (Nat.cast_nonneg (index t) : (0 : ℝ) ≤ index t)
    · filter_upwards [hcalendar_pos] with t ht
      have hbound := (abs_le.mp (hpartial t ht)).2
      have hle : earnings t ≤ cyclePrefix reward (index t) + gross (index t) := by linarith
      simpa only [add_div] using div_le_div_of_nonneg_right hle (Nat.cast_nonneg (index t) : (0 : ℝ) ≤ index t)
  have hratio := hreward_calendar.div htime_calendar hmeanTime.ne'
  apply hratio.congr'
  filter_upwards [hindex_pos, eventually_ge_atTop (1 : ℝ)] with t hn ht
  have hn_ne : (index t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have ht_ne : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht).ne'
  change (earnings t / (index t : ℝ)) / (t / (index t : ℝ)) = earnings t / t
  field_simp [hn_ne, ht_ne]

/-- Positive finite empirical mean makes cumulative cycle time diverge. -/
theorem cyclePrefix_tendsto_atTop_of_positive_mean
    (time : ℕ → ℝ) (meanTime : ℝ)
    (hmean : Tendsto (fun n : ℕ => cyclePrefix time n / (n : ℝ)) atTop (𝓝 meanTime))
    (hmeanTime : 0 < meanTime) :
    Tendsto (cyclePrefix time) atTop atTop := by
  have hhalf : 0 < meanTime / 2 := by positivity
  have hlinear : Tendsto (fun n : ℕ => (meanTime / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hhalf
  have hmean_lower : ∀ᶠ n : ℕ in atTop, meanTime / 2 < cyclePrefix time n / (n : ℝ) :=
    (tendsto_order.1 hmean).1 (meanTime / 2) (by linarith)
  apply tendsto_atTop_mono' atTop _ hlinear
  filter_upwards [hmean_lower, eventually_ge_atTop 1] with n hn hpositive
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hpositive)
  exact ((lt_div_iff₀ hn_pos).mp hn).le

/-- Index of the cycle containing a calendar time: the first next cycle
boundary strictly above that time. The default branch is irrelevant when
cumulative cycle time diverges. -/
def completedCycleIndex (time : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, t < cyclePrefix time (n + 1) then Nat.find h else 0

/-- Diverging cumulative cycle times make the canonical index satisfy its
literal boundary brackets at every nonnegative real time. -/
theorem completedCycleIndex_brackets
    (time : ℕ → ℝ) (htop : Tendsto (cyclePrefix time) atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) :
    cyclePrefix time (completedCycleIndex time t) ≤ t ∧
      t < cyclePrefix time (completedCycleIndex time t + 1) := by
  classical
  have hex : ∃ n : ℕ, t < cyclePrefix time (n + 1) :=
    ((htop.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop t)).exists
  unfold completedCycleIndex
  rw [dif_pos hex]
  refine ⟨?_, Nat.find_spec hex⟩
  by_cases hzero : Nat.find hex = 0
  · simpa only [hzero, cyclePrefix_zero] using ht
  · have hpred : Nat.find hex - 1 < Nat.find hex := by omega
    have hnot := Nat.find_min hex hpred
    have hpred_succ : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [hpred_succ] at hnot
    exact le_of_not_gt hnot

/-- The empirical means alone construct a canonical completed-cycle count
and imply convergence over all real calendar times. -/
theorem calendar_reward_tendsto_of_empirical_means
    (time reward gross : ℕ → ℝ) (earnings : ℝ → ℝ)
    (meanTime meanReward meanGross : ℝ)
    (htime : ∀ n, 0 ≤ time n)
    (hpartial : ∀ t : ℝ, 0 ≤ t →
      |earnings t - cyclePrefix reward (completedCycleIndex time t)| ≤
        gross (completedCycleIndex time t))
    (htime_mean : Tendsto (fun n : ℕ => cyclePrefix time n / (n : ℝ)) atTop (𝓝 meanTime))
    (hreward_mean : Tendsto (fun n : ℕ => cyclePrefix reward n / (n : ℝ)) atTop (𝓝 meanReward))
    (hgross_mean : Tendsto (fun n : ℕ => cyclePrefix gross n / (n : ℝ)) atTop (𝓝 meanGross))
    (hmeanTime : 0 < meanTime) :
    Tendsto (fun t : ℝ => earnings t / t) atTop (𝓝 (meanReward / meanTime)) := by
  have htop := cyclePrefix_tendsto_atTop_of_positive_mean time meanTime htime_mean hmeanTime
  exact calendar_reward_tendsto_of_cycle_empirical_means time reward gross earnings
    (completedCycleIndex time) meanTime meanReward meanGross htime
    (fun t ht => completedCycleIndex_brackets time htop t ht) hpartial
    htime_mean hreward_mean hgross_mean hmeanTime

/-- IID cycle time, signed reward, and gross absolute payments yield the
full-calendar reward limit. The unfinished-payment condition is a primitive
pathwise bound, not a premise asserting the desired real-time limit. -/
theorem ae_calendar_reward_tendsto_of_iid_cycles
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (time reward gross : ℕ → Ω → ℝ) (earnings : Ω → ℝ → ℝ)
    (htime_int : Integrable (time 0) P)
    (hreward_int : Integrable (reward 0) P)
    (hgross_int : Integrable (gross 0) P)
    (htime_indep : Pairwise ((· ⟂ᵢ[P] ·) on time))
    (hreward_indep : Pairwise ((· ⟂ᵢ[P] ·) on reward))
    (hgross_indep : Pairwise ((· ⟂ᵢ[P] ·) on gross))
    (htime_ident : ∀ n, IdentDistrib (time n) (time 0) P P)
    (hreward_ident : ∀ n, IdentDistrib (reward n) (reward 0) P P)
    (hgross_ident : ∀ n, IdentDistrib (gross n) (gross 0) P P)
    (htime_nonneg : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 ≤ time n ω)
    (hpartial : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      |earnings ω t - cyclePrefix (fun n => reward n ω)
        (completedCycleIndex (fun n => time n ω) t)| ≤
          gross (completedCycleIndex (fun n => time n ω) t) ω)
    (hmeanTime : 0 < ∫ ω, time 0 ω ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => earnings ω t / t) atTop
      (𝓝 ((∫ ω, reward 0 ω ∂P) / (∫ ω, time 0 ω ∂P))) := by
  have ht := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid
    time htime_int htime_indep htime_ident
  have hr := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid
    reward hreward_int hreward_indep hreward_ident
  have hg := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid
    gross hgross_int hgross_indep hgross_ident
  filter_upwards [ht, hr, hg, htime_nonneg, hpartial] with ω htω hrω hgω hnonneg hbound
  exact calendar_reward_tendsto_of_empirical_means
    (fun n => time n ω) (fun n => reward n ω) (fun n => gross n ω) (earnings ω)
    (∫ ω, time 0 ω ∂P) (∫ ω, reward 0 ω ∂P) (∫ ω, gross 0 ω ∂P)
    hnonneg hbound htω hrω hgω hmeanTime

/-- A measurable regenerative step with an independent literal tail supplies
the IID cycle laws needed for full-calendar interpolation. All moment and
sign hypotheses are on the one-step summary law; the calendar earnings enter
only through their unfinished-cycle absolute-payment bound. -/
theorem ae_calendar_reward_tendsto_of_regenerative_step
    {State Summary : Type*} [MeasurableSpace State] [MeasurableSpace Summary]
    (P : Measure State) [IsProbabilityMeasure P]
    (B : Measure Summary) [SFinite B]
    (step : State → Summary × State) (hstep : Measurable step)
    (hstep_law : Measure.map step P = B.prod P)
    (time reward gross : Summary → ℝ) (earnings : State → ℝ → ℝ)
    (htime_meas : Measurable time) (hreward_meas : Measurable reward)
    (hgross_meas : Measurable gross)
    (htime_int : Integrable time B) (hreward_int : Integrable reward B)
    (hgross_int : Integrable gross B)
    (htime_nonneg : ∀ᵐ b ∂B, 0 ≤ time b)
    (hpartial : ∀ᵐ state ∂P, ∀ t : ℝ, 0 ≤ t →
      |earnings state t - cyclePrefix
        (fun n => reward (regenerativeSummary step n state))
        (completedCycleIndex (fun n => time (regenerativeSummary step n state)) t)| ≤
          gross (regenerativeSummary step
            (completedCycleIndex (fun n => time (regenerativeSummary step n state)) t) state))
    (hmeanTime : 0 < ∫ b, time b ∂B) :
    ∀ᵐ state ∂P, Tendsto (fun t : ℝ => earnings state t / t) atTop
      (𝓝 ((∫ b, reward b ∂B) / (∫ b, time b ∂B))) := by
  let T : ℕ → State → ℝ := fun n => time ∘ regenerativeSummary step n
  let R : ℕ → State → ℝ := fun n => reward ∘ regenerativeSummary step n
  let G : ℕ → State → ℝ := fun n => gross ∘ regenerativeSummary step n
  have hsummary_meas := measurable_regenerativeSummary step hstep
  have hsummary_map := regenerativeSummary_map_eq P B step hstep hstep_law
  have hsummary_law : HasLaw (regenerativeSummary step 0) B P :=
    ⟨(hsummary_meas 0).aemeasurable, hsummary_map 0⟩
  have hT_int : Integrable (T 0) P := by
    apply Integrable.comp_measurable ?_ (hsummary_meas 0)
    simpa only [hsummary_map 0] using htime_int
  have hR_int : Integrable (R 0) P := by
    apply Integrable.comp_measurable ?_ (hsummary_meas 0)
    simpa only [hsummary_map 0] using hreward_int
  have hG_int : Integrable (G 0) P := by
    apply Integrable.comp_measurable ?_ (hsummary_meas 0)
    simpa only [hsummary_map 0] using hgross_int
  have hsummary_indep := regenerativeSummary_pairwise_indepFun P B step hstep hstep_law
  have hT_indep : Pairwise ((· ⟂ᵢ[P] ·) on T) := by
    intro n m hnm
    exact (hsummary_indep hnm).comp htime_meas htime_meas
  have hR_indep : Pairwise ((· ⟂ᵢ[P] ·) on R) := by
    intro n m hnm
    exact (hsummary_indep hnm).comp hreward_meas hreward_meas
  have hG_indep : Pairwise ((· ⟂ᵢ[P] ·) on G) := by
    intro n m hnm
    exact (hsummary_indep hnm).comp hgross_meas hgross_meas
  have hT_ident : ∀ n, IdentDistrib (T n) (T 0) P P := fun n =>
    (regenerativeSummary_identDistrib P B step hstep hstep_law n).comp htime_meas
  have hR_ident : ∀ n, IdentDistrib (R n) (R 0) P P := fun n =>
    (regenerativeSummary_identDistrib P B step hstep hstep_law n).comp hreward_meas
  have hG_ident : ∀ n, IdentDistrib (G n) (G 0) P P := fun n =>
    (regenerativeSummary_identDistrib P B step hstep hstep_law n).comp hgross_meas
  have hT_nonneg : ∀ᵐ state ∂P, ∀ n : ℕ, 0 ≤ T n state := by
    apply eventually_countable_forall.mpr
    intro n
    have hn : ∀ᵐ b ∂(Measure.map (regenerativeSummary step n) P), 0 ≤ time b := by
      simpa only [hsummary_map n] using htime_nonneg
    exact (ae_map_iff (hsummary_meas n).aemeasurable
      (measurableSet_le measurable_const htime_meas)).mp hn
  have hT_integral : (∫ state, T 0 state ∂P) = ∫ b, time b ∂B :=
    hsummary_law.integral_comp htime_int.aestronglyMeasurable
  have hR_integral : (∫ state, R 0 state ∂P) = ∫ b, reward b ∂B :=
    hsummary_law.integral_comp hreward_int.aestronglyMeasurable
  have hpositive : 0 < ∫ state, T 0 state ∂P := by
    simpa only [hT_integral] using hmeanTime
  have hlimit := ae_calendar_reward_tendsto_of_iid_cycles P T R G earnings
    hT_int hR_int hG_int hT_indep hR_indep hG_indep
    hT_ident hR_ident hG_ident hT_nonneg hpartial hpositive
  simpa only [hT_integral, hR_integral] using hlimit

/-- The same full-calendar limit identifies the source's real-time liminf,
without requiring nonnegative net payments. -/
theorem calendar_reward_liminf_eq_of_tendsto
    (earnings : ℝ → ℝ) (rate : ℝ)
    (h : Tendsto (fun t : ℝ => earnings t / t) atTop (𝓝 rate)) :
    Filter.liminf (fun t : ℝ => earnings t / t) atTop = rate :=
  h.liminf_eq

end

end GN21DriverSurgePricing.CalendarTimeRewardBridge

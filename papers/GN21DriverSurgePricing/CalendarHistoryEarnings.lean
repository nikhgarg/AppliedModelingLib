import GN21DriverSurgePricing.NullPolicyCalendar
import GN21DriverSurgePricing.CalendarTimeRewardBridge

/-!
# Earnings from actual acceptance times in chronological histories

A record carries the state in which its trip was accepted and the native
switch-or-trip history. Trip payments enter at the recorded waiting-time
offset, rather than at completion. Finite chronological prefixes determine
calendar earnings once their elapsed time exceeds the requested time.
-/

namespace GN21DriverSurgePricing.CalendarHistoryEarnings

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology Function
open CalendarTimeRewardBridge

/-- The source state of an acceptance and its literal tagged subcycle history. -/
abbrev History := Fin 2 × GN21RawPostThinningRaceHistory

def recordTime (h : History) : ℝ := gn21RawPostThinningRaceHistoryTime h.2

def recordReward (w : Fin 2 → PricingFunction) (h : History) : ℝ :=
  gn21RawPostThinningRaceHistoryEarning (w h.1) h.2

/-- Absolute payment of the individual accepted trip, or zero for a switch. -/
def recordGross (w : Fin 2 → PricingFunction) (h : History) : ℝ := |recordReward w h|

def validRecord (h : History) : Prop :=
  match h.2 with
  | Sum.inl elapsed => 0 ≤ elapsed
  | Sum.inr z => 0 ≤ z.2.1 ∧ 0 ≤ z.2.2

/-- A trip contributes as soon as its request is accepted after the recorded
open waiting time. Its busy time is not an additional payment delay. -/
def acceptedReward (w : Fin 2 → PricingFunction) (t : ℝ) (h : History) : ℝ :=
  match h.2 with
  | Sum.inl _ => 0
  | Sum.inr z => if z.2.1 ≤ t then w h.1 z.2.2 else 0

def historyTime : List History → ℝ
  | [] => 0
  | h :: hs => recordTime h + historyTime hs

def historyReward (w : Fin 2 → PricingFunction) : List History → ℝ
  | [] => 0
  | h :: hs => recordReward w h + historyReward w hs

def historyGross (w : Fin 2 → PricingFunction) : List History → ℝ
  | [] => 0
  | h :: hs => recordGross w h + historyGross w hs

/-- Net payments for requests accepted by elapsed time `t` in this literal
chronological history. The remaining time is shifted by each native subcycle. -/
def historyAcceptedEarning (w : Fin 2 → PricingFunction) : List History → ℝ → ℝ
  | [], _ => 0
  | h :: hs, t => acceptedReward w t h + historyAcceptedEarning w hs (t - recordTime h)

theorem recordGross_eq_abs_price (w : Fin 2 → PricingFunction) (h : History) :
    recordGross w h = recordReward (fun state τ => |w state τ|) h := by
  rcases h with ⟨state, h⟩
  cases h <;> simp [recordGross, recordReward, gn21RawPostThinningRaceHistoryEarning]

theorem recordTime_nonneg (h : History) (hh : validRecord h) : 0 ≤ recordTime h := by
  rcases h with ⟨state, h⟩
  cases h with
  | inl elapsed => exact hh
  | inr z => exact add_nonneg hh.1 hh.2

theorem abs_acceptedReward_le (w : Fin 2 → PricingFunction) (t : ℝ) (h : History) :
    |acceptedReward w t h| ≤ recordGross w h := by
  rcases h with ⟨state, h⟩
  cases h with
  | inl elapsed => simp [acceptedReward, recordGross, recordReward,
      gn21RawPostThinningRaceHistoryEarning]
  | inr z =>
      simp only [acceptedReward, recordGross, recordReward,
        gn21RawPostThinningRaceHistoryEarning]
      split_ifs <;> simp

theorem acceptedReward_eq_full_of_time_le
    (w : Fin 2 → PricingFunction) (t : ℝ) (h : History)
    (hh : validRecord h) (ht : recordTime h ≤ t) :
    acceptedReward w t h = recordReward w h := by
  rcases h with ⟨state, h⟩
  cases h with
  | inl elapsed => rfl
  | inr z =>
      have hwait : z.2.1 ≤ t := le_trans (le_add_of_nonneg_right hh.2) ht
      simp only [acceptedReward, recordReward, gn21RawPostThinningRaceHistoryEarning,
        if_pos hwait]

theorem acceptedReward_eq_zero_of_neg
    (w : Fin 2 → PricingFunction) (t : ℝ) (h : History)
    (hh : validRecord h) (ht : t < 0) : acceptedReward w t h = 0 := by
  rcases h with ⟨state, h⟩
  cases h with
  | inl elapsed => rfl
  | inr z =>
      have hwait : ¬z.2.1 ≤ t := by linarith [hh.1]
      simp only [acceptedReward, if_neg hwait]

theorem historyTime_append (a b : List History) :
    historyTime (a ++ b) = historyTime a + historyTime b := by
  induction a with
  | nil => simp [historyTime]
  | cons h hs ih => simp only [List.cons_append, historyTime, ih]; ring

theorem historyReward_append (w : Fin 2 → PricingFunction) (a b : List History) :
    historyReward w (a ++ b) = historyReward w a + historyReward w b := by
  induction a with
  | nil => simp [historyReward]
  | cons h hs ih => simp only [List.cons_append, historyReward, ih]; ring

theorem historyGross_append (w : Fin 2 → PricingFunction) (a b : List History) :
    historyGross w (a ++ b) = historyGross w a + historyGross w b := by
  induction a with
  | nil => simp [historyGross]
  | cons h hs ih => simp only [List.cons_append, historyGross, ih]; ring

theorem historyGross_eq_abs_price (w : Fin 2 → PricingFunction) (hs : List History) :
    historyGross w hs = historyReward (fun state τ => |w state τ|) hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [historyGross, historyReward, recordGross_eq_abs_price, ih]

theorem historyAcceptedEarning_append
    (w : Fin 2 → PricingFunction) (a b : List History) (t : ℝ) :
    historyAcceptedEarning w (a ++ b) t =
      historyAcceptedEarning w a t + historyAcceptedEarning w b (t - historyTime a) := by
  induction a generalizing t with
  | nil => simp [historyAcceptedEarning, historyTime]
  | cons h hs ih =>
      simp only [List.cons_append, historyAcceptedEarning, historyTime, ih]
      rw [show t - recordTime h - historyTime hs = t - (recordTime h + historyTime hs) by ring]
      ring

theorem historyTime_nonneg (hs : List History) (hh : ∀ h ∈ hs, validRecord h) :
    0 ≤ historyTime hs := by
  induction hs with
  | nil => exact le_rfl
  | cons h hs ih =>
      exact add_nonneg (recordTime_nonneg h (hh h (by simp)))
        (ih (fun z hz => hh z (by simp [hz])))

/-- Every accepted-payment subset is controlled by the sum of individual
absolute payments, irrespective of their signs. -/
theorem abs_historyAcceptedEarning_le_gross
    (w : Fin 2 → PricingFunction) (hs : List History) (t : ℝ) :
    |historyAcceptedEarning w hs t| ≤ historyGross w hs := by
  induction hs generalizing t with
  | nil => simp [historyAcceptedEarning, historyGross]
  | cons h hs ih =>
      exact le_trans (abs_add_le _ _)
        (add_le_add (abs_acceptedReward_le w t h) (ih (t - recordTime h)))

theorem historyAcceptedEarning_eq_full_of_time_le
    (w : Fin 2 → PricingFunction) (hs : List History) (t : ℝ)
    (hh : ∀ h ∈ hs, validRecord h) (ht : historyTime hs ≤ t) :
    historyAcceptedEarning w hs t = historyReward w hs := by
  induction hs generalizing t with
  | nil => rfl
  | cons h hs ih =>
      have hhead := hh h (by simp)
      have htail : ∀ z ∈ hs, validRecord z := fun z hz => hh z (by simp [hz])
      have hhead_time : recordTime h ≤ t := by
        have htail_time := historyTime_nonneg hs htail
        change recordTime h + historyTime hs ≤ t at ht
        linarith
      have htail_time : historyTime hs ≤ t - recordTime h := by
        change recordTime h + historyTime hs ≤ t at ht
        linarith
      simp only [historyAcceptedEarning, historyReward,
        acceptedReward_eq_full_of_time_le w t h hhead hhead_time, ih _ htail htail_time]

theorem historyAcceptedEarning_eq_zero_of_neg
    (w : Fin 2 → PricingFunction) (hs : List History) (t : ℝ)
    (hh : ∀ h ∈ hs, validRecord h) (ht : t < 0) :
    historyAcceptedEarning w hs t = 0 := by
  induction hs generalizing t with
  | nil => rfl
  | cons h hs ih =>
      have hhead := hh h (by simp)
      have htail : ∀ z ∈ hs, validRecord z := fun z hz => hh z (by simp [hz])
      have hnext : t - recordTime h < 0 := by linarith [recordTime_nonneg h hhead]
      simp only [historyAcceptedEarning, acceptedReward_eq_zero_of_neg w t h hhead ht,
        ih _ htail hnext, zero_add]

/-- The complete records in the first `n` alternating cycles. -/
def historyPrefix (cycles : ℕ → List History) : ℕ → List History
  | 0 => []
  | n + 1 => historyPrefix cycles n ++ cycles n

theorem historyPrefix_time (cycles : ℕ → List History) (n : ℕ) :
    historyTime (historyPrefix cycles n) = cyclePrefix (fun i => historyTime (cycles i)) n := by
  induction n with
  | zero => simp [historyPrefix, historyTime, cyclePrefix]
  | succ n ih => rw [historyPrefix, historyTime_append, ih, cyclePrefix_succ]

theorem historyPrefix_reward (w : Fin 2 → PricingFunction)
    (cycles : ℕ → List History) (n : ℕ) :
    historyReward w (historyPrefix cycles n) = cyclePrefix (fun i => historyReward w (cycles i)) n := by
  induction n with
  | zero => simp [historyPrefix, historyReward, cyclePrefix]
  | succ n ih => rw [historyPrefix, historyReward_append, ih, cyclePrefix_succ]

theorem historyPrefix_valid (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h) (n : ℕ) :
    ∀ h ∈ historyPrefix cycles n, validRecord h := by
  induction n with
  | zero => simp [historyPrefix]
  | succ n ih =>
      intro h hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact ih h hmem
      · exact hh n h hmem

/-- Calendar earnings are the actual accepted-trip payments in a complete
chronological prefix extending beyond the calendar time. -/
def calendarEarning (w : Fin 2 → PricingFunction) (cycles : ℕ → List History) (t : ℝ) : ℝ :=
  historyAcceptedEarning w
    (historyPrefix cycles (completedCycleIndex (fun n => historyTime (cycles n)) t + 1)) t

theorem calendarEarning_eq_completed_and_partial
    (w : Fin 2 → PricingFunction) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (htop : Tendsto (cyclePrefix (fun n => historyTime (cycles n))) atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) :
    calendarEarning w cycles t =
      cyclePrefix (fun n => historyReward w (cycles n))
        (completedCycleIndex (fun n => historyTime (cycles n)) t) +
      historyAcceptedEarning w
        (cycles (completedCycleIndex (fun n => historyTime (cycles n)) t))
        (t - cyclePrefix (fun n => historyTime (cycles n))
          (completedCycleIndex (fun n => historyTime (cycles n)) t)) := by
  let N := completedCycleIndex (fun n => historyTime (cycles n)) t
  have hbound := (completedCycleIndex_brackets (fun n => historyTime (cycles n)) htop t ht).1
  unfold calendarEarning
  rw [historyPrefix, historyAcceptedEarning_append,
    historyAcceptedEarning_eq_full_of_time_le w (historyPrefix cycles N) t
      (historyPrefix_valid cycles hh N) (by simpa only [historyPrefix_time] using hbound),
    historyPrefix_reward, historyPrefix_time]

/-- The unfinished-cycle error is a derived finite absolute-payment bound,
not a condition imposed on the desired calendar reward process. -/
theorem calendarEarning_unfinished_bound
    (w : Fin 2 → PricingFunction) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (htop : Tendsto (cyclePrefix (fun n => historyTime (cycles n))) atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) :
    |calendarEarning w cycles t -
      cyclePrefix (fun n => historyReward w (cycles n))
        (completedCycleIndex (fun n => historyTime (cycles n)) t)| ≤
      historyGross w (cycles (completedCycleIndex (fun n => historyTime (cycles n)) t)) := by
  rw [calendarEarning_eq_completed_and_partial w cycles hh htop t ht, add_sub_cancel_left]
  exact abs_historyAcceptedEarning_le_gross _ _ _

/-- Once a complete prefix reaches beyond `t`, later histories contain no
additional request accepted by `t`. -/
theorem historyPrefix_earning_stable
    (w : Fin 2 → PricingFunction) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (n : ℕ) (t : ℝ) (ht : t < historyTime (historyPrefix cycles n)) (k : ℕ) :
    historyAcceptedEarning w (historyPrefix cycles (n + k)) t =
      historyAcceptedEarning w (historyPrefix cycles n) t := by
  have hmono := monotone_cyclePrefix_of_nonneg (fun i => historyTime (cycles i))
    (fun i => historyTime_nonneg (cycles i) (hh i))
  induction k with
  | zero => simp
  | succ k ih =>
      have hclock : historyTime (historyPrefix cycles n) ≤
          historyTime (historyPrefix cycles (n + k)) := by
        simp only [historyPrefix_time]
        exact hmono (Nat.le_add_right n k)
      have hremaining : t - historyTime (historyPrefix cycles (n + k)) < 0 := by linarith
      rw [show n + (k + 1) = (n + k) + 1 by omega,
        historyPrefix, historyAcceptedEarning_append,
        historyAcceptedEarning_eq_zero_of_neg w (cycles (n + k)) _ (hh (n + k)) hremaining,
        add_zero, ih]

/-- The calendar definition equals the accepted-payment sum in every longer
literal cycle prefix, so its value is independent of the chosen truncation. -/
theorem calendarEarning_eq_any_longer_prefix
    (w : Fin 2 → PricingFunction) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (htop : Tendsto (cyclePrefix (fun n => historyTime (cycles n))) atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ)
    (hn : completedCycleIndex (fun i => historyTime (cycles i)) t + 1 ≤ n) :
    calendarEarning w cycles t = historyAcceptedEarning w (historyPrefix cycles n) t := by
  let N := completedCycleIndex (fun i => historyTime (cycles i)) t
  have hupper : t < historyTime (historyPrefix cycles (N + 1)) := by
    simpa only [historyPrefix_time] using
      (completedCycleIndex_brackets (fun i => historyTime (cycles i)) htop t ht).2
  have heq : n = (N + 1) + (n - (N + 1)) := by dsimp [N] at *; omega
  unfold calendarEarning
  rw [heq]
  exact (historyPrefix_earning_stable w cycles hh (N + 1) t hupper _).symm

/-- Finite cycle means imply the lifetime earnings limit for payments made
at their native request-acceptance times. -/
theorem calendarEarning_tendsto_of_cycle_means
    (w : Fin 2 → PricingFunction) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (meanTime meanReward meanGross : ℝ)
    (htime_mean : Tendsto
      (fun n : ℕ => cyclePrefix (fun i => historyTime (cycles i)) n / (n : ℝ)) atTop (𝓝 meanTime))
    (hreward_mean : Tendsto
      (fun n : ℕ => cyclePrefix (fun i => historyReward w (cycles i)) n / (n : ℝ)) atTop (𝓝 meanReward))
    (hgross_mean : Tendsto
      (fun n : ℕ => cyclePrefix (fun i => historyGross w (cycles i)) n / (n : ℝ)) atTop (𝓝 meanGross))
    (hmeanTime : 0 < meanTime) :
    Tendsto (fun t : ℝ => calendarEarning w cycles t / t) atTop (𝓝 (meanReward / meanTime)) := by
  have htop := cyclePrefix_tendsto_atTop_of_positive_mean
    (fun n => historyTime (cycles n)) meanTime htime_mean hmeanTime
  exact calendar_reward_tendsto_of_empirical_means
    (fun n => historyTime (cycles n)) (fun n => historyReward w (cycles n))
    (fun n => historyGross w (cycles n)) (calendarEarning w cycles)
    meanTime meanReward meanGross
    (fun n => historyTime_nonneg (cycles n) (hh n))
    (fun t ht => calendarEarning_unfinished_bound w cycles hh htop t ht)
    htime_mean hreward_mean hgross_mean hmeanTime

/-- Actual same-state records through a finite continuation prefix. -/
def nativeHistoryPrefix (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) : ℕ → List History
  | 0 => []
  | n + 1 => nativeHistoryPrefix initial policy seed n ++
      [(initial, gn21RawPostThinningRaceHistory initial (policy initial)
        (gn21RawCalendarTraceSeed initial policy n seed))]

theorem nativeHistoryPrefix_time
    (initial : Fin 2) (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) (n : ℕ) :
    historyTime (nativeHistoryPrefix initial policy seed n) =
      gn21RawCalendarNoExitHistoryFold initial policy 0
        (fun elapsed history => elapsed + gn21RawPostThinningRaceHistoryTime history) n seed := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [nativeHistoryPrefix, historyTime_append, ih,
        gn21RawCalendarNoExitHistoryFold, historyTime, recordTime, add_zero]

theorem nativeHistoryPrefix_reward
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) (n : ℕ) :
    historyReward w (nativeHistoryPrefix initial policy seed n) =
      gn21RawCalendarNoExitHistoryFold initial policy 0
        (fun earned history => earned + gn21RawPostThinningRaceHistoryEarning (w initial) history) n seed := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [nativeHistoryPrefix, historyReward_append, ih,
        gn21RawCalendarNoExitHistoryFold, historyReward, recordReward, add_zero]

/-- Actual finite history through the first cross-state exit. -/
def nativeFirstExitHistory (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) : List History :=
  nativeHistoryPrefix initial policy seed (gn21RawCalendarFirstExitIndex initial policy seed + 1)

theorem nativeFirstExitHistory_time
    (initial : Fin 2) (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    historyTime (nativeFirstExitHistory initial policy seed) =
      gn21RawCalendarFirstExitAccumulatedTime initial policy seed :=
  nativeHistoryPrefix_time initial policy seed _

theorem nativeFirstExitHistory_reward
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) :
    historyReward w (nativeFirstExitHistory initial policy seed) =
      gn21RawCalendarFirstExitAccumulatedEarning initial (w initial) policy seed :=
  nativeHistoryPrefix_reward initial w policy seed _

/-- A null-acceptance sojourn records only its literal switch head; a
positive-acceptance sojourn records the actual stopped native history. -/
def nullableSojournHistory (μI μJ : Measure TripLength) (initial : Fin 2)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) : List History :=
  if gn21CycleMarkLaw μI μJ initial (policy initial) = 0 then
    [(initial, Sum.inl (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1)]
  else nativeFirstExitHistory initial policy seed

theorem nullableSojournHistory_time
    (μI μJ : Measure TripLength) (initial : Fin 2) (w : PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    historyTime (nullableSojournHistory μI μJ initial policy seed) =
      (NullPolicyCalendar.nullableSojournStep μI μJ initial w policy seed).1.1 := by
  classical
  by_cases hnull : gn21CycleMarkLaw μI μJ initial (policy initial) = 0
  · simp only [nullableSojournHistory, NullPolicyCalendar.nullableSojournStep,
      if_pos hnull, historyTime, recordTime, gn21RawPostThinningRaceHistoryTime, add_zero]
  · simp only [nullableSojournHistory, NullPolicyCalendar.nullableSojournStep,
      if_neg hnull, nativeFirstExitHistory_time]

theorem nullableSojournHistory_reward
    (μI μJ : Measure TripLength) (initial : Fin 2) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    historyReward w (nullableSojournHistory μI μJ initial policy seed) =
      (NullPolicyCalendar.nullableSojournStep μI μJ initial (w initial) policy seed).1.2 := by
  classical
  by_cases hnull : gn21CycleMarkLaw μI μJ initial (policy initial) = 0
  · simp only [nullableSojournHistory, NullPolicyCalendar.nullableSojournStep,
      if_pos hnull, historyReward, recordReward, gn21RawPostThinningRaceHistoryEarning, zero_add]
  · simp only [nullableSojournHistory, NullPolicyCalendar.nullableSojournStep,
      if_neg hnull, nativeFirstExitHistory_reward]

/-- Both state histories of one actual alternating cycle, using its physical
price-independent tail. Zero prices here select the same tail as any payout. -/
def nullableCycleHistory (μI μJ : Measure TripLength) (initial : Fin 2)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) : List History :=
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  let tail := (NullPolicyCalendar.nullableSojournStep μI μJ initial (fun _ => 0) policy seed).2
  nullableSojournHistory μI μJ initial policy seed ++
    nullableSojournHistory μI μJ other policy tail

theorem nullableCycleHistory_time
    (μI μJ : Measure TripLength) (initial : Fin 2) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    historyTime (nullableCycleHistory μI μJ initial policy seed) =
      (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy seed).1.1.1 +
        (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy seed).1.2.1 := by
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  dsimp only [nullableCycleHistory, NullPolicyCalendar.nullableCycleStep]
  rw [historyTime_append,
    nullableSojournHistory_time μI μJ initial (w initial) policy seed,
    nullableSojournHistory_time μI μJ other (w other) policy,
    NullPolicyCalendar.nullableSojournStep_tail_price_independent
      μI μJ initial (fun _ => 0) (w initial) policy seed]

theorem nullableCycleHistory_reward
    (μI μJ : Measure TripLength) (initial : Fin 2) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    historyReward w (nullableCycleHistory μI μJ initial policy seed) =
      (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy seed).1.1.2 +
        (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy seed).1.2.2 := by
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  dsimp only [nullableCycleHistory, NullPolicyCalendar.nullableCycleStep]
  rw [historyReward_append, nullableSojournHistory_reward,
    nullableSojournHistory_reward,
    NullPolicyCalendar.nullableSojournStep_tail_price_independent
      μI μJ initial (fun _ => 0) (w initial) policy seed]

theorem nullableCycleHistory_gross
    (μI μJ : Measure TripLength) (initial : Fin 2) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    historyGross w (nullableCycleHistory μI μJ initial policy seed) =
      (NullPolicyCalendar.nullableCycleStep μI μJ initial
        (fun state τ => |w state τ|) policy seed).1.1.2 +
      (NullPolicyCalendar.nullableCycleStep μI μJ initial
        (fun state τ => |w state τ|) policy seed).1.2.2 := by
  rw [historyGross_eq_abs_price, nullableCycleHistory_reward]

/-- Successive cycle histories are read from the same literal regenerative
source tail, independent of prices used to observe their payments. -/
def nullableCycleHistories (μI μJ : Measure TripLength) (initial : Fin 2)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) (n : ℕ) : List History :=
  nullableCycleHistory μI μJ initial policy
    ((AppliedModelingLib.Probability.regenerativeTail
      (NullPolicyCalendar.nullableCycleStep μI μJ initial (fun _ _ => 0) policy))^[n] seed)

theorem nullableCycleHistories_time
    (μI μJ : Measure TripLength) (initial : Fin 2) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) (n : ℕ) :
    historyTime (nullableCycleHistories μI μJ initial policy seed n) =
      (AppliedModelingLib.Probability.regenerativeSummary
        (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy) n seed).1.1 +
      (AppliedModelingLib.Probability.regenerativeSummary
        (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy) n seed).2.1 := by
  unfold nullableCycleHistories
  rw [NullPolicyCalendar.nullableCycle_regenerativeTail_price_independent
    μI μJ initial (fun _ _ => 0) w policy, nullableCycleHistory_time μI μJ initial w]
  rfl

theorem nullableCycleHistories_reward
    (μI μJ : Measure TripLength) (initial : Fin 2) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) (n : ℕ) :
    historyReward w (nullableCycleHistories μI μJ initial policy seed n) =
      (AppliedModelingLib.Probability.regenerativeSummary
        (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy) n seed).1.2 +
      (AppliedModelingLib.Probability.regenerativeSummary
        (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy) n seed).2.2 := by
  unfold nullableCycleHistories
  rw [NullPolicyCalendar.nullableCycle_regenerativeTail_price_independent
    μI μJ initial (fun _ _ => 0) w policy, nullableCycleHistory_reward μI μJ initial w]
  rfl

theorem nullableCycleHistories_gross
    (μI μJ : Measure TripLength) (initial : Fin 2) (w : Fin 2 → PricingFunction)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) (n : ℕ) :
    historyGross w (nullableCycleHistories μI μJ initial policy seed n) =
      (AppliedModelingLib.Probability.regenerativeSummary
        (NullPolicyCalendar.nullableCycleStep μI μJ initial
          (fun state τ => |w state τ|) policy) n seed).1.2 +
      (AppliedModelingLib.Probability.regenerativeSummary
        (NullPolicyCalendar.nullableCycleStep μI μJ initial
          (fun state τ => |w state τ|) policy) n seed).2.2 := by
  rw [historyGross_eq_abs_price, nullableCycleHistories_reward]

theorem nativeFirstExitHistory_eq_historyFold
    (initial : Fin 2) (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    nativeFirstExitHistory initial policy seed =
      gn21RawCalendarFirstExitHistoryFold initial policy ([] : List History)
        (fun records history => records ++ [(initial, history)]) seed := by
  have hprefix (n : ℕ) : nativeHistoryPrefix initial policy seed n =
      gn21RawCalendarNoExitHistoryFold initial policy ([] : List History)
        (fun records history => records ++ [(initial, history)]) n seed := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [nativeHistoryPrefix, gn21RawCalendarNoExitHistoryFold, ih]
  exact hprefix _

theorem nativeFirstExitHistory_congr_policy_at_initial
    (initial : Fin 2) (policy alternative : Fin 2 → TripPolicy)
    (hpolicy : policy initial = alternative initial) (seed : GN21RawCycleSeed) :
    nativeFirstExitHistory initial policy seed = nativeFirstExitHistory initial alternative seed := by
  rw [nativeFirstExitHistory_eq_historyFold, nativeFirstExitHistory_eq_historyFold]
  exact NullPolicyCalendar.first_exit_history_fold_congr_policy_at_initial
    initial policy alternative hpolicy [] (fun records history => records ++ [(initial, history)]) seed

/-- The original clock gap is the elapsed time of a switch-only record. -/
theorem switch_head_eq_raw_gap (initial : Fin 2) (seed : GN21RawCycleSeed) :
    (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1 =
      AcceptedArrivalTime.rawClockStream (RawTwoStateCTMC.switchClockIndex initial) seed 0 := by
  fin_cases initial <;> rfl

/-- On an accepted-request branch, the record's waiting-time offset is the
literal first accepted raw arrival time, not its trip completion time. -/
theorem raw_history_of_accepted_branch
    (initial : Fin 2) (σ : TripPolicy) (seed : GN21RawCycleSeed)
    (haccepted : seed ∉ gn21RawPostThinningRaceSwitchesFirst initial σ) :
    gn21RawPostThinningRaceHistory initial σ seed =
      Sum.inr (gn21RawPostThinningRaceCalendarCompletionState initial σ seed,
        (AcceptedArrivalTime.gn21RawFirstAcceptedArrivalTime
          (gn21ArrivalClockIndex initial) initial σ seed,
         AcceptedTripSelection.gn21RawFirstAcceptedTripMark initial σ seed)) := by
  classical
  have horder : (gn21RawPostThinningRaceSeed initial σ seed).1 ≤
      (gn21RawPostThinningRaceSeed initial σ seed).2.1 := le_of_not_gt haccepted
  simp only [gn21RawPostThinningRaceHistory, if_neg haccepted,
    gn21RawPostThinningRaceMinimum, AppliedModelingLib.Probability.exponentialRaceMinimum,
    min_eq_left horder]
  rfl

/-- A switch-first record's elapsed time is the literal active switch gap. -/
theorem raw_history_of_switch_branch
    (initial : Fin 2) (σ : TripPolicy) (seed : GN21RawCycleSeed)
    (hswitch : seed ∈ gn21RawPostThinningRaceSwitchesFirst initial σ) :
    gn21RawPostThinningRaceHistory initial σ seed =
      Sum.inl (AcceptedArrivalTime.rawClockStream
        (RawTwoStateCTMC.switchClockIndex initial) seed 0) := by
  classical
  have horder : (gn21RawPostThinningRaceSeed initial σ seed).2.1 ≤
      (gn21RawPostThinningRaceSeed initial σ seed).1 := hswitch.le
  simp only [gn21RawPostThinningRaceHistory, if_pos hswitch,
    gn21RawPostThinningRaceMinimum, AppliedModelingLib.Probability.exponentialRaceMinimum,
    min_eq_right horder]
  rfl

section SourceLaw

variable (μI μJ : Measure TripLength) (arrivalI arrivalJ switchIJ switchJI : ℝ)
variable [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
variable (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
variable (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)

include harrivalI harrivalJ hswitchIJ hswitchJI

/-- Raw nonnegative gaps and actual first-hit marks make the chronological
record physically nonnegative, before any stopped-history interpolation. -/
theorem ae_raw_history_valid
    (initial : Fin 2) (σ : TripPolicy) (hσ : MeasurableSet σ)
    (hsubset : σ ⊆ acceptAllPolicy)
    (hmass : 0 < singleStateTripMass (gn21CycleMarkLaw μI μJ initial) σ) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      validRecord (initial, gn21RawPostThinningRaceHistory initial σ seed) := by
  have harrival := AcceptedArrivalTime.ae_gn21RawFirstAcceptedArrivalTime_nonnegative
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    (gn21ArrivalClockIndex initial) initial σ
  have hgap := AcceptedArrivalTime.ae_rawClockStream_nonnegative
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    (RawTwoStateCTMC.switchClockIndex initial)
  have hmark_law := AcceptedTripSelection.gn21RawFirstAcceptedTripMark_hasLaw
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    initial σ hσ hmass
  have hmark_source : ∀ᵐ τ ∂gn21AcceptedTripLaw (gn21CycleMarkLaw μI μJ initial) σ, 0 ≤ τ := by
    exact (ProbabilityTheory.ae_cond_mem hσ).mono (fun τ hτ => (hsubset hτ).le)
  have hmark : ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      0 ≤ AcceptedTripSelection.gn21RawFirstAcceptedTripMark initial σ seed := by
    apply ae_of_ae_map hmark_law.aemeasurable
    simpa only [hmark_law.map_eq] using hmark_source
  filter_upwards [harrival, hgap, hmark] with seed ha hg hm
  have hminimum : 0 ≤ gn21RawPostThinningRaceMinimum initial σ seed := by
    exact le_min ha (hg 0)
  unfold gn21RawPostThinningRaceHistory
  split_ifs
  · exact hminimum
  · exact ⟨hminimum, hm⟩

/-- Filling only the other state's policy lets the native deterministic trace
law establish validity of every observed prefix of a positive-mass sojourn. -/
theorem ae_nativeFirstExitHistory_valid
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hmass : 0 < singleStateTripMass (gn21CycleMarkLaw μI μJ initial) (policy initial)) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      ∀ h ∈ nativeFirstExitHistory initial policy seed, validRecord h := by
  classical
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let auxiliary : Fin 2 → TripPolicy := fun state =>
    if state = initial then policy initial else acceptAllPolicy
  have haux_initial : auxiliary initial = policy initial := by simp [auxiliary]
  have haux_meas : ∀ state, MeasurableSet (auxiliary state) := by
    intro state
    dsimp [auxiliary]
    split_ifs
    · exact hpolicy initial
    · exact measurableSet_acceptAllPolicy
  have haux_subset : ∀ state, auxiliary state ⊆ acceptAllPolicy := by
    intro state
    dsimp [auxiliary]
    split_ifs
    · exact hsubset initial
    · exact Set.Subset.refl _
  have haux_mass : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) (auxiliary state) := by
    intro state
    dsimp [auxiliary]
    split_ifs with hstate
    · simpa only [hstate] using hmass
    · exact hcarrier state
  have hraw := ae_raw_history_valid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial (auxiliary initial)
    (haux_meas initial) (haux_subset initial) (haux_mass initial)
  have hobs : ∀ᵐ seed ∂P, ∀ n : ℕ,
      validRecord (initial, gn21RawPostThinningRaceHistory initial (auxiliary initial)
        (gn21RawCalendarTraceSeed initial auxiliary n seed)) := by
    apply eventually_countable_forall.mpr
    intro n
    have hpres : MeasurePreserving (gn21RawCalendarTraceSeed initial auxiliary n) P P :=
      ⟨measurable_gn21RawCalendarTraceSeed initial auxiliary haux_meas n,
       map_gn21RawCalendarTraceSeed μI μJ arrivalI arrivalJ switchIJ switchJI
         harrivalI harrivalJ hswitchIJ hswitchJI initial auxiliary
         haux_meas haux_subset haux_mass n⟩
    exact hpres.quasiMeasurePreserving.ae hraw
  filter_upwards [hobs] with seed hobs
  rw [nativeFirstExitHistory_congr_policy_at_initial initial policy auxiliary haux_initial.symm seed]
  have hpref (n : ℕ) : ∀ h ∈ nativeHistoryPrefix initial auxiliary seed n, validRecord h := by
    induction n with
    | zero => simp [nativeHistoryPrefix]
    | succ n ih =>
        intro h hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact ih h hmem
        · have heq : h = (initial, gn21RawPostThinningRaceHistory initial (auxiliary initial)
              (gn21RawCalendarTraceSeed initial auxiliary n seed)) := by simpa using hmem
          rw [heq]
          exact hobs n
  exact hpref _

/-- Every finite nullable sojourn consists of valid literal records, including
null acceptance where there is only the original nonnegative switch head. -/
theorem ae_nullableSojournHistory_valid
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      ∀ h ∈ nullableSojournHistory μI μJ initial policy seed, validRecord h := by
  classical
  by_cases hnull : gn21CycleMarkLaw μI μJ initial (policy initial) = 0
  · have hgap := AcceptedArrivalTime.ae_rawClockStream_nonnegative
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      (RawTwoStateCTMC.switchClockIndex initial)
    filter_upwards [hgap] with seed hg
    intro h hmem
    have heq : h = (initial, Sum.inl (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1) := by
      simpa only [nullableSojournHistory, if_pos hnull, List.mem_singleton] using hmem
    rw [heq]
    change 0 ≤ (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1
    rw [switch_head_eq_raw_gap]
    exact hg 0
  · letI : IsProbabilityMeasure (gn21CycleMarkLaw μI μJ initial) := by
      fin_cases initial <;> simp only [gn21CycleMarkLaw] <;> infer_instance
    have hmass := singleStateTripMass_pos_of_measure_ne_zero_ne_top
      (gn21CycleMarkLaw μI μJ initial) (policy initial) hnull (measure_ne_top _ _)
    simpa only [nullableSojournHistory, if_neg hnull] using
      ae_nativeFirstExitHistory_valid μI μJ arrivalI arrivalJ switchIJ switchJI
        harrivalI harrivalJ hswitchIJ hswitchJI initial policy hpolicy hsubset hcarrier hmass

/-- Both histories of one alternating cycle are valid on the actual source
path, because the second sojourn uses the first sojourn's measure-preserving
literal tail. -/
theorem ae_nullableCycleHistory_valid
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      ∀ h ∈ nullableCycleHistory μI μJ initial policy seed, validRecord h := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  letI : IsProbabilityMeasure P := isProbabilityMeasure_gn21RawCycleSeedMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  let step := NullPolicyCalendar.nullableSojournStep μI μJ initial (fun _ => 0) policy
  let B := Measure.map (NullPolicyCalendar.nullableSojournSummary μI μJ initial (fun _ => 0) policy) P
  have hstep : Measurable step := NullPolicyCalendar.measurable_nullableSojournStep
    μI μJ initial (fun _ => 0) policy hpolicy measurable_const
  have hlaw : Measure.map step P = B.prod P :=
    NullPolicyCalendar.map_nullableSojournStep μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI initial (fun _ => 0) policy
      hpolicy hsubset hcarrier measurable_const
  have htail := AppliedModelingLib.Probability.regenerativeTail_measurePreserving P B step hstep hlaw
  have hfirst := ae_nullableSojournHistory_valid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial policy hpolicy hsubset hcarrier
  have hother := ae_nullableSojournHistory_valid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI other policy hpolicy hsubset hcarrier
  have hsecond := htail.quasiMeasurePreserving.ae hother
  filter_upwards [hfirst, hsecond] with seed hfirst hsecond
  intro h hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hfirst h hmem
  · exact hsecond h hmem

/-- A countable intersection along actual regenerative tail iterates makes
every chronological cycle record valid on one common full-measure event. -/
theorem ae_nullableCycleHistories_valid
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      ∀ n, ∀ h ∈ nullableCycleHistories μI μJ initial policy seed n, validRecord h := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  letI : IsProbabilityMeasure P := isProbabilityMeasure_gn21RawCycleSeedMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  let zeroPrices : Fin 2 → PricingFunction := fun _ _ => 0
  let step := NullPolicyCalendar.nullableCycleStep μI μJ initial zeroPrices policy
  let B :=
    (Measure.map (NullPolicyCalendar.nullableSojournSummary μI μJ initial (fun _ => 0) policy) P).prod
    (Measure.map (NullPolicyCalendar.nullableSojournSummary μI μJ other (fun _ => 0) policy) P)
  have hstep : Measurable step := NullPolicyCalendar.measurable_nullableCycleStep
    μI μJ initial zeroPrices policy hpolicy (fun _ => measurable_const)
  have hlaw : Measure.map step P = B.prod P :=
    NullPolicyCalendar.map_nullableCycleStep μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI initial zeroPrices policy
      hpolicy hsubset hcarrier (fun _ => measurable_const)
  have hcycle := ae_nullableCycleHistory_valid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial policy hpolicy hsubset hcarrier
  apply eventually_countable_forall.mpr
  intro n
  have hpres := AppliedModelingLib.Probability.regenerativeTail_iterate_measurePreserving
    P B step hstep hlaw n
  exact hpres.quasiMeasurePreserving.ae hcycle

/-- Measurable observations of the actual nullable-cycle summary are IID.
The product law comes from the literal raw source clocks and tails. -/
theorem nullable_cycle_observation_iid
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (observe : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hobserve : Measurable observe) :
    let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
    let X := fun n => observe ∘ AppliedModelingLib.Probability.regenerativeSummary
      (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy) n
    Pairwise ((· ⟂ᵢ[P] ·) on X) ∧ ∀ n, IdentDistrib (X n) (X 0) P P := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  letI : IsProbabilityMeasure P := isProbabilityMeasure_gn21RawCycleSeedMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  let step := NullPolicyCalendar.nullableCycleStep μI μJ initial w policy
  let B :=
    (Measure.map (NullPolicyCalendar.nullableSojournSummary μI μJ initial (w initial) policy) P).prod
    (Measure.map (NullPolicyCalendar.nullableSojournSummary μI μJ other (w other) policy) P)
  have hstep : Measurable step := NullPolicyCalendar.measurable_nullableCycleStep
    μI μJ initial w policy hpolicy hw
  have hlaw : Measure.map step P = B.prod P :=
    NullPolicyCalendar.map_nullableCycleStep μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier hw
  have hindep := AppliedModelingLib.Probability.regenerativeSummary_pairwise_indepFun
    P B step hstep hlaw
  refine ⟨?_, ?_⟩
  · intro n m hnm
    exact (hindep hnm).comp hobserve hobserve
  · intro n
    exact (AppliedModelingLib.Probability.regenerativeSummary_identDistrib
      P B step hstep hlaw n).comp hobserve

end SourceLaw

/-- Genuine cycle IID laws and integrable moments give full-calendar and
lifetime-liminf limits for the actual chronological accepted-payment sum.
The unfinished-payment estimate is derived from the finite histories. -/
theorem ae_calendarEarning_lifetime_rate_of_iid
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (w : Fin 2 → PricingFunction) (cycles : ℕ → Ω → List History)
    (htime_int : Integrable (fun ω => historyTime (cycles 0 ω)) P)
    (hreward_int : Integrable (fun ω => historyReward w (cycles 0 ω)) P)
    (hgross_int : Integrable (fun ω => historyGross w (cycles 0 ω)) P)
    (htime_indep : Pairwise ((· ⟂ᵢ[P] ·) on (fun n ω => historyTime (cycles n ω))))
    (hreward_indep : Pairwise ((· ⟂ᵢ[P] ·) on (fun n ω => historyReward w (cycles n ω))))
    (hgross_indep : Pairwise ((· ⟂ᵢ[P] ·) on (fun n ω => historyGross w (cycles n ω))))
    (htime_ident : ∀ n, IdentDistrib (fun ω => historyTime (cycles n ω))
      (fun ω => historyTime (cycles 0 ω)) P P)
    (hreward_ident : ∀ n, IdentDistrib (fun ω => historyReward w (cycles n ω))
      (fun ω => historyReward w (cycles 0 ω)) P P)
    (hgross_ident : ∀ n, IdentDistrib (fun ω => historyGross w (cycles n ω))
      (fun ω => historyGross w (cycles 0 ω)) P P)
    (hvalid : ∀ᵐ ω ∂P, ∀ n, ∀ h ∈ cycles n ω, validRecord h)
    (hmeanTime : 0 < ∫ ω, historyTime (cycles 0 ω) ∂P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ => calendarEarning w (fun n => cycles n ω) t / t) atTop
        (𝓝 ((∫ ω, historyReward w (cycles 0 ω) ∂P) / (∫ ω, historyTime (cycles 0 ω) ∂P))) ∧
      Filter.liminf (fun t : ℝ => calendarEarning w (fun n => cycles n ω) t / t) atTop =
        (∫ ω, historyReward w (cycles 0 ω) ∂P) / (∫ ω, historyTime (cycles 0 ω) ∂P) := by
  have ht := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid
    (fun n ω => historyTime (cycles n ω)) htime_int htime_indep htime_ident
  have hr := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid
    (fun n ω => historyReward w (cycles n ω)) hreward_int hreward_indep hreward_ident
  have hg := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid
    (fun n ω => historyGross w (cycles n ω)) hgross_int hgross_indep hgross_ident
  filter_upwards [ht, hr, hg, hvalid] with ω ht hr hg hvalid
  have hlimit := calendarEarning_tendsto_of_cycle_means w (fun n => cycles n ω) hvalid
    (∫ ω, historyTime (cycles 0 ω) ∂P) (∫ ω, historyReward w (cycles 0 ω) ∂P)
    (∫ ω, historyGross w (cycles 0 ω) ∂P) ht hr hg hmeanTime
  exact ⟨hlimit, hlimit.liminf_eq⟩

/-- Payments of jobs accepted by a real calendar time on the literal nullable
alternating-cycle history. -/
def nullableCalendarEarning (μI μJ : Measure TripLength) (initial : Fin 2)
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) (t : ℝ) : ℝ :=
  calendarEarning w (nullableCycleHistories μI μJ initial policy seed) t

/-- Actual raw-source regeneration, finite cycle moments, and nonnegative
literal records imply the earnings limit over all real times. Absolute
payments are observed using `|w|` on the same price-independent source tail.
No independence, clock-limit, or unfinished-payment certificate is assumed. -/
theorem ae_nullableCalendarEarning_lifetime_rate_of_cycle_integrability
    (μI μJ : Measure TripLength) (arrivalI arrivalJ switchIJ switchJI : ℝ)
    [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state))
    (htime_int : Integrable
      (fun seed => historyTime (nullableCycleHistory μI μJ initial policy seed))
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI))
    (hreward_int : Integrable
      (fun seed => historyReward w (nullableCycleHistory μI μJ initial policy seed))
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI))
    (hgross_int : Integrable
      (fun seed => historyGross w (nullableCycleHistory μI μJ initial policy seed))
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI))
    (hmeanTime : 0 < ∫ seed,
      historyTime (nullableCycleHistory μI μJ initial policy seed)
      ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) :
    let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
    let rate := (∫ seed, historyReward w (nullableCycleHistory μI μJ initial policy seed) ∂P) /
      (∫ seed, historyTime (nullableCycleHistory μI μJ initial policy seed) ∂P)
    ∀ᵐ seed ∂P,
      Tendsto (fun t : ℝ => nullableCalendarEarning μI μJ initial w policy seed t / t)
        atTop (𝓝 rate) ∧
      Filter.liminf (fun t : ℝ => nullableCalendarEarning μI μJ initial w policy seed t / t)
        atTop = rate := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let cycles : ℕ → GN21RawCycleSeed → List History := fun n seed =>
    nullableCycleHistories μI μJ initial policy seed n
  let timeObs : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => z.1.1 + z.2.1
  let rewardObs : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => z.1.2 + z.2.2
  let absPrices : Fin 2 → PricingFunction := fun state τ => |w state τ|
  have htimeObs : Measurable timeObs :=
    (measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)
  have hrewardObs : Measurable rewardObs :=
    (measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)
  have habs : ∀ state, Measurable (absPrices state) := fun state => (hw state).abs
  have htime_eq (n : ℕ) : (fun seed => historyTime (cycles n seed)) =
      timeObs ∘ AppliedModelingLib.Probability.regenerativeSummary
        (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy) n := by
    funext seed
    exact nullableCycleHistories_time μI μJ initial w policy seed n
  have hreward_eq (n : ℕ) : (fun seed => historyReward w (cycles n seed)) =
      rewardObs ∘ AppliedModelingLib.Probability.regenerativeSummary
        (NullPolicyCalendar.nullableCycleStep μI μJ initial w policy) n := by
    funext seed
    exact nullableCycleHistories_reward μI μJ initial w policy seed n
  have hgross_eq (n : ℕ) : (fun seed => historyGross w (cycles n seed)) =
      rewardObs ∘ AppliedModelingLib.Probability.regenerativeSummary
        (NullPolicyCalendar.nullableCycleStep μI μJ initial absPrices policy) n := by
    funext seed
    exact nullableCycleHistories_gross μI μJ initial w policy seed n
  have hT := nullable_cycle_observation_iid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier hw timeObs htimeObs
  have hR := nullable_cycle_observation_iid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier hw rewardObs hrewardObs
  have hG := nullable_cycle_observation_iid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial absPrices policy
    hpolicy hsubset hcarrier habs rewardObs hrewardObs
  have hT_indep : Pairwise ((· ⟂ᵢ[P] ·) on (fun n seed => historyTime (cycles n seed))) := by
    intro n m hnm
    change IndepFun (fun seed => historyTime (cycles n seed))
      (fun seed => historyTime (cycles m seed)) P
    rw [htime_eq n, htime_eq m]
    exact hT.1 hnm
  have hR_indep : Pairwise ((· ⟂ᵢ[P] ·) on (fun n seed => historyReward w (cycles n seed))) := by
    intro n m hnm
    change IndepFun (fun seed => historyReward w (cycles n seed))
      (fun seed => historyReward w (cycles m seed)) P
    rw [hreward_eq n, hreward_eq m]
    exact hR.1 hnm
  have hG_indep : Pairwise ((· ⟂ᵢ[P] ·) on (fun n seed => historyGross w (cycles n seed))) := by
    intro n m hnm
    change IndepFun (fun seed => historyGross w (cycles n seed))
      (fun seed => historyGross w (cycles m seed)) P
    rw [hgross_eq n, hgross_eq m]
    exact hG.1 hnm
  have hT_ident : ∀ n, IdentDistrib (fun seed => historyTime (cycles n seed))
      (fun seed => historyTime (cycles 0 seed)) P P := by
    intro n
    rw [htime_eq n, htime_eq 0]
    exact hT.2 n
  have hR_ident : ∀ n, IdentDistrib (fun seed => historyReward w (cycles n seed))
      (fun seed => historyReward w (cycles 0 seed)) P P := by
    intro n
    rw [hreward_eq n, hreward_eq 0]
    exact hR.2 n
  have hG_ident : ∀ n, IdentDistrib (fun seed => historyGross w (cycles n seed))
      (fun seed => historyGross w (cycles 0 seed)) P P := by
    intro n
    rw [hgross_eq n, hgross_eq 0]
    exact hG.2 n
  have hvalid := ae_nullableCycleHistories_valid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial policy hpolicy hsubset hcarrier
  exact ae_calendarEarning_lifetime_rate_of_iid P w cycles
    htime_int hreward_int hgross_int hT_indep hR_indep hG_indep
    hT_ident hR_ident hG_ident hvalid hmeanTime

end

end GN21DriverSurgePricing.CalendarHistoryEarnings

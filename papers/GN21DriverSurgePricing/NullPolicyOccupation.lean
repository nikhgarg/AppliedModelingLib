import GN21DriverSurgePricing.NullPolicyRewardBridge

/-!
# Calendar occupation attributed to a trip's incoming state

Open waiting time and the entire ensuing busy trip are credited to the state
in which the trip was accepted. Intermediate world-state switches during a
busy trip do not change this attribution. Nullable chronological cycles give
the scaled time-fraction formula without dividing by accepted-trip mass.
-/

namespace GN21DriverSurgePricing.NullPolicyOccupation

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open CalendarHistoryEarnings CalendarTimeRewardBridge
open NullPolicyCalendar NullPolicyMoments
open AppliedModelingLib.Probability
open scoped Topology Function

/-- Elapsed part of a record, credited to its incoming rather than completion
state. Busy time has the same incoming tag as the preceding open wait. -/
def recordOccupation (state : Fin 2) (h : History) (t : ℝ) : ℝ :=
  if h.1 = state then min (max t 0) (recordTime h) else 0

def historyStateTime (state : Fin 2) : List History → ℝ
  | [] => 0
  | h :: hs => (if h.1 = state then recordTime h else 0) + historyStateTime state hs

/-- Time up to `t` spent open in `state` or busy on trips started in `state`,
read from the actual finite chronological history. -/
def historyOccupation (state : Fin 2) : List History → ℝ → ℝ
  | [], _ => 0
  | h :: hs, t => recordOccupation state h t + historyOccupation state hs (t - recordTime h)

/-- Every portion of a busy trip is attributed to its incoming state, even
when its actual completion state is different. -/
theorem recordOccupation_trip_incoming
    (initial completion : Fin 2) (wait τ t : ℝ) :
    recordOccupation initial (initial, Sum.inr (completion, (wait, τ))) t =
      min (max t 0) (wait + τ) := by
  simp [recordOccupation, recordTime, gn21RawPostThinningRaceHistoryTime]

theorem recordOccupation_nonneg_le
    (state : Fin 2) (h : History) (t : ℝ) (hh : validRecord h) :
    0 ≤ recordOccupation state h t ∧ recordOccupation state h t ≤ recordTime h := by
  have htime := recordTime_nonneg h hh
  unfold recordOccupation
  split_ifs
  · exact ⟨le_min (le_max_right _ _) htime, min_le_right _ _⟩
  · exact ⟨le_rfl, htime⟩

theorem recordOccupation_eq_full_of_time_le
    (state : Fin 2) (h : History) (t : ℝ) (hh : validRecord h) (ht : recordTime h ≤ t) :
    recordOccupation state h t = if h.1 = state then recordTime h else 0 := by
  have ht_nonneg : 0 ≤ t := le_trans (recordTime_nonneg h hh) ht
  simp only [recordOccupation, max_eq_left ht_nonneg, min_eq_right ht]

theorem recordOccupation_eq_zero_of_neg
    (state : Fin 2) (h : History) (t : ℝ) (hh : validRecord h) (ht : t < 0) :
    recordOccupation state h t = 0 := by
  have htime := recordTime_nonneg h hh
  simp only [recordOccupation, max_eq_right ht.le, min_eq_left htime, ite_self]

theorem historyStateTime_append (state : Fin 2) (a b : List History) :
    historyStateTime state (a ++ b) = historyStateTime state a + historyStateTime state b := by
  induction a with
  | nil => simp [historyStateTime]
  | cons h hs ih => simp only [List.cons_append, historyStateTime, ih]; ring

theorem historyOccupation_append (state : Fin 2) (a b : List History) (t : ℝ) :
    historyOccupation state (a ++ b) t =
      historyOccupation state a t + historyOccupation state b (t - historyTime a) := by
  induction a generalizing t with
  | nil => simp [historyOccupation, historyTime]
  | cons h hs ih =>
      simp only [List.cons_append, historyOccupation, historyTime, ih]
      rw [show t - recordTime h - historyTime hs = t - (recordTime h + historyTime hs) by ring]
      ring

theorem historyOccupation_nonneg_le
    (state : Fin 2) (hs : List History) (t : ℝ) (hh : ∀ h ∈ hs, validRecord h) :
    0 ≤ historyOccupation state hs t ∧ historyOccupation state hs t ≤ historyTime hs := by
  induction hs generalizing t with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons h hs ih =>
      have hhead := recordOccupation_nonneg_le state h t (hh h (by simp))
      have htail := ih (t - recordTime h) (fun z hz => hh z (by simp [hz]))
      exact ⟨add_nonneg hhead.1 htail.1, add_le_add hhead.2 htail.2⟩

theorem historyOccupation_eq_full_of_time_le
    (state : Fin 2) (hs : List History) (t : ℝ)
    (hh : ∀ h ∈ hs, validRecord h) (ht : historyTime hs ≤ t) :
    historyOccupation state hs t = historyStateTime state hs := by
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
      simp only [historyOccupation, historyStateTime,
        recordOccupation_eq_full_of_time_le state h t hhead hhead_time, ih _ htail htail_time]

theorem historyOccupation_eq_zero_of_neg
    (state : Fin 2) (hs : List History) (t : ℝ) (hh : ∀ h ∈ hs, validRecord h) (ht : t < 0) :
    historyOccupation state hs t = 0 := by
  induction hs generalizing t with
  | nil => rfl
  | cons h hs ih =>
      have hhead := hh h (by simp)
      have htail : ∀ z ∈ hs, validRecord z := fun z hz => hh z (by simp [hz])
      have hnext : t - recordTime h < 0 := by linarith [recordTime_nonneg h hhead]
      simp only [historyOccupation, recordOccupation_eq_zero_of_neg state h t hhead ht,
        ih _ htail hnext, zero_add]

theorem clippedTime_add (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (max t 0) a + min (max (t - a) 0) b = min (max t 0) (a + b) := by
  by_cases ht : t ≤ 0
  · have hta : t - a ≤ 0 := by linarith
    simp only [max_eq_right ht, max_eq_right hta, min_eq_left ha, min_eq_left hb,
      min_eq_left (add_nonneg ha hb), zero_add]
  · have ht_pos : 0 < t := lt_of_not_ge ht
    rw [max_eq_left ht_pos.le]
    by_cases hta : t ≤ a
    · have hremaining : t - a ≤ 0 := by linarith
      have htotal : t ≤ a + b := by linarith
      simp only [min_eq_left hta, max_eq_right hremaining, min_eq_left hb,
        min_eq_left htotal, add_zero]
    · have ha_lt : a < t := lt_of_not_ge hta
      have hremaining : 0 ≤ t - a := by linarith
      rw [min_eq_right ha_lt.le, max_eq_left hremaining]
      by_cases htb : t - a ≤ b
      · have htotal : t ≤ a + b := by linarith
        rw [min_eq_left htb, min_eq_left htotal]
        ring
      · have hb_lt : b < t - a := lt_of_not_ge htb
        have htotal : a + b ≤ t := by linarith
        rw [min_eq_right hb_lt.le, min_eq_right htotal]

theorem recordOccupation_add (h : History) (t : ℝ) :
    recordOccupation 0 h t + recordOccupation 1 h t = min (max t 0) (recordTime h) := by
  rcases h with ⟨state, record⟩
  fin_cases state <;> simp [recordOccupation]

/-- Incoming-state occupation partitions elapsed time even if the world
switches while a trip is busy. -/
theorem historyOccupation_add
    (hs : List History) (t : ℝ) (hh : ∀ h ∈ hs, validRecord h) :
    historyOccupation 0 hs t + historyOccupation 1 hs t = min (max t 0) (historyTime hs) := by
  induction hs generalizing t with
  | nil => simp [historyOccupation, historyTime]
  | cons h hs ih =>
      have hhead := hh h (by simp)
      have htail : ∀ z ∈ hs, validRecord z := fun z hz => hh z (by simp [hz])
      calc
        historyOccupation 0 (h :: hs) t + historyOccupation 1 (h :: hs) t =
          (recordOccupation 0 h t + recordOccupation 1 h t) +
            (historyOccupation 0 hs (t - recordTime h) +
              historyOccupation 1 hs (t - recordTime h)) := by simp only [historyOccupation]; ring
        _ = min (max t 0) (recordTime h) + min (max (t - recordTime h) 0) (historyTime hs) := by
          rw [recordOccupation_add, ih _ htail]
        _ = min (max t 0) (historyTime (h :: hs)) :=
          clippedTime_add _ _ _ (recordTime_nonneg h hhead) (historyTime_nonneg hs htail)

theorem historyPrefix_stateTime (state : Fin 2) (cycles : ℕ → List History) (n : ℕ) :
    historyStateTime state (historyPrefix cycles n) =
      cyclePrefix (fun i => historyStateTime state (cycles i)) n := by
  induction n with
  | zero => simp [historyPrefix, historyStateTime, cyclePrefix]
  | succ n ih => rw [historyPrefix, historyStateTime_append, ih, cyclePrefix_succ]

/-- Calendar occupation reads a complete history prefix that reaches beyond
the time in question, using the canonical count of completed cycles. -/
def calendarOccupation (state : Fin 2) (cycles : ℕ → List History) (t : ℝ) : ℝ :=
  historyOccupation state
    (historyPrefix cycles (completedCycleIndex (fun n => historyTime (cycles n)) t + 1)) t

theorem calendarOccupation_eq_completed_and_partial
    (state : Fin 2) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (htop : Tendsto (cyclePrefix (fun n => historyTime (cycles n))) atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) :
    calendarOccupation state cycles t =
      cyclePrefix (fun n => historyStateTime state (cycles n))
        (completedCycleIndex (fun n => historyTime (cycles n)) t) +
      historyOccupation state (cycles (completedCycleIndex (fun n => historyTime (cycles n)) t))
        (t - cyclePrefix (fun n => historyTime (cycles n))
          (completedCycleIndex (fun n => historyTime (cycles n)) t)) := by
  let N := completedCycleIndex (fun n => historyTime (cycles n)) t
  have hbound := (completedCycleIndex_brackets (fun n => historyTime (cycles n)) htop t ht).1
  unfold calendarOccupation
  rw [historyPrefix, historyOccupation_append,
    historyOccupation_eq_full_of_time_le state (historyPrefix cycles N) t
      (historyPrefix_valid cycles hh N) (by simpa only [historyPrefix_time] using hbound),
    historyPrefix_stateTime, historyPrefix_time]

/-- The unfinished-cycle occupation error is bounded by that cycle's actual
total time, derived from nonnegative individual waiting and trip times. -/
theorem calendarOccupation_unfinished_bound
    (state : Fin 2) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (htop : Tendsto (cyclePrefix (fun n => historyTime (cycles n))) atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) :
    |calendarOccupation state cycles t -
      cyclePrefix (fun n => historyStateTime state (cycles n))
        (completedCycleIndex (fun n => historyTime (cycles n)) t)| ≤
      historyTime (cycles (completedCycleIndex (fun n => historyTime (cycles n)) t)) := by
  rw [calendarOccupation_eq_completed_and_partial state cycles hh htop t ht, add_sub_cancel_left]
  have hpartial := historyOccupation_nonneg_le state
    (cycles (completedCycleIndex (fun n => historyTime (cycles n)) t))
    (t - cyclePrefix (fun n => historyTime (cycles n))
      (completedCycleIndex (fun n => historyTime (cycles n)) t))
    (hh (completedCycleIndex (fun n => historyTime (cycles n)) t))
  rw [abs_of_nonneg hpartial.1]
  exact hpartial.2

/-- At every nonnegative real time the two incoming-state occupations sum to
the actual elapsed calendar time. -/
theorem calendarOccupation_add_eq_time
    (cycles : ℕ → List History) (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (htop : Tendsto (cyclePrefix (fun n => historyTime (cycles n))) atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) :
    calendarOccupation 0 cycles t + calendarOccupation 1 cycles t = t := by
  have hupper : t ≤ historyTime (historyPrefix cycles
      (completedCycleIndex (fun n => historyTime (cycles n)) t + 1)) := by
    simpa only [historyPrefix_time] using
      (completedCycleIndex_brackets (fun n => historyTime (cycles n)) htop t ht).2.le
  unfold calendarOccupation
  rw [historyOccupation_add _ t (historyPrefix_valid cycles hh _),
    max_eq_left ht, min_eq_left hupper]

theorem historyPrefix_occupation_stable
    (state : Fin 2) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (n : ℕ) (t : ℝ) (ht : t < historyTime (historyPrefix cycles n)) (k : ℕ) :
    historyOccupation state (historyPrefix cycles (n + k)) t =
      historyOccupation state (historyPrefix cycles n) t := by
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
        historyPrefix, historyOccupation_append,
        historyOccupation_eq_zero_of_neg state (cycles (n + k)) _ (hh (n + k)) hremaining,
        add_zero, ih]

/-- Once a prefix extends beyond `t`, its occupation is independent of how
many additional literal cycles are included in the chronological prefix. -/
theorem calendarOccupation_eq_any_longer_prefix
    (state : Fin 2) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h)
    (htop : Tendsto (cyclePrefix (fun n => historyTime (cycles n))) atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ)
    (hn : completedCycleIndex (fun i => historyTime (cycles i)) t + 1 ≤ n) :
    calendarOccupation state cycles t = historyOccupation state (historyPrefix cycles n) t := by
  let N := completedCycleIndex (fun i => historyTime (cycles i)) t
  have hupper : t < historyTime (historyPrefix cycles (N + 1)) := by
    simpa only [historyPrefix_time] using
      (completedCycleIndex_brackets (fun i => historyTime (cycles i)) htop t ht).2
  have heq : n = (N + 1) + (n - (N + 1)) := by dsimp [N] at *; omega
  unfold calendarOccupation
  rw [heq]
  exact (historyPrefix_occupation_stable state cycles hh (N + 1) t hupper _).symm

theorem calendarOccupation_tendsto_of_cycle_means
    (state : Fin 2) (cycles : ℕ → List History)
    (hh : ∀ n, ∀ h ∈ cycles n, validRecord h) (meanTime meanState : ℝ)
    (htime_mean : Tendsto
      (fun n : ℕ => cyclePrefix (fun i => historyTime (cycles i)) n / (n : ℝ)) atTop (𝓝 meanTime))
    (hstate_mean : Tendsto
      (fun n : ℕ => cyclePrefix (fun i => historyStateTime state (cycles i)) n / (n : ℝ))
      atTop (𝓝 meanState)) (hmeanTime : 0 < meanTime) :
    Tendsto (fun t : ℝ => calendarOccupation state cycles t / t) atTop (𝓝 (meanState / meanTime)) := by
  have htop := cyclePrefix_tendsto_atTop_of_positive_mean
    (fun n => historyTime (cycles n)) meanTime htime_mean hmeanTime
  exact calendar_reward_tendsto_of_empirical_means
    (fun n => historyTime (cycles n)) (fun n => historyStateTime state (cycles n))
    (fun n => historyTime (cycles n)) (calendarOccupation state cycles)
    meanTime meanState meanTime (fun n => historyTime_nonneg (cycles n) (hh n))
    (fun t ht => calendarOccupation_unfinished_bound state cycles hh htop t ht)
    htime_mean hstate_mean htime_mean hmeanTime

theorem historyStateTime_of_constant_tag
    (state tag : Fin 2) (hs : List History) (htag : ∀ h ∈ hs, h.1 = tag) :
    historyStateTime state hs = if tag = state then historyTime hs else 0 := by
  induction hs with
  | nil => simp [historyStateTime, historyTime]
  | cons h hs ih =>
      have hhead := htag h (by simp)
      have htail : ∀ z ∈ hs, z.1 = tag := fun z hz => htag z (by simp [hz])
      simp only [historyStateTime, historyTime, hhead, ih htail]
      split_ifs <;> simp

theorem nativeHistoryPrefix_tag
    (initial : Fin 2) (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) (n : ℕ) :
    ∀ h ∈ nativeHistoryPrefix initial policy seed n, h.1 = initial := by
  induction n with
  | zero => simp [nativeHistoryPrefix]
  | succ n ih =>
      intro h hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact ih h hmem
      · have heq : h = (initial, gn21RawPostThinningRaceHistory initial (policy initial)
            (gn21RawCalendarTraceSeed initial policy n seed)) := by simpa using hmem
        rw [heq]

theorem nullableSojournHistory_tag
    (μI μJ : Measure TripLength) (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) : ∀ h ∈ nullableSojournHistory μI μJ initial policy seed, h.1 = initial := by
  classical
  unfold nullableSojournHistory
  split_ifs
  · intro h hh
    have heq : h = (initial, Sum.inl (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1) := by
      simpa using hh
    rw [heq]
  · exact nativeHistoryPrefix_tag initial policy seed _

def zeroPrices : Fin 2 → PricingFunction := fun _ _ => 0

theorem nullableSojournHistory_stateTime
    (μI μJ : Measure TripLength) (initial state : Fin 2)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    historyStateTime state (nullableSojournHistory μI μJ initial policy seed) =
      if initial = state then (nullableSojournStep μI μJ initial (fun _ => 0) policy seed).1.1 else 0 := by
  rw [historyStateTime_of_constant_tag state initial _
    (nullableSojournHistory_tag μI μJ initial policy seed),
    nullableSojournHistory_time μI μJ initial (fun _ => 0) policy seed]

def summaryStateTime (state : Fin 2) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if state = 0 then z.1.1 else z.2.1

theorem measurable_summaryStateTime (state : Fin 2) : Measurable (summaryStateTime state) := by
  unfold summaryStateTime
  split_ifs
  · exact measurable_fst.comp measurable_fst
  · exact measurable_fst.comp measurable_snd

theorem nullableCycleHistory_stateTime
    (μI μJ : Measure TripLength) (state : Fin 2) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) :
    historyStateTime state (nullableCycleHistory μI μJ 0 policy seed) =
      summaryStateTime state (nullableCycleStep μI μJ 0 zeroPrices policy seed).1 := by
  unfold nullableCycleHistory
  rw [historyStateTime_append, nullableSojournHistory_stateTime, nullableSojournHistory_stateTime]
  fin_cases state <;>
    (simp [summaryStateTime, nullableCycleStep,
      AppliedModelingLib.Probability.TwoStateSwitching.otherState]; rfl)

theorem nullableCycleHistories_stateTime
    (μI μJ : Measure TripLength) (state : Fin 2) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) (n : ℕ) :
    historyStateTime state (nullableCycleHistories μI μJ 0 policy seed n) =
      summaryStateTime state (regenerativeSummary (nullableCycleStep μI μJ 0 zeroPrices policy) n seed) := by
  unfold nullableCycleHistories
  rw [nullableCycleHistory_stateTime]
  rfl

/-- Source occupation time is attributed to the open/acceptance state, not to
the evolving world state during a busy trip. -/
def nullableCalendarOccupation (μI μJ : Measure TripLength) (state : Fin 2)
    (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) (t : ℝ) : ℝ :=
  calendarOccupation state (nullableCycleHistories μI μJ 0 policy seed) t

/-- Scaled source fraction, well-defined even when either acceptance mass is
zero. It agrees with the printed normalized formula on its nonzero domain. -/
def scaledOccupationFraction (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ) (σI σJ : TripPolicy) (state : Fin 2) : ℝ :=
  let TI := gn21ScaledStateTime μI arrivalI σI
  let TJ := gn21ScaledStateTime μJ arrivalJ σJ
  let QI := gn21ExitWeightIntegral μI arrivalI switchIJ switchJI σI
  let QJ := gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ σJ
  (if state = 0 then TI * QJ else TJ * QI) / (TI * QJ + TJ * QI)

def cycleStateTime (μI μJ : Measure TripLength) (state : Fin 2)
    (policy : Fin 2 → TripPolicy) : GN21RawCycleSeed → ℝ :=
  fun seed => summaryStateTime state (nullableCycleStep μI μJ 0 zeroPrices policy seed).1

private theorem divided_means_fraction
    (TI TJ QI QJ : ℝ) (state : Fin 2)
    (hTI : 0 < TI) (hTJ : 0 < TJ) (hQI : 0 < QI) (hQJ : 0 < QJ) :
    (if state = 0 then TI / QI else TJ / QJ) / (TI / QI + TJ / QJ) =
      (if state = 0 then TI * QJ else TJ * QI) / (TI * QJ + TJ * QI) := by
  have hsum := add_pos (div_pos hTI hQI) (div_pos hTJ hQJ)
  have hden := add_pos (mul_pos hTI hQJ) (mul_pos hTJ hQI)
  fin_cases state
  · change (TI / QI) / (TI / QI + TJ / QJ) = (TI * QJ) / (TI * QJ + TJ * QI)
    field_simp [hQI.ne', hQJ.ne', hsum.ne', hden.ne']
  · change (TJ / QJ) / (TI / QI + TJ / QJ) = (TJ * QI) / (TI * QJ + TJ * QI)
    field_simp [hQI.ne', hQJ.ne', hsum.ne', hden.ne']

section SourceLaw

variable (μI μJ : Measure TripLength) (arrivalI arrivalJ switchIJ switchJI : ℝ)
variable [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
variable (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
variable (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)

include harrivalI harrivalJ hswitchIJ hswitchJI

/-- Each incoming-state coordinate of an actual nullable cycle has the
scaled sojourn mean `T_i/Q_i`, including switch-only null-policy sojourns. -/
theorem cycle_state_time_moments
    (state : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    Integrable (cycleStateTime μI μJ state policy)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) ∧
      (∫ seed, cycleStateTime μI μJ state policy seed
        ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
        if state = 0 then
          gn21ScaledStateTime μI arrivalI (policy 0) /
            gn21ExitWeightIntegral μI arrivalI switchIJ switchJI (policy 0)
        else
          gn21ScaledStateTime μJ arrivalJ (policy 1) /
            gn21ExitWeightIntegral μJ arrivalJ switchJI switchIJ (policy 1) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let first := fun seed => (nullableSojournSummary μI μJ 0 (fun _ => 0) policy seed).1
  let second := fun seed => (nullableSojournSummary μI μJ 1 (fun _ => 0) policy seed).1
  let tail := fun seed => (nullableSojournStep μI μJ 0 (fun _ => 0) policy seed).2
  have h0 := nullable_sojourn_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI 0 (fun _ => 0) policy hpolicy hsubset hcarrier (htime 0)
  have h1 := nullable_sojourn_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI 1 (fun _ => 0) policy hpolicy hsubset hcarrier (htime 1)
  have htail : MeasurePreserving tail P P :=
    NullPolicyRewardBridge.sojourn_tail_measurePreserving μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI 0 (fun _ => 0) policy
      hpolicy hsubset hcarrier measurable_const
  fin_cases state
  · change Integrable first P ∧ (∫ seed, first seed ∂P) = _
    exact ⟨h0.1, by simpa only [gn21CycleMarkLaw, if_pos rfl] using h0.2⟩
  · change Integrable (second ∘ tail) P ∧ (∫ seed, (second ∘ tail) seed ∂P) = _
    refine ⟨htail.integrable_comp_of_integrable h1.1, ?_⟩
    rw [htail.hasLaw.integral_comp h1.1.aestronglyMeasurable]
    simpa only [gn21CycleMarkLaw, if_neg (show (1 : Fin 2) ≠ 0 by decide)] using h1.2

/-- The actual calendar occupation fraction over all real times equals the
scaled source formula, including either or both null acceptance policies.
All cycle moments, IID laws, chronological validity, and unfinished-cycle
bounds are derived from the native source construction. -/
theorem ae_calendar_occupation_fraction_eq_scaled
    (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (htime : ∀ state, IntegrableOn (fun τ : TripLength => τ) (policy state)
      (gn21CycleMarkLaw μI μJ state)) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      ∀ state : Fin 2, Tendsto
        (fun t : ℝ => nullableCalendarOccupation μI μJ state policy seed t / t) atTop
        (𝓝 (scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI
          (policy 0) (policy 1) state)) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let cycles : ℕ → GN21RawCycleSeed → List History := fun n seed =>
    nullableCycleHistories μI μJ 0 policy seed n
  let T : ℕ → GN21RawCycleSeed → ℝ := fun n seed => historyTime (cycles n seed)
  have hTmom := NullPolicyRewardBridge.cycle_time_moments
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    zeroPrices policy hpolicy hsubset hcarrier (fun _ => measurable_const) htime
  have hT_eq (n : ℕ) : T n = NullPolicyRewardBridge.summaryTime ∘
      regenerativeSummary (nullableCycleStep μI μJ 0 zeroPrices policy) n := by
    funext seed
    exact nullableCycleHistories_time μI μJ 0 zeroPrices policy seed n
  have hT0_eq : T 0 = NullPolicyRewardBridge.cycleTime μI μJ zeroPrices policy := by
    funext seed
    exact nullableCycleHistory_time μI μJ 0 zeroPrices policy seed
  have hT_int : Integrable (T 0) P := by rw [hT0_eq]; exact hTmom.1
  have hT_pos : 0 < ∫ seed, T 0 seed ∂P := by rw [hT0_eq]; exact hTmom.2.2
  have hT_iid := nullable_cycle_observation_iid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI 0 zeroPrices policy hpolicy hsubset hcarrier
    (fun _ => measurable_const) NullPolicyRewardBridge.summaryTime NullPolicyRewardBridge.measurable_summaryTime
  have hT_indep : Pairwise ((· ⟂ᵢ[P] ·) on T) := by
    intro n m hnm
    change IndepFun (T n) (T m) P
    rw [hT_eq n, hT_eq m]
    exact hT_iid.1 hnm
  have hT_ident : ∀ n, IdentDistrib (T n) (T 0) P P := by
    intro n
    rw [hT_eq n, hT_eq 0]
    exact hT_iid.2 n
  have hT_law := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid T hT_int hT_indep hT_ident
  have hvalid := ae_nullableCycleHistories_valid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI 0 policy hpolicy hsubset hcarrier
  apply eventually_countable_forall.mpr
  intro state
  let S : ℕ → GN21RawCycleSeed → ℝ := fun n seed => historyStateTime state (cycles n seed)
  have hSmom := cycle_state_time_moments μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI state policy hpolicy hsubset hcarrier htime
  have hS_eq (n : ℕ) : S n = summaryStateTime state ∘
      regenerativeSummary (nullableCycleStep μI μJ 0 zeroPrices policy) n := by
    funext seed
    exact nullableCycleHistories_stateTime μI μJ state policy seed n
  have hS0_eq : S 0 = cycleStateTime μI μJ state policy := by
    funext seed
    exact nullableCycleHistory_stateTime μI μJ state policy seed
  have hS_int : Integrable (S 0) P := by rw [hS0_eq]; exact hSmom.1
  have hS_iid := nullable_cycle_observation_iid μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI 0 zeroPrices policy hpolicy hsubset hcarrier
    (fun _ => measurable_const) (summaryStateTime state) (measurable_summaryStateTime state)
  have hS_indep : Pairwise ((· ⟂ᵢ[P] ·) on S) := by
    intro n m hnm
    change IndepFun (S n) (S m) P
    rw [hS_eq n, hS_eq m]
    exact hS_iid.1 hnm
  have hS_ident : ∀ n, IdentDistrib (S n) (S 0) P P := by
    intro n
    rw [hS_eq n, hS_eq 0]
    exact hS_iid.2 n
  have hS_law := AppliedModelingLib.ae_tendsto_empirical_mean_real_of_iid S hS_int hS_indep hS_ident
  have hratio : (∫ seed, S 0 seed ∂P) / (∫ seed, T 0 seed ∂P) =
      scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI (policy 0) (policy 1) state := by
    rw [hS0_eq, hT0_eq, hSmom.2, hTmom.2.1]
    exact divided_means_fraction _ _ _ _ state
      (gn21ScaledStateTime_pos_of_nonneg μI arrivalI (policy 0) harrivalI.le (hpolicy 0) (hsubset 0))
      (gn21ScaledStateTime_pos_of_nonneg μJ arrivalJ (policy 1) harrivalJ.le (hpolicy 1) (hsubset 1))
      (gn21ExitWeightIntegral_pos_of_switch_pos μI arrivalI switchIJ switchJI (policy 0)
        harrivalI.le hswitchIJ (add_pos hswitchIJ hswitchJI) (hpolicy 0) (hsubset 0))
      (gn21ExitWeightIntegral_pos_of_switch_pos μJ arrivalJ switchJI switchIJ (policy 1)
        harrivalJ.le hswitchJI (add_pos hswitchJI hswitchIJ) (hpolicy 1) (hsubset 1))
  filter_upwards [hT_law, hS_law, hvalid] with seed hT hS hvalid
  have hlimit := calendarOccupation_tendsto_of_cycle_means state (fun n => cycles n seed) hvalid
    (∫ seed, T 0 seed ∂P) (∫ seed, S 0 seed ∂P) hT hS hT_pos
  simpa only [hratio] using hlimit

end SourceLaw

theorem scaledOccupationFraction_eq_measured_of_positive_mass
    (μI μJ : Measure TripLength) (arrivalI arrivalJ switchIJ switchJI : ℝ)
    (σI σJ : TripPolicy)
    (hmassI : singleStateTripMass μI σI ≠ 0) (hmassJ : singleStateTripMass μJ σJ ≠ 0)
    (harrivalMassI : arrivalI * singleStateTripMass μI σI ≠ 0)
    (harrivalMassJ : arrivalJ * singleStateTripMass μJ σJ ≠ 0) :
    scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI σI σJ 0 =
      gn21MeasuredTimeFraction μI μJ arrivalI arrivalJ switchIJ switchJI σI σJ := by
  rw [gn21MeasuredTimeFraction_eq_scaled_primitives μI μJ arrivalI arrivalJ switchIJ switchJI
    σI σJ hmassI hmassJ harrivalMassI harrivalMassJ]
  simp only [scaledOccupationFraction, ite_true, add_comm]

/-- If neither state accepts jobs, the physical occupation is still the
ordinary switch-clock stationary fraction, not a zero-mass totalization. -/
theorem scaledOccupationFraction_both_empty
    (μI μJ : Measure TripLength) (arrivalI arrivalJ switchIJ switchJI : ℝ) :
    scaledOccupationFraction μI μJ arrivalI arrivalJ switchIJ switchJI ∅ ∅ 0 =
      switchJI / (switchJI + switchIJ) := by
  simp only [scaledOccupationFraction, gn21ScaledStateTime_empty,
    gn21ExitWeightIntegral_empty, ite_true, one_mul]

end

end GN21DriverSurgePricing.NullPolicyOccupation

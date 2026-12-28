import GN21DriverSurgePricing.RawCalendarCycleConstruction

/-!
# Literal switch-only continuation at null acceptance

A source trip policy of measure zero accepts no mark on the countable raw
request stream almost surely. The literal switch-first continuation therefore
has its unrestricted exponential-head/product-tail law. No conditional accepted
mark or finite accepted-arrival clock is used on this branch.
-/

namespace GN21DriverSurgePricing.NullPolicyCalendar

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- An IID source stream never visits a null acceptance set, almost surely. -/
theorem ae_iid_marks_not_mem_of_null
    (μ : Measure TripLength) [IsProbabilityMeasure μ]
    (σ : TripPolicy) (hnull : μ σ = 0) :
    ∀ᵐ marks ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ n, marks n ∉ σ := by
  apply ae_all_iff.mpr
  intro n
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp hnull)

/-- No literal raw request mark is accepted under a null source policy. -/
theorem ae_raw_marks_not_mem_of_policy_null
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (state : Fin 2) (σ : TripPolicy)
    (hnull : gn21CycleMarkLaw μI μJ state σ = 0) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      ∀ n, gn21RawCycleMark state n seed ∉ σ := by
  letI : IsProbabilityMeasure (gn21CycleMarkLaw μI μJ state) := by
    fin_cases state <;> simp only [gn21CycleMarkLaw] <;> infer_instance
  have hmarks := gn21RawCycleMarkStream_hasLaw μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI state
  have hnever := ae_iid_marks_not_mem_of_null (gn21CycleMarkLaw μI μJ state) σ hnull
  rw [← hmarks.map_eq] at hnever
  exact ae_of_ae_map hmarks.aemeasurable hnever

/-- The literal no-accepted-prefix event has full source measure at null
acceptance, independently of the totalized first-accepted index. -/
theorem ae_raw_switch_first_no_hit_of_policy_null
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (state : Fin 2) (σ : TripPolicy)
    (hnull : gn21CycleMarkLaw μI μJ state σ = 0) :
    ∀ᵐ seed ∂gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI,
      seed ∈ gn21RawSwitchFirstJointNoHit state σ := by
  filter_upwards [ae_raw_marks_not_mem_of_policy_null μI μJ
    arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    state σ hnull] with seed hnever
  change ∀ i, i < AppliedModelingLib.Probability.PoissonProcess.canonicalRenewalCount
    (max 0 (gn21RawSwitchFirstJointContinuationInput state seed).1.1.1)
    (gn21RawSwitchFirstJointContinuationInput state seed).1.2 →
      (gn21RawSwitchFirstJointContinuationInput state seed).2 i ∉ σ
  exact fun i _ => hnever i

/-- A null acceptance set gives a genuine independent exponential switch
head and fresh deterministic raw tail, without conditioning on an accepted
request or resampling a proposal cycle. -/
theorem raw_switch_head_and_next_seed_hasLaw_of_policy_null
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (state : Fin 2) (σ : TripPolicy) (hσ : MeasurableSet σ)
    (hnull : gn21CycleMarkLaw μI μJ state σ = 0) :
    HasLaw (gn21RawSwitchFirstHeadAndNextCycleSeed state)
      ((if state = 0 then expMeasure switchIJ else expMeasure switchJI).prod
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI))
      (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  let history := gn21SwitchFirstHeadHistoryMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI state σ
  let heads : Measure ℝ := if state = 0 then expMeasure switchIJ else expMeasure switchJI
  let tails :=
    (AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure switchIJ).prod
      (AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure switchJI)
  letI : IsProbabilityMeasure P := isProbabilityMeasure_gn21RawCycleSeedMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
  letI : IsProbabilityMeasure
      (AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure switchIJ) :=
    AppliedModelingLib.Probability.PoissonProcess.isProbabilityMeasure_exponentialInterarrivalMeasure
      hswitchIJ
  letI : IsProbabilityMeasure
      (AppliedModelingLib.Probability.PoissonProcess.exponentialInterarrivalMeasure switchJI) :=
    AppliedModelingLib.Probability.PoissonProcess.isProbabilityMeasure_exponentialInterarrivalMeasure
      hswitchJI
  letI : IsProbabilityMeasure tails := by
    dsimp [tails]
    infer_instance
  letI : IsProbabilityMeasure heads := by
    dsimp [heads]
    split_ifs
    · exact isProbabilityMeasure_expMeasure hswitchIJ
    · exact isProbabilityMeasure_expMeasure hswitchJI
  have hfull : gn21RawSwitchFirstJointNoHit state σ =ᵐ[P] Set.univ := by
    filter_upwards [ae_raw_switch_first_no_hit_of_policy_null μI μJ
      arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      state σ hnull] with seed hseed
    exact propext (iff_of_true hseed (Set.mem_univ seed))
  have hrestrict : P.restrict (gn21RawSwitchFirstJointNoHit state σ) = P := by
    rw [Measure.restrict_congr_set hfull, Measure.restrict_univ]
  have hjoint : Measure.map (gn21RawSwitchFirstHeadAndNextCycleSeed state) P =
      history.prod P := by
    have h := map_gn21RawSwitchFirstHeadAndNextCycleSeed_restrict_noHit
      μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI state σ hσ
    change Measure.map (gn21RawSwitchFirstHeadAndNextCycleSeed state)
      (P.restrict (gn21RawSwitchFirstJointNoHit state σ)) = history.prod P at h
    simpa only [hrestrict] using h
  have hraw : HasLaw (RawTwoStateCTMC.rawSwitchTailAndFirstGap state)
      (tails.prod heads) P := by
    simpa [P, tails, heads] using RawTwoStateCTMC.rawSwitchTailAndFirstGap_hasLaw
      μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI state
  have hhead := (measurePreserving_snd (μ := tails) (ν := heads)).hasLaw.comp hraw
  have hfun : Prod.fst ∘ gn21RawSwitchFirstHeadAndNextCycleSeed state =
      Prod.snd ∘ RawTwoStateCTMC.rawSwitchTailAndFirstGap state := by
    funext seed
    rfl
  have hhistory : heads = history := by
    have h := congrArg (Measure.map (Prod.fst : ℝ × GN21RawCycleSeed → ℝ)) hjoint
    rw [Measure.map_map measurable_fst
      (measurable_gn21RawSwitchFirstHeadAndNextCycleSeed state), hfun, hhead.map_eq,
      Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  refine ⟨(measurable_gn21RawSwitchFirstHeadAndNextCycleSeed state).aemeasurable, ?_⟩
  change Measure.map (gn21RawSwitchFirstHeadAndNextCycleSeed state) P = heads.prod P
  rw [hhistory]
  exact hjoint

/-- Before its first cross-state exit, a literal state sojourn depends only
on the acceptance policy of its initial state. The other state's policy may
be replaced without changing any surviving prefix or its source tail. -/
theorem no_exit_prefix_congr_policy_at_initial
    (initial : Fin 2) (σ π : Fin 2 → TripPolicy)
    (hpolicy : σ initial = π initial) (n : ℕ) :
    gn21RawCalendarTraceNoExitEvent initial σ n =
      gn21RawCalendarTraceNoExitEvent initial π n ∧
    (∀ seed, seed ∈ gn21RawCalendarTraceNoExitEvent initial σ n →
      gn21RawCalendarTraceSeed initial σ n seed =
        gn21RawCalendarTraceSeed initial π n seed) := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    constructor
    · ext seed
      change (seed ∈ gn21RawCalendarTraceNoExitEvent initial σ n ∧
          gn21RawCalendarTraceSeed initial σ n seed ∉
            gn21RawPostThinningRaceExitState initial (σ initial)) ↔
        (seed ∈ gn21RawCalendarTraceNoExitEvent initial π n ∧
          gn21RawCalendarTraceSeed initial π n seed ∉
            gn21RawPostThinningRaceExitState initial (π initial))
      constructor
      · rintro ⟨hprefix, hnext⟩
        refine ⟨by rwa [← ih.1], ?_⟩
        simpa only [hpolicy, ih.2 seed hprefix] using hnext
      · rintro ⟨hprefix, hnext⟩
        have hprefixσ : seed ∈ gn21RawCalendarTraceNoExitEvent initial σ n := by
          rwa [ih.1]
        refine ⟨hprefixσ, ?_⟩
        simpa only [hpolicy, ih.2 seed hprefixσ] using hnext
    · intro seed hprefix
      have hprior : seed ∈ gn21RawCalendarTraceNoExitEvent initial σ n := hprefix.1
      have hpriorπ : seed ∈ gn21RawCalendarTraceNoExitEvent initial π n := by
        rwa [← ih.1]
      rw [gn21RawCalendarTraceSeed_succ, gn21RawCalendarTraceSeed_succ,
        gn21RawCalendarTraceState_eq_initial_on_noExitEvent initial σ n seed hprior,
        gn21RawCalendarTraceState_eq_initial_on_noExitEvent initial π n seed hpriorπ,
        hpolicy, ih.2 seed hprior]

/-- The closing subcycle and its post-exit source tail also use only the
current state's policy, whether that subcycle exits or continues. -/
theorem trace_seed_succ_congr_on_no_exit_prefix
    (initial : Fin 2) (σ π : Fin 2 → TripPolicy)
    (hpolicy : σ initial = π initial) (n : ℕ) (seed : GN21RawCycleSeed)
    (hprefix : seed ∈ gn21RawCalendarTraceNoExitEvent initial σ n) :
    gn21RawCalendarTraceSeed initial σ (n + 1) seed =
      gn21RawCalendarTraceSeed initial π (n + 1) seed := by
  have h := no_exit_prefix_congr_policy_at_initial initial σ π hpolicy n
  have hprefixπ : seed ∈ gn21RawCalendarTraceNoExitEvent initial π n := by
    rwa [← h.1]
  rw [gn21RawCalendarTraceSeed_succ, gn21RawCalendarTraceSeed_succ,
    gn21RawCalendarTraceState_eq_initial_on_noExitEvent initial σ n seed hprefix,
    gn21RawCalendarTraceState_eq_initial_on_noExitEvent initial π n seed hprefixπ,
    hpolicy, h.2 seed hprefix]

/-- The first-exit fibers of a sojourn are unchanged when only the other
state's policy changes. -/
theorem first_exit_event_congr_policy_at_initial
    (initial : Fin 2) (σ π : Fin 2 → TripPolicy)
    (hpolicy : σ initial = π initial) (n : ℕ) :
    gn21RawCalendarTraceExitEvent initial σ n =
      gn21RawCalendarTraceExitEvent initial π n := by
  have h := no_exit_prefix_congr_policy_at_initial initial σ π hpolicy n
  ext seed
  change (seed ∈ gn21RawCalendarTraceNoExitEvent initial σ n ∧
      gn21RawCalendarTraceSeed initial σ n seed ∈
        gn21RawPostThinningRaceExitState initial (σ initial)) ↔
    (seed ∈ gn21RawCalendarTraceNoExitEvent initial π n ∧
      gn21RawCalendarTraceSeed initial π n seed ∈
        gn21RawPostThinningRaceExitState initial (π initial))
  constructor
  · rintro ⟨hprefix, hnext⟩
    refine ⟨by rwa [← h.1], ?_⟩
    simpa only [hpolicy, h.2 seed hprefix] using hnext
  · rintro ⟨hprefix, hnext⟩
    have hprefixσ : seed ∈ gn21RawCalendarTraceNoExitEvent initial σ n := by
      rwa [h.1]
    refine ⟨hprefixσ, ?_⟩
    simpa only [hpolicy, h.2 seed hprefixσ] using hnext

/-- The totalized first-exit index is local to its initial state's policy. -/
theorem first_exit_index_congr_policy_at_initial
    (initial : Fin 2) (σ π : Fin 2 → TripPolicy)
    (hpolicy : σ initial = π initial) (seed : GN21RawCycleSeed) :
    gn21RawCalendarFirstExitIndex initial σ seed =
      gn21RawCalendarFirstExitIndex initial π seed := by
  have h : gn21RawCalendarTraceExitEvent initial σ =
      gn21RawCalendarTraceExitEvent initial π := by
    funext n
    exact first_exit_event_congr_policy_at_initial initial σ π hpolicy n
  classical
  exact congrArg (fun events : ℕ → Set GN21RawCycleSeed =>
    if h : ∃ n, seed ∈ events n then Nat.find h else 0) h

/-- The complete raw tail after first leaving a physical state does not
depend on the acceptance policy of the state that is entered. -/
theorem post_exit_seed_congr_policy_at_initial
    (initial : Fin 2) (σ π : Fin 2 → TripPolicy)
    (hpolicy : σ initial = π initial) (seed : GN21RawCycleSeed) :
    gn21RawCalendarPostExitSeed initial σ seed =
      gn21RawCalendarPostExitSeed initial π seed := by
  classical
  have hindex := first_exit_index_congr_policy_at_initial initial σ π hpolicy seed
  change gn21RawCalendarTraceSeed initial σ
      (gn21RawCalendarFirstExitIndex initial σ seed + 1) seed =
    gn21RawCalendarTraceSeed initial π
      (gn21RawCalendarFirstExitIndex initial π seed + 1) seed
  rw [← hindex]
  apply trace_seed_succ_congr_on_no_exit_prefix initial σ π hpolicy
  by_cases h : ∃ n, seed ∈ gn21RawCalendarTraceExitEvent initial σ n
  · have hmem : seed ∈ gn21RawCalendarTraceExitEvent initial σ
        (gn21RawCalendarFirstExitIndex initial σ seed) := by
      simpa only [gn21RawCalendarFirstExitIndex, dif_pos h] using Nat.find_spec h
    exact hmem.1
  · simp only [gn21RawCalendarFirstExitIndex, dif_neg h,
      gn21RawCalendarTraceNoExitEvent]
    exact Set.mem_univ seed

/-- Every finite surviving history summary is local to the policy in the
state being left. -/
theorem no_exit_history_fold_congr_policy_at_initial
    {β : Type*} (initial : Fin 2) (σ π : Fin 2 → TripPolicy)
    (hpolicy : σ initial = π initial) (value : β)
    (update : β → GN21RawPostThinningRaceHistory → β)
    (n : ℕ) (seed : GN21RawCycleSeed)
    (hprefix : seed ∈ gn21RawCalendarTraceNoExitEvent initial σ n) :
    gn21RawCalendarNoExitHistoryFold initial σ value update n seed =
      gn21RawCalendarNoExitHistoryFold initial π value update n seed := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprior : seed ∈ gn21RawCalendarTraceNoExitEvent initial σ n := hprefix.1
    have htail := (no_exit_prefix_congr_policy_at_initial initial σ π hpolicy n).2 seed hprior
    change update (gn21RawCalendarNoExitHistoryFold initial σ value update n seed)
        (gn21RawPostThinningRaceHistory initial (σ initial)
          (gn21RawCalendarTraceSeed initial σ n seed)) =
      update (gn21RawCalendarNoExitHistoryFold initial π value update n seed)
        (gn21RawPostThinningRaceHistory initial (π initial)
          (gn21RawCalendarTraceSeed initial π n seed))
    rw [ih hprior, hpolicy, htail]

/-- The history summary including the closing subcycle is local as well. -/
theorem first_exit_history_fold_congr_policy_at_initial
    {β : Type*} (initial : Fin 2) (σ π : Fin 2 → TripPolicy)
    (hpolicy : σ initial = π initial) (value : β)
    (update : β → GN21RawPostThinningRaceHistory → β)
    (seed : GN21RawCycleSeed) :
    gn21RawCalendarFirstExitHistoryFold initial σ value update seed =
      gn21RawCalendarFirstExitHistoryFold initial π value update seed := by
  classical
  have hindex := first_exit_index_congr_policy_at_initial initial σ π hpolicy seed
  change gn21RawCalendarNoExitHistoryFold initial σ value update
      (gn21RawCalendarFirstExitIndex initial σ seed + 1) seed =
    gn21RawCalendarNoExitHistoryFold initial π value update
      (gn21RawCalendarFirstExitIndex initial π seed + 1) seed
  rw [← hindex]
  have hprefix : seed ∈ gn21RawCalendarTraceNoExitEvent initial σ
      (gn21RawCalendarFirstExitIndex initial σ seed) := by
    by_cases h : ∃ n, seed ∈ gn21RawCalendarTraceExitEvent initial σ n
    · have hmem : seed ∈ gn21RawCalendarTraceExitEvent initial σ
          (gn21RawCalendarFirstExitIndex initial σ seed) := by
        simpa only [gn21RawCalendarFirstExitIndex, dif_pos h] using Nat.find_spec h
      exact hmem.1
    · simp only [gn21RawCalendarFirstExitIndex, dif_neg h,
        gn21RawCalendarTraceNoExitEvent]
      exact Set.mem_univ seed
  change update (gn21RawCalendarNoExitHistoryFold initial σ value update
      (gn21RawCalendarFirstExitIndex initial σ seed) seed)
      (gn21RawPostThinningRaceHistory initial (σ initial)
        (gn21RawCalendarTraceSeed initial σ (gn21RawCalendarFirstExitIndex initial σ seed) seed)) =
    update (gn21RawCalendarNoExitHistoryFold initial π value update
      (gn21RawCalendarFirstExitIndex initial σ seed) seed)
      (gn21RawPostThinningRaceHistory initial (π initial)
        (gn21RawCalendarTraceSeed initial π (gn21RawCalendarFirstExitIndex initial σ seed) seed))
  rw [no_exit_history_fold_congr_policy_at_initial initial σ π hpolicy value update
      (gn21RawCalendarFirstExitIndex initial σ seed) seed hprefix,
    hpolicy, (no_exit_prefix_congr_policy_at_initial initial σ π hpolicy
      (gn21RawCalendarFirstExitIndex initial σ seed)).2 seed hprefix]

/-- Positive acceptance is needed only in the state whose sojourn is being
stopped. Replacing the other state's policy by accept-all permits reuse of
the existing source-tail theorem without excluding a null other policy. -/
theorem map_post_exit_seed_of_positive_initial_mass
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hmass : 0 < singleStateTripMass (gn21CycleMarkLaw μI μJ initial) (policy initial)) :
    Measure.map (gn21RawCalendarPostExitSeed initial policy)
        (gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI) =
      gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI := by
  classical
  let auxiliary : Fin 2 → TripPolicy := fun state =>
    if state = initial then policy initial else acceptAllPolicy
  have haux_initial : policy initial = auxiliary initial := by simp [auxiliary]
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
  have htail : gn21RawCalendarPostExitSeed initial policy =
      gn21RawCalendarPostExitSeed initial auxiliary := by
    funext seed
    exact post_exit_seed_congr_policy_at_initial initial policy auxiliary haux_initial seed
  rw [htail]
  exact map_gn21RawCalendarPostExitSeed μI μJ arrivalI arrivalJ switchIJ switchJI
    harrivalI harrivalJ hswitchIJ hswitchJI initial auxiliary haux_meas haux_subset haux_mass

/-- An arbitrary measurable summary of a positive-mass initial-state
sojourn is independent of its actual post-exit tail, even when the incoming
state has a null acceptance policy. -/
theorem map_initial_history_fold_and_post_exit_seed_of_positive_initial_mass
    {β : Type*} [MeasurableSpace β]
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hmass : 0 < singleStateTripMass (gn21CycleMarkLaw μI μJ initial) (policy initial))
    (value : β) (update : β → GN21RawPostThinningRaceHistory → β)
    (hupdate : Measurable fun z : β × GN21RawPostThinningRaceHistory => update z.1 z.2) :
    let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
    let fold := gn21RawCalendarFirstExitHistoryFold initial policy value update
    Measure.map (fun seed => (fold seed, gn21RawCalendarPostExitSeed initial policy seed)) P =
      (Measure.map fold P).prod P := by
  classical
  let auxiliary : Fin 2 → TripPolicy := fun state =>
    if state = initial then policy initial else acceptAllPolicy
  have haux_initial : policy initial = auxiliary initial := by simp [auxiliary]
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
  have htail : gn21RawCalendarPostExitSeed initial policy =
      gn21RawCalendarPostExitSeed initial auxiliary := by
    funext seed
    exact post_exit_seed_congr_policy_at_initial initial policy auxiliary haux_initial seed
  have hfold : gn21RawCalendarFirstExitHistoryFold initial policy value update =
      gn21RawCalendarFirstExitHistoryFold initial auxiliary value update := by
    funext seed
    exact first_exit_history_fold_congr_policy_at_initial initial policy auxiliary
      haux_initial value update seed
  dsimp
  rw [htail, hfold]
  exact map_gn21RawCalendarFirstExitHistoryFoldAndPostExitSeed
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
    initial auxiliary haux_meas haux_subset haux_mass value update hupdate

/-- The joint elapsed-time/payment fold is the pair of the two existing
literal first-exit folds. Both coordinates read the same stopped history. -/
theorem first_exit_time_earning_fold_eq
    (initial : Fin 2) (w : PricingFunction) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) :
    gn21RawCalendarFirstExitHistoryFold initial policy ((0 : ℝ), (0 : ℝ))
      (fun value history =>
        (value.1 + gn21RawPostThinningRaceHistoryTime history,
         value.2 + gn21RawPostThinningRaceHistoryEarning w history)) seed =
      (gn21RawCalendarFirstExitAccumulatedTime initial policy seed,
       gn21RawCalendarFirstExitAccumulatedEarning initial w policy seed) := by
  have hfold (n : ℕ) :
      gn21RawCalendarNoExitHistoryFold initial policy ((0 : ℝ), (0 : ℝ))
        (fun value history =>
          (value.1 + gn21RawPostThinningRaceHistoryTime history,
           value.2 + gn21RawPostThinningRaceHistoryEarning w history)) n seed =
        (gn21RawCalendarNoExitHistoryFold initial policy 0
          (fun elapsed history => elapsed + gn21RawPostThinningRaceHistoryTime history) n seed,
         gn21RawCalendarNoExitHistoryFold initial policy 0
          (fun earned history => earned + gn21RawPostThinningRaceHistoryEarning w history) n seed) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [gn21RawCalendarNoExitHistoryFold, ih]
  exact hfold (gn21RawCalendarFirstExitIndex initial policy seed + 1)

/-- A state sojourn with null acceptance waits for the literal world-switch
head and earns zero. Otherwise it reads the actual stopped history and tail.
The null branch never uses a totalized first accepted-request index. -/
def nullableSojournStep
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w : PricingFunction) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) : (ℝ × ℝ) × GN21RawCycleSeed :=
  if gn21CycleMarkLaw μI μJ initial (policy initial) = 0 then
    (((gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1, 0),
      (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).2)
  else
    ((gn21RawCalendarFirstExitAccumulatedTime initial policy seed,
      gn21RawCalendarFirstExitAccumulatedEarning initial w policy seed),
      gn21RawCalendarPostExitSeed initial policy seed)

/-- Elapsed time and payments exposed by one nullable literal state sojourn. -/
def nullableSojournSummary
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w : PricingFunction) (policy : Fin 2 → TripPolicy) : GN21RawCycleSeed → ℝ × ℝ :=
  fun seed => (nullableSojournStep μI μJ initial w policy seed).1

theorem measurable_nullableSojournStep
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w : PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state)) (hw : Measurable w) :
    Measurable (nullableSojournStep μI μJ initial w policy) := by
  classical
  change Measurable (fun seed =>
    if gn21CycleMarkLaw μI μJ initial (policy initial) = 0 then
      (((gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).1, (0 : ℝ)),
        (gn21RawSwitchFirstHeadAndNextCycleSeed initial seed).2)
    else
      ((gn21RawCalendarFirstExitAccumulatedTime initial policy seed,
        gn21RawCalendarFirstExitAccumulatedEarning initial w policy seed),
        gn21RawCalendarPostExitSeed initial policy seed))
  by_cases hnull : gn21CycleMarkLaw μI μJ initial (policy initial) = 0
  · simp only [if_pos hnull]
    exact
      (((measurable_fst.comp (measurable_gn21RawSwitchFirstHeadAndNextCycleSeed initial)).prodMk
        (measurable_const : Measurable (fun _ : GN21RawCycleSeed => (0 : ℝ)))).prodMk
          (measurable_snd.comp (measurable_gn21RawSwitchFirstHeadAndNextCycleSeed initial)))
  · simp only [if_neg hnull]
    exact
      (((measurable_gn21RawCalendarFirstExitAccumulatedTime initial policy hpolicy).prodMk
        (measurable_gn21RawCalendarFirstExitAccumulatedEarning initial w policy hpolicy hw)).prodMk
          (measurable_gn21RawCalendarPostExitSeed initial policy hpolicy))

/-- For every feasible measurable policy, including null acceptance in
either state, one nullable sojourn leaves an independent fresh raw source tail.
Its time/payment law is obtained from that actual deterministic source map. -/
theorem map_nullableSojournStep
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (w : PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : Measurable w) :
    let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
    Measure.map (nullableSojournStep μI μJ initial w policy) P =
      (Measure.map (nullableSojournSummary μI μJ initial w policy) P).prod P := by
  classical
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  letI : IsProbabilityMeasure P := isProbabilityMeasure_gn21RawCycleSeedMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
  by_cases hnull : gn21CycleMarkLaw μI μJ initial (policy initial) = 0
  · let heads : Measure ℝ := if initial = 0 then expMeasure switchIJ else expMeasure switchJI
    let addZero : ℝ → ℝ × ℝ := fun elapsed => (elapsed, 0)
    let headAndTail := gn21RawSwitchFirstHeadAndNextCycleSeed initial
    letI : IsProbabilityMeasure heads := by
      dsimp [heads]
      split_ifs
      · exact isProbabilityMeasure_expMeasure hswitchIJ
      · exact isProbabilityMeasure_expMeasure hswitchJI
    have hhead : Measure.map headAndTail P = heads.prod P :=
      (raw_switch_head_and_next_seed_hasLaw_of_policy_null μI μJ
        arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
        initial (policy initial) (hpolicy initial) hnull).map_eq
    have hadd : Measurable addZero := measurable_id.prodMk measurable_const
    have hstep : nullableSojournStep μI μJ initial w policy =
        Prod.map addZero id ∘ headAndTail := by
      funext seed
      simp only [nullableSojournStep, if_pos hnull]
      rfl
    have hjoint : Measure.map (nullableSojournStep μI μJ initial w policy) P =
        (Measure.map addZero heads).prod P := by
      rw [hstep, ← Measure.map_map (hadd.prodMap measurable_id)
        (measurable_gn21RawSwitchFirstHeadAndNextCycleSeed initial), hhead,
        ← Measure.map_prod_map heads P hadd measurable_id, Measure.map_id]
    have hmarginal : Measure.map (nullableSojournSummary μI μJ initial w policy) P =
        Measure.map addZero heads := by
      have h := congrArg (Measure.map (Prod.fst : (ℝ × ℝ) × GN21RawCycleSeed → ℝ × ℝ)) hjoint
      rw [Measure.map_map measurable_fst
        (measurable_nullableSojournStep μI μJ initial w policy hpolicy hw),
        Measure.map_fst_prod, measure_univ, one_smul] at h
      exact h
    change Measure.map (nullableSojournStep μI μJ initial w policy) P =
      (Measure.map (nullableSojournSummary μI μJ initial w policy) P).prod P
    rw [hmarginal]
    exact hjoint
  · letI : IsProbabilityMeasure (gn21CycleMarkLaw μI μJ initial) := by
      fin_cases initial <;> simp only [gn21CycleMarkLaw] <;> infer_instance
    have hmass := singleStateTripMass_pos_of_measure_ne_zero_ne_top
      (gn21CycleMarkLaw μI μJ initial) (policy initial) hnull (measure_ne_top _ _)
    have hupdate : Measurable fun z : (ℝ × ℝ) × GN21RawPostThinningRaceHistory =>
        (z.1.1 + gn21RawPostThinningRaceHistoryTime z.2,
         z.1.2 + gn21RawPostThinningRaceHistoryEarning w z.2) :=
      ((measurable_fst.comp measurable_fst).add
        (measurable_gn21RawPostThinningRaceHistoryTime.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).add
        ((measurable_gn21RawPostThinningRaceHistoryEarning w hw).comp measurable_snd))
    have h := map_initial_history_fold_and_post_exit_seed_of_positive_initial_mass
      μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
      initial policy hpolicy hsubset hcarrier hmass ((0 : ℝ), (0 : ℝ))
      (fun value history =>
        (value.1 + gn21RawPostThinningRaceHistoryTime history,
         value.2 + gn21RawPostThinningRaceHistoryEarning w history)) hupdate
    have hfold : gn21RawCalendarFirstExitHistoryFold initial policy ((0 : ℝ), (0 : ℝ))
        (fun value history =>
          (value.1 + gn21RawPostThinningRaceHistoryTime history,
           value.2 + gn21RawPostThinningRaceHistoryEarning w history)) =
        fun seed => (gn21RawCalendarFirstExitAccumulatedTime initial policy seed,
          gn21RawCalendarFirstExitAccumulatedEarning initial w policy seed) := by
      funext seed
      exact first_exit_time_earning_fold_eq initial w policy seed
    have hstep : nullableSojournStep μI μJ initial w policy = fun seed =>
        ((gn21RawCalendarFirstExitAccumulatedTime initial policy seed,
          gn21RawCalendarFirstExitAccumulatedEarning initial w policy seed),
          gn21RawCalendarPostExitSeed initial policy seed) := by
      funext seed
      exact if_neg hnull
    have hsummary : nullableSojournSummary μI μJ initial w policy = fun seed =>
        (gn21RawCalendarFirstExitAccumulatedTime initial policy seed,
          gn21RawCalendarFirstExitAccumulatedEarning initial w policy seed) := by
      funext seed
      change (nullableSojournStep μI μJ initial w policy seed).1 = _
      rw [hstep]
    dsimp only at h ⊢
    rw [hstep, hsummary]
    simpa only [hfold] using h

/-- A complete nullable alternating cycle reads the incoming-state sojourn
from the literal tail left by the outgoing-state sojourn. Neither continuation
is resampled. Each summary retains its own elapsed time and payment. -/
def nullableCycleStep
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (seed : GN21RawCycleSeed) : ((ℝ × ℝ) × (ℝ × ℝ)) × GN21RawCycleSeed :=
  let first := nullableSojournStep μI μJ initial (w initial) policy seed
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  let second := nullableSojournStep μI μJ other (w other) policy first.2
  ((first.1, second.1), second.2)

theorem measurable_nullableCycleStep
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hw : ∀ state, Measurable (w state)) :
    Measurable (nullableCycleStep μI μJ initial w policy) := by
  let first := nullableSojournStep μI μJ initial (w initial) policy
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  let second := nullableSojournStep μI μJ other (w other) policy
  have hfirst := measurable_nullableSojournStep μI μJ initial (w initial) policy hpolicy (hw initial)
  have hsecond := measurable_nullableSojournStep μI μJ other (w other) policy hpolicy (hw other)
  exact ((measurable_fst.comp hfirst).prodMk
    ((measurable_fst.comp hsecond).comp (measurable_snd.comp hfirst))).prodMk
      ((measurable_snd.comp hsecond).comp (measurable_snd.comp hfirst))

/-- The actual two-sojourn summaries and final raw tail have their product
law for arbitrary feasible policies. In particular neither state's accepted
trip mass has to be positive. -/
theorem map_nullableCycleStep
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state)) :
    let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
    let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
    let B := (Measure.map (nullableSojournSummary μI μJ initial (w initial) policy) P).prod
      (Measure.map (nullableSojournSummary μI μJ other (w other) policy) P)
    Measure.map (nullableCycleStep μI μJ initial w policy) P = B.prod P := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  letI : IsProbabilityMeasure P := isProbabilityMeasure_gn21RawCycleSeedMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  exact map_compose_freshRawTailKernels P
    (Measure.map (nullableSojournSummary μI μJ initial (w initial) policy) P)
    (Measure.map (nullableSojournSummary μI μJ other (w other) policy) P)
    (nullableSojournStep μI μJ initial (w initial) policy)
    (nullableSojournStep μI μJ other (w other) policy)
    (measurable_nullableSojournStep μI μJ initial (w initial) policy hpolicy (hw initial))
    (measurable_nullableSojournStep μI μJ other (w other) policy hpolicy (hw other))
    (map_nullableSojournStep μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI initial (w initial) policy hpolicy hsubset hcarrier (hw initial))
    (map_nullableSojournStep μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI other (w other) policy hpolicy hsubset hcarrier (hw other))

/-- Successive summaries exposed by the same nullable alternating-cycle
tail are pairwise independent; the product law is proved from source clocks,
not supplied as a regenerative-model certificate. -/
theorem nullable_cycle_summaries_pairwise_indepFun
    (μI μJ : Measure TripLength)
    (arrivalI arrivalJ switchIJ switchJI : ℝ)
    [IsProbabilityMeasure μI] [IsProbabilityMeasure μJ]
    (harrivalI : 0 < arrivalI) (harrivalJ : 0 < arrivalJ)
    (hswitchIJ : 0 < switchIJ) (hswitchJI : 0 < switchJI)
    (initial : Fin 2) (w : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy)
    (hpolicy : ∀ state, MeasurableSet (policy state))
    (hsubset : ∀ state, policy state ⊆ acceptAllPolicy)
    (hcarrier : ∀ state,
      0 < singleStateTripMass (gn21CycleMarkLaw μI μJ state) acceptAllPolicy)
    (hw : ∀ state, Measurable (w state)) :
    let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
    Pairwise (fun n m => IndepFun
      (AppliedModelingLib.Probability.regenerativeSummary (nullableCycleStep μI μJ initial w policy) n)
      (AppliedModelingLib.Probability.regenerativeSummary (nullableCycleStep μI μJ initial w policy) m) P) := by
  let P := gn21RawCycleSeedMeasure μI μJ arrivalI arrivalJ switchIJ switchJI
  letI : IsProbabilityMeasure P := isProbabilityMeasure_gn21RawCycleSeedMeasure
    μI μJ arrivalI arrivalJ switchIJ switchJI harrivalI harrivalJ hswitchIJ hswitchJI
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  let B := (Measure.map (nullableSojournSummary μI μJ initial (w initial) policy) P).prod
    (Measure.map (nullableSojournSummary μI μJ other (w other) policy) P)
  exact AppliedModelingLib.Probability.regenerativeSummary_pairwise_indepFun P B
    (nullableCycleStep μI μJ initial w policy)
    (measurable_nullableCycleStep μI μJ initial w policy hpolicy hw)
    (map_nullableCycleStep μI μJ arrivalI arrivalJ switchIJ switchJI
      harrivalI harrivalJ hswitchIJ hswitchJI initial w policy hpolicy hsubset hcarrier hw)

/-- Changing prices does not change the physical tail of a state sojourn.
This lets absolute-payment histories use the same underlying source path as
signed-payment histories. -/
theorem nullableSojournStep_tail_price_independent
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w v : PricingFunction) (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    (nullableSojournStep μI μJ initial w policy seed).2 =
      (nullableSojournStep μI μJ initial v policy seed).2 := by
  classical
  unfold nullableSojournStep
  split_ifs <;> rfl

/-- The elapsed time of a state sojourn is likewise independent of prices. -/
theorem nullableSojournStep_time_price_independent
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w v : PricingFunction) (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    (nullableSojournStep μI μJ initial w policy seed).1.1 =
      (nullableSojournStep μI μJ initial v policy seed).1.1 := by
  classical
  unfold nullableSojournStep
  split_ifs <;> rfl

/-- The alternating-cycle tail is price independent, including every null
acceptance branch. Iterating it for signed or absolute payouts therefore
selects the same literal cycles. -/
theorem nullableCycleStep_tail_price_independent
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w v : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    (nullableCycleStep μI μJ initial w policy seed).2 =
      (nullableCycleStep μI μJ initial v policy seed).2 := by
  let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
  change (nullableSojournStep μI μJ other (w other) policy
      (nullableSojournStep μI μJ initial (w initial) policy seed).2).2 =
    (nullableSojournStep μI μJ other (v other) policy
      (nullableSojournStep μI μJ initial (v initial) policy seed).2).2
  rw [nullableSojournStep_tail_price_independent μI μJ initial (w initial) (v initial) policy seed]
  exact nullableSojournStep_tail_price_independent μI μJ other (w other) (v other) policy _

/-- Both state-time coordinates of an alternating cycle are price independent. -/
theorem nullableCycleStep_times_price_independent
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w v : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy) (seed : GN21RawCycleSeed) :
    ((nullableCycleStep μI μJ initial w policy seed).1.1.1,
      (nullableCycleStep μI μJ initial w policy seed).1.2.1) =
      ((nullableCycleStep μI μJ initial v policy seed).1.1.1,
        (nullableCycleStep μI μJ initial v policy seed).1.2.1) := by
  apply Prod.ext
  · exact nullableSojournStep_time_price_independent μI μJ initial (w initial) (v initial) policy seed
  · let other := AppliedModelingLib.Probability.TwoStateSwitching.otherState initial
    change (nullableSojournStep μI μJ other (w other) policy
        (nullableSojournStep μI μJ initial (w initial) policy seed).2).1.1 =
      (nullableSojournStep μI μJ other (v other) policy
        (nullableSojournStep μI μJ initial (v initial) policy seed).2).1.1
    rw [nullableSojournStep_tail_price_independent μI μJ initial (w initial) (v initial) policy seed]
    exact nullableSojournStep_time_price_independent μI μJ other (w other) (v other) policy _

/-- The literal regenerative map itself is the same for every price pair. -/
theorem nullableCycle_regenerativeTail_price_independent
    (μI μJ : Measure TripLength) (initial : Fin 2)
    (w v : Fin 2 → PricingFunction) (policy : Fin 2 → TripPolicy) :
    AppliedModelingLib.Probability.regenerativeTail (nullableCycleStep μI μJ initial w policy) =
      AppliedModelingLib.Probability.regenerativeTail (nullableCycleStep μI μJ initial v policy) := by
  funext seed
  exact nullableCycleStep_tail_price_independent μI μJ initial w v policy seed

end

end GN21DriverSurgePricing.NullPolicyCalendar

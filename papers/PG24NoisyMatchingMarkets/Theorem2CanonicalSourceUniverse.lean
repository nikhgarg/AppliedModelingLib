import PG24NoisyMatchingMarkets.Theorem2AllRealLiteralBasic
import PG24NoisyMatchingMarkets.SupplementaryBasicEconomy
import Mathlib.Tactic

/-!
# PG24 Theorem 2 canonical source universe

The paper defines an economy using a value together with a strict student
ranking, an arbitrary law on those types, a capacity vector, and a stable
matching.  This module records those source objects explicitly and converts a
source stable matching into the selected-cutoff datum used by the analytic
Theorem 2 proof.  A source size `C + 1` is represented by `Fin (C + 1)`, the
development's nonempty finite-market convention.

This is deliberately a source-facing bridge around the all-real literal
theorem, not another analytic proof.  The bridge retains the arbitrary joint
law of values and rankings, the literal most-preferred-affordable demand rule,
and the cutoff characterization of stability.
-/

open Filter MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

/-- A strict ranking of the `C + 1` canonically indexed colleges. -/
abbrev PG24CanonicalStrictRanking (C : ℕ) :=
  { ranking : Fin (C + 1) → ℕ // Function.Injective ranking }

/-- The source paper's basic student type: a true value and a strict ranking. -/
abbrev PG24CanonicalStudentType (C : ℕ) :=
  ℝ × PG24CanonicalStrictRanking C

/-- The literal source demand rule at a vector of college cutoffs. -/
noncomputable def PG24CanonicalDemandAt
    (C : ℕ) (P : Fin (C + 1) → ℝ)
    (outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ)) :
    Option (Fin (C + 1)) :=
  theorem4DemandFromPreferences
    (fun outcome college => outcome.1.2.1 college)
    id
    (fun _ outcome college => outcome.1.1 + outcome.2 college)
    P outcome

/--
At a literal source cutoff, a college is selected precisely when it is
affordable and has the best strict student rank among affordable colleges.
-/
theorem pg24CanonicalDemandAt_eq_some_iff
    {C : ℕ} (P : Fin (C + 1) → ℝ)
    (outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ))
    (college : Fin (C + 1)) :
    PG24CanonicalDemandAt C P outcome = some college ↔
      P college < outcome.1.1 + outcome.2 college ∧
        ∀ other : Fin (C + 1),
          P other < outcome.1.1 + outcome.2 other →
            outcome.1.2.1 college ≤ outcome.1.2.1 other := by
  classical
  constructor
  · intro hdemand
    change theorem4DemandFromPreferences
      (fun outcome college => outcome.1.2.1 college) id
      (fun _ outcome college => outcome.1.1 + outcome.2 college) P outcome = some college at hdemand
    exact theorem4DemandFromPreferences_some_is_mostPreferredAffordable
      (fun outcome college => outcome.1.2.1 college) id
      (fun _ outcome college => outcome.1.1 + outcome.2 college) P outcome hdemand
  · rintro ⟨hcollege, hbest⟩
    rw [PG24CanonicalDemandAt, theorem4DemandFromPreferences,
      List.argmin_eq_some_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa [theorem4AffordableColleges] using hcollege
    · intro other hother
      exact hbest other (by simpa [theorem4AffordableColleges] using hother)
    · intro other hother hrank
      have hother_affordable :
          P other < outcome.1.1 + outcome.2 other := by
        simpa [theorem4AffordableColleges] using hother
      have hbest_other := hbest other hother_affordable
      have hrank_eq : outcome.1.2.1 college = outcome.1.2.1 other :=
        Nat.le_antisymm hbest_other hrank
      have hcollege_eq_other : college = other := outcome.1.2.2 hrank_eq
      subst other
      exact le_rfl

/-- Each singleton event of the literal source demand rule is measurable. -/
theorem pg24CanonicalDemandAt_singleton_measurable
    {C : ℕ} (P : Fin (C + 1) → ℝ) (college : Fin (C + 1)) :
    MeasurableSet
      {outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) |
        PG24CanonicalDemandAt C P outcome = some college} := by
  have hvalue : Measurable
      (fun outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) =>
        outcome.1.1) :=
    measurable_fst.fst
  have hnoise (other : Fin (C + 1)) : Measurable
      (fun outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) =>
        outcome.2 other) :=
    (measurable_pi_apply other).comp measurable_snd
  have hscore (other : Fin (C + 1)) : Measurable
      (fun outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) =>
        outcome.1.1 + outcome.2 other) :=
    hvalue.add (hnoise other)
  have hranking : Measurable
      (fun outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) =>
        outcome.1.2.1) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have hrank (other : Fin (C + 1)) : Measurable
      (fun outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) =>
        outcome.1.2.1 other) :=
    (measurable_pi_apply other).comp hranking
  have hbest (other : Fin (C + 1)) : MeasurableSet
      {outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) |
        P other < outcome.1.1 + outcome.2 other →
          outcome.1.2.1 college ≤ outcome.1.2.1 other} := by
    have heq :
        {outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) |
          P other < outcome.1.1 + outcome.2 other →
            outcome.1.2.1 college ≤ outcome.1.2.1 other} =
        {outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) |
          outcome.1.1 + outcome.2 other ≤ P other ∨
            outcome.1.2.1 college ≤ outcome.1.2.1 other} := by
      ext outcome
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h
        by_cases haffordable : P other < outcome.1.1 + outcome.2 other
        · exact Or.inr (h haffordable)
        · exact Or.inl (le_of_not_gt haffordable)
      · rintro (hnot_affordable | hrank) haffordable
        · exact False.elim (not_lt_of_ge hnot_affordable haffordable)
        · exact hrank
    rw [heq]
    exact (measurableSet_le (hscore other) measurable_const).union
      (measurableSet_le (hrank college) (hrank other))
  have hset :
      {outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) |
        PG24CanonicalDemandAt C P outcome = some college} =
      {outcome : PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) |
        P college < outcome.1.1 + outcome.2 college ∧
          ∀ other : Fin (C + 1),
            P other < outcome.1.1 + outcome.2 other →
              outcome.1.2.1 college ≤ outcome.1.2.1 other} := by
    ext outcome
    exact pg24CanonicalDemandAt_eq_some_iff P outcome college
  rw [hset]
  refine (measurableSet_lt measurable_const (hscore college)).inter ?_
  convert MeasurableSet.iInter hbest using 1
  ext outcome
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  change (∀ other : Fin (C + 1),
    P other < outcome.1.1 + outcome.2 other →
      outcome.1.2.1 college ≤ outcome.1.2.1 other) ↔ _
  rfl

/--
The paper's raw economy with `C + 1` colleges.  `rho` is an arbitrary joint
law over values and strict rankings whose value marginal is `eta`; capacities
have the fixed total supply and the paper's per-college regularity bound.
-/
structure PG24PaperEconomy
    (C : ℕ) (noiseLaw eta : Measure ℝ) (totalSupply alpha : ℝ) where
  rho : Measure (PG24CanonicalStudentType C)
  rho_isProbability : IsProbabilityMeasure rho
  rho_value_marginal : Measure.map (fun student : PG24CanonicalStudentType C => student.1) rho = eta
  capacity : Fin (C + 1) → ℝ
  totalCapacity_eq : (∑ college : Fin (C + 1), capacity college) = totalSupply
  capacity_regular : capacityRegular capacity alpha (C + 1)

namespace PG24PaperEconomy

/-- The finite preferred-demand object directly induced by a raw paper economy. -/
noncomputable def demand
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (economy : PG24PaperEconomy C noiseLaw eta totalSupply alpha) :
    PG24FinitePreferredDemand
      (PG24CanonicalStudentType C × (Fin (C + 1) → ℝ))
      (Fin (C + 1)) (Fin (C + 1) → ℝ) where
  outcomeLaw := economy.rho.prod (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
  preferenceRank := fun outcome college => outcome.1.2.1 college
  preferenceRank_injective := fun outcome => outcome.1.2.2
  cutoffCoordinates := id
  globalScore := fun _ outcome college => outcome.1.1 + outcome.2 college
  singletonDemandMeasurable := pg24CanonicalDemandAt_singleton_measurable

/-- Build the analytic literal market directly from the paper's raw primitives. -/
noncomputable def literalMarket
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (economy : PG24PaperEconomy C noiseLaw eta totalSupply alpha) :
    PG24LiteralBasicMarket C noiseLaw eta totalSupply alpha
      (PG24CanonicalStudentType C) (Fin (C + 1) → ℝ) where
  studentLaw := economy.rho
  studentLaw_isProbability := economy.rho_isProbability
  value := fun student => student.1
  value_measurable := measurable_fst
  value_marginal := economy.rho_value_marginal
  demand := economy.demand
  studentPreferenceRank := fun student college => student.2.1 college
  studentPreferenceRank_injective := fun student => student.2.2
  demand_preferenceRank_eq_studentPreferenceRank := by
    intro student noise college
    rfl
  demand_outcomeLaw_eq_iid := rfl
  capacity := economy.capacity
  totalCapacity_eq := economy.totalCapacity_eq
  approximateScore := fun outcome college => outcome.1.1 + outcome.2 college
  demand_globalScore_eq_approximateScore := by
    intro P outcome college
    rfl
  basic_score := by
    intro outcome college
    rfl
  capacity_regular := economy.capacity_regular

end PG24PaperEconomy

/--
A paper stable matching, using the source cutoff characterization.  Its demand
rule is literal, its selected cutoff clears the raw economy, and the stored
random matching is that demand rule at the selected cutoff.
-/
structure PG24PaperStableMatching
    (C : ℕ) (noiseLaw eta : Measure ℝ) (totalSupply alpha : ℝ) where
  economy : PG24PaperEconomy C noiseLaw eta totalSupply alpha
  matching :
    PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) → Option (Fin (C + 1))
  selectedCutoff : Fin (C + 1) → ℝ
  matching_eq_demand : matching = PG24CanonicalDemandAt C selectedCutoff
  selectedCutoff_clearing : ∀ college : Fin (C + 1),
    eventMass (economy.rho.prod (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)))
      (fun outcome => PG24CanonicalDemandAt C selectedCutoff outcome = some college) =
        economy.capacity college

/-- Paper stable matchings indexed by their literal number of colleges. -/
abbrev PG24PaperStableMatchingAtCollegeCount
    (N : ℕ) (noiseLaw eta : Measure ℝ) (totalSupply alpha : ℝ) :=
  PG24PaperStableMatching (N - 1) noiseLaw eta totalSupply alpha

/--
One source economy with `C + 1` colleges.  Its student law is the paper's
arbitrary joint law `rho` on values and strict rankings; `value_marginal`
inside `market` fixes its value marginal to `eta`.  The coordinate fields make
the source primitives literal rather than treating an arbitrary Lean carrier as
if it were already the paper's type space.
-/
structure PG24SourceEconomy
    (C : ℕ) (noiseLaw eta : Measure ℝ) (totalSupply alpha : ℝ) where
  market :
    PG24LiteralBasicMarket C noiseLaw eta totalSupply alpha
      (PG24CanonicalStudentType C) (Fin (C + 1) → ℝ)
  value_eq_fst : ∀ student : PG24CanonicalStudentType C,
    market.value student = student.1
  ranking_eq_snd : ∀ (student : PG24CanonicalStudentType C)
    (college : Fin (C + 1)),
    market.studentPreferenceRank student college = student.2.1 college

/--
A source stable matching in a source economy.  The equality to the literal
demand map is the source cutoff characterization: the selected cutoff clears
the market and the matching chooses each student's most-preferred affordable
college.
-/
structure PG24SourceStableMatching
    (C : ℕ) (noiseLaw eta : Measure ℝ) (totalSupply alpha : ℝ) where
  economy : PG24SourceEconomy C noiseLaw eta totalSupply alpha
  matching :
    PG24CanonicalStudentType C × (Fin (C + 1) → ℝ) → Option (Fin (C + 1))
  selectedCutoff : Fin (C + 1) → ℝ
  selectedCutoff_clearing : economy.market.marketClearing selectedCutoff
  matching_eq_demand : matching = economy.market.demand.demandAt selectedCutoff

namespace PG24PaperStableMatching

/--
The raw paper economy and its cutoff-defined stable matching produce the
selected-cutoff source datum required by the analytic theorem.
-/
noncomputable def toSourceStableMatching
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24PaperStableMatching C noiseLaw eta totalSupply alpha) :
    PG24SourceStableMatching C noiseLaw eta totalSupply alpha where
  economy := {
    market := source.economy.literalMarket
    value_eq_fst := fun _ => rfl
    ranking_eq_snd := fun _ _ => rfl }
  matching := source.matching
  selectedCutoff := source.selectedCutoff
  selectedCutoff_clearing := by
    intro college
    simpa only [PG24PaperEconomy.literalMarket, PG24PaperEconomy.demand,
      PG24FinitePreferredDemand.aggregateDemand, PG24FinitePreferredDemand.demandAt,
      PG24CanonicalDemandAt] using source.selectedCutoff_clearing college
  matching_eq_demand := by
    simpa only [PG24PaperEconomy.literalMarket, PG24PaperEconomy.demand,
      PG24FinitePreferredDemand.demandAt, PG24CanonicalDemandAt] using
      source.matching_eq_demand

end PG24PaperStableMatching

/--
Source objects indexed by their literal positive number of colleges.  At a
positive count `N`, the analytic nonempty-market index is `N - 1`, whose
college carrier `Fin ((N - 1) + 1)` has exactly `N` elements.
-/
abbrev PG24SourceStableMatchingAtCollegeCount
    (N : ℕ) (noiseLaw eta : Measure ℝ) (totalSupply alpha : ℝ) :=
  PG24SourceStableMatching (N - 1) noiseLaw eta totalSupply alpha

/-- The nonempty-index convention preserves a positive source college count. -/
theorem PG24SourceStableMatchingAtCollegeCount.card_eq
    (N : ℕ) (hN : 0 < N) :
    Fintype.card (Fin ((N - 1) + 1)) = N := by
  simp only [Fintype.card_fin]
  omega

/--
The selected-cutoff form consumed by the analytic result.  It is obtained from
a source stable matching, rather than being an additional source assumption.
-/
structure PG24CanonicalSourceStableCutoff
    (C : ℕ) (noiseLaw eta : Measure ℝ) (totalSupply alpha : ℝ) where
  market :
    PG24LiteralBasicMarket C noiseLaw eta totalSupply alpha
      (PG24CanonicalStudentType C) (Fin (C + 1) → ℝ)
  value_eq_fst : ∀ student : PG24CanonicalStudentType C,
    market.value student = student.1
  ranking_eq_snd : ∀ (student : PG24CanonicalStudentType C)
    (college : Fin (C + 1)),
    market.studentPreferenceRank student college = student.2.1 college
  selectedCutoff : Fin (C + 1) → ℝ
  selectedCutoff_clearing : market.marketClearing selectedCutoff

namespace PG24CanonicalSourceStableCutoff

/-- The source `p_mu(v)` for the stable matching represented by this cutoff. -/
noncomputable def matchProbability
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (data : PG24CanonicalSourceStableCutoff C noiseLaw eta totalSupply alpha)
    (value : ℝ) : ℝ :=
  cutoffAffordanceProbability
    (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
    (Finset.univ : Finset (Fin (C + 1))) value
    (data.market.demand.cutoffCoordinates data.selectedCutoff)

/-- The canonical value coordinate has the fixed source value distribution. -/
theorem value_marginal
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (data : PG24CanonicalSourceStableCutoff C noiseLaw eta totalSupply alpha) :
    Measure.map (fun student : PG24CanonicalStudentType C => student.1)
      data.market.studentLaw = eta := by
  have hvalue : data.market.value = fun student : PG24CanonicalStudentType C => student.1 :=
    funext data.value_eq_fst
  simpa only [hvalue] using data.market.value_marginal

/-- The cutoff stored in a canonical source datum realizes its selected stable matching. -/
theorem selectedMatching_isStable
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (data : PG24CanonicalSourceStableCutoff C noiseLaw eta totalSupply alpha) :
    data.market.isStable (data.market.demand.demandAt data.selectedCutoff) :=
  ⟨data.selectedCutoff, data.selectedCutoff_clearing, rfl⟩

set_option maxHeartbeats 800000 in
-- The inherited literal all-real theorem expands several product-measure terms.
/--
The canonical-family form of Theorem 2.  The threshold is shared by every
canonical economy and every selected stable matching at a fixed market size.
This result alone does not establish coverage of every paper matching in
`M(D,C)`.
-/
theorem theorem2_amplification_allCanonicalSourceStableCutoffs
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    {totalSupply alpha : ℝ}
    (hregular : PG24HolderIntervalRegular eta)
    (_hconnected : IsPreconnected eta.support)
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (htotalSupply_pos : 0 < totalSupply)
    (htotalSupply_lt_one : totalSupply < 1)
    (halpha_pos : 0 < alpha) :
    ∀ target epsilon : ℝ, 0 < epsilon →
      ∀ᶠ C : ℕ in atTop,
        ∀ data : PG24CanonicalSourceStableCutoff C noiseLaw eta totalSupply alpha,
          |data.matchProbability target - totalSupply| < epsilon := by
  have hbound :=
    PG24LiteralBasicTwoScaleInstance.theorem2_eventually_allRealTargetAbsBound_uniform_of_holder_longTailed
      (StudentTypeSeq := PG24CanonicalStudentType)
      (Admissible := fun C : ℕ =>
        PG24CanonicalSourceStableCutoff C noiseLaw eta totalSupply alpha)
      (CutoffSeq := fun C : ℕ => Fin (C + 1) → ℝ)
      (fun C data =>
        (data.market).basicInstanceAt data.selectedCutoff
          data.selectedCutoff_clearing)
      hregular hlong htotalSupply_pos htotalSupply_lt_one halpha_pos.le
  intro target epsilon hepsilon
  filter_upwards [hbound target epsilon hepsilon] with C hC data
  simpa only [matchProbability,
    PG24LiteralBasicMarket.basicInstanceAt_selectedCutoffVector] using hC data

end PG24CanonicalSourceStableCutoff

namespace PG24SourceEconomy

/-- A source economy's value coordinate has the paper's fixed marginal `eta`. -/
theorem value_marginal
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (economy : PG24SourceEconomy C noiseLaw eta totalSupply alpha) :
    Measure.map (fun student : PG24CanonicalStudentType C => student.1)
      economy.market.studentLaw = eta := by
  have hvalue : economy.market.value = fun student : PG24CanonicalStudentType C => student.1 :=
    funext economy.value_eq_fst
  simpa only [hvalue] using economy.market.value_marginal

end PG24SourceEconomy

namespace PG24SourceStableMatching

/-- The paper's cutoff characterization gives source stability of this matching. -/
theorem isStable
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24SourceStableMatching C noiseLaw eta totalSupply alpha) :
    source.economy.market.isStable source.matching := by
  exact ⟨source.selectedCutoff, source.selectedCutoff_clearing,
    source.matching_eq_demand⟩

/-- Convert a source economy and stable matching into the analytic cutoff datum. -/
noncomputable def toCanonicalSourceStableCutoff
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24SourceStableMatching C noiseLaw eta totalSupply alpha) :
    PG24CanonicalSourceStableCutoff C noiseLaw eta totalSupply alpha where
  market := source.economy.market
  value_eq_fst := source.economy.value_eq_fst
  ranking_eq_snd := source.economy.ranking_eq_snd
  selectedCutoff := source.selectedCutoff
  selectedCutoff_clearing := source.selectedCutoff_clearing

/-- The source matching probability is the probability of affordability at its clearing cutoff. -/
noncomputable def matchProbability
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24SourceStableMatching C noiseLaw eta totalSupply alpha)
    (value : ℝ) : ℝ :=
  cutoffAffordanceProbability
    (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
    (Finset.univ : Finset (Fin (C + 1))) value
    (source.economy.market.demand.cutoffCoordinates source.selectedCutoff)

/-- Conversion preserves the source probability `p_mu(v)` definitionally. -/
theorem matchProbability_eq_canonical
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24SourceStableMatching C noiseLaw eta totalSupply alpha)
    (value : ℝ) :
    source.matchProbability value =
      source.toCanonicalSourceStableCutoff.matchProbability value :=
  rfl

set_option maxHeartbeats 800000 in
/--
Theorem 2 for every source economy and every source stable matching with
`C + 1` colleges.  The eventual threshold is uniform over the source's
arbitrary joint student law, capacity vector, and selected stable matching.
-/
theorem theorem2_amplification_allSourceStableMatchings
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    {totalSupply alpha : ℝ}
    (hregular : PG24HolderIntervalRegular eta)
    (hconnected : IsPreconnected eta.support)
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (htotalSupply_pos : 0 < totalSupply)
    (htotalSupply_lt_one : totalSupply < 1)
    (halpha_pos : 0 < alpha) :
    ∀ target epsilon : ℝ, 0 < epsilon →
      ∀ᶠ C : ℕ in atTop,
        ∀ source : PG24SourceStableMatching C noiseLaw eta totalSupply alpha,
          |source.matchProbability target - totalSupply| < epsilon := by
  have hcanonical :=
    PG24CanonicalSourceStableCutoff.theorem2_amplification_allCanonicalSourceStableCutoffs
      noiseLaw eta hregular hconnected hlong htotalSupply_pos htotalSupply_lt_one halpha_pos
  intro target epsilon hepsilon
  filter_upwards [hcanonical target epsilon hepsilon] with C hC source
  simpa only [matchProbability_eq_canonical] using
    hC source.toCanonicalSourceStableCutoff

set_option maxHeartbeats 800000 in
/--
Theorem 2 in the paper's college-count indexing.  For an eventual positive
source count `N`, its source economy is represented on `Fin ((N - 1) + 1)`;
the preceding cardinality theorem proves that this carrier has exactly `N`
colleges.  Thus the analytic nonempty-market index is only a cofinal reindexing
of the source's market-size parameter.
-/
theorem theorem2_amplification_allSourceStableMatchings_byCollegeCount
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    {totalSupply alpha : ℝ}
    (hregular : PG24HolderIntervalRegular eta)
    (hconnected : IsPreconnected eta.support)
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (htotalSupply_pos : 0 < totalSupply)
    (htotalSupply_lt_one : totalSupply < 1)
    (halpha_pos : 0 < alpha) :
    ∀ target epsilon : ℝ, 0 < epsilon →
      ∀ᶠ N : ℕ in atTop,
        ∀ source : PG24SourceStableMatchingAtCollegeCount N noiseLaw eta totalSupply alpha,
          |source.matchProbability target - totalSupply| < epsilon := by
  intro target epsilon hepsilon
  rcases Filter.eventually_atTop.1
      (theorem2_amplification_allSourceStableMatchings noiseLaw eta
        hregular hconnected hlong htotalSupply_pos htotalSupply_lt_one halpha_pos
        target epsilon hepsilon) with ⟨threshold, hthreshold⟩
  refine Filter.eventually_atTop.2 ⟨threshold + 1, ?_⟩
  intro N hN source
  have hindex : threshold ≤ N - 1 := by
    omega
  exact hthreshold (N - 1) hindex source

end PG24SourceStableMatching

namespace PG24PaperStableMatching

/-- The paper's `p_mu(v)`: affordance probability at a stable matching's cutoff. -/
noncomputable def pMu
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24PaperStableMatching C noiseLaw eta totalSupply alpha)
    (value : ℝ) : ℝ :=
  cutoffAffordanceProbability
    (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
    (Finset.univ : Finset (Fin (C + 1))) value source.selectedCutoff

/-- Probability that one source student type is matched under the random matching. -/
noncomputable def matchingProbability
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24PaperStableMatching C noiseLaw eta totalSupply alpha)
    (ranking : PG24CanonicalStrictRanking C) (value : ℝ) : ℝ :=
  eventMass (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
    (fun noise => source.matching ((value, ranking), noise) ≠ none)

/-- A source matching is nonempty exactly when the student can afford a college. -/
theorem matching_some_iff_affordable
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24PaperStableMatching C noiseLaw eta totalSupply alpha)
    (ranking : PG24CanonicalStrictRanking C) (value : ℝ)
    (noise : Fin (C + 1) → ℝ) :
    source.matching ((value, ranking), noise) ≠ none ↔
      cutoffCrossedOn (Finset.univ : Finset (Fin (C + 1)))
        (noisyScore value noise) source.selectedCutoff := by
  rw [source.matching_eq_demand]
  have hnone :
      PG24CanonicalDemandAt C source.selectedCutoff ((value, ranking), noise) = none ↔
        ¬ cutoffCrossed (noisyScore value noise) source.selectedCutoff := by
    simpa [PG24CanonicalDemandAt, noisyScore] using
      (theorem4DemandFromPreferences_none_iff_no_cutoffCrossed
        (fun outcome college => outcome.1.2.1 college) id
        (fun _ outcome college => outcome.1.1 + outcome.2 college)
        source.selectedCutoff ((value, ranking), noise))
  rw [cutoffCrossedOn_univ_iff_cutoffCrossed]
  constructor
  · intro h
    by_contra hcross
    exact h (hnone.mpr hcross)
  · intro h hnone'
    exact (hnone.mp hnone') h

/-- The individual matching probability is independent of the strict ranking. -/
theorem matchingProbability_eq_pMu
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24PaperStableMatching C noiseLaw eta totalSupply alpha)
    (ranking : PG24CanonicalStrictRanking C) (value : ℝ) :
    source.matchingProbability ranking value = source.pMu value := by
  unfold matchingProbability pMu cutoffAffordanceProbability
  change
    (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)).real
      {noise | source.matching ((value, ranking), noise) ≠ none} =
    (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)).real
      {noise | cutoffCrossedOn (Finset.univ : Finset (Fin (C + 1)))
        (noisyScore value noise) source.selectedCutoff}
  congr 1
  ext noise
  exact source.matching_some_iff_affordable ranking value noise

/--
The raw paper source bridge preserves the cutoff-affordance expression for
the matching probability `p_mu(v)`.
-/
theorem matchProbability_eq_source
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24PaperStableMatching C noiseLaw eta totalSupply alpha)
    (value : ℝ) :
    source.toSourceStableMatching.matchProbability value =
      source.toSourceStableMatching.toCanonicalSourceStableCutoff.matchProbability value :=
  PG24SourceStableMatching.matchProbability_eq_canonical
    source.toSourceStableMatching value

/-- The raw paper definition of `p_mu` agrees with the analytic source datum. -/
theorem pMu_eq_sourceMatchProbability
    {C : ℕ} {noiseLaw eta : Measure ℝ} {totalSupply alpha : ℝ}
    (source : PG24PaperStableMatching C noiseLaw eta totalSupply alpha)
    (value : ℝ) :
    source.pMu value = source.toSourceStableMatching.matchProbability value :=
  rfl

set_option maxHeartbeats 800000 in
/--
Theorem 2 for every raw paper economy and every cutoff-defined stable matching
with `C + 1` colleges.  This is the explicit source-to-analytic bridge: no
literal market, demand object, or cutoff-coordinate map is assumed as an
input beyond the paper primitives.
-/
theorem theorem2_amplification_allPaperStableMatchings
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    {totalSupply alpha : ℝ}
    (hregular : PG24HolderIntervalRegular eta)
    (hconnected : IsPreconnected eta.support)
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (htotalSupply_pos : 0 < totalSupply)
    (htotalSupply_lt_one : totalSupply < 1)
    (halpha_pos : 0 < alpha) :
    ∀ target epsilon : ℝ, 0 < epsilon →
      ∀ᶠ C : ℕ in atTop,
        ∀ source : PG24PaperStableMatching C noiseLaw eta totalSupply alpha,
          |source.pMu target - totalSupply| < epsilon := by
  have hsource :=
    PG24SourceStableMatching.theorem2_amplification_allSourceStableMatchings
      noiseLaw eta hregular hconnected hlong htotalSupply_pos htotalSupply_lt_one halpha_pos
  intro target epsilon hepsilon
  filter_upwards [hsource target epsilon hepsilon] with C hC source
  simpa only [pMu_eq_sourceMatchProbability] using hC source.toSourceStableMatching

set_option maxHeartbeats 800000 in
/--
The raw-paper result in the source's own positive college-count indexing.  The
`N - 1` analytic index is cofinal, and its carrier has cardinality `N` by
`PG24SourceStableMatchingAtCollegeCount.card_eq`.
-/
theorem theorem2_amplification_allPaperStableMatchings_byCollegeCount
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    {totalSupply alpha : ℝ}
    (hregular : PG24HolderIntervalRegular eta)
    (hconnected : IsPreconnected eta.support)
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (htotalSupply_pos : 0 < totalSupply)
    (htotalSupply_lt_one : totalSupply < 1)
    (halpha_pos : 0 < alpha) :
    ∀ target epsilon : ℝ, 0 < epsilon →
      ∀ᶠ N : ℕ in atTop,
        ∀ source : PG24PaperStableMatchingAtCollegeCount N noiseLaw eta totalSupply alpha,
          |source.pMu target - totalSupply| < epsilon := by
  intro target epsilon hepsilon
  rcases Filter.eventually_atTop.1
      (theorem2_amplification_allPaperStableMatchings noiseLaw eta
        hregular hconnected hlong htotalSupply_pos htotalSupply_lt_one halpha_pos
        target epsilon hepsilon) with ⟨threshold, hthreshold⟩
  refine Filter.eventually_atTop.2 ⟨threshold + 1, ?_⟩
  intro N hN source
  have hindex : threshold ≤ N - 1 := by
    omega
  exact hthreshold (N - 1) hindex source

end PG24PaperStableMatching

end

end PG24NoisyMatchingMarkets

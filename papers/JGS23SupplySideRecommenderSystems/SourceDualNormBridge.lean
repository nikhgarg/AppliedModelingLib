import JGS23SupplySideRecommenderSystems.FiniteDimensionalSourceNorm

/-!+# The source restricted dual score and normalized aggregate

The paper defines its dual score by maximization over nonnegative unit-norm
content. Compact norm sublevels attain that score. This module binds the
paper's user normalization and aggregate Z to that exact maximization domain,
then applies the existing normalized-population threshold arguments.
-/

namespace JGS23SupplySideRecommenderSystems

/-- The source's restricted dual: maximum score on nonnegative unit-norm content. -/
noncomputable def sourceDualScore {D : ℕ} (ν : SourceNorm D) (u : Content D) : ℝ :=
  sSup ((score u) '' {p : Content D | NonnegativeContent p ∧ ν.norm p = 1})

/-- Source nonnegative, nonzero users have a positive attained restricted dual score. -/
theorem sourceDualScore_attained
    {D : ℕ} (ν : SourceNorm D) {u : Content D}
    (hu : NonnegativeContent u) (hu_nonzero : NonzeroContent u)
    (hcompact : SourceNormCompactSublevels ν) :
    0 < sourceDualScore ν u ∧
      ∃ p : Content D, NonnegativeContent p ∧ ν.norm p = 1 ∧
        score u p = sourceDualScore ν u ∧
        ∀ q : Content D, NonnegativeContent q → ν.norm q ≤ 1 →
          score u q ≤ sourceDualScore ν u := by
  obtain ⟨p, hp, hpnorm, hpscore, hpmax⟩ :=
    exists_nonnegative_unit_score_maximizer_of_compactSublevels ν hu hu_nonzero hcompact
  have hbounded : BddAbove ((score u) '' {q : Content D | NonnegativeContent q ∧ ν.norm q = 1}) := by
    refine ⟨score u p, ?_⟩
    rintro value ⟨q, ⟨hq, hqnorm⟩, rfl⟩
    exact hpmax q hq hqnorm.le
  have heq : sourceDualScore ν u = score u p := by
    apply le_antisymm
    · apply csSup_le (s := (score u) '' {q : Content D | NonnegativeContent q ∧ ν.norm q = 1})
        ⟨score u p, ⟨p, ⟨hp, hpnorm⟩, rfl⟩⟩
      rintro value ⟨q, ⟨hq, hqnorm⟩, rfl⟩
      exact hpmax q hq hqnorm.le
    · exact le_csSup hbounded ⟨p, ⟨hp, hpnorm⟩, rfl⟩
  rw [heq]
  exact ⟨hpscore, p, hp, hpnorm, rfl, hpmax⟩

/-- Each source user divided by its own restricted dual score. -/
noncomputable def sourceDualNormalizedUsers
    {D N : ℕ} (ν : SourceNorm D) (users : Fin N → Content D) : Fin N → Content D :=
  fun i => scaleContent (sourceDualScore ν (users i))⁻¹ (users i)

/-- The source Z: restricted dual score of the aggregate dual-normalized users. -/
noncomputable def sourceNormalizedDualZ
    {D N : ℕ} (ν : SourceNorm D) (users : Fin N → Content D) : ℝ :=
  sourceDualScore ν (aggregateUsersContent (sourceDualNormalizedUsers ν users))

/-- The source normalization supplies nonnegative nonzero users and actual score-one witnesses. -/
theorem sourceDualNormalizedUsers_properties
    {D N : ℕ} (ν : SourceNorm D) (users : Fin N → Content D)
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hcompact : SourceNormCompactSublevels ν) :
    (∀ i, NonnegativeContent (sourceDualNormalizedUsers ν users i)) ∧
    (∀ i, NonzeroContent (sourceDualNormalizedUsers ν users i)) ∧
    (∀ i, ∃ p : Content D, NonnegativeContent p ∧ ν.norm p = 1 ∧
      score (sourceDualNormalizedUsers ν users i) p = 1) ∧
    ∀ i, ∀ q : Content D, NonnegativeContent q → ν.norm q ≤ 1 →
      score (sourceDualNormalizedUsers ν users i) q ≤ 1 := by
  have hdual := fun i => sourceDualScore_attained ν (husers i) (husers_nonzero i) hcompact
  have hnonnegative : ∀ i, NonnegativeContent (sourceDualNormalizedUsers ν users i) := by
    intro i
    exact scaleContent_nonnegative (inv_nonneg.mpr (hdual i).1.le) (husers i)
  have hwitness : ∀ i, ∃ p : Content D, NonnegativeContent p ∧ ν.norm p = 1 ∧
      score (sourceDualNormalizedUsers ν users i) p = 1 := by
    intro i
    obtain ⟨p, hp, hpnorm, hpscore, _⟩ := (hdual i).2
    refine ⟨p, hp, hpnorm, ?_⟩
    change score (scaleContent (sourceDualScore ν (users i))⁻¹ (users i)) p = 1
    rw [score_scaleUser, hpscore, inv_mul_cancel₀ (hdual i).1.ne']
  have hnonzero : ∀ i, NonzeroContent (sourceDualNormalizedUsers ν users i) := by
    intro i
    obtain ⟨p, _, _, hscore⟩ := hwitness i
    by_contra hnot
    have hzero := content_eq_zero_of_not_nonzeroContent hnot
    rw [hzero, score_zero_left] at hscore
    exact zero_ne_one hscore
  refine ⟨hnonnegative, hnonzero, hwitness, ?_⟩
  intro i q hq hqnorm
  obtain ⟨p, _, _, _, hpmax⟩ := (hdual i).2
  change score (scaleContent (sourceDualScore ν (users i))⁻¹ (users i)) q ≤ 1
  rw [score_scaleUser]
  calc
    (sourceDualScore ν (users i))⁻¹ * score (users i) q ≤
        (sourceDualScore ν (users i))⁻¹ * sourceDualScore ν (users i) :=
      mul_le_mul_of_nonneg_left (hpmax q hq hqnorm) (inv_nonneg.mpr (hdual i).1.le)
    _ = 1 := inv_mul_cancel₀ (hdual i).1.ne'

/-- The actual source aggregate dual lies in [1,N] and bounds every feasible aggregate score. -/
theorem sourceNormalizedDualZ_properties
    {D N : ℕ} [Nonempty (Fin N)] (ν : SourceNorm D) (users : Fin N → Content D)
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hcompact : SourceNormCompactSublevels ν) :
    1 ≤ sourceNormalizedDualZ ν users ∧ sourceNormalizedDualZ ν users ≤ (N : ℝ) ∧
      ∀ q : Content D, NonnegativeContent q → ν.norm q ≤ 1 →
        (∑ i : Fin N, score (sourceDualNormalizedUsers ν users i) q) ≤
          sourceNormalizedDualZ ν users := by
  classical
  obtain ⟨hnonnegative, hnonzero, hwitness, hscorebound⟩ :=
    sourceDualNormalizedUsers_properties ν users husers husers_nonzero hcompact
  have haggregate_nonnegative := aggregateUsersContent_nonnegative hnonnegative
  have haggregate_nonzero : NonzeroContent (aggregateUsersContent (sourceDualNormalizedUsers ν users)) :=
    nonzeroContent_of_positive_score (score_aggregateUsersContent_pos hnonnegative hnonzero)
  obtain ⟨_, p, hp, hpnorm, hpscore, hpmax⟩ :=
    sourceDualScore_attained ν haggregate_nonnegative haggregate_nonzero hcompact
  have hbound : ∀ q : Content D, NonnegativeContent q → ν.norm q ≤ 1 →
      (∑ i : Fin N, score (sourceDualNormalizedUsers ν users i) q) ≤
        sourceNormalizedDualZ ν users := by
    intro q hq hqnorm
    rw [← score_aggregateUsersContent_eq_sum_scores]
    exact hpmax q hq hqnorm
  refine ⟨?_, ?_, hbound⟩
  · let i0 : Fin N := Classical.choice (inferInstance : Nonempty (Fin N))
    obtain ⟨q, hq, hqnorm, hqscore⟩ := hwitness i0
    calc
      1 = score (sourceDualNormalizedUsers ν users i0) q := hqscore.symm
      _ ≤ ∑ i : Fin N, score (sourceDualNormalizedUsers ν users i) q :=
        Finset.single_le_sum (fun i _ => score_nonneg_of_nonnegative (hnonnegative i) hq)
          (Finset.mem_univ i0)
      _ ≤ sourceNormalizedDualZ ν users := hbound q hq hqnorm.le
  · change sourceDualScore ν (aggregateUsersContent (sourceDualNormalizedUsers ν users)) ≤ (N : ℝ)
    rw [← hpscore, score_aggregateUsersContent_eq_sum_scores]
    calc
      (∑ i : Fin N, score (sourceDualNormalizedUsers ν users i) p) ≤
          ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hscorebound i p hp hpnorm.le)
      _ = (N : ℝ) := by simp

/-- Dual-score normalization preserves the actual source symmetric Nash predicate. -/
theorem sourceSymmetricMixedNash_dualNormalizedUsers_iff
    {D N P : ℕ} (ν : SourceNorm D) (users : Fin N → Content D)
    {cost : Content D → ℝ} {μ : MixedContentStrategy D}
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hcompact : SourceNormCompactSublevels ν) :
    SourceSymmetricMixedNash (P := P) (sourceDualNormalizedUsers ν users) cost μ ↔
      SourceSymmetricMixedNash (P := P) users cost μ := by
  exact sourceSymmetricMixedNash_scaleUsers_pos_iff users
    (fun i => inv_pos.mpr (sourceDualScore_attained ν (husers i) (husers_nonzero i) hcompact).1)

/-- The source logarithmic upper bound, read as infinity at its zero-denominator endpoint. -/
noncomputable def sourceDualBetaUpperBound (N : ℕ) (Z : ℝ) : WithTop ℝ :=
  if Z = (N : ℝ) then ⊤ else
    (Real.log (N : ℝ) / (Real.log (N : ℝ) - Real.log Z) : ℝ)

/-- The actual source dual Z rules out singleton equilibria above its finite logarithmic bound. -/
theorem source_no_singleGenre_equilibrium_of_dual_log_bound
    {D N P : ℕ} [Nonempty (Fin N)] [Nonempty (Fin P)] [Nontrivial (Fin P)]
    (ν : SourceNorm D) (users : Fin N → Content D) {β : ℝ}
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hperturb : SourceNormPerturbationContinuous ν)
    (hcompact : SourceNormCompactSublevels ν) (hcontinuous : Continuous ν.norm)
    (hZ_lt_card : sourceNormalizedDualZ ν users < (N : ℝ))
    (hβ_bound : Real.log (N : ℝ) /
      (Real.log (N : ℝ) - Real.log (sourceNormalizedDualZ ν users)) < β) :
    ¬ ∃ (μ : MixedContentStrategy D) (genre : Content D),
      SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ ∧
      SourceNonzeroSupportGenres ν μ = ({genre} : Set (Content D)) := by
  classical
  let Z := sourceNormalizedDualZ ν users
  obtain ⟨hZ_one_le, _, haggregate⟩ :=
    sourceNormalizedDualZ_properties ν users husers husers_nonzero hcompact
  have hN_real : 1 < (N : ℝ) := hZ_one_le.trans_lt hZ_lt_card
  have hN_nat : 1 < N := by exact_mod_cast hN_real
  letI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (Nat.succ_le_iff.mpr hN_nat)
  obtain ⟨hnonnegative, hnonzero, hwitness, _⟩ :=
    sourceDualNormalizedUsers_properties ν users husers husers_nonzero hcompact
  rintro ⟨μ, genre, hnash, hgenres⟩
  have hnormalized_nash : SourceSymmetricMixedNash (P := P)
      (sourceDualNormalizedUsers ν users) (normRpowCost ν β) μ :=
    (sourceSymmetricMixedNash_dualNormalizedUsers_iff ν users
      husers husers_nonzero hcompact).mpr hnash
  by_cases hZone : Z = 1
  · have hβ_gt : 1 < β := by
      have hlogN : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN_real).ne'
      change Real.log (N : ℝ) / (Real.log (N : ℝ) - Real.log Z) < β at hβ_bound
      simpa [hZone, hlogN] using hβ_bound
    have haggregate_one : ∀ p : Content D, NonnegativeContent p → ν.norm p ≤ 1 →
        (∑ i : Fin N, score (sourceDualNormalizedUsers ν users i) p) ≤ 1 := by
      simpa only [← hZone] using haggregate
    exact (not_exists_sourceSymmetricMixedNash_singleton_nonzeroSupportGenre_of_Z_eq_one
      (P := P) ν hnonnegative hnonzero hperturb hcompact hcontinuous
      haggregate_one hwitness hβ_gt) ⟨μ, genre, hnormalized_nash, hgenres⟩
  · exact (not_exists_sourceSymmetricMixedNash_singleton_nonzeroSupportGenre_of_lt_general_threshold
      (P := P) ν hnonnegative hnonzero hperturb hcompact hcontinuous
      haggregate hwitness (lt_of_le_of_ne hZ_one_le (Ne.symm hZone)) hZ_lt_card hβ_bound)
      ⟨μ, genre, hnormalized_nash, hgenres⟩

/--
Corollary `beta` with the actual source dual normalization and aggregate Z.
The finite logarithmic bound follows from the existing strict product-gap
argument; at Z=N its upper-bound value is top, without asserting unboundedness
of the exponent set.
-/
theorem source_betaStar_le_dualThreshold
    {D N : ℕ} [Nonempty (Fin N)] (ν : SourceNorm D) (users : Fin N → Content D)
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hperturb : SourceNormPerturbationContinuous ν)
    (hcompact : SourceNormCompactSublevels ν) (hcontinuous : Continuous ν.norm) :
    sSup ((fun β : ℝ => (β : WithTop ℝ)) ''
      {β : ℝ | 1 ≤ β ∧ SingleGenreProductSupCondition
        {y : Fin N → ℝ | InPoweredUnitImage users
          (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y}}) ≤
      sourceDualBetaUpperBound N (sourceNormalizedDualZ ν users) := by
  classical
  let Z := sourceNormalizedDualZ ν users
  by_cases hZeq : Z = (N : ℝ)
  · change _ ≤ sourceDualBetaUpperBound N Z
    simp only [sourceDualBetaUpperBound, hZeq, ↓reduceIte]
    exact le_top
  obtain ⟨hZ_one_le, hZ_le_card, haggregate⟩ :=
    sourceNormalizedDualZ_properties ν users husers husers_nonzero hcompact
  have hZ_lt_card : Z < (N : ℝ) := lt_of_le_of_ne hZ_le_card hZeq
  have hN_real : 1 < (N : ℝ) := hZ_one_le.trans_lt hZ_lt_card
  let threshold : ℝ := Real.log (N : ℝ) / (Real.log (N : ℝ) - Real.log Z)
  have hthreshold_pos : 0 < threshold := by
    apply div_pos (Real.log_pos hN_real)
    exact sub_pos.mpr (Real.log_lt_log (zero_lt_one.trans_le hZ_one_le) hZ_lt_card)
  let S : Set ℝ := {β : ℝ | 1 ≤ β ∧ SingleGenreProductSupCondition
    {y : Fin N → ℝ | InPoweredUnitImage users
      (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y}}
  have hupper : ∀ β ∈ S, β ≤ threshold := by
    rintro β ⟨hβ_one, hproduct⟩
    by_contra hnot
    have hβ_bound : threshold < β := lt_of_not_ge hnot
    obtain ⟨μ, genre, hnash, hgenres⟩ :=
      (exists_sourceSymmetricMixedNash_singleton_nonzeroSupportGenre_iff_productSupCondition_of_compactSublevels
        (P := 2) ν (zero_lt_one.trans_le hβ_one) husers husers_nonzero
        hperturb hcompact hcontinuous).mpr hproduct
    exact (source_no_singleGenre_equilibrium_of_dual_log_bound (P := 2) ν users
      husers husers_nonzero hperturb hcompact hcontinuous hZ_lt_card hβ_bound)
      ⟨μ, genre, hnash, hgenres⟩
  change sSup ((fun β : ℝ => (β : WithTop ℝ)) '' S) ≤ sourceDualBetaUpperBound N Z
  simp only [sourceDualBetaUpperBound, hZeq, ↓reduceIte]
  change sSup ((fun β : ℝ => (β : WithTop ℝ)) '' S) ≤ (threshold : WithTop ℝ)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Set.image_empty, WithTop.sSup_eq (by simp) (by simp)]
    simpa only [Set.preimage_empty, Real.sSup_empty] using
      WithTop.coe_le_coe.mpr hthreshold_pos.le
  · have hbounded : BddAbove S := ⟨threshold, fun β hβ => hupper β hβ⟩
    rw [← WithTop.coe_sSup' hbounded]
    exact WithTop.coe_le_coe.mpr (csSup_le hS fun β hβ => hupper β hβ)

/-- An ordinary finite-dimensional mathematical norm supplies every norm property in the dual bound. -/
theorem source_betaStar_le_dualThreshold_of_finiteDimensionalNorm
    {D N : ℕ} [Nonempty (Fin N)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) (users : Fin N → Content D)
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i)) :
    sSup ((fun β : ℝ => (β : WithTop ℝ)) ''
      {β : ℝ | 1 ≤ β ∧ SingleGenreProductSupCondition
        {y : Fin N → ℝ | InPoweredUnitImage users
          (fun p => NonnegativeContent p ∧ (SourceNorm.ofFiniteDimensionalNorm coordinates).norm p ≤ 1) β y}}) ≤
      sourceDualBetaUpperBound N (sourceNormalizedDualZ (SourceNorm.ofFiniteDimensionalNorm coordinates) users) := by
  exact source_betaStar_le_dualThreshold (SourceNorm.ofFiniteDimensionalNorm coordinates)
    users husers husers_nonzero
    (SourceNorm.ofFiniteDimensionalNorm_perturbationContinuous coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_compactSublevels coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates)

end JGS23SupplySideRecommenderSystems

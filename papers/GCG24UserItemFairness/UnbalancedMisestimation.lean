import GCG24UserItemFairness.Misestimation

/-!
# Misestimation with arbitrary realized cold-start type counts

The correctly estimated groups give each true type a positive population
share.  At maximal item fairness, the two extreme items then force positive
recommendation probability on each type's favorite item.  This supplies a
uniform true-utility benchmark without requiring the cold-start sample to
contain exactly equal numbers of the two true types.
-/

open scoped BigOperators
open AppliedModelingLib

namespace GCG24UserItemFairness

namespace RecommendationModel.UserTypeAssignment

/-- Inclusion of finite type fibers preserves their population proportions. -/
theorem typeWeight_le_of_fiber_inclusion {m K L : ℕ}
    (τ : RecommendationModel.UserTypeAssignment m K)
    (σ : RecommendationModel.UserTypeAssignment m L)
    (k : UserType K) (l : UserType L)
    (h : ∀ u, τ.toType u = k → σ.toType u = l) :
    τ.typeWeight k ≤ σ.typeWeight l := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  exact_mod_cast Finset.card_le_card (show
      (Finset.univ.filter fun u => τ.toType u = k) ⊆
        (Finset.univ.filter fun u => σ.toType u = l) from by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u (Finset.mem_filter.mp hu).2⟩)

end RecommendationModel.UserTypeAssignment

namespace OpposingTypes

/-- An endpoint's item-fairness constraint forces its own type to receive
probability at least half the uniform probability when the opposing endpoint
value is sufficiently small. -/
private theorem endpoint_probability_lower
    {a d q x y : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hy1 : y ≤ 1)
    (hsmall : d ≤ a * q / 2)
    (hitem : q ≤ (a * x + (1 - a) * d * y) / (a + (1 - a) * d)) :
    q / 2 ≤ x := by
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hden : 0 < a + (1 - a) * d := by positivity
  have hmul := (le_div_iff₀ hden).mp hitem
  have hother : (1 - a) * d * y ≤ d := by
    calc
      (1 - a) * d * y ≤ (1 - a) * d :=
        mul_le_of_le_one_right (by positivity) hy1
      _ ≤ d := mul_le_of_le_one_left hd (by linarith)
  have hden_lower : q * a ≤ q * (a + (1 - a) * d) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) hq
  have hax : a * (q / 2) ≤ a * x := by linarith
  exact le_of_mul_le_mul_left hax ha

/-- The uniform policy attains item fairness `1/n` for any strictly positive
finite weighted model. -/
theorem itemFairness_uniform_eq_inv_card
    {K n : ℕ} [NeZero K] [NeZero n]
    (T : TypeWeightedRecommendationModel K n)
    (hw : T.PositiveWeights) (hv : T.PositiveUtilities) :
    TypeWeightedRecommendationModel.itemFairness T
      TypeWeightedRecommendationModel.uniformTypePolicy = (n : ℝ)⁻¹ := by
  apply finiteMin_eq_of_forall
  intro j
  have hden := TypeWeightedRecommendationModel.itemNormalizer_pos_of_positive T hw hv j
  simp only [TypeWeightedRecommendationModel.normalizedItemUtility, hden.ne.symm, ↓reduceDIte]
  have hraw : TypeWeightedRecommendationModel.rawItemUtility T
      TypeWeightedRecommendationModel.uniformTypePolicy j =
      TypeWeightedRecommendationModel.itemNormalizer T j * (n : ℝ)⁻¹ := by
    simp only [TypeWeightedRecommendationModel.rawItemUtility,
      TypeWeightedRecommendationModel.uniformTypePolicy_apply_toReal,
      TypeWeightedRecommendationModel.itemNormalizer, Finset.sum_mul]
  rw [hraw]
  field_simp

/-- With both true population shares bounded below by `beta`, every reduced
maximal-item-fairness policy gives user fairness at least `1/(2n)`, provided
the least endpoint value is at most `beta/(2n)` and the greatest is one. -/
theorem twoType_typeFairness_lower_of_maximal_itemFairness
    {n : ℕ} [NeZero n] {alpha beta : ℝ} {v : Item n → ℝ}
    (hbeta : 0 < beta) (hleft : beta ≤ alpha) (hright : beta ≤ 1 - alpha)
    (hv : ∀ j, 0 < v j) (hdec : StrictlyDecreasingByIndex v)
    (hfirst : v theorem4FirstItem = 1)
    (hsmall : v theorem4LastItem ≤ beta * (n : ℝ)⁻¹ / 2)
    (ρ : TypePolicy 2 n)
    (hfeas : TypeWeightedRecommendationModel.feasibleAtLevel
      (twoTypeReducedModel alpha v) 1 ρ) :
    (n : ℝ)⁻¹ / 2 ≤
      TypeWeightedRecommendationModel.typeFairness (twoTypeReducedModel alpha v) ρ := by
  have ha : 0 < alpha := lt_of_lt_of_le hbeta hleft
  have ha1 : alpha < 1 := by linarith
  have hw := twoTypeReducedModel_positiveWeights alpha v ha ha1
  have hu := twoTypeReducedModel_positiveUtilities alpha v hv
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hq : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hn).le
  have hopt : (n : ℝ)⁻¹ ≤
      TypeWeightedRecommendationModel.optimalItemFairness (twoTypeReducedModel alpha v) := by
    rw [← itemFairness_uniform_eq_inv_card (twoTypeReducedModel alpha v) hw hu]
    apply le_csSup (TypeWeightedRecommendationModel.attainableItemFairnessSet_bddAbove_of_nonnegative
      _ (fun k => (hw k).le) (fun k j => (hu k j).le))
    exact ⟨_, rfl⟩
  have hitem (j : Item n) : (n : ℝ)⁻¹ ≤
      TypeWeightedRecommendationModel.normalizedItemUtility
        (twoTypeReducedModel alpha v) ρ j := by
    have hf : TypeWeightedRecommendationModel.optimalItemFairness
        (twoTypeReducedModel alpha v) ≤
        TypeWeightedRecommendationModel.itemFairness (twoTypeReducedModel alpha v) ρ := by
      simpa [TypeWeightedRecommendationModel.feasibleAtLevel] using hfeas
    exact hopt.trans (hf.trans (finiteMin_le _ j))
  have hnorm (j : Item n) :
      TypeWeightedRecommendationModel.normalizedItemUtility
        (twoTypeReducedModel alpha v) ρ j =
      (alpha * v j * (ρ 0 j).toReal +
        (1 - alpha) * v (reverseItem j) * (ρ 1 j).toReal) /
      (alpha * v j + (1 - alpha) * v (reverseItem j)) := by
    have hd := (TypeWeightedRecommendationModel.itemNormalizer_pos_of_positive
      (twoTypeReducedModel alpha v) hw hu j).ne.symm
    simp only [TypeWeightedRecommendationModel.normalizedItemUtility, hd, ↓reduceDIte]
    rw [twoTypeReducedModel_rawItemUtility_eq, twoTypeReducedModel_itemNormalizer_eq]
  have hprob0 : (n : ℝ)⁻¹ / 2 ≤ (ρ 0 theorem4FirstItem).toReal := by
    apply endpoint_probability_lower (y := (ρ 1 theorem4FirstItem).toReal)
      ha ha1.le (hv theorem4LastItem).le hq
      (pmf_apply_toReal_le_one _ _)
      (hsmall.trans (by nlinarith))
    have h := hitem theorem4FirstItem
    rw [hnorm] at h
    simpa [hfirst, theorem4LastItem] using h
  have hprob1 : (n : ℝ)⁻¹ / 2 ≤ (ρ 1 theorem4LastItem).toReal := by
    apply endpoint_probability_lower (y := (ρ 0 theorem4LastItem).toReal)
      (by linarith : 0 < 1 - alpha)
      (by linarith) (hv theorem4LastItem).le hq
      (pmf_apply_toReal_le_one _ _)
      (hsmall.trans (by nlinarith))
    have h := hitem theorem4LastItem
    rw [hnorm] at h
    simpa [hfirst, add_comm, mul_comm, mul_left_comm] using h
  apply le_finiteMin
  intro k
  have hbest : TypeWeightedRecommendationModel.bestItemUtility
      (twoTypeReducedModel alpha v) k = 1 := by
    fin_cases k
    · simpa [TypeWeightedRecommendationModel.bestItemUtility] using
        (theorem4_finiteMax_eq_first hdec).trans hfirst
    · change TypeWeightedRecommendationModel.bestItemUtility
        (twoTypeReducedModel alpha v) 1 = 1
      rw [twoTypeReducedModel_bestItemUtility_one_eq_zero]
      simpa [TypeWeightedRecommendationModel.bestItemUtility] using
        (theorem4_finiteMax_eq_first hdec).trans hfirst
  rw [TypeWeightedRecommendationModel.normalizedTypeUtility, hbest, div_one]
  fin_cases k
  · apply hprob0.trans
    have hsingle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Item n))) =>
      mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ (ρ 0 j).toReal) (hv j).le)
      (Finset.mem_univ theorem4FirstItem)
    simpa [TypeWeightedRecommendationModel.rawTypeUtility, Policy.agentScore,
      pmfExp, hfirst] using hsingle
  · apply hprob1.trans
    have hsingle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Item n))) =>
      mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ (ρ 1 j).toReal) (hv (reverseItem j)).le)
      (Finset.mem_univ theorem4LastItem)
    simpa [TypeWeightedRecommendationModel.rawTypeUtility, Policy.agentScore,
      pmfExp, hfirst] using hsingle

end OpposingTypes

namespace EstimatedRecommendationModel

/-- At zero item fairness, the mirror-pair policy gives every true user at
least half their best-item utility, independently of the realized type counts. -/
theorem theorem4_noFairness_le_half_without_balance
    {m n : ℕ} [NeZero m] [NeZero n]
    (E : EstimatedRecommendationModel m n)
    (Rtrue : ReductionWitness m n 2)
    (Rest : ReductionWitness m n 3)
    (repsEst : UserTypeAssignment.TypeRepresentatives Rest.data.types)
    {alpha beta : ℝ} {v : Item n → ℝ}
    (htrue : E.trueModel = Rtrue.data.model)
    (hestimated : E.estimatedModel = Rest.data.model)
    (hredTrue : Rtrue.reduced = OpposingTypes.twoTypeReducedModel alpha v)
    (hredEst : Rest.reduced = OpposingTypes.theorem4EstimatedReducedModel beta v)
    (hknown0 : ∀ u : User m, Rest.data.types.toType u = 0 →
      Rtrue.data.types.toType u = 0)
    (hknown1 : ∀ u : User m, Rest.data.types.toType u = 1 →
      Rtrue.data.types.toType u = 1)
    (hbeta : 0 ≤ beta) (hcold : 0 ≤ 1 - 2 * beta)
    (hpos : ∀ j : Item n, 0 < v j)
    (hdec : OpposingTypes.StrictlyDecreasingByIndex v) :
    let ρ : TypePolicy 3 n := OpposingTypes.theorem4NoFairnessPolicyCollapsed v
    E.SolvesEstimatedProblem 0 (Rest.liftedPolicy ρ) ∧
      E.priceOfMisestimation 0 (Rest.liftedPolicy ρ) ≤ (1 / 2 : ℝ) := by
  let ρ : TypePolicy 3 n := OpposingTypes.theorem4NoFairnessPolicyCollapsed v
  have hsolve : E.SolvesEstimatedProblem 0 (Rest.liftedPolicy ρ) := by
    exact E.theorem4_solvesEstimatedProblem_from_estimated_reduction
      Rest repsEst hestimated hredEst hpos
      (OpposingTypes.theorem4NoFairnessPolicyCollapsed_estimated_optimalAtLevel_zero
        hbeta hcold hpos hdec)
  have hpositive : Rtrue.data.model.Positive := by
    intro u j
    rw [Rtrue.utility_agrees u j, hredTrue]
    exact OpposingTypes.twoTypeReducedModel_positiveUtilities alpha v hpos _ _
  have hbase : RecommendationModel.optimalUserFairnessAtLevel E.trueModel 0 = 1 := by
    rw [htrue]
    exact Rtrue.data.model.optimalUserFairnessAtLevel_zero_eq_one
      (RecommendationModel.nonnegative_of_positive _ hpositive)
      (RecommendationModel.rowHasPositiveItem_of_positive _ hpositive)
  have huser : (1 / 2 : ℝ) ≤
      RecommendationModel.userFairness E.trueModel (Rest.liftedPolicy ρ) := by
    rw [htrue]
    unfold RecommendationModel.userFairness
    apply AppliedModelingLib.le_finiteMin
    intro u
    have hraw : RecommendationModel.rawUserUtility Rtrue.data.model
          (Rest.liftedPolicy ρ) u =
        AppliedModelingLib.pmfExp (ρ (Rest.data.types.toType u))
          ((OpposingTypes.twoTypeReducedModel alpha v).utility
            (Rtrue.data.types.toType u)) := by
      unfold RecommendationModel.rawUserUtility AppliedModelingLib.Policy.agentScore
        AppliedModelingLib.pmfExp ReductionWitness.liftedPolicy
        UserTypeAssignment.liftTypePolicy AppliedModelingLib.Policy.liftAlong
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Rtrue.utility_agrees u j, hredTrue]
    have hbest : RecommendationModel.bestItemUtility Rtrue.data.model u =
        TypeWeightedRecommendationModel.bestItemUtility
          (OpposingTypes.twoTypeReducedModel alpha v) (Rtrue.data.types.toType u) := by
      rw [Rtrue.bestItemUtility_eq_bestTypeUtility u, hredTrue]
    unfold RecommendationModel.normalizedUserUtility
    rw [hraw, hbest]
    simpa only [OpposingTypes.twoTypeReducedModel,
      TypeWeightedRecommendationModel.bestItemUtility] using
      OpposingTypes.theorem4NoFairnessPolicyCollapsed_trueHalf_normalizedRowUtility_ge_half
        hpos hdec (Rtrue.data.types.toType u) (Rest.data.types.toType u)
        (fun h0 => hknown0 u h0) (fun h1 => hknown1 u h1)
  exact ⟨hsolve, E.priceOfMisestimation_at_zero_le_half_of_userFairness_ge_half
    (Rest.liftedPolicy ρ) hbase huser⟩

/-- The true maximal-fairness benchmark is bounded below uniformly over the
realized proportions of the two true types. -/
theorem theorem4_true_optimum_lower_without_balance
    {m n : ℕ} [NeZero m] [NeZero n]
    (E : EstimatedRecommendationModel m n) (R : ReductionWitness m n 2)
    (reps : UserTypeAssignment.TypeRepresentatives R.data.types)
    {alpha beta : ℝ} {v : Item n → ℝ}
    (htrue : E.trueModel = R.data.model)
    (hred : R.reduced = OpposingTypes.twoTypeReducedModel alpha v)
    (hbeta : 0 < beta) (hleft : beta ≤ alpha) (hright : beta ≤ 1 - alpha)
    (hv : ∀ j, 0 < v j) (hdec : OpposingTypes.StrictlyDecreasingByIndex v)
    (hfirst : v OpposingTypes.theorem4FirstItem = 1)
    (hsmall : v OpposingTypes.theorem4LastItem ≤ beta * (n : ℝ)⁻¹ / 2) :
    (n : ℝ)⁻¹ / 2 ≤ RecommendationModel.optimalUserFairnessAtLevel E.trueModel 1 := by
  have hpositive : R.data.model.Positive := by
    intro u j
    rw [R.utility_agrees u j, hred]
    exact OpposingTypes.twoTypeReducedModel_positiveUtilities alpha v hv _ j
  rw [htrue, R.optimalUserFairnessAtLevel_eq_reduced_one_of_positive reps hpositive, hred]
  have hw := OpposingTypes.twoTypeReducedModel_positiveWeights alpha v
    (lt_of_lt_of_le hbeta hleft) (by linarith)
  have hu := OpposingTypes.twoTypeReducedModel_positiveUtilities alpha v hv
  obtain ⟨ρ, hρ⟩ := TypeWeightedRecommendationModel.exists_isOptimalAtLevel_one_of_nonnegative
    (OpposingTypes.twoTypeReducedModel alpha v) (fun k => (hw k).le) (fun k j => (hu k j).le)
  rw [← hρ.2]
  exact OpposingTypes.twoType_typeFairness_lower_of_maximal_itemFairness
    hbeta hleft hright hv hdec hfirst hsmall ρ hρ.1

/-- Cold-start row transport depends on the utility row, independently of
the population weight of that true type. -/
theorem theorem4_coldUser_typeZero_normalizedUserUtility_eq_without_balance
    {m n : ℕ} [NeZero n]
    (E : EstimatedRecommendationModel m n)
    (Rtrue : ReductionWitness m n 2) (Rest : ReductionWitness m n 3)
    {alpha beta : ℝ} {v : Item n → ℝ} {ρ : TypePolicy 3 n}
    (u : User m) (htrue : E.trueModel = Rtrue.data.model)
    (hredTrue : Rtrue.reduced = OpposingTypes.twoTypeReducedModel alpha v)
    (htrueType : Rtrue.data.types.toType u = 0)
    (hestimatedType : Rest.data.types.toType u = 2) :
    RecommendationModel.normalizedUserUtility E.trueModel (Rest.liftedPolicy ρ) u =
      TypeWeightedRecommendationModel.normalizedTypeUtility
        (OpposingTypes.theorem4TrueReducedModelTypeZero beta v) ρ 2 := by
  have hrow : E.trueModel.utility u =
      (OpposingTypes.theorem4TrueReducedModelTypeZero beta v).utility 2 := by
    funext j
    rw [htrue, Rtrue.utility_agrees u j, hredTrue, htrueType]
    simp [OpposingTypes.theorem4TrueReducedModelTypeZero]
  unfold RecommendationModel.normalizedUserUtility
    TypeWeightedRecommendationModel.normalizedTypeUtility
  congr 1
  · unfold RecommendationModel.rawUserUtility TypeWeightedRecommendationModel.rawTypeUtility
      Policy.agentScore pmfExp ReductionWitness.liftedPolicy
      UserTypeAssignment.liftTypePolicy Policy.liftAlong
    refine Finset.sum_congr rfl ?_
    intro j _hj
    rw [htrue, Rtrue.utility_agrees u j, hredTrue, htrueType, hestimatedType]
    simp [OpposingTypes.theorem4TrueReducedModelTypeZero]
  · unfold RecommendationModel.bestItemUtility TypeWeightedRecommendationModel.bestItemUtility
    rw [hrow]

/-- The mirrored cold-start row transport also leaves true population weights
unrestricted. -/
theorem theorem4_coldUser_typeOne_normalizedUserUtility_eq_without_balance
    {m n : ℕ} [NeZero n]
    (E : EstimatedRecommendationModel m n)
    (Rtrue : ReductionWitness m n 2) (Rest : ReductionWitness m n 3)
    {alpha beta : ℝ} {v : Item n → ℝ} {ρ : TypePolicy 3 n}
    (u : User m) (htrue : E.trueModel = Rtrue.data.model)
    (hredTrue : Rtrue.reduced = OpposingTypes.twoTypeReducedModel alpha v)
    (htrueType : Rtrue.data.types.toType u = 1)
    (hestimatedType : Rest.data.types.toType u = 2) :
    RecommendationModel.normalizedUserUtility E.trueModel (Rest.liftedPolicy ρ) u =
      TypeWeightedRecommendationModel.normalizedTypeUtility
        (OpposingTypes.theorem4TrueReducedModelTypeOne beta v) ρ 2 := by
  have hrow : E.trueModel.utility u =
      (OpposingTypes.theorem4TrueReducedModelTypeOne beta v).utility 2 := by
    funext j
    rw [htrue, Rtrue.utility_agrees u j, hredTrue, htrueType]
    simp [OpposingTypes.theorem4TrueReducedModelTypeOne]
  unfold RecommendationModel.normalizedUserUtility
    TypeWeightedRecommendationModel.normalizedTypeUtility
  congr 1
  · unfold RecommendationModel.rawUserUtility TypeWeightedRecommendationModel.rawTypeUtility
      Policy.agentScore pmfExp ReductionWitness.liftedPolicy
      UserTypeAssignment.liftTypePolicy Policy.liftAlong
    refine Finset.sum_congr rfl ?_
    intro j _hj
    rw [htrue, Rtrue.utility_agrees u j, hredTrue, htrueType, hestimatedType]
    simp [OpposingTypes.theorem4TrueReducedModelTypeOne]
  · unfold RecommendationModel.bestItemUtility TypeWeightedRecommendationModel.bestItemUtility
    rw [hrow]

/-- The high-fairness misestimation bound uses only the positive known-group
masses, not exact balance among the realized cold-start true types. -/
theorem theorem4_highFairness_of_small_endpoints
    {m n : ℕ} [NeZero m] [NeZero n]
    (E : EstimatedRecommendationModel m n)
    (Rtrue : ReductionWitness m n 2) (Rest : ReductionWitness m n 3)
    (repsTrue : UserTypeAssignment.TypeRepresentatives Rtrue.data.types)
    (repsEst : UserTypeAssignment.TypeRepresentatives Rest.data.types)
    {alpha beta eps : ℝ} {v : Item n → ℝ}
    (hbeta : (n : ℝ)⁻¹ < beta) (hbeta_half : beta < 1 / 2) (heps : 0 < eps)
    (hv : ∀ j, 0 < v j) (hdec : OpposingTypes.StrictlyDecreasingByIndex v)
    (hfirst : v OpposingTypes.theorem4FirstItem = 1)
    (hsmall : v OpposingTypes.theorem4LastItem ≤ beta * (n : ℝ)⁻¹ / 2)
    (hsecond : ∀ hn : 1 < n, v (OpposingTypes.theorem4SecondItem hn) <
      (eps / 2) / (n : ℝ) * v OpposingTypes.theorem4FirstItem)
    (htrue : E.trueModel = Rtrue.data.model)
    (hestimated : E.estimatedModel = Rest.data.model)
    (hredTrue : Rtrue.reduced = OpposingTypes.twoTypeReducedModel alpha v)
    (hredEst : Rest.reduced = OpposingTypes.theorem4EstimatedReducedModel beta v)
    (hknown0 : ∀ u, Rest.data.types.toType u = 0 → Rtrue.data.types.toType u = 0)
    (hknown1 : ∀ u, Rest.data.types.toType u = 1 → Rtrue.data.types.toType u = 1) :
    ∃ ρ : TypePolicy 3 n,
      E.SolvesEstimatedProblem 1 (Rest.liftedPolicy ρ) ∧
        1 - eps < E.priceOfMisestimation 1 (Rest.liftedPolicy ρ) := by
  have hn : 2 < n := OpposingTypes.theorem4_at_least_three_items_of_beta_domain hbeta hbeta_half
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hbeta_pos : 0 < beta := lt_trans (inv_pos.mpr hnpos) hbeta
  have hleft : beta ≤ alpha := by
    have h := RecommendationModel.UserTypeAssignment.typeWeight_le_of_fiber_inclusion
      Rest.data.types Rtrue.data.types 0 0 hknown0
    rw [← Rest.weight_eq_typeWeight 0, ← Rtrue.weight_eq_typeWeight 0,
      hredTrue, hredEst] at h
    simpa [OpposingTypes.theorem4EstimatedReducedModel] using h
  have hright : beta ≤ 1 - alpha := by
    have h := RecommendationModel.UserTypeAssignment.typeWeight_le_of_fiber_inclusion
      Rest.data.types Rtrue.data.types 1 1 hknown1
    rw [← Rest.weight_eq_typeWeight 1, ← Rtrue.weight_eq_typeWeight 1,
      hredTrue, hredEst] at h
    simpa [OpposingTypes.theorem4EstimatedReducedModel] using h
  have hbase := E.theorem4_true_optimum_lower_without_balance Rtrue repsTrue
    htrue hredTrue hbeta_pos hleft hright hv hdec hfirst hsmall
  have hbase_pos : 0 < RecommendationModel.optimalUserFairnessAtLevel E.trueModel 1 :=
    lt_of_lt_of_le (by positivity) hbase
  have hpivot : ∃ t : Item n, t.val ≤ (OpposingTypes.reverseItem t).val ∧
      OpposingTypes.Theorem4Problem11ClosedPivotBounds beta v t := by
    rcases OpposingTypes.midpoint_center_or_succ_center (n := n) with
      ⟨c, hc⟩ | ⟨c, hc⟩
    · exact OpposingTypes.theorem4Problem11ClosedPivotBounds_exists_of_center hbeta_pos hbeta_half hv hc
    · exact OpposingTypes.theorem4Problem11ClosedPivotBounds_exists_of_succ_center hbeta_pos hbeta_half hv hc
  obtain ⟨t, hleft_t, hbounds⟩ := hpivot
  have hbfs := OpposingTypes.theorem4Problem11EqualityFormOptimalBFS_of_closed_bounds
    hbeta_pos hbeta_half hv hdec hleft_t hbounds
  let ρ : TypePolicy 3 n := OpposingTypes.theorem4Problem11PolicyOfRealVectors
    (OpposingTypes.theorem4Problem11ClosedX beta v t)
    (OpposingTypes.theorem4Problem11ClosedZ beta v t)
    hbfs.feasible.x_nonneg hbfs.feasible.z_nonneg hbfs.feasible.sum_x hbfs.feasible.sum_z
  have hsolve : E.SolvesEstimatedProblem 1 (Rest.liftedPolicy ρ) := by
    exact E.theorem4_problem11EqualityFormOptimalBFS_solvesEstimatedProblem_one_from_reduction_of_policyOptimal_unique
      Rest repsEst hestimated hredEst hbeta_pos.le (by linarith) hv hbfs (by
        intro ρ' ell' hopt'
        exact (OpposingTypes.theorem4Problem11PolicyOptimal_pairwise_unique_of_closed_policyOptimal
          hn hbeta_pos hbeta_half hv hdec hleft_t
          (OpposingTypes.theorem4Problem11PolicyOptimal_of_equalityFormOptimalBFS hbfs))
          ρ' ρ ell' (OpposingTypes.theorem4Problem11ClosedDualValue beta v t)
          hopt' (OpposingTypes.theorem4Problem11PolicyOptimal_of_equalityFormOptimalBFS hbfs))
  have heq : OpposingTypes.Theorem4Problem11EqualizedBasicOptimal beta v ρ
      (OpposingTypes.theorem4Problem11ClosedDualValue beta v t) :=
    OpposingTypes.theorem4Problem11EqualizedBasicOptimal_of_equalityFormOptimalBFS hbfs
  have hno := OpposingTypes.theorem4Problem11_no_extremes_of_equalized hn hbeta hbeta_half hv hdec heq
  let u := repsEst.repr 2
  have hu : Rest.data.types.toType u = 2 := repsEst.repr_spec 2
  have hcold : RecommendationModel.normalizedUserUtility E.trueModel (Rest.liftedPolicy ρ) u <
      (eps / 2) / (n : ℝ) := by
    generalize htype : Rtrue.data.types.toType u = k
    fin_cases k
    · rw [E.theorem4_coldUser_typeZero_normalizedUserUtility_eq_without_balance
        (beta := beta) Rtrue Rest u htrue hredTrue htype hu]
      exact OpposingTypes.paper_theorem4_coldStart_typeZero_normalizedUtility_lt
        (by omega) hdec (hv _) (hsecond _) ρ hno.1
    · rw [E.theorem4_coldUser_typeOne_normalizedUserUtility_eq_without_balance
        (beta := beta) Rtrue Rest u htrue hredTrue htype hu]
      exact OpposingTypes.paper_theorem4_coldStart_typeOne_normalizedUtility_lt
        (by omega) hdec (hv _) (hsecond _) ρ hno.2
  refine ⟨ρ, hsolve, E.priceOfMisestimation_gt_one_sub_of_userFairness_lt_mul_optimum
    1 eps (Rest.liftedPolicy ρ) hbase_pos ?_⟩
  have huser := (RecommendationModel.userFairness_le_normalizedUserUtility
    E.trueModel (Rest.liftedPolicy ρ) u).trans_lt hcold
  have hscale : (eps / 2) / (n : ℝ) = eps * ((n : ℝ)⁻¹ / 2) := by
    rw [div_eq_mul_inv]; ring
  rw [hscale] at huser
  exact huser.trans_le (mul_le_mul_of_nonneg_left hbase heps.le)

end EstimatedRecommendationModel

end GCG24UserItemFairness

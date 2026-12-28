import JGS23SupplySideRecommenderSystems.PositiveRatioAttainment

/-!
# Positive-domain source minimax values

The denominator row is restricted to the positive source domain. Comparison
rows retain zero coordinates. Their max-min value follows from the positive
coordinate-product maximizer and density of positive source rows.
-/

namespace JGS23SupplySideRecommenderSystems

open Filter

/-- The source inner infimum for a fixed comparison row. -/
noncomputable def sourceRatioInfFor {N : ℕ} (S : Set (Fin N → ℝ))
    (q : Fin N → ℝ) : ℝ :=
  sInf ((fun y => ratioObjective y q) '' {y | y ∈ S ∧ ∀ i, 0 < y i})

/-- The source max-min value on its positive denominator domain. -/
noncomputable def sourceRatioMaximin {N : ℕ} (S : Set (Fin N → ℝ)) : ℝ :=
  sSup ((sourceRatioInfFor S) '' S)

/-- Nonnegative comparison rows give a finite lower bound for the inner infimum. -/
theorem bddBelow_ratioObjective_positive_image
    {N : ℕ} (S : Set (Fin N → ℝ)) {q : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i) :
    BddBelow ((fun y => ratioObjective y q) '' {y | y ∈ S ∧ ∀ i, 0 < y i}) := by
  refine ⟨0, ?_⟩
  rintro value ⟨y, ⟨_, hy⟩, rfl⟩
  exact Finset.sum_nonneg (fun i _ => div_nonneg (hq i) (hy i).le)

/-- The ratio function has a continuous extension at its own comparison row. -/
theorem continuousAt_ratioObjective_left_self {N : ℕ} (q : Fin N → ℝ) :
    ContinuousAt (fun y => ratioObjective y q) q := by
  classical
  unfold ratioObjective
  apply tendsto_finset_sum Finset.univ
  intro i _
  by_cases hq : q i = 0
  · simp only [hq, zero_div]
    exact continuousAt_const
  · exact continuousAt_const.div (continuous_apply i).continuousAt hq

/-- The limiting self-ratio counts at most all source coordinates. -/
theorem ratioObjective_self_le_card {N : ℕ} (q : Fin N → ℝ) :
    ratioObjective q q ≤ (N : ℝ) := by
  classical
  unfold ratioObjective
  calc
    (∑ i : Fin N, q i / q i) ≤ ∑ _i : Fin N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hq : q i = 0 <;> simp [hq]
    _ = (N : ℝ) := by simp

/-- Positive-row density handles zero-coordinate comparison rows in the inner infimum. -/
theorem sourceRatioInfFor_le_card_of_mem_closure_positive
    {N : ℕ} (S : Set (Fin N → ℝ)) {q : Fin N → ℝ}
    (hq : ∀ i, 0 ≤ q i)
    (hclosure : q ∈ closure {y | y ∈ S ∧ ∀ i, 0 < y i}) :
    sourceRatioInfFor S q ≤ (N : ℝ) := by
  classical
  let positive := {y : Fin N → ℝ | y ∈ S ∧ ∀ i, 0 < y i}
  letI : NeBot (nhdsWithin q positive) := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hlimit : Tendsto (fun y => ratioObjective y q) (nhdsWithin q positive)
      (nhds (ratioObjective q q)) :=
    (continuousAt_ratioObjective_left_self q).tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ y in nhdsWithin q positive, sourceRatioInfFor S q ≤ ratioObjective y q := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact csInf_le (bddBelow_ratioObjective_positive_image S hq) ⟨y, hy, rfl⟩
  exact (ge_of_tendsto hlimit hle).trans (ratioObjective_self_le_card q)

/--
For a compact nonnegative source row set with a positive row and dense positive
part, the full source max-min value is exactly the number of users.
-/
theorem sourceRatioMaximin_eq_card_of_positive_dense
    {N : ℕ} [Nonempty (Fin N)] (S : Set (Fin N → ℝ)) (hcompact : IsCompact S)
    {a : Fin N → ℝ} (haS : a ∈ S) (ha : ∀ i, 0 < a i)
    (hnonnegative : ∀ y ∈ S, ∀ i, 0 ≤ y i)
    (hdense : S ⊆ closure {y | y ∈ S ∧ ∀ i, 0 < y i}) :
    sourceRatioMaximin S = (N : ℝ) := by
  classical
  have hupper : ∀ q ∈ S, sourceRatioInfFor S q ≤ (N : ℝ) :=
    fun q hq => sourceRatioInfFor_le_card_of_mem_closure_positive S
      (hnonnegative q hq) (hdense hq)
  have hvalues_nonempty : ((sourceRatioInfFor S) '' S).Nonempty :=
    ⟨sourceRatioInfFor S a, ⟨a, haS, rfl⟩⟩
  have hvalues_bdd : BddAbove ((sourceRatioInfFor S) '' S) := by
    refine ⟨(N : ℝ), ?_⟩
    rintro value ⟨q, hq, rfl⟩
    exact hupper q hq
  have hproduct_continuous : Continuous (coordinateProduct : (Fin N → ℝ) → ℝ) := by
    unfold coordinateProduct
    exact continuous_finset_prod Finset.univ (fun i _ => continuous_apply i)
  obtain ⟨star, hstarS, hstar_max⟩ :=
    hcompact.exists_isMaxOn ⟨a, haS⟩ hproduct_continuous.continuousOn
  have hstar_product_positive : 0 < coordinateProduct star :=
    lt_of_lt_of_le (Finset.prod_pos (fun i _ => ha i)) (hstar_max haS)
  have hstarpositive : ∀ i, 0 < star i := by
    intro i
    apply lt_of_le_of_ne (hnonnegative star hstarS i)
    intro hzero
    have hproduct_zero : coordinateProduct star = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm
    rw [hproduct_zero] at hstar_product_positive
    exact (lt_irrefl 0) hstar_product_positive
  have hstar_inf_lower : (N : ℝ) ≤ sourceRatioInfFor S star := by
    apply le_csInf (s := (fun y => ratioObjective y star) ''
      {y | y ∈ S ∧ ∀ i, 0 < y i})
      ⟨ratioObjective a star, ⟨a, ⟨haS, ha⟩, rfl⟩⟩
    rintro value ⟨y, ⟨hyS, hypositive⟩, rfl⟩
    exact ratioObjective_ge_card_of_coordinateProduct_le hypositive hstarpositive
      (hstar_max hyS)
  apply le_antisymm
  · apply csSup_le (s := (sourceRatioInfFor S) '' S) hvalues_nonempty
    rintro value ⟨q, hq, rfl⟩
    exact hupper q hq
  · exact hstar_inf_lower.trans (le_csSup hvalues_bdd ⟨star, hstarS, rfl⟩)

/-- Positive-score powered rows are dense throughout the source powered unit image. -/
theorem poweredSourceRows_subset_closure_positive
    {D N : ℕ} [Nonempty (Fin N)] (users : Fin N → Content D) (ν : SourceNorm D)
    {β : ℝ} (hβ : 0 < β)
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hconvex : SourceNormConvexSublevels ν) :
    {y : Fin N → ℝ |
      InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y} ⊆
      closure {y : Fin N → ℝ |
        InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y ∧
          ∀ i, 0 < y i} := by
  intro y hy
  obtain ⟨base, ⟨p, hp, hbase⟩, hyvalue⟩ := hy
  have hy : y = fun i => (score (users i) p) ^ β := by
    rw [hyvalue, hbase]
  obtain ⟨anchor, hanchor_nonnegative, hanchor_norm, hanchor_positive⟩ :=
    SourceNorm.exists_nonnegative_unit_direction_positive_score_of_nonnegative_nonzero_users
      ν husers husers_nonzero
  let curve : ℝ → Content D := fun t => (1 - t) • p + t • anchor
  have hcurve_continuous : Continuous curve := by
    dsimp [curve]
    fun_prop
  have hcurve_feasible : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      curve t ∈ sourceTruncatedActionSet ν 1 := by
    intro t ht
    exact convex_sourceTruncatedActionSet_of_convexSublevels ν 1 hconvex
      hp ⟨hanchor_nonnegative, hanchor_norm.le⟩
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hcurve_positive : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i,
      0 < score (users i) (curve t) := by
    intro t ht i
    dsimp only [curve]
    rw [score_add, score_smul, score_smul]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht.2.le)
        (score_nonneg_of_nonnegative (husers i) hp.1))
      (mul_pos ht.1 (hanchor_positive i))
  let powered : Content D → Fin N → ℝ := fun q i => (score (users i) q) ^ β
  have hmap_continuous : Continuous (fun t => powered (curve t)) :=
    (continuous_poweredScoreRow users hβ.le).comp hcurve_continuous
  have hlimit0 : Tendsto (fun t => powered (curve t)) (nhds (0 : ℝ))
      (nhds (powered (curve 0))) := hmap_continuous.continuousAt.tendsto
  have hlimit : Tendsto (fun t => powered (curve t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds y) := by
    rw [hy]
    simpa only [curve, sub_zero, one_smul, zero_smul, add_zero] using
      hlimit0.mono_left nhdsWithin_le_nhds
  have hupper : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  apply mem_closure_of_tendsto hlimit
  filter_upwards [self_mem_nhdsWithin, hupper] with t htpos htupper
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htpos, htupper⟩
  refine ⟨⟨fun i => score (users i) (curve t),
    ⟨curve t, hcurve_feasible t ht, rfl⟩, rfl⟩, ?_⟩
  intro i
  exact Real.rpow_pos_of_pos (hcurve_positive t ht i) β

/-- The full source max-min value is the user count for compact convex source norms. -/
theorem source_powered_rows_maximin_eq_card
    {D N : ℕ} [Nonempty (Fin N)] (users : Fin N → Content D) (ν : SourceNorm D)
    {β : ℝ} (hβ : 0 < β)
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hcompact : SourceNormCompactSublevels ν) (hconvex : SourceNormConvexSublevels ν) :
    sourceRatioMaximin {y : Fin N → ℝ |
      InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y} =
      (N : ℝ) := by
  obtain ⟨anchor, hanchor_nonnegative, hanchor_norm, hanchor_positive⟩ :=
    SourceNorm.exists_nonnegative_unit_direction_positive_score_of_nonnegative_nonzero_users
      ν husers husers_nonzero
  apply sourceRatioMaximin_eq_card_of_positive_dense _
    (isCompact_inPoweredUnitImage_of_compactSublevels users ν hcompact hβ.le)
    (a := fun i => (score (users i) anchor) ^ β)
    ⟨fun i => score (users i) anchor,
      ⟨anchor, ⟨hanchor_nonnegative, hanchor_norm.le⟩, rfl⟩, rfl⟩
    (fun i => Real.rpow_pos_of_pos (hanchor_positive i) β)
  · intro y hy i
    obtain ⟨base, ⟨p, hp, hbase⟩, hyvalue⟩ := hy
    rw [hyvalue, hbase]
    exact Real.rpow_nonneg (score_nonneg_of_nonnegative (husers i) hp.1) β
  · exact poweredSourceRows_subset_closure_positive users ν hβ husers husers_nonzero hconvex

/-- The source max-min value with the inner variable in the positive-score content ball. -/
noncomputable def sourcePositiveBallRatioMaximin
    {D N : ℕ} (users : Fin N → Content D) (ν : SourceNorm D) (β : ℝ) : ℝ :=
  let S := {y : Fin N → ℝ |
    InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y}
  sSup ((fun q =>
    sInf ((fun p : Content D => ratioObjective (fun i => (score (users i) p) ^ β) q) ''
      {p | NonnegativeContent p ∧ ν.norm p ≤ 1 ∧ ∀ i, 0 < score (users i) p})) '' S)

/-- The content-domain and positive-row-domain inner infima have exactly the same values. -/
theorem sourcePositiveBallRatioMaximin_eq_sourceRatioMaximin
    {D N : ℕ} (users : Fin N → Content D) (ν : SourceNorm D)
    {β : ℝ} (hβ : 0 < β) (husers : ∀ i, NonnegativeContent (users i)) :
    sourcePositiveBallRatioMaximin users ν β =
      sourceRatioMaximin {y : Fin N → ℝ |
        InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y} := by
  unfold sourcePositiveBallRatioMaximin sourceRatioMaximin sourceRatioInfFor
  simp only [Set.mem_setOf_eq]
  rw [positive_powered_rows_eq_sourceBall_image users ν hβ husers]
  simp only [Set.image_image]

/-- The source restated max-min expression is exactly the number of users. -/
theorem sourcePositiveBallRatioMaximin_eq_card
    {D N : ℕ} [Nonempty (Fin N)] (users : Fin N → Content D) (ν : SourceNorm D)
    {β : ℝ} (hβ : 0 < β)
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hcompact : SourceNormCompactSublevels ν) (hconvex : SourceNormConvexSublevels ν) :
    sourcePositiveBallRatioMaximin users ν β = (N : ℝ) := by
  rw [sourcePositiveBallRatioMaximin_eq_sourceRatioMaximin users ν hβ husers]
  exact source_powered_rows_maximin_eq_card users ν hβ husers husers_nonzero hcompact hconvex

/-- Every positive denominator row has self-comparison value equal to the user count. -/
theorem positive_sourceRatioInf_ge_card
    {N : ℕ} (S : Set (Fin N → ℝ)) (hcompact : IsCompact S)
    {a : Fin N → ℝ} (haS : a ∈ S) (ha : ∀ i, 0 < a i) :
    (N : ℝ) ≤ sInf (sourceRatioSup S '' {y | y ∈ S ∧ ∀ i, 0 < y i}) := by
  apply le_csInf (s := sourceRatioSup S '' {y | y ∈ S ∧ ∀ i, 0 < y i})
    ⟨sourceRatioSup S a, ⟨a, ⟨haS, ha⟩, rfl⟩⟩
  rintro value ⟨y, ⟨hyS, hypositive⟩, rfl⟩
  have hself := ratioObjective_le_sourceRatioSup S hcompact y y hyS
  rwa [ratioObjective_self_of_pos (fun i => (hypositive i).ne')] at hself

/-- The content-domain infimum is the infimum over all positive powered source rows. -/
theorem sourcePositiveBallRatioInf_eq_positive_sourceRatioInf
    {D N : ℕ} (users : Fin N → Content D) (ν : SourceNorm D)
    {β : ℝ} (hβ : 0 < β) (husers : ∀ i, NonnegativeContent (users i)) :
    sourcePositiveBallRatioInf users ν β =
      sInf (sourceRatioSup {y : Fin N → ℝ |
        InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y} ''
        {y : Fin N → ℝ |
          InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y ∧
            ∀ i, 0 < y i}) := by
  rw [positive_powered_rows_eq_sourceBall_image users ν hβ husers, Set.image_image]
  rfl

/-- The source min-max value cannot be less than the user count. -/
theorem sourcePositiveBallRatioInf_ge_card
    {D N : ℕ} [Nonempty (Fin N)] (users : Fin N → Content D) (ν : SourceNorm D)
    {β : ℝ} (hβ : 0 < β)
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hcompact : SourceNormCompactSublevels ν) :
    (N : ℝ) ≤ sourcePositiveBallRatioInf users ν β := by
  rw [sourcePositiveBallRatioInf_eq_positive_sourceRatioInf users ν hβ husers]
  obtain ⟨anchor, hanchor_nonnegative, hanchor_norm, hanchor_positive⟩ :=
    SourceNorm.exists_nonnegative_unit_direction_positive_score_of_nonnegative_nonzero_users
      ν husers husers_nonzero
  exact positive_sourceRatioInf_ge_card _
    (isCompact_inPoweredUnitImage_of_compactSublevels users ν hcompact hβ.le)
    ⟨fun i => score (users i) anchor,
      ⟨anchor, ⟨hanchor_nonnegative, hanchor_norm.le⟩, rfl⟩, rfl⟩
    (fun i => Real.rpow_pos_of_pos (hanchor_positive i) β)

/--
The positive-domain source minimax equality holds exactly when a symmetric
equilibrium with one nonzero support genre exists. The inner max-min value and
the positive min-max minimizer are derived, rather than supplied certificates.
-/
theorem source_singleGenre_equilibrium_iff_positiveBall_minimax
    {D N P : ℕ} [Nonempty (Fin N)] [Nonempty (Fin P)] [Nontrivial (Fin P)]
    (users : Fin N → Content D) (ν : SourceNorm D) {β : ℝ}
    (hβ : 0 < β) (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hperturb : SourceNormPerturbationContinuous ν)
    (hcompact : SourceNormCompactSublevels ν) (hcontinuous : Continuous ν.norm)
    (hconvex : SourceNormConvexSublevels ν) :
    (∃ (μ : MixedContentStrategy D) (genre : Content D),
      SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ ∧
      SourceNonzeroSupportGenres ν μ = ({genre} : Set (Content D))) ↔
      sourcePositiveBallRatioInf users ν β = sourcePositiveBallRatioMaximin users ν β := by
  rw [source_singleGenre_equilibrium_iff_positiveBallRatioInf users ν hβ husers
    husers_nonzero hperturb hcompact hcontinuous,
    sourcePositiveBallRatioMaximin_eq_card users ν hβ husers husers_nonzero hcompact hconvex]
  exact ⟨fun hinf => le_antisymm hinf
    (sourcePositiveBallRatioInf_ge_card users ν hβ husers husers_nonzero hcompact),
    fun heq => heq.le⟩

/--
An ordinary finite-dimensional mathematical norm supplies the entire regularity
needed for the positive-score source minimax characterization of equilibrium.
-/
theorem source_singleGenre_equilibrium_iff_positiveBall_minimax_of_finiteDimensionalNorm
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) (users : Fin N → Content D) {β : ℝ}
    (hβ : 0 < β) (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i)) :
    (∃ (μ : MixedContentStrategy D) (genre : Content D),
      SourceSymmetricMixedNash (P := P) users
        (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ ∧
      SourceNonzeroSupportGenres (SourceNorm.ofFiniteDimensionalNorm coordinates) μ =
        ({genre} : Set (Content D))) ↔
      sourcePositiveBallRatioInf users (SourceNorm.ofFiniteDimensionalNorm coordinates) β =
        sourcePositiveBallRatioMaximin users (SourceNorm.ofFiniteDimensionalNorm coordinates) β := by
  exact source_singleGenre_equilibrium_iff_positiveBall_minimax users
    (SourceNorm.ofFiniteDimensionalNorm coordinates) hβ husers husers_nonzero
    (SourceNorm.ofFiniteDimensionalNorm_perturbationContinuous coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_compactSublevels coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_convexSublevels coordinates)

/--
The powered-row formulation of the main minimax lemma, with its denominator
row restricted to positive coordinates. The unrestricted comparison row still
ranges over the entire powered source unit image.
-/
theorem source_singleGenre_equilibrium_iff_positiveRow_minimax
    {D N P : ℕ} [Nonempty (Fin N)] [Nonempty (Fin P)] [Nontrivial (Fin P)]
    (users : Fin N → Content D) (ν : SourceNorm D) {β : ℝ}
    (hβ : 0 < β) (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hperturb : SourceNormPerturbationContinuous ν)
    (hcompact : SourceNormCompactSublevels ν) (hcontinuous : Continuous ν.norm)
    (hconvex : SourceNormConvexSublevels ν) :
    (∃ (μ : MixedContentStrategy D) (genre : Content D),
      SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ ∧
      SourceNonzeroSupportGenres ν μ = ({genre} : Set (Content D))) ↔
      sInf (sourceRatioSup {y : Fin N → ℝ |
        InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y} ''
        {y : Fin N → ℝ |
          InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y ∧
            ∀ i, 0 < y i}) =
        sourceRatioMaximin {y : Fin N → ℝ |
          InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y} := by
  rw [← sourcePositiveBallRatioInf_eq_positive_sourceRatioInf users ν hβ husers,
    ← sourcePositiveBallRatioMaximin_eq_sourceRatioMaximin users ν hβ husers]
  exact source_singleGenre_equilibrium_iff_positiveBall_minimax users ν hβ husers
    husers_nonzero hperturb hcompact hcontinuous hconvex

end JGS23SupplySideRecommenderSystems

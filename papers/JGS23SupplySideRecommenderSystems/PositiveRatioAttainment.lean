import JGS23SupplySideRecommenderSystems.FiniteDimensionalSourceNorm

/-!
# Attainment on the positive score domain

A fixed strictly positive source row forces every coordinate of a point with
bounded ratio objective away from zero. Compactness then turns arbitrarily
close ratio bounds into an attained positive point.
-/

namespace JGS23SupplySideRecommenderSystems

/-- Bounded ratio sublevels cannot approach a zero-coordinate face. -/
theorem positive_ratio_coordinate_lower_bound
    {N : ℕ} {a y : Fin N → ℝ} {L : ℝ}
    (ha : ∀ i, 0 < a i) (hy : ∀ i, 0 < y i) (hL : 0 < L)
    (hratio : ratioObjective y a ≤ L) (i : Fin N) :
    a i / L ≤ y i := by
  classical
  have hterm : a i / y i ≤ ratioObjective y a :=
    Finset.single_le_sum (fun j _ => div_nonneg (ha j).le (hy j).le)
      (Finset.mem_univ i)
  have hmul : a i ≤ L * y i := (div_le_iff₀ (hy i)).mp (hterm.trans hratio)
  exact (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hmul)

/--
On a compact source row set containing a positive row, approximate positive
ratio witnesses yield an attained positive witness at the limiting bound.
-/
theorem exists_positive_ratio_witness_of_approximation
    {N : ℕ} (S : Set (Fin N → ℝ)) (hcompact : IsCompact S)
    {a : Fin N → ℝ} (haS : a ∈ S) (ha : ∀ i, 0 < a i)
    {B : ℝ} (hB : 0 ≤ B)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ S, (∀ i, 0 < y i) ∧
        ∀ q ∈ S, ratioObjective y q ≤ B + ε) :
    ∃ y ∈ S, (∀ i, 0 < y i) ∧ ∀ q ∈ S, ratioObjective y q ≤ B := by
  classical
  let K : Set (Fin N → ℝ) := S ∩ {y | ∀ i, a i / (B + 1) ≤ y i}
  have hL : 0 < B + 1 := by linarith
  have hclosed_lower : IsClosed {y : Fin N → ℝ | ∀ i, a i / (B + 1) ≤ y i} := by
    have hclosed := isClosed_iInter (fun i : Fin N =>
      isClosed_le (continuous_const : Continuous (fun _ : Fin N → ℝ => a i / (B + 1)))
        (continuous_apply i))
    simpa only [Set.iInter_setOf] using hclosed
  have hK : IsCompact K := hcompact.inter_right hclosed_lower
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hpositive : ∀ y : K, ∀ i, 0 < (y : Fin N → ℝ) i := by
    intro y i
    exact lt_of_lt_of_le (div_pos (ha i) hL) (y.property.2 i)
  have hcontinuous : ∀ q : Fin N → ℝ,
      Continuous (fun y : K => ratioObjective (y : Fin N → ℝ) q) := by
    intro q
    unfold ratioObjective
    apply continuous_finset_sum
    intro i _
    exact continuous_const.div ((continuous_apply i).comp continuous_subtype_val)
      (fun y => (hpositive y i).ne')
  let C : {ε : ℝ // 0 < ε} → Set K := fun ε =>
    {y | ∀ q ∈ S, ratioObjective (y : Fin N → ℝ) q ≤ B + ε.val}
  have hclosed : ∀ ε, IsClosed (C ε) := by
    intro ε
    have hc := isClosed_iInter (fun q : Fin N → ℝ =>
      isClosed_iInter (fun _ : q ∈ S =>
        isClosed_le (hcontinuous q)
          (continuous_const : Continuous (fun _ : K => B + ε.val))))
    simpa only [Set.iInter_setOf] using hc
  have hnonempty : ∀ ε, (C ε).Nonempty := by
    intro ε
    obtain ⟨y, hyS, hypositive, hybound⟩ :=
      happrox (min ε.val 1) (lt_min ε.property zero_lt_one)
    have hcap : ratioObjective y a ≤ B + 1 :=
      (hybound a haS).trans (add_le_add le_rfl (min_le_right ε.val 1))
    have hyK : y ∈ K :=
      ⟨hyS, fun i => positive_ratio_coordinate_lower_bound ha hypositive hL hcap i⟩
    refine ⟨⟨y, hyK⟩, ?_⟩
    intro q hq
    exact (hybound q hq).trans (add_le_add le_rfl (min_le_left ε.val 1))
  have hdirected : Directed (· ⊇ ·) C := by
    intro ε δ
    refine ⟨⟨min ε.val δ.val, lt_min ε.property δ.property⟩, ?_, ?_⟩
    · intro y hy q hq
      exact (hy q hq).trans (add_le_add le_rfl (min_le_left ε.val δ.val))
    · intro y hy q hq
      exact (hy q hq).trans (add_le_add le_rfl (min_le_right ε.val δ.val))
  letI : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, zero_lt_one⟩⟩
  obtain ⟨y, hy⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
      hdirected hnonempty (fun ε => (hclosed ε).isCompact) hclosed
  refine ⟨y.val, y.property.1, hpositive y, ?_⟩
  intro q hq
  apply le_of_forall_pos_le_add
  intro ε hε
  exact (Set.mem_iInter.mp hy ⟨ε, hε⟩) q hq

/-- The source supremum over comparison rows for a positive candidate row. -/
noncomputable def sourceRatioSup {N : ℕ} (S : Set (Fin N → ℝ))
    (y : Fin N → ℝ) : ℝ :=
  sSup ((ratioObjective y) '' S)

/-- Ratio values over a compact comparison set are bounded above. -/
theorem bddAbove_ratioObjective_image
    {N : ℕ} (S : Set (Fin N → ℝ)) (hcompact : IsCompact S) (y : Fin N → ℝ) :
    BddAbove ((ratioObjective y) '' S) := by
  have hcontinuous : Continuous (ratioObjective y) := by
    unfold ratioObjective
    fun_prop
  exact (hcompact.image hcontinuous).bddAbove

/-- Every comparison ratio lies below the source supremum. -/
theorem ratioObjective_le_sourceRatioSup
    {N : ℕ} (S : Set (Fin N → ℝ)) (hcompact : IsCompact S)
    (y q : Fin N → ℝ) (hq : q ∈ S) :
    ratioObjective y q ≤ sourceRatioSup S y := by
  exact le_csSup (bddAbove_ratioObjective_image S hcompact y) ⟨q, hq, rfl⟩

/-- The positive-domain values of the source supremum have a finite lower bound. -/
theorem bddBelow_positive_sourceRatioSup_image
    {N : ℕ} (S : Set (Fin N → ℝ)) (hcompact : IsCompact S) :
    BddBelow (sourceRatioSup S '' {y | y ∈ S ∧ ∀ i, 0 < y i}) := by
  refine ⟨0, ?_⟩
  rintro value ⟨y, ⟨hyS, hypositive⟩, rfl⟩
  have hle := ratioObjective_le_sourceRatioSup S hcompact y y hyS
  rw [ratioObjective_self_of_pos (fun i => (hypositive i).ne')] at hle
  exact (Nat.cast_nonneg N).trans hle

/--
The source infimum inequality on a compact positive-row domain is equivalent
to an attained positive point satisfying every comparison ratio inequality.
-/
theorem positive_sourceRatioInf_le_iff_attained
    {N : ℕ} (S : Set (Fin N → ℝ)) (hcompact : IsCompact S)
    {a : Fin N → ℝ} (haS : a ∈ S) (ha : ∀ i, 0 < a i)
    {B : ℝ} (hB : 0 ≤ B) :
    sInf (sourceRatioSup S '' {y | y ∈ S ∧ ∀ i, 0 < y i}) ≤ B ↔
      ∃ y ∈ S, (∀ i, 0 < y i) ∧ ∀ q ∈ S, ratioObjective y q ≤ B := by
  classical
  have hvalues_nonempty :
      (sourceRatioSup S '' {y | y ∈ S ∧ ∀ i, 0 < y i}).Nonempty :=
    ⟨sourceRatioSup S a, ⟨a, ⟨haS, ha⟩, rfl⟩⟩
  constructor
  · intro hinf
    apply exists_positive_ratio_witness_of_approximation S hcompact haS ha hB
    intro ε hε
    have hlt : sInf (sourceRatioSup S '' {y | y ∈ S ∧ ∀ i, 0 < y i}) < B + ε :=
      lt_of_le_of_lt hinf (by linarith)
    obtain ⟨value, ⟨y, ⟨hyS, hypositive⟩, rfl⟩, hvalue⟩ :=
      exists_lt_of_csInf_lt hvalues_nonempty hlt
    refine ⟨y, hyS, hypositive, ?_⟩
    intro q hq
    exact (ratioObjective_le_sourceRatioSup S hcompact y q hq).trans hvalue.le
  · rintro ⟨y, hyS, hypositive, hybound⟩
    have hsup : sourceRatioSup S y ≤ B := by
      unfold sourceRatioSup
      apply csSup_le (s := (ratioObjective y) '' S) ⟨ratioObjective y a, ⟨a, haS, rfl⟩⟩
      rintro value ⟨q, hq, rfl⟩
      exact hybound q hq
    exact (csInf_le (bddBelow_positive_sourceRatioSup_image S hcompact)
      ⟨y, ⟨hyS, hypositive⟩, rfl⟩).trans hsup

/-- The source ratio infimum itself is attained inside the positive domain. -/
theorem positive_sourceRatioInf_attained
    {N : ℕ} (S : Set (Fin N → ℝ)) (hcompact : IsCompact S)
    {a : Fin N → ℝ} (haS : a ∈ S) (ha : ∀ i, 0 < a i) :
    ∃ y ∈ S, (∀ i, 0 < y i) ∧
      sourceRatioSup S y = sInf (sourceRatioSup S '' {q | q ∈ S ∧ ∀ i, 0 < q i}) := by
  classical
  let values := sourceRatioSup S '' {q | q ∈ S ∧ ∀ i, 0 < q i}
  have hnonempty : values.Nonempty :=
    ⟨sourceRatioSup S a, ⟨a, ⟨haS, ha⟩, rfl⟩⟩
  have hnonnegative : ∀ value ∈ values, 0 ≤ value := by
    rintro value ⟨y, ⟨hyS, hypositive⟩, rfl⟩
    have hle := ratioObjective_le_sourceRatioSup S hcompact y y hyS
    rw [ratioObjective_self_of_pos (fun i => (hypositive i).ne')] at hle
    exact (Nat.cast_nonneg N).trans hle
  have hinf_nonnegative : 0 ≤ sInf values := le_csInf hnonempty hnonnegative
  obtain ⟨y, hyS, hypositive, hybound⟩ :=
    (positive_sourceRatioInf_le_iff_attained S hcompact haS ha hinf_nonnegative).mp le_rfl
  have hsup : sourceRatioSup S y ≤ sInf values := by
    unfold sourceRatioSup
    apply csSup_le (s := (ratioObjective y) '' S) ⟨ratioObjective y a, ⟨a, haS, rfl⟩⟩
    rintro value ⟨q, hq, rfl⟩
    exact hybound q hq
  have hinf : sInf values ≤ sourceRatioSup S y :=
    csInf_le (bddBelow_positive_sourceRatioSup_image S hcompact)
      ⟨y, ⟨hyS, hypositive⟩, rfl⟩
  exact ⟨y, hyS, hypositive, le_antisymm hsup hinf⟩

/-- The literal source infimum over the positive-score nonnegative unit ball. -/
noncomputable def sourcePositiveBallRatioInf
    {D N : ℕ} (users : Fin N → Content D) (ν : SourceNorm D) (β : ℝ) : ℝ :=
  let S := {y : Fin N → ℝ |
    InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y}
  sInf ((fun p : Content D => sourceRatioSup S (fun i => (score (users i) p) ^ β)) ''
    {p | NonnegativeContent p ∧ ν.norm p ≤ 1 ∧ ∀ i, 0 < score (users i) p})

/-- Positive powered source rows are exactly the image of the positive-score source ball. -/
theorem positive_powered_rows_eq_sourceBall_image
    {D N : ℕ} (users : Fin N → Content D) (ν : SourceNorm D)
    {β : ℝ} (hβ : 0 < β) (husers : ∀ i, NonnegativeContent (users i)) :
    {y : Fin N → ℝ |
      InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y ∧
        ∀ i, 0 < y i} =
      (fun p : Content D => fun i => (score (users i) p) ^ β) ''
        {p | NonnegativeContent p ∧ ν.norm p ≤ 1 ∧ ∀ i, 0 < score (users i) p} := by
  ext y
  constructor
  · rintro ⟨⟨base, ⟨p, ⟨hpnonnegative, hpnorm⟩, hbase⟩, hy⟩, hypositive⟩
    have hyvalue : y = fun i => (score (users i) p) ^ β := by
      rw [hy, hbase]
    refine ⟨p, ⟨hpnonnegative, hpnorm, ?_⟩, hyvalue.symm⟩
    intro i
    have hscore : 0 ≤ score (users i) p :=
      score_nonneg_of_nonnegative (husers i) hpnonnegative
    by_contra hnotpositive
    have hzero : score (users i) p = 0 := le_antisymm (le_of_not_gt hnotpositive) hscore
    have hpowered := hypositive i
    rw [hyvalue] at hpowered
    change 0 < (score (users i) p) ^ β at hpowered
    rw [hzero, Real.zero_rpow hβ.ne'] at hpowered
    exact (lt_irrefl 0) hpowered
  · rintro ⟨p, ⟨hpnonnegative, hpnorm, hppositive⟩, rfl⟩
    exact ⟨⟨fun i => score (users i) p, ⟨p, ⟨hpnonnegative, hpnorm⟩, rfl⟩, rfl⟩,
      fun i => Real.rpow_pos_of_pos (hppositive i) β⟩

/--
The source positive-ball infimum condition supplies an attained positive
direction with the required ratio bound. No minimizer is assumed.
-/
theorem sourcePositiveBallRatioInf_le_iff_attained
    {D N : ℕ} [Nonempty (Fin N)]
    (users : Fin N → Content D) (ν : SourceNorm D) {β : ℝ}
    (hβ : 0 < β) (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hcompact : SourceNormCompactSublevels ν) :
    sourcePositiveBallRatioInf users ν β ≤ (N : ℝ) ↔
      ∃ p : Content D, NonnegativeContent p ∧ ν.norm p ≤ 1 ∧
        (∀ i, 0 < score (users i) p) ∧
        ∀ y' : Fin N → ℝ,
          InPoweredUnitImage users (fun q => NonnegativeContent q ∧ ν.norm q ≤ 1) β y' →
          ratioObjective (fun i => (score (users i) p) ^ β) y' ≤ (N : ℝ) := by
  classical
  let S := {y : Fin N → ℝ |
    InPoweredUnitImage users (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β y}
  let positiveBall := {p : Content D |
    NonnegativeContent p ∧ ν.norm p ≤ 1 ∧ ∀ i, 0 < score (users i) p}
  let powered := fun p : Content D => fun i => (score (users i) p) ^ β
  have hScompact : IsCompact S :=
    isCompact_inPoweredUnitImage_of_compactSublevels users ν hcompact hβ.le
  obtain ⟨a0, ha0nonnegative, ha0norm, ha0positive⟩ :=
    SourceNorm.exists_nonnegative_unit_direction_positive_score_of_nonnegative_nonzero_users
      ν husers husers_nonzero
  have haS : powered a0 ∈ S :=
    ⟨fun i => score (users i) a0, ⟨a0, ⟨ha0nonnegative, ha0norm.le⟩, rfl⟩, rfl⟩
  have hapositive : ∀ i, 0 < powered a0 i :=
    fun i => Real.rpow_pos_of_pos (ha0positive i) β
  have hrows : {y | y ∈ S ∧ ∀ i, 0 < y i} = powered '' positiveBall :=
    positive_powered_rows_eq_sourceBall_image users ν hβ husers
  have hvalues : sourceRatioSup S '' {y | y ∈ S ∧ ∀ i, 0 < y i} =
      (fun p : Content D => sourceRatioSup S (powered p)) '' positiveBall := by
    rw [hrows, Set.image_image]
  change sInf ((fun p : Content D => sourceRatioSup S (powered p)) '' positiveBall) ≤
    (N : ℝ) ↔ _
  rw [← hvalues, positive_sourceRatioInf_le_iff_attained S hScompact haS hapositive
    (Nat.cast_nonneg N)]
  constructor
  · rintro ⟨y, hyS, hypositive, hybound⟩
    have hyimage : y ∈ powered '' positiveBall := by
      rw [← hrows]
      exact ⟨hyS, hypositive⟩
    obtain ⟨p, ⟨hpnonnegative, hpnorm, hppositive⟩, hpvalue⟩ := hyimage
    refine ⟨p, hpnonnegative, hpnorm, hppositive, ?_⟩
    intro y' hy'
    change ratioObjective (powered p) y' ≤ (N : ℝ)
    rw [hpvalue]
    exact hybound y' hy'
  · rintro ⟨p, hpnonnegative, hpnorm, hppositive, hpbound⟩
    have hpimage : powered p ∈ powered '' positiveBall :=
      ⟨p, ⟨hpnonnegative, hpnorm, hppositive⟩, rfl⟩
    rw [← hrows] at hpimage
    exact ⟨powered p, hpimage.1, hpimage.2, hpbound⟩

/--
Lemma `conditiongen` with its source infimum, using the zero-safe support-genre
convention. The positive minimizer follows from compactness and the source
nonzero-user conditions rather than being supplied as a hypothesis.
-/
theorem source_singleGenre_equilibrium_iff_positiveBallRatioInf
    {D N P : ℕ} [Nonempty (Fin N)] [Nonempty (Fin P)] [Nontrivial (Fin P)]
    (users : Fin N → Content D) (ν : SourceNorm D) {β : ℝ}
    (hβ : 0 < β) (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i))
    (hperturb : SourceNormPerturbationContinuous ν)
    (hcompact : SourceNormCompactSublevels ν) (hcontinuous : Continuous ν.norm) :
    (∃ (μ : MixedContentStrategy D) (genre : Content D),
      SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ ∧
      SourceNonzeroSupportGenres ν μ = ({genre} : Set (Content D))) ↔
      sourcePositiveBallRatioInf users ν β ≤ (N : ℝ) := by
  classical
  rw [sourcePositiveBallRatioInf_le_iff_attained users ν hβ husers husers_nonzero hcompact]
  constructor
  · rintro ⟨μ, genre, hnash, hgenres⟩
    have hcost : PerturbationCostContinuous (normRpowCost ν β) :=
      perturbationCostContinuous_normRpowCost ν hβ.le hperturb
    obtain ⟨p0, hp0, hp0nonzero⟩ :=
      sourceSymmetricMixedNash_exists_nonzero_support_of_nonzero_users
        hnash husers husers_nonzero hcost
    have hgenre_norm : ν.norm genre = 1 :=
      sourceNorm_genre_eq_one_of_singleton_nonzeroSupportGenres_of_exists
        hgenres.le ⟨p0, hp0, hp0nonzero⟩
    have hgenre_nonnegative : NonnegativeContent genre :=
      genre_nonnegative_of_singleton_nonzeroSupportGenres_of_exists
        hgenres.le ⟨p0, hp0, hp0nonzero⟩ hnash.2.1
    have hgenre_score : ∀ i, 0 < score (users i) genre :=
      sourceSymmetricMixedNash_genre_score_pos_of_singleton_nonzeroSupportGenres_of_nonzero_users
        hnash hgenres.le husers husers_nonzero hcost
    have heq : μ = singleGenreContentLaw N P β genre :=
      sourceSymmetricMixedNash_eq_singleGenreContentLaw_of_compactSublevels_of_singleton_nonzeroSupportGenres_of_nonzero_users
        (j := Classical.choice (inferInstance : Nonempty (Fin P))) hnash
        hgenres.le husers husers_nonzero hperturb hβ hcompact hcontinuous
    rw [heq] at hnash
    exact ⟨genre, hgenre_nonnegative, hgenre_norm.le, hgenre_score,
      (singleGenreContentLaw_sourceSymmetricMixedNash_iff_ball_directionCondition
        ν hβ hgenre_norm hgenre_nonnegative husers hgenre_score).mp hnash⟩
  · rintro ⟨p, hp_nonnegative, hp_norm, hp_score, hcondition⟩
    have hp_nonzero : NonzeroContent p := nonzeroContent_of_positive_score hp_score
    refine ⟨singleGenreContentLaw N P β (SourceNorm.normalizedContent ν p),
      SourceNorm.normalizedContent ν p, ?_, ?_⟩
    · exact singleGenreContentLaw_is_sourceSymmetricMixedNash_of_positive_ball_condition
        ν hβ husers hp_nonnegative hp_norm hp_score hcondition
    · exact singleGenreContentLaw_nonzeroSupportGenres_eq_singleton ν hβ
        (SourceNorm.norm_normalizedContent_eq_one ν hp_nonzero)

/--
For an ordinary finite-dimensional mathematical norm, the source positive-ball
infimum condition is equivalent to a singleton-genre symmetric equilibrium.
All norm regularity is derived from the norm and its linear coordinates.
-/
theorem source_singleGenre_equilibrium_iff_positiveBallRatioInf_of_finiteDimensionalNorm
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
      sourcePositiveBallRatioInf users (SourceNorm.ofFiniteDimensionalNorm coordinates) β ≤
        (N : ℝ) := by
  exact source_singleGenre_equilibrium_iff_positiveBallRatioInf users
    (SourceNorm.ofFiniteDimensionalNorm coordinates) hβ husers husers_nonzero
    (SourceNorm.ofFiniteDimensionalNorm_perturbationContinuous coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_compactSublevels coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates)

end JGS23SupplySideRecommenderSystems

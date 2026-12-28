import JGS23SupplySideRecommenderSystems.MainTheorems
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-dimensional mathematical norms in the source game

A linear coordinate identification with a finite-dimensional real normed space
induces the source content norm. Continuity, compact radius sublevels,
convexity and perturbation continuity follow from the mathematical norm.
They are therefore derived properties of this source model.
-/

namespace JGS23SupplySideRecommenderSystems

open MeasureTheory

namespace SourceNorm

/-- A mathematical norm expressed in the source's finite content coordinates. -/
noncomputable def ofFiniteDimensionalNorm
    {D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) : SourceNorm D where
  norm := fun p => ‖coordinates p‖
  nonneg := fun p => norm_nonneg _
  pos_of_nonzero := by
    intro p hp
    obtain ⟨d, hd⟩ := hp
    have hpne : p ≠ 0 := by
      intro hzero
      apply hd
      simp [hzero]
    apply norm_pos_iff.mpr
    intro hzero
    exact hpne (coordinates.injective (by simpa using hzero))
  scale_nonneg := by
    intro a p ha
    change ‖coordinates (a • p)‖ = a * ‖coordinates p‖
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

/-- Linear coordinates and a finite-dimensional norm give a continuous source norm. -/
theorem ofFiniteDimensionalNorm_continuous
    {D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (coordinates : Content D ≃ₗ[ℝ] E) :
    Continuous (ofFiniteDimensionalNorm coordinates).norm := by
  exact coordinates.toContinuousLinearEquiv.continuous.norm

/-- Every closed radius sublevel of the induced mathematical norm is compact. -/
theorem ofFiniteDimensionalNorm_compactSublevels
    {D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (coordinates : Content D ≃ₗ[ℝ] E) :
    SourceNormCompactSublevels (ofFiniteDimensionalNorm coordinates) := by
  intro R
  have hcompact :=
    coordinates.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr
      (isCompact_closedBall (0 : E) R)
  have heq : coordinates.toContinuousLinearEquiv.toHomeomorph ⁻¹'
      Metric.closedBall (0 : E) R = {p | ‖coordinates p‖ ≤ R} := by
    ext p
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_setOf_eq]
    rfl
  change IsCompact {p | ‖coordinates p‖ ≤ R}
  rw [← heq]
  exact hcompact

/-- The norm triangle inequality gives convex source radius sublevels. -/
theorem ofFiniteDimensionalNorm_convexSublevels
    {D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) :
    SourceNormConvexSublevels (ofFiniteDimensionalNorm coordinates) := by
  apply sourceNormConvexSublevels_of_triangle
  intro p q
  change ‖coordinates (p + q)‖ ≤ ‖coordinates p‖ + ‖coordinates q‖
  rw [map_add]
  exact norm_add_le _ _

/-- Mathematical norms are continuous along the paper's positive perturbation rays. -/
theorem ofFiniteDimensionalNorm_perturbationContinuous
    {D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (coordinates : Content D ≃ₗ[ℝ] E) :
    SourceNormPerturbationContinuous (ofFiniteDimensionalNorm coordinates) := by
  intro p u
  have hcontinuous : Continuous (fun ε : ℝ =>
      (ofFiniteDimensionalNorm coordinates).norm (fun d => p d + ε * u d)) :=
    (ofFiniteDimensionalNorm_continuous coordinates).comp
      (continuous_pi fun d => continuous_const.add (continuous_id.mul continuous_const))
  have htend : Filter.Tendsto
      (fun ε : ℝ =>
        (ofFiniteDimensionalNorm coordinates).norm (fun d => p d + ε * u d))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((ofFiniteDimensionalNorm coordinates).norm (fun d => p d + 0 * u d))) :=
    hcontinuous.continuousAt.continuousWithinAt.tendsto
  simpa only [zero_mul, add_zero] using htend

end SourceNorm

/--
The source's cone-restricted dual norm of a user vector: its largest score
against a nonnegative unit-cost production action.  The source writes this
quantity as `||u||_*`; it is not in general the ordinary primal cost norm of
the user vector.
-/
noncomputable def sourcePositiveConeDualNorm {D : ℕ} (ν : SourceNorm D)
    (u : Content D) : ℝ :=
  sSup {z : ℝ | ∃ p : Content D,
    NonnegativeContent p ∧ ν.norm p ≤ 1 ∧ z = score u p}

/-- Source user normalization by the cone-restricted dual norm. -/
noncomputable def sourcePositiveConeDualNormalizedContent {D : ℕ}
    (ν : SourceNorm D) (u : Content D) : Content D :=
  scaleContent (sourcePositiveConeDualNorm ν u)⁻¹ u

/--
For each raw user, a positive-cone support direction is a nonnegative
unit-cost action attaining that user's maximum score over the nonnegative unit
ball.  This is deliberately a *cone-restricted* support value: the paper's
production actions are nonnegative.  It is precisely the cone-restricted dual
norm used in the source's `betageneral` display, and need not agree with the
ordinary primal norm of an arbitrary source norm.
-/
def SourcePositiveConeSupportDirections {D N : ℕ} (users : Fin N → Content D)
    (ν : SourceNorm D) (direction : Fin N → Content D) : Prop :=
  ∀ i : Fin N, NonnegativeContent (direction i) ∧ ν.norm (direction i) = 1 ∧
    0 < score (users i) (direction i) ∧
    ∀ q : Content D, NonnegativeContent q → ν.norm q ≤ 1 →
      score (users i) q ≤ score (users i) (direction i)

/--
Every certified positive-cone support direction realizes the corresponding
source cone-dual norm exactly.
-/
theorem sourcePositiveConeDualNorm_eq_score_of_sourcePositiveConeSupportDirections
    {D N : ℕ} {users : Fin N → Content D} {ν : SourceNorm D}
    {direction : Fin N → Content D}
    (hdirection : SourcePositiveConeSupportDirections users ν direction)
    (i : Fin N) :
    sourcePositiveConeDualNorm ν (users i) = score (users i) (direction i) := by
  unfold sourcePositiveConeDualNorm
  apply le_antisymm
  · apply csSup_le
    · exact ⟨score (users i) (direction i), direction i, (hdirection i).1,
        (hdirection i).2.1.le, rfl⟩
    · intro z hz
      rcases hz with ⟨p, hp_nonnegative, hp_norm, hz⟩
      rw [hz]
      exact (hdirection i).2.2.2 p hp_nonnegative hp_norm
  · apply le_csSup
    · refine ⟨score (users i) (direction i), ?_⟩
      intro z hz
      rcases hz with ⟨p, hp_nonnegative, hp_norm, hz⟩
      rw [hz]
      exact (hdirection i).2.2.2 p hp_nonnegative hp_norm
    · exact ⟨direction i, (hdirection i).1, (hdirection i).2.1.le, rfl⟩

/--
Positive-cone support normalization of the raw user vectors.  When the
directions satisfy `SourcePositiveConeSupportDirections`, its denominator is
exactly the attained positive-cone support value for that user.
-/
noncomputable def positiveConeSupportNormalizedUsers {D N : ℕ}
    (users : Fin N → Content D) (direction : Fin N → Content D) : Fin N → Content D :=
  fun i => scaleContent (score (users i) (direction i))⁻¹ (users i)

/--
The support-normalized user vector is definitionally the user divided by the
source cone-dual norm once a maximizing direction has been constructed.
-/
theorem positiveConeSupportNormalizedUsers_eq_sourcePositiveConeDualNormalized
    {D N : ℕ} {users : Fin N → Content D} {ν : SourceNorm D}
    {direction : Fin N → Content D}
    (hdirection : SourcePositiveConeSupportDirections users ν direction) :
    positiveConeSupportNormalizedUsers users direction =
      fun i => sourcePositiveConeDualNormalizedContent ν (users i) := by
  funext i
  unfold positiveConeSupportNormalizedUsers sourcePositiveConeDualNormalizedContent
  rw [sourcePositiveConeDualNorm_eq_score_of_sourcePositiveConeSupportDirections
    hdirection i]

/--
The source max--min bound on nonnegative unit-cost production directions.
-/
def SourceNonnegativeUnitDirectionQUpperBound {D N : ℕ}
    (users : Fin N → Content D) (ν : SourceNorm D) (Q : ℝ) : Prop :=
  ∀ p : Content D, NonnegativeContent p → ν.norm p = 1 →
    ∃ i : Fin N, score (users i) p ≤ Q

/-- An ambient unit-direction bound also bounds every source production direction. -/
theorem SourceUnitDirectionQUpperBound.nonnegative
    {D N : ℕ} {users : Fin N → Content D} {ν : SourceNorm D} {Q : ℝ}
    (hQupper : SourceUnitDirectionQUpperBound users ν Q) :
    SourceNonnegativeUnitDirectionQUpperBound users ν Q := by
  intro p _hp hp_norm
  exact hQupper p hp_norm

/-- A minimum-score user bounds the score of every nonnegative content action. -/
theorem sourceMinDirectionSet_bound_of_nonnegativeQUpper
    {D N : ℕ} {users : Fin N → Content D} {ν : SourceNorm D} {Q : ℝ}
    (hQupper : SourceNonnegativeUnitDirectionQUpperBound users ν Q)
    (i : Fin N) (p : Content D) (hp_nonnegative : NonnegativeContent p)
    (hpmin : p ∈ SourceMinDirectionSet users ν i) :
    score (users i) p ≤ Q * ν.norm p := by
  by_cases hp : NonzeroContent p
  · obtain ⟨k, hkQ⟩ := hQupper (SourceNorm.normalizedContent ν p)
      (SourceNorm.normalizedContent_nonnegative ν hp_nonnegative)
      (SourceNorm.norm_normalizedContent_eq_one ν hp)
    have hscore_norm_le :=
      mul_le_mul_of_nonneg_left ((hpmin k).trans hkQ) (ν.nonneg p)
    rw [SourceNorm.score_eq_norm_mul_score_normalizedContent ν (users i) hp]
    simpa only [mul_comm] using hscore_norm_le
  · have hp_zero : p = 0 := content_eq_zero_of_not_nonzeroContent hp
    subst p
    simp

/--
The bounded minimum-direction event guarantees a winning deviation almost
everywhere when the opponent law is concentrated on source production actions.
The cover and product-event probabilities are the existing ambient ones; only
their score bound is restricted to the full-measure nonnegative action domain.
-/
theorem expectedUsersWonAgainstSymmetricMixed_lower_bound_of_nonnegative_bounded_source_min_direction_event
    {D N P : ℕ} {users : Fin N → Content D} {ν : SourceNorm D}
    {i : Fin N} {j : Fin P}
    {μ : MixedContentStrategy D} [MeasureTheory.IsFiniteMeasure μ]
    {p : Content D} {Q R : ℝ}
    (hE : MeasurableSet
      (AllOtherProducersInBoundedSourceMinDirectionSet j users i ν R))
    (hint : MeasureTheory.Integrable
      (fun profile : Fin P → Content D =>
        usersWon users (deviateProfile profile j p) j)
      (MeasureTheory.Measure.pi (fun _ : Fin P => μ)))
    (hae_nonnegative : ∀ᵐ q ∂μ, NonnegativeContent q)
    (hQupper : SourceNonnegativeUnitDirectionQUpperBound users ν Q)
    (hQ_nonneg : 0 ≤ Q)
    (hdev_score : Q * R < score (users i) p) :
    (MeasureTheory.Measure.pi (fun _ : Fin P => μ)).real
        (AllOtherProducersInBoundedSourceMinDirectionSet j users i ν R) ≤
      ExpectedUsersWonAgainstSymmetricMixed users j p μ := by
  classical
  have hae_profile : ∀ᵐ profile ∂MeasureTheory.Measure.pi (fun _ : Fin P => μ),
      ∀ k : Fin P, NonnegativeContent (profile k) := by
    exact Filter.eventually_all.mpr fun k =>
      MeasureTheory.Measure.tendsto_eval_ae_ae.eventually hae_nonnegative
  have hevent : ∀ᵐ profile ∂MeasureTheory.Measure.pi (fun _ : Fin P => μ),
      profile ∈ AllOtherProducersInBoundedSourceMinDirectionSet j users i ν R →
        (1 : ℝ) ≤ usersWon users (deviateProfile profile j p) j := by
    filter_upwards [hae_profile] with profile hprofile_nonnegative hprofile
    have hstrict : StrictWinner (users i) (deviateProfile profile j p) j := by
      intro k hk
      have hprofile_k : profile k ∈ BoundedSourceMinDirectionSet users ν i R :=
        hprofile k hk
      have hscore_le_norm := sourceMinDirectionSet_bound_of_nonnegativeQUpper
        hQupper i (profile k) (hprofile_nonnegative k) hprofile_k.1
      have hscore_lt : score (users i) (profile k) < score (users i) p :=
        lt_of_le_of_lt
          (hscore_le_norm.trans (mul_le_mul_of_nonneg_left hprofile_k.2 hQ_nonneg))
          hdev_score
      rw [deviateProfile_of_ne profile p hk, deviateProfile_self]
      exact hscore_lt
    have hshare := tieShare_eq_one_of_strictWinner hstrict
    simpa only [usersWon, hshare] using
      (Finset.single_le_sum
        (fun i' _hi' => tieShare_nonneg (users i') (deviateProfile profile j p) j)
        (Finset.mem_univ i))
  simpa only [one_mul] using
    (expectedUsersWonAgainstSymmetricMixed_lower_bound_of_event
      hE hint hevent (show (0 : ℝ) ≤ 1 by norm_num))

/--
The source max--min `Q` upper bound written directly with the cone-dual
normalized users.  This is the correction of the printed primal-norm
normalization in Proposition `utility`; it makes no choice of support
maximizers part of the statement.
-/
def SourcePositiveConeDualQUpperBound {D N : ℕ} (users : Fin N → Content D)
    (ν : SourceNorm D) (Q : ℝ) : Prop :=
  SourceNonnegativeUnitDirectionQUpperBound
    (fun i => sourcePositiveConeDualNormalizedContent ν (users i)) ν Q

/--
The source max--min quantity with cone-dual user denominators and
nonnegative content directions.  The maximum is taken over the paper's global
production domain and recorded by `sSup` without choosing an argmax.
-/
noncomputable def sourcePositiveConeDualQValue {D N : ℕ}
    (users : Fin N → Content D) (ν : SourceNorm D) : ℝ :=
  sSup {q : ℝ | ∃ p : Content D, NonnegativeContent p ∧ ν.norm p ≤ 1 ∧
    ∀ i : Fin N,
      q ≤ score (sourcePositiveConeDualNormalizedContent ν (users i)) p}

/--
The repaired max--min upper-bound premise: normalize each user by its attained
positive-cone support value, then impose the paper's nonnegative-unit-direction `Q`
upper bound.  The existential is intentional: different maximizing directions
give the same support values, and no arbitrary tie-breaking is part of the
source statement.  This is the source's already-defined positive-cone dual
normalization, expressed through an attained maximizer rather than a hidden
max operator.
-/
def SourcePositiveConeSupportQUpperBound {D N : ℕ} (users : Fin N → Content D)
    (ν : SourceNorm D) (Q : ℝ) : Prop :=
  ∃ direction : Fin N → Content D,
    SourcePositiveConeSupportDirections users ν direction ∧
      SourceNonnegativeUnitDirectionQUpperBound
        (positiveConeSupportNormalizedUsers users direction) ν Q

/--
Finite-dimensional norm compactness attains every raw nonnegative user's
positive-cone support value.  A nonzero nonnegative user has a strictly
positive feasible score, so the maximizing direction may be chosen on the
unit sphere and is suitable for the source game's nonnegative action domain.
-/
theorem exists_sourcePositiveConeSupportDirections_of_finiteDimensionalNorm
    {D N : ℕ} [Nonempty (Fin N)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D}
    (husers_nonnegative : ∀ i : Fin N, NonnegativeContent (users i))
    (husers_nonzero : ∀ i : Fin N, NonzeroContent (users i)) :
    ∃ direction : Fin N → Content D,
      SourcePositiveConeSupportDirections users
        (SourceNorm.ofFiniteDimensionalNorm coordinates) direction := by
  classical
  let ν := SourceNorm.ofFiniteDimensionalNorm coordinates
  let unitSet : Set (Content D) :=
    {p | NonnegativeContent p ∧ ν.norm p = 1}
  have hunitSet_compact : IsCompact unitSet := by
    have hsublevel := SourceNorm.ofFiniteDimensionalNorm_compactSublevels coordinates 1
    have hnorm_closed : IsClosed {p : Content D | ν.norm p = 1} := by
      exact isClosed_singleton.preimage
        (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates)
    convert (hsublevel.inter_right isClosed_nonnegativeContentSet).inter_right hnorm_closed using 1
    ext p
    simp only [unitSet, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hp_nonnegative, hp_norm⟩
      exact ⟨⟨hp_norm.le, hp_nonnegative⟩, hp_norm⟩
    · rintro ⟨⟨_hp_le, hp_nonnegative⟩, hp_norm⟩
      exact ⟨hp_nonnegative, hp_norm⟩
  have hperUser : ∀ i : Fin N, ∃ p : Content D,
      NonnegativeContent p ∧ ν.norm p = 1 ∧ 0 < score (users i) p ∧
        ∀ q : Content D, NonnegativeContent q → ν.norm q ≤ 1 →
          score (users i) q ≤ score (users i) p := by
    intro i
    let u := users i
    let d := SourceNorm.normalizedContent ν u
    have hu_score_pos : 0 < score u u :=
      score_self_pos_of_nonnegative_nonzero (husers_nonnegative i) (husers_nonzero i)
    have hd_nonnegative : NonnegativeContent d := by
      dsimp [d]
      exact SourceNorm.normalizedContent_nonnegative ν (husers_nonnegative i)
    have hd_norm : ν.norm d = 1 := by
      dsimp [d]
      exact SourceNorm.norm_normalizedContent_eq_one ν (husers_nonzero i)
    have hd_score_pos : 0 < score u d := by
      dsimp [d]
      exact SourceNorm.score_normalizedContent_pos_of_score_pos ν u
        (husers_nonzero i) hu_score_pos
    have hunitSet_nonempty : unitSet.Nonempty := ⟨d, hd_nonnegative, hd_norm⟩
    obtain ⟨p, hp_unitSet, hp_max⟩ := hunitSet_compact.exists_isMaxOn
      hunitSet_nonempty (continuous_score_right u).continuousOn
    refine ⟨p, hp_unitSet.1, hp_unitSet.2, ?_, ?_⟩
    · exact lt_of_lt_of_le hd_score_pos (hp_max ⟨hd_nonnegative, hd_norm⟩)
    · intro q hq_nonnegative hq_norm
      exact SourceNorm.score_le_of_nonnegative_unit_direction_maximizer ν
        (husers_nonnegative i)
        (lt_of_lt_of_le hd_score_pos (hp_max ⟨hd_nonnegative, hd_norm⟩))
        (fun q hq_nonnegative hq_unit => hp_max ⟨hq_nonnegative, hq_unit⟩)
        hq_nonnegative hq_norm
  choose direction hdirection_nonnegative hdirection_norm hdirection_score
    hdirection_max using hperUser
  exact ⟨direction, fun i =>
    ⟨hdirection_nonnegative i, hdirection_norm i, hdirection_score i,
      hdirection_max i⟩⟩

/--
In the finite-dimensional source model, the direction-free cone-dual `Q`
condition supplies the maximizer-witnessed form used by the profitable
deviation proof.
-/
theorem sourcePositiveConeSupportQUpperBound_of_sourcePositiveConeDualQUpperBound_of_finiteDimensionalNorm
    {D N : ℕ} [Nonempty (Fin N)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) {users : Fin N → Content D} {Q : ℝ}
    (husers_nonnegative : ∀ i : Fin N, NonnegativeContent (users i))
    (husers_nonzero : ∀ i : Fin N, NonzeroContent (users i))
    (hQupper : SourcePositiveConeDualQUpperBound users
      (SourceNorm.ofFiniteDimensionalNorm coordinates) Q) :
    SourcePositiveConeSupportQUpperBound users
      (SourceNorm.ofFiniteDimensionalNorm coordinates) Q := by
  obtain ⟨direction, hdirection⟩ :=
    exists_sourcePositiveConeSupportDirections_of_finiteDimensionalNorm
      coordinates husers_nonnegative husers_nonzero
  refine ⟨direction, hdirection, ?_⟩
  rw [positiveConeSupportNormalizedUsers_eq_sourcePositiveConeDualNormalized hdirection]
  exact hQupper

/--
For a finite-dimensional source norm, the corrected displayed max--min value
is a nonnegative bound on every nonnegative unit direction.  This exposes the two facts
used by the profitable-deviation proof without changing the source display to
an arbitrary chosen maximizer.
-/
theorem sourcePositiveConeDualQUpperBound_and_nonneg_of_finiteDimensionalNorm
    {D N : ℕ} [Nonempty (Fin N)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) {users : Fin N → Content D} :
    SourcePositiveConeDualQUpperBound users
      (SourceNorm.ofFiniteDimensionalNorm coordinates)
      (sourcePositiveConeDualQValue users
        (SourceNorm.ofFiniteDimensionalNorm coordinates)) ∧
      0 ≤ sourcePositiveConeDualQValue users
        (SourceNorm.ofFiniteDimensionalNorm coordinates) := by
  classical
  let ν := SourceNorm.ofFiniteDimensionalNorm coordinates
  let S : Set ℝ := {q : ℝ | ∃ p : Content D, NonnegativeContent p ∧ ν.norm p ≤ 1 ∧
    ∀ i : Fin N,
      q ≤ score (sourcePositiveConeDualNormalizedContent ν (users i)) p}
  have hball_compact : IsCompact {p : Content D | ν.norm p ≤ 1} := by
    simpa [ν] using SourceNorm.ofFiniteDimensionalNorm_compactSublevels coordinates 1
  have hbounded : BddAbove S := by
    let i0 : Fin N := Classical.choice inferInstance
    obtain ⟨bound, hbound⟩ :=
      (hball_compact.image_of_continuousOn
        (continuous_score_right
          (sourcePositiveConeDualNormalizedContent ν (users i0))).continuousOn).bddAbove
    refine ⟨bound, ?_⟩
    intro q hq
    rcases hq with ⟨p, _hp_nonnegative, hp_norm, hq⟩
    exact (hq i0).trans (hbound ⟨p, hp_norm, rfl⟩)
  have hzero_mem : (0 : ℝ) ∈ S := by
    refine ⟨0, zeroContent_nonnegative, ?_, ?_⟩
    · rw [SourceNorm.norm_zero]
      norm_num
    · intro i
      simp
  have hvalue : sourcePositiveConeDualQValue users ν = sSup S := by
    rfl
  constructor
  · intro p hp_nonnegative hp_norm
    obtain ⟨i, _hi, hmin⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin N))
      (fun i : Fin N => score (sourcePositiveConeDualNormalizedContent ν (users i)) p)
      Finset.univ_nonempty
    let q := score (sourcePositiveConeDualNormalizedContent ν (users i)) p
    have hq_mem : q ∈ S := by
      refine ⟨p, hp_nonnegative, le_of_eq hp_norm, ?_⟩
      intro k
      exact hmin k (Finset.mem_univ k)
    refine ⟨i, ?_⟩
    change q ≤ sourcePositiveConeDualQValue users ν
    rw [hvalue]
    exact le_csSup hbounded hq_mem
  · change 0 ≤ sourcePositiveConeDualQValue users ν
    rw [hvalue]
    exact le_csSup hbounded hzero_mem

/-- The support-normalized user scores one at its own cone-support direction. -/
theorem score_positiveConeSupportNormalizedUsers_direction_eq_one
    {D N : ℕ} {users : Fin N → Content D} {ν : SourceNorm D}
    {direction : Fin N → Content D}
    (hdirection : SourcePositiveConeSupportDirections users ν direction)
    (i : Fin N) :
    score (positiveConeSupportNormalizedUsers users direction i) (direction i) = 1 := by
  rw [positiveConeSupportNormalizedUsers, score_scaleUser]
  exact inv_mul_cancel₀ (ne_of_gt (hdirection i).2.2.1)

/--
For one source user, the cone-dual-normalized max--min quantity is at least
one.  The user's own nonnegative unit-cost support direction witnesses that
lower bound.  Thus the repaired strict condition in Proposition `utility`
cannot hold in the homogeneous one-user regime, as it should not: its
threshold is exactly one there.
-/
theorem one_le_sourcePositiveConeDualQValue_of_singleUser_finiteDimensionalNorm
    {D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) {user : Content D}
    (huser_nonnegative : NonnegativeContent user)
    (huser_nonzero : NonzeroContent user) :
    1 ≤ sourcePositiveConeDualQValue (fun _ : Fin 1 => user)
      (SourceNorm.ofFiniteDimensionalNorm coordinates) := by
  let users : Fin 1 → Content D := fun _ => user
  let ν := SourceNorm.ofFiniteDimensionalNorm coordinates
  obtain ⟨direction, hdirection⟩ :=
    exists_sourcePositiveConeSupportDirections_of_finiteDimensionalNorm
      coordinates (users := users)
      (by intro i; exact huser_nonnegative)
      (by intro i; exact huser_nonzero)
  obtain ⟨hQupper, _⟩ :=
    sourcePositiveConeDualQUpperBound_and_nonneg_of_finiteDimensionalNorm
      coordinates (users := users)
  obtain ⟨i, hi⟩ := hQupper (direction 0) (hdirection 0).1 (hdirection 0).2.1
  have hi_zero : i = 0 := Subsingleton.elim _ _
  subst i
  have hscore :
      score (sourcePositiveConeDualNormalizedContent ν (users 0)) (direction 0) = 1 := by
    simpa only [positiveConeSupportNormalizedUsers_eq_sourcePositiveConeDualNormalized hdirection] using
      (score_positiveConeSupportNormalizedUsers_direction_eq_one hdirection 0)
  change 1 ≤ sourcePositiveConeDualQValue users ν
  calc
    1 = score (sourcePositiveConeDualNormalizedContent ν (users 0)) (direction 0) :=
      hscore.symm
    _ ≤ sourcePositiveConeDualQValue users ν := hi

/-- The repaired Proposition `utility` premise is impossible with one user. -/
theorem not_sourcePositiveConeDualQValue_lt_singleUser_threshold_of_finiteDimensionalNorm
    {D P : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) {user : Content D} {β : ℝ}
    (huser_nonnegative : NonnegativeContent user)
    (huser_nonzero : NonzeroContent user) :
    ¬ sourcePositiveConeDualQValue (fun _ : Fin 1 => user)
        (SourceNorm.ofFiniteDimensionalNorm coordinates) <
      (1 / (1 : ℝ)) ^ ((P : ℝ) / β) := by
  simpa using not_lt_of_ge
    (one_le_sourcePositiveConeDualQValue_of_singleUser_finiteDimensionalNorm
      coordinates huser_nonnegative huser_nonzero)

/--
Positive-cone support normalization is an independent positive rescaling of
the raw users, hence it leaves every source mixed allocation unchanged.
-/
theorem expectedUsersWonAgainstSymmetricMixed_positiveConeSupportNormalizedUsers_eq
    {D N P : ℕ} {users : Fin N → Content D} {j : Fin P}
    {p : Content D} {μ : MeasureTheory.Measure (Content D)}
    {ν : SourceNorm D} {direction : Fin N → Content D}
    (hdirection : SourcePositiveConeSupportDirections users ν direction) :
    ExpectedUsersWonAgainstSymmetricMixed
        (positiveConeSupportNormalizedUsers users direction) j p μ =
      ExpectedUsersWonAgainstSymmetricMixed users j p μ := by
  let scale : Fin N → ℝ := fun i => (score (users i) (direction i))⁻¹
  have hscale : ∀ i : Fin N, 0 < scale i := by
    intro i
    exact inv_pos.mpr (hdirection i).2.2.1
  simpa [positiveConeSupportNormalizedUsers, scale] using
    (expectedUsersWonAgainstSymmetricMixed_scaleUsers_pos
      (users := users) (j := j) (p := p) (μ := μ) hscale)

/--
Positive-cone support normalization preserves the source symmetric mixed-Nash
predicate exactly, because its per-user scaling coefficients are positive.
-/
theorem sourceSymmetricMixedNash_positiveConeSupportNormalizedUsers_iff
    {D N P : ℕ} (users : Fin N → Content D) {ν : SourceNorm D}
    {direction : Fin N → Content D} {cost : Content D → ℝ}
    {μ : MixedContentStrategy D}
    (hdirection : SourcePositiveConeSupportDirections users ν direction) :
    SourceSymmetricMixedNash (P := P)
        (positiveConeSupportNormalizedUsers users direction) cost μ ↔
      SourceSymmetricMixedNash (P := P) users cost μ := by
  let scale : Fin N → ℝ := fun i => (score (users i) (direction i))⁻¹
  have hscale : ∀ i : Fin N, 0 < scale i := by
    intro i
    exact inv_pos.mpr (hdirection i).2.2.1
  simpa [positiveConeSupportNormalizedUsers, scale] using
    (sourceSymmetricMixedNash_scaleUsers_pos_iff
      (P := P) users (cost := cost) (μ := μ) hscale)

/--
Positive profit in the source game with positive-cone support-normalized users.
The score bound and the profitable deviation use nonnegative content directions.
-/
theorem sourceSymmetricMixedNash_supportPayoff_pos_of_positiveConeSupportNormalization
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {users : Fin N → Content D} {j : Fin P}
    {ν : SourceNorm D} {μ : MixedContentStrategy D} {p0 : Content D}
    {direction : Fin N → Content D} {β Q : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ)
    (hp0 : p0 ∈ μ.support)
    (hdirection : SourcePositiveConeSupportDirections users ν direction)
    (hνmeasurable : Measurable ν.norm)
    (hQupper : SourceNonnegativeUnitDirectionQUpperBound
      (positiveConeSupportNormalizedUsers users direction) ν Q)
    (hβ : 0 < β) (hQ_nonneg : 0 ≤ Q)
    (hQ : Q < (1 / (N : ℝ)) ^ ((P : ℝ) / β)) :
    0 < SourceMixedPurePayoff
      (ExpectedUsersWonAgainstSymmetricMixed users j)
      (normRpowCost ν β) p0 μ := by
  letI : MeasureTheory.IsProbabilityMeasure μ := hnash.1
  have hno :=
    sourceSymmetricMixedNash_noProfitableNonnegativeDeviation_of_mem_support
      (j := j) hnash hp0
  have hae_support_payoff :=
    ae_sourceMixedPurePayoff_eq_of_sourceSymmetricMixedNash_of_mem_support
      (j := j) hnash hp0
  have hpayoff_nonneg :
      0 ≤ SourceMixedPurePayoff
        (ExpectedUsersWonAgainstSymmetricMixed users j) (normRpowCost ν β) p0 μ := by
    exact le_trans (sourceMixedPurePayoff_zero_nonneg_of_normRpowCost ν hβ)
      (hno (0 : Content D) zeroContent_nonnegative)
  have hae_norm : ∀ᵐ p ∂μ, ν.norm p ≤ (N : ℝ) ^ β⁻¹ := by
    filter_upwards [hae_support_payoff] with p hp
    by_contra hnot
    have hcap : (N : ℝ) ^ β⁻¹ < ν.norm p := lt_of_not_ge hnot
    have hcost : (N : ℝ) < normRpowCost ν β p :=
      normRpowCost_gt_card_of_support_cap_lt_norm ν hβ hcap
    have hpayoff_nonneg_p :
        0 ≤ SourceMixedPurePayoff
          (ExpectedUsersWonAgainstSymmetricMixed users j) (normRpowCost ν β) p μ := by
      rw [hp]
      exact hpayoff_nonneg
    have hupper :
        SourceMixedPurePayoff
            (ExpectedUsersWonAgainstSymmetricMixed users j) (normRpowCost ν β) p μ ≤
          (N : ℝ) - normRpowCost ν β p :=
      sourceMixedPurePayoff_le_card_sub_normRpowCost
        (users := users) (j := j) (μ := μ) ν (β := β) (p := p)
        (integrable_usersWon_deviateProfile_const users j p)
    linarith
  let R : ℝ := (N : ℝ) ^ β⁻¹
  have hsupport : μ.real (SourceSupportBall ν R) = 1 :=
    measureReal_sourceSupportBall_eq_one_of_ae_norm_le hae_norm
  obtain ⟨i, hmass⟩ :=
    exists_bounded_source_min_direction_set_mass_ge_one_div_card
      (positiveConeSupportNormalizedUsers users direction) ν R hsupport
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    have hN_card : 0 < Fintype.card (Fin N) := Fintype.card_pos_iff.mpr inferInstance
    have hN_nat : 0 < N := by simpa using hN_card
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN_nat
    exact Real.rpow_nonneg hN_pos.le _
  have hR : R ^ β ≤ (N : ℝ) := by
    dsimp [R]
    have hN_card : 0 < Fintype.card (Fin N) := Fintype.card_pos_iff.mpr inferInstance
    have hN_nat : 0 < N := by simpa using hN_card
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN_nat
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    rw [← Real.rpow_mul hN_pos.le]
    have hmul : β⁻¹ * β = 1 := by field_simp [hβ_ne]
    rw [hmul, Real.rpow_one]
  have hE :
      MeasurableSet
        (AllOtherProducersInBoundedSourceMinDirectionSet j
          (positiveConeSupportNormalizedUsers users direction) i ν R) :=
    measurableSet_allOtherProducersInBoundedSourceMinDirectionSet
      (measurableSet_boundedSourceMinDirectionSet_of_measurable_norm i hνmeasurable) j
  have hevent_lower :
      (1 / (N : ℝ)) ^ ((P : ℝ) - 1) ≤
        (MeasureTheory.Measure.pi (fun _ : Fin P => μ)).real
          (AllOtherProducersInBoundedSourceMinDirectionSet j
            (positiveConeSupportNormalizedUsers users direction) i ν R) := by
    exact selected_group_event_lower_bound_of_mass_power
      (N := N) (P := P) MeasureTheory.measureReal_nonneg hmass
      (measureReal_allOtherProducersInBoundedSourceMinDirectionSet_eq_rpow
        (μ := μ) j (positiveConeSupportNormalizedUsers users direction) i ν R)
  have hgap : 0 < PositiveProfitGeometryGap N P β Q R :=
    positiveProfitGeometryGap_pos_of_positive_profit_condition_and_support_bound
      hβ hQ_nonneg hR_nonneg hR hQ
  have hprob_gap :
      (Q * R) ^ β <
        (MeasureTheory.Measure.pi (fun _ : Fin P => μ)).real
          (AllOtherProducersInBoundedSourceMinDirectionSet j
            (positiveConeSupportNormalizedUsers users direction) i ν R) := by
    unfold PositiveProfitGeometryGap at hgap
    linarith
  have hthreshold_nonneg : 0 ≤ Q * R := mul_nonneg hQ_nonneg hR_nonneg
  obtain ⟨a, ha_gt, ha_cost⟩ :=
    exists_scale_gt_with_rpow_lt hβ hthreshold_nonneg hprob_gap
  have ha_nonneg : 0 ≤ a := le_trans hthreshold_nonneg ha_gt.le
  let p : Content D := scaleContent a (direction i)
  have hp_nonnegative : NonnegativeContent p := by
    dsimp [p]
    exact scaleContent_nonnegative ha_nonneg (hdirection i).1
  have hdev_score : Q * R <
      score (positiveConeSupportNormalizedUsers users direction i) p := by
    dsimp [p]
    rw [score_scaleContent,
      score_positiveConeSupportNormalizedUsers_direction_eq_one hdirection i, mul_one]
    exact ha_gt
  have hcost : normRpowCost ν β p <
      (MeasureTheory.Measure.pi (fun _ : Fin P => μ)).real
        (AllOtherProducersInBoundedSourceMinDirectionSet j
          (positiveConeSupportNormalizedUsers users direction) i ν R) := by
    dsimp [p, normRpowCost]
    rw [ν.scale_nonneg ha_nonneg, (hdirection i).2.1, mul_one]
    exact ha_cost
  have hexpected_normalized :
      (MeasureTheory.Measure.pi (fun _ : Fin P => μ)).real
          (AllOtherProducersInBoundedSourceMinDirectionSet j
            (positiveConeSupportNormalizedUsers users direction) i ν R) ≤
        ExpectedUsersWonAgainstSymmetricMixed
          (positiveConeSupportNormalizedUsers users direction) j p μ :=
    expectedUsersWonAgainstSymmetricMixed_lower_bound_of_nonnegative_bounded_source_min_direction_event
      (users := positiveConeSupportNormalizedUsers users direction) (ν := ν) (i := i)
      (j := j) (μ := μ) (p := p) (Q := Q) (R := R)
      hE (integrable_usersWon_deviateProfile_const
        (positiveConeSupportNormalizedUsers users direction) j p)
      (by
        filter_upwards [Measure.support_mem_ae] with q hq
        exact hnash.2.1 hq) hQupper hQ_nonneg hdev_score
  have husers_eq :
      ExpectedUsersWonAgainstSymmetricMixed
          (positiveConeSupportNormalizedUsers users direction) j p μ =
        ExpectedUsersWonAgainstSymmetricMixed users j p μ :=
    expectedUsersWonAgainstSymmetricMixed_positiveConeSupportNormalizedUsers_eq hdirection
  have hexpected :
      (MeasureTheory.Measure.pi (fun _ : Fin P => μ)).real
          (AllOtherProducersInBoundedSourceMinDirectionSet j
            (positiveConeSupportNormalizedUsers users direction) i ν R) ≤
        ExpectedUsersWonAgainstSymmetricMixed users j p μ := by
    rw [← husers_eq]
    exact hexpected_normalized
  have hpayoff_pos :
      0 < SourceMixedPurePayoff
        (ExpectedUsersWonAgainstSymmetricMixed users j) (normRpowCost ν β) p μ := by
    unfold SourceMixedPurePayoff
    linarith
  exact lt_of_lt_of_le hpayoff_pos (hno p hp_nonnegative)

/--
Expected-profit form of the positive-cone support normalization argument.
Source Nash supplies the norm cap and support-payoff indifference needed to
identify the paper's diagonal expected profit with a positive support payoff.
-/
theorem sourceSymmetricMixedDiagonalPayoff_pos_of_positiveConeSupportNormalization
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {users : Fin N → Content D} {j : Fin P}
    {ν : SourceNorm D} {μ : MixedContentStrategy D}
    {direction : Fin N → Content D} {β Q : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ)
    (hdirection : SourcePositiveConeSupportDirections users ν direction)
    (hcontinuous : Continuous ν.norm)
    (hQupper : SourceNonnegativeUnitDirectionQUpperBound
      (positiveConeSupportNormalizedUsers users direction) ν Q)
    (hβ : 0 < β) (hQ_nonneg : 0 ≤ Q)
    (hQ : Q < (1 / (N : ℝ)) ^ ((P : ℝ) / β)) :
    0 < SourceSymmetricMixedDiagonalPayoff users (normRpowCost ν β) j μ := by
  letI : MeasureTheory.IsProbabilityMeasure μ := hnash.1
  obtain ⟨p0, hp0⟩ := sourceSymmetricMixedNash_exists_mem_support hnash
  have hae_norm : ∀ᵐ p ∂μ, ν.norm p ≤ (N : ℝ) ^ β⁻¹ :=
    ae_norm_le_supportCap_of_sourceSymmetricMixedNash_of_mem_support
      (j := j) hnash hp0 hβ
  have hcost : MeasureTheory.Integrable (normRpowCost ν β) μ :=
    integrable_normRpowCost_of_ae_norm_le hcontinuous hβ.le hae_norm
  have hpayoff : MeasureTheory.Integrable
      (fun p => SourceMixedPurePayoff
        (ExpectedUsersWonAgainstSymmetricMixed users j) (normRpowCost ν β) p μ) μ :=
    integrable_sourceMixedPurePayoff_of_sourceSymmetricMixedNash_of_mem_support hnash hp0
  rw [sourceSymmetricMixedDiagonalPayoff_eq_supportPayoff_of_mem_support
    hnash hp0 hcost hpayoff]
  exact sourceSymmetricMixedNash_supportPayoff_pos_of_positiveConeSupportNormalization
    hnash hp0 hdirection hcontinuous.measurable hQupper hβ hQ_nonneg hQ

/--
Literal integral form of the corrected positive-profit proposition.  This is
the quantity denoted `ProfitEq` in the source, not only a pointwise support
payoff certificate.
-/
theorem integral_sourceMixedPurePayoff_pos_of_positiveConeSupportNormalization
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {users : Fin N → Content D} {j : Fin P}
    {ν : SourceNorm D} {μ : MixedContentStrategy D}
    {direction : Fin N → Content D} {β Q : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ)
    (hdirection : SourcePositiveConeSupportDirections users ν direction)
    (hcontinuous : Continuous ν.norm)
    (hQupper : SourceNonnegativeUnitDirectionQUpperBound
      (positiveConeSupportNormalizedUsers users direction) ν Q)
    (hβ : 0 < β) (hQ_nonneg : 0 ≤ Q)
    (hQ : Q < (1 / (N : ℝ)) ^ ((P : ℝ) / β)) :
    0 < ∫ p, SourceMixedPurePayoff
      (ExpectedUsersWonAgainstSymmetricMixed users j) (normRpowCost ν β) p μ ∂μ := by
  letI : MeasureTheory.IsProbabilityMeasure μ := hnash.1
  obtain ⟨p0, hp0⟩ := sourceSymmetricMixedNash_exists_mem_support hnash
  have hae_norm : ∀ᵐ p ∂μ, ν.norm p ≤ (N : ℝ) ^ β⁻¹ :=
    ae_norm_le_supportCap_of_sourceSymmetricMixedNash_of_mem_support
      (j := j) hnash hp0 hβ
  have hcost : MeasureTheory.Integrable (normRpowCost ν β) μ :=
    integrable_normRpowCost_of_ae_norm_le hcontinuous hβ.le hae_norm
  have hpayoff : MeasureTheory.Integrable
      (fun p => SourceMixedPurePayoff
        (ExpectedUsersWonAgainstSymmetricMixed users j) (normRpowCost ν β) p μ) μ :=
    integrable_sourceMixedPurePayoff_of_sourceSymmetricMixedNash_of_mem_support hnash hp0
  rw [integral_sourceMixedPurePayoff_eq_sourceSymmetricMixedDiagonalPayoff
    users (normRpowCost ν β) j μ hcost hpayoff]
  exact sourceSymmetricMixedDiagonalPayoff_pos_of_positiveConeSupportNormalization
    hnash hdirection hcontinuous hQupper hβ hQ_nonneg hQ

/--
Finite-dimensional form of the positive-cone support repair of Proposition
`utility`.  The source already defines this cone support as its dual norm;
the paper-literal display instead writes the ordinary norm in the denominator.
For a general norm these differ, so the displayed statement needs that narrow
dual-norm correction.  Under the corrected normalization, the original
nonnegative production game has strictly positive payoff at every support
action of a symmetric mixed Nash equilibrium.
-/
theorem sourceSymmetricMixedNash_supportPayoff_pos_of_finiteDimensionalNorm_positiveConeSupportQUpperBound
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {j : Fin P}
    {μ : MixedContentStrategy D} {p0 : Content D} {β Q : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ)
    (hp0 : p0 ∈ μ.support)
    (hQupper : SourcePositiveConeSupportQUpperBound users
      (SourceNorm.ofFiniteDimensionalNorm coordinates) Q)
    (hβ : 0 < β) (hQ_nonneg : 0 ≤ Q)
    (hQ : Q < (1 / (N : ℝ)) ^ ((P : ℝ) / β)) :
    0 < SourceMixedPurePayoff
      (ExpectedUsersWonAgainstSymmetricMixed users j)
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) p0 μ := by
  obtain ⟨direction, hdirection, hQupper⟩ := hQupper
  exact sourceSymmetricMixedNash_supportPayoff_pos_of_positiveConeSupportNormalization
    hnash hp0 hdirection
    (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates).measurable
    hQupper hβ hQ_nonneg hQ

/--
Finite-dimensional literal expected-profit form of the corrected Proposition
`utility`: cone-dual user normalization and the paper's `Q` threshold imply
strictly positive `ProfitEq` for every source symmetric equilibrium.
-/
theorem integral_sourceMixedPurePayoff_pos_of_finiteDimensionalNorm_positiveConeSupportQUpperBound
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {j : Fin P}
    {μ : MixedContentStrategy D} {β Q : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ)
    (hQupper : SourcePositiveConeSupportQUpperBound users
      (SourceNorm.ofFiniteDimensionalNorm coordinates) Q)
    (hβ : 0 < β) (hQ_nonneg : 0 ≤ Q)
    (hQ : Q < (1 / (N : ℝ)) ^ ((P : ℝ) / β)) :
    0 < ∫ p, SourceMixedPurePayoff
      (ExpectedUsersWonAgainstSymmetricMixed users j)
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) p μ ∂μ := by
  obtain ⟨direction, hdirection, hQupper⟩ := hQupper
  exact integral_sourceMixedPurePayoff_pos_of_positiveConeSupportNormalization
    hnash hdirection (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates)
    hQupper hβ hQ_nonneg hQ

/--
Direction-free finite-dimensional form of the corrected Proposition `utility`.
The displayed source denominator is the cone-dual norm `||u_i||_*`, and the
conclusion is the literal common expected-profit integral of every symmetric
equilibrium.
-/
theorem integral_sourceMixedPurePayoff_pos_of_finiteDimensionalNorm_positiveConeDualQUpperBound
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {j : Fin P}
    {μ : MixedContentStrategy D} {β Q : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ)
    (husers_nonnegative : ∀ i : Fin N, NonnegativeContent (users i))
    (husers_nonzero : ∀ i : Fin N, NonzeroContent (users i))
    (hQupper : SourcePositiveConeDualQUpperBound users
      (SourceNorm.ofFiniteDimensionalNorm coordinates) Q)
    (hβ : 0 < β) (hQ_nonneg : 0 ≤ Q)
    (hQ : Q < (1 / (N : ℝ)) ^ ((P : ℝ) / β)) :
    0 < ∫ p, SourceMixedPurePayoff
      (ExpectedUsersWonAgainstSymmetricMixed users j)
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) p μ ∂μ := by
  exact integral_sourceMixedPurePayoff_pos_of_finiteDimensionalNorm_positiveConeSupportQUpperBound
    coordinates hnash
    (sourcePositiveConeSupportQUpperBound_of_sourcePositiveConeDualQUpperBound_of_finiteDimensionalNorm
      coordinates husers_nonnegative husers_nonzero hQupper)
    hβ hQ_nonneg hQ

/--
Cone-dual sufficient condition for positive expected profit in a
finite-dimensional source game. The max--min quantity ranges over nonnegative
content in the cost unit ball, with users normalized by their positive-cone
support values.
-/
def finiteDimensionalPropositionUtilityConeDualSpec : Prop :=
  ∀ {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {μ : MixedContentStrategy D} {β : ℝ},
    SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ →
    (∀ i : Fin N, NonnegativeContent (users i)) →
    (∀ i : Fin N, NonzeroContent (users i)) →
    1 ≤ β →
    sourcePositiveConeDualQValue users
      (SourceNorm.ofFiniteDimensionalNorm coordinates) <
        (1 / (N : ℝ)) ^ ((P : ℝ) / β) →
    ∀ j : Fin P,
      0 < ∫ p, SourceMixedPurePayoff
        (ExpectedUsersWonAgainstSymmetricMixed users j)
        (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) p μ ∂μ

/--
The source's cone-dual correction of Proposition `utility` satisfies its
literal common expected-profit conclusion in every finite-dimensional source
game.  The source max--min value is converted to the internally needed
unit-direction bound by compactness; no maximizing action is assumed.
-/
theorem finiteDimensionalPropositionUtilityConeDual :
    finiteDimensionalPropositionUtilityConeDualSpec := by
  intro D N P _ _ E _ _ _ coordinates users μ β hnash husers_nonnegative
    husers_nonzero hβ hQ j
  obtain ⟨hQupper, hQ_nonneg⟩ :=
    sourcePositiveConeDualQUpperBound_and_nonneg_of_finiteDimensionalNorm
      coordinates (users := users)
  exact integral_sourceMixedPurePayoff_pos_of_finiteDimensionalNorm_positiveConeDualQUpperBound
    coordinates hnash husers_nonnegative husers_nonzero hQupper
      (lt_of_lt_of_le zero_lt_one hβ) hQ_nonneg hQ

/--
For an ordinary finite-dimensional mathematical norm, every source symmetric
Nash equilibrium with one nonzero support genre is the canonical ray law.
Norm regularity, score positivity and atomlessness are derived internally.
-/
theorem sourceEquilibrium_eq_singleGenreLaw_of_finiteDimensionalNorm
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {μ : MixedContentStrategy D}
    {genre : Content D} {β : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ)
    (hgenres : SourceNonzeroSupportGenres
      (SourceNorm.ofFiniteDimensionalNorm coordinates) μ = ({genre} : Set (Content D)))
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i)) (hβ : 0 < β) :
    μ = singleGenreContentLaw N P β genre := by
  classical
  exact
    sourceSymmetricMixedNash_eq_singleGenreContentLaw_of_compactSublevels_of_singleton_nonzeroSupportGenres_of_nonzero_users
      (j := Classical.choice (inferInstance : Nonempty (Fin P)))
      hnash hgenres.le husers husers_nonzero
      (SourceNorm.ofFiniteDimensionalNorm_perturbationContinuous coordinates) hβ
      (SourceNorm.ofFiniteDimensionalNorm_compactSublevels coordinates)
      (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates)

/--
Lemma `cdf` for an arbitrary singleton-genre source equilibrium and an ordinary
finite-dimensional norm. The nonzero-support genre convention avoids
normalizing the zero content vector.
-/
theorem sourceEquilibrium_normCdf_of_finiteDimensionalNorm
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {μ : MixedContentStrategy D}
    {genre : Content D} {β z : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ)
    (hgenres : SourceNonzeroSupportGenres
      (SourceNorm.ofFiniteDimensionalNorm coordinates) μ = ({genre} : Set (Content D)))
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i)) (hβ : 0 < β) (hz : 0 ≤ z) :
    Measure.map (fun p : Content D => ‖coordinates p‖) μ (Set.Iic z) =
      ENNReal.ofReal (min 1 (((z ^ β) / (N : ℝ)) ^ (((P : ℝ) - 1)⁻¹))) := by
  classical
  let ν := SourceNorm.ofFiniteDimensionalNorm coordinates
  have hperturb := SourceNorm.ofFiniteDimensionalNorm_perturbationContinuous coordinates
  have hcost_cont : PerturbationCostContinuous (normRpowCost ν β) :=
    perturbationCostContinuous_normRpowCost ν hβ.le hperturb
  obtain ⟨p0, hp0, hp0_nonzero⟩ :=
    sourceSymmetricMixedNash_exists_nonzero_support_of_nonzero_users
      hnash husers husers_nonzero hcost_cont
  have hgenre_norm : ν.norm genre = 1 :=
    sourceNorm_genre_eq_one_of_singleton_nonzeroSupportGenres_of_exists
      hgenres.le ⟨p0, hp0, hp0_nonzero⟩
  have heq := sourceEquilibrium_eq_singleGenreLaw_of_finiteDimensionalNorm
    coordinates hnash hgenres husers husers_nonzero hβ
  rw [heq]
  exact singleGenreContentLaw_sourceNorm_map_cdf_eq_singleGenreCdf_of_nonneg ν
    (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates).measurable
    hgenre_norm hβ hz

/--
In the paper's finite-dimensional norm model, the powered score image of the
nonnegative unit ball has a coordinate-product maximizer with strictly
positive coordinates.  Compactness supplies attainment; the aggregate of the
nonzero nonnegative users rules out a zero-product maximizer.  This is the
application-specific bridge for the positive-score set used in Lemma `supinf`,
not an assertion about arbitrary subsets of the positive orthant.
-/
theorem exists_positive_coordinateProductMaximizer_inPoweredUnitImage_of_finiteDimensionalNorm
    {D N : ℕ} [Nonempty (Fin N)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {β : ℝ}
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i)) (hβ : 0 ≤ β) :
    ∃ y : Fin N → ℝ,
      IsCoordinateProductMaximizer
        {z : Fin N → ℝ | InPoweredUnitImage users
          (fun p => NonnegativeContent p ∧
            (SourceNorm.ofFiniteDimensionalNorm coordinates).norm p ≤ 1) β z} y ∧
      ∀ i, 0 < y i := by
  classical
  let ν := SourceNorm.ofFiniteDimensionalNorm coordinates
  obtain ⟨y, hy, hymax⟩ :=
    exists_coordinateProductMaximizer_inPoweredUnitImage_of_compactSublevels
      users ν (SourceNorm.ofFiniteDimensionalNorm_compactSublevels coordinates) hβ
  obtain ⟨genre, hgenre_nonnegative, hgenre_norm, hgenre_score⟩ :=
    SourceNorm.exists_nonnegative_unit_direction_positive_score_of_nonnegative_nonzero_users
      ν husers husers_nonzero
  let positiveRow : Fin N → ℝ := fun i => (score (users i) genre) ^ β
  have hpositiveRow_mem : positiveRow ∈ {z : Fin N → ℝ |
      InPoweredUnitImage users
        (fun p => NonnegativeContent p ∧ ν.norm p ≤ 1) β z} := by
    refine ⟨fun i => score (users i) genre, ?_, rfl⟩
    exact ⟨genre, ⟨hgenre_nonnegative, hgenre_norm.le⟩, rfl⟩
  have hpositiveRow_product : 0 < coordinateProduct positiveRow := by
    unfold coordinateProduct positiveRow
    exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hgenre_score i) β
  have hy_product_positive : 0 < coordinateProduct y :=
    lt_of_lt_of_le hpositiveRow_product (hymax positiveRow hpositiveRow_mem)
  refine ⟨y, ?_, ?_⟩
  · simpa [ν] using ⟨hy, hymax⟩
  · intro i
    have hy_nonnegative : 0 ≤ y i := by
      rcases hy with ⟨base, ⟨p, hp, hbase⟩, hy_eq⟩
      rw [hy_eq, hbase]
      exact Real.rpow_nonneg (score_nonneg_of_nonnegative (husers i) hp.1) β
    have hy_ne : y i ≠ 0 := by
      intro hi
      have hy_product_zero : coordinateProduct y = 0 := by
        unfold coordinateProduct
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hy_product_zero] at hy_product_positive
      exact (lt_irrefl (0 : ℝ)) hy_product_positive
    exact lt_of_le_of_ne hy_nonnegative (Ne.symm hy_ne)

/--
The attained maximizer in the source finite-dimensional application can be
represented by a nonnegative unit-ball direction with every base score
strictly positive.  This is the direct bridge from the compact powered image
to the source's positive-score set `Set_m^beta` when `beta > 0`.
-/
theorem exists_positive_score_coordinateProductMaximizer_inPoweredUnitImage_of_finiteDimensionalNorm
    {D N : ℕ} [Nonempty (Fin N)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {β : ℝ}
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i)) (hβ : 0 < β) :
    ∃ p : Content D,
      NonnegativeContent p ∧
      (SourceNorm.ofFiniteDimensionalNorm coordinates).norm p ≤ 1 ∧
      (∀ i, 0 < score (users i) p) ∧
      IsCoordinateProductMaximizer
        {z : Fin N → ℝ | InPoweredUnitImage users
          (fun q => NonnegativeContent q ∧
            (SourceNorm.ofFiniteDimensionalNorm coordinates).norm q ≤ 1) β z}
        (fun i => (score (users i) p) ^ β) := by
  obtain ⟨y, hymax, hypositive⟩ :=
    exists_positive_coordinateProductMaximizer_inPoweredUnitImage_of_finiteDimensionalNorm
      coordinates husers husers_nonzero hβ.le
  rcases hymax.1 with ⟨base, ⟨p, hp, hbase⟩, hy_eq⟩
  have hy_formula : y = fun i => (score (users i) p) ^ β := by
    rw [hy_eq, hbase]
  have hscore_positive : ∀ i, 0 < score (users i) p := by
    intro i
    have hscore_nonnegative : 0 ≤ score (users i) p :=
      score_nonneg_of_nonnegative (husers i) hp.1
    by_contra hnot
    have hscore_zero : score (users i) p = 0 :=
      le_antisymm (le_of_not_gt hnot) hscore_nonnegative
    have hy_zero : y i = 0 := by
      rw [hy_formula]
      change (score (users i) p) ^ β = 0
      rw [hscore_zero, Real.zero_rpow hβ.ne']
    exact (ne_of_gt (hypositive i)) hy_zero
  refine ⟨p, hp.1, hp.2, hscore_positive, ?_⟩
  simpa only [hy_formula] using hymax

/--
The source finite-dimensional norm model supplies the perturbation continuity
needed by Proposition `atom`; hence every source symmetric Nash law is
atomless whenever the source users are nonnegative and at least one is nonzero.
-/
theorem sourceEquilibrium_noAtoms_of_finiteDimensionalNorm
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {μ : MixedContentStrategy D} {β : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ)
    (husers : ∀ i, NonnegativeContent (users i))
    (huser_nonzero : ∃ i, NonzeroContent (users i)) (hβ : 0 ≤ β) :
    MeasureTheory.NoAtoms μ := by
  have hcost_cont : PerturbationCostContinuous
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) :=
    perturbationCostContinuous_normRpowCost
      (SourceNorm.ofFiniteDimensionalNorm coordinates) hβ
      (SourceNorm.ofFiniteDimensionalNorm_perturbationContinuous coordinates)
  obtain ⟨i, hi⟩ := huser_nonzero
  exact noAtoms_of_sourceSymmetricMixedNash hnash hcost_cont husers hi

/--
The source finite-dimensional norm model also supplies the perturbation
continuity used by Proposition `pure`; a nonnegative population containing a
nonzero user admits no pure Nash profile for a positive norm-power cost.
-/
theorem not_sourcePureNash_of_finiteDimensionalNorm
    {D N P : ℕ} [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {profile : Fin P → Content D} {β : ℝ}
    (hβ : 0 < β) (husers : ∀ i, NonnegativeContent (users i))
    (huser_nonzero : ∃ i, NonzeroContent (users i)) :
    ¬ PureNashEquilibrium users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) profile := by
  exact not_pureNash_normRpowCost_of_exists_nonzeroUser
    (SourceNorm.ofFiniteDimensionalNorm coordinates) hβ husers huser_nonzero
    (SourceNorm.ofFiniteDimensionalNorm_perturbationContinuous coordinates)

/--
In the finite-dimensional source norm model, a singleton nonzero-support genre
scores every nonnegative nonzero user strictly positively.  This is the valid
part of the source's Lemma `nonzero`, without its false span conclusion.
-/
theorem sourceEquilibrium_singletonGenre_scores_positive_of_finiteDimensionalNorm
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {μ : MixedContentStrategy D}
    {genre : Content D} {β : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ)
    (hgenres : SourceNonzeroSupportGenres
      (SourceNorm.ofFiniteDimensionalNorm coordinates) μ ⊆ ({genre} : Set (Content D)))
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i)) (hβ : 0 ≤ β) :
    ∀ i, 0 < score (users i) genre := by
  have hcost_cont : PerturbationCostContinuous
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) :=
    perturbationCostContinuous_normRpowCost
      (SourceNorm.ofFiniteDimensionalNorm coordinates) hβ
      (SourceNorm.ofFiniteDimensionalNorm_perturbationContinuous coordinates)
  exact sourceSymmetricMixedNash_genre_score_pos_of_singleton_nonzeroSupportGenres_of_nonzero_users
    hnash hgenres husers husers_nonzero hcost_cont

/--
For a finite-dimensional source norm, the literal expected-profit conclusion
of Proposition `zeroutilitysinglegenre` follows directly from source Nash and
the corrected singleton nonzero-genre condition.  In particular, atomlessness,
positive genre scores, and norm regularity are derived here rather than added
as certificates to the proposition's application.
-/
theorem sourceEquilibrium_expectedPayoff_eq_zero_of_finiteDimensionalNorm
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {μ : MixedContentStrategy D}
    {genre : Content D} {β : ℝ}
    (hnash : SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ)
    (hgenres : SourceNonzeroSupportGenres
      (SourceNorm.ofFiniteDimensionalNorm coordinates) μ = ({genre} : Set (Content D)))
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i)) (hβ : 0 < β) :
    ∀ j : Fin P, (∫ q, SourceMixedPurePayoff
      (ExpectedUsersWonAgainstSymmetricMixed users j)
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) q μ ∂μ) = 0 := by
  let ν := SourceNorm.ofFiniteDimensionalNorm coordinates
  have hgenres_subset : SourceNonzeroSupportGenres ν μ ⊆ ({genre} : Set (Content D)) := by
    simpa only [ν] using hgenres.le
  let i0 : Fin N := Classical.choice (inferInstance : Nonempty (Fin N))
  have hi0 : NonzeroContent (users i0) := husers_nonzero i0
  have hno_atoms : MeasureTheory.NoAtoms μ :=
    sourceEquilibrium_noAtoms_of_finiteDimensionalNorm
      coordinates hnash husers ⟨i0, hi0⟩ hβ.le
  have hgenre_score : ∀ i, 0 < score (users i) genre :=
    sourceEquilibrium_singletonGenre_scores_positive_of_finiteDimensionalNorm
      coordinates hnash hgenres_subset husers husers_nonzero hβ.le
  intro j
  exact integral_sourceMixedPurePayoff_eq_zero_of_singleton_nonzeroSupportGenres
    hnash hno_atoms hgenres_subset hgenre_score
    (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates).measurable husers hβ
    (SourceNorm.ofFiniteDimensionalNorm_compactSublevels coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates)

/--
The source's ordinary finite-dimensional norm model instantiates Proposition
`existence` without separately assuming compactness or norm regularity.  The
result remains the source's full nonnegative-content symmetric mixed-Nash
predicate, rather than an equilibrium only for a truncated auxiliary game.
-/
theorem exists_sourceSymmetricMixedNash_of_finiteDimensionalNorm
    {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) (users : Fin N → Content D) {β : ℝ}
    (husers : ∀ i, NonnegativeContent (users i))
    (husers_nonzero : ∀ i, NonzeroContent (users i)) (hβ : 1 ≤ β) :
    ∃ μ : MixedContentStrategy D,
      SourceSymmetricMixedNash (P := P) users
        (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ := by
  exact exists_sourceSymmetricMixedNash_normRpowCost husers husers_nonzero
    (SourceNorm.ofFiniteDimensionalNorm_compactSublevels coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_continuous coordinates)
    (SourceNorm.ofFiniteDimensionalNorm_perturbationContinuous coordinates) hβ

/--
The support-ball conclusion in Proposition `supportrestriction` does not
require unit-length source users.  Positive L2 normalization preserves the
uniform-tie Nash predicate and transports each score law by a nonzero scalar,
so the normalized two-user endpoint applies to the source's original user
coordinates.  This proves only the displayed no-open-ball conclusion, not the
source prose's stronger support-dimension interpretation.
-/
theorem sourceEquilibrium_noL2SupportBall_of_rawTwoUserL2Norm
    {P : ℕ} [Nonempty (Fin P)] {α β θ ε : ℝ}
    {u v p0 : Content 2} {μ : Measure (Content 2)} [IsProbabilityMeasure μ]
    (hP : 1 < P)
    (hu_nonzero : NonzeroContent u) (hv_nonzero : NonzeroContent v)
    (hu_nonnegative : NonnegativeContent u) (hv_nonnegative : NonnegativeContent v)
    (hε : 0 < ε)
    (hcontent_ball : ∀ p : Content 2,
      (p 0 - p0 0) ^ 2 + (p 1 - p0 1) ^ 2 < ε ^ 2 → p ∈ μ.support)
    (hangle : score u v /
      (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
        AppliedModelingLib.FiniteDimensionalNorms.l2 v) = Real.cos θ)
    (hα : 0 < α) (hβ : 0 < β) (hsin : 0 < Real.sin θ)
    (hθ_nonneg : 0 ≤ θ) (hθ_le_half_pi : θ ≤ Real.pi / 2)
    (hnondegenerate : β ≠ 2 ∨ θ ≠ Real.pi / 2)
    (hnash : SourceSymmetricMixedNash (P := P)
      (fun i : Fin 2 => if i = 0 then u else v)
      (fun p => α * normRpowCost (SourceNorm.l2 2) β p) μ)
    (hscore_ac : ∀ i : Fin 2,
      Measure.map (fun q : Content 2 => score (if i = 0 then u else v) q) μ ≪ volume) :
    False := by
  have hu_norm : 0 < AppliedModelingLib.FiniteDimensionalNorms.l2 u :=
    (SourceNorm.l2 2).pos_of_nonzero hu_nonzero
  have hv_norm : 0 < AppliedModelingLib.FiniteDimensionalNorms.l2 v :=
    (SourceNorm.l2 2).pos_of_nonzero hv_nonzero
  let users : Fin 2 → Content 2 := fun i => if i = 0 then u else v
  have husers_nonzero : ∀ i, NonzeroContent (users i) := by
    intro i
    fin_cases i
    · simpa [users] using hu_nonzero
    · simpa [users] using hv_nonzero
  have hnash_normalized : SourceSymmetricMixedNash (P := P)
      (fun i : Fin 2 =>
        if i = 0 then twoUserNormalizedContent u else twoUserNormalizedContent v)
      (fun p => α * normRpowCost (SourceNorm.l2 2) β p) μ := by
    have h := (sourceSymmetricMixedNash_l2NormalizedUsers_iff
      (P := P) users husers_nonzero).2 (by simpa [users] using hnash)
    simpa [users, l2NormalizedUsers, SourceNorm.normalizedContent,
      twoUserNormalizedContent] using h
  have hfirst_law := scoreLaw_twoUserNormalizedContent u μ
  have hsecond_law := scoreLaw_twoUserNormalizedContent v μ
  have hscore_ac_normalized : ∀ i : Fin 2,
      Measure.map (fun q : Content 2 => score
        (if i = 0 then twoUserNormalizedContent u else twoUserNormalizedContent v) q) μ ≪
          volume := by
    intro i
    fin_cases i
    · simpa [hfirst_law] using
        (AppliedModelingLib.Probability.map_mul_const_absolutelyContinuous
          (inv_ne_zero hu_norm.ne') (by simpa using hscore_ac 0))
    · simpa [hsecond_law] using
        (AppliedModelingLib.Probability.map_mul_const_absolutelyContinuous
          (inv_ne_zero hv_norm.ne') (by simpa using hscore_ac 1))
  exact twoUser_no_l2Ball_contentSupport_of_sourceSymmetricMixedNash_of_source_nondegenerate
    hε hcontent_ball
    (score_twoUserNormalizedContent_self hu_norm)
    (score_twoUserNormalizedContent_self hv_norm)
    (score_twoUserNormalizedContent_pair_eq_cos hu_norm hv_norm hangle)
    hα hβ hsin hθ_nonneg hθ_le_half_pi hnondegenerate hnash_normalized
    hscore_ac_normalized

end JGS23SupplySideRecommenderSystems

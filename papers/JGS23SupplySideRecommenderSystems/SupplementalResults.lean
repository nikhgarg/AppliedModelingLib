import JGS23SupplySideRecommenderSystems.ProofInterface
import JGS23SupplySideRecommenderSystems.MinimaxSourceBridge
import JGS23SupplySideRecommenderSystems.SourceDualNormBridge
import JGS23SupplySideRecommenderSystems.GeneralInfiniteGenreBridge

/-!
# Additional results on supply-side equilibria

The namespace `Supplement` distinguishes the additional formulations from
the original results on the same topics. The original declarations retain
their names and statements.
-/

namespace JGS23SupplySideRecommenderSystems

open MeasureTheory

section
open scoped Topology
open AppliedModelingLib.Optimization

namespace Supplement

/--
Corrected source definition of a finite-genre equilibrium in the
infinite-producer limit: normalized nonnegative genres, conditional maximum
quality laws, probability weights, and support-wise global best responses.
Every user--genre score denominator is positive. Optimality is required
on every conditional support, including components with zero weight.
The object is deliberately general in the number of genres; the later
two-genre construction is an instantiated candidate, not the definition.
-/
def infiniteGenreDefinitionSpec {D N G : ℕ} (users : Fin N → Content D)
    (cost : Content D → ℝ) (genres : Fin G → Content D)
    (conditionalQuality : Fin G → Measure ℝ)
    (maximumQualityCdf : Fin G → ℝ → ℝ) (weights : Fin G → ℝ) : Prop :=
  (∀ g : Fin G,
    NonnegativeContent (genres g) ∧ (SourceNorm.l2 D).norm (genres g) = 1) ∧
  (∀ g : Fin G,
    IsProbabilityMeasure (conditionalQuality g) ∧
      (∀ q : ℝ,
        conditionalQuality g (Set.Iic q) = ENNReal.ofReal (maximumQualityCdf g q)) ∧
      (∀ q : ℝ, 0 ≤ maximumQualityCdf g q) ∧
      (conditionalQuality g).support ⊆ Set.Ici 0) ∧
  (∀ g : Fin G, 0 ≤ weights g) ∧
  (∑ g : Fin G, weights g) = 1 ∧
  (∀ (i : Fin N) (g : Fin G), 0 < score (users i) (genres g)) ∧
  ∀ (g : Fin G) ⦃r : ℝ⦄, r ∈ (conditionalQuality g).support →
    scaleContent r (genres g) ∈ {p : Content D | NonnegativeContent p} ∧
      IsMaxOn
        (infiniteGenreContentObjectiveSpec users cost genres maximumQualityCdf weights)
        {p : Content D | NonnegativeContent p}
        (scaleContent r (genres g))

/--
Corrected governing source model for the infinite-producer limit.  This keeps
the source's arbitrary finite genre family separate from the particular
two-genre construction used in Theorems `infinitegenre` and
`infinitegenreformal`.
-/
def infiniteProducerModelSpec {D N G : ℕ} (users : Fin N → Content D)
    (cost : Content D → ℝ) (genres : Fin G → Content D)
    (conditionalQuality : Fin G → Measure ℝ)
    (maximumQualityCdf : Fin G → ℝ → ℝ) (weights : Fin G → ℝ) : Prop :=
  infiniteGenreDefinitionSpec users cost genres conditionalQuality
    maximumQualityCdf weights

/-- The source positive-score minimax equality characterizes singleton-genre equilibrium. -/
def lemmaOptimizationProgramSpec : Prop :=
  ∀ {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) (users : Fin N → Content D) {β : ℝ},
    1 ≤ β → (∀ i, NonnegativeContent (users i)) → (∀ i, NonzeroContent (users i)) →
    let ν := SourceNorm.ofFiniteDimensionalNorm coordinates
    ((∃ (μ : MixedContentStrategy D) (genre : Content D),
      SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ ∧
      SourceNonzeroSupportGenres ν μ = ({genre} : Set (Content D))) ↔
      sourcePositiveBallRatioInf users ν β = sourcePositiveBallRatioMaximin users ν β)

/-- The source positive-score minimax equality characterizes singleton-genre equilibrium. -/
def lemmaOptimizationProgramRestatedSpec : Prop :=
  ∀ {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) (users : Fin N → Content D) {β : ℝ},
    1 ≤ β → (∀ i, NonnegativeContent (users i)) → (∀ i, NonzeroContent (users i)) →
    let ν := SourceNorm.ofFiniteDimensionalNorm coordinates
    ((∃ (μ : MixedContentStrategy D) (genre : Content D),
      SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ ∧
      SourceNonzeroSupportGenres ν μ = ({genre} : Set (Content D))) ↔
      sourcePositiveBallRatioInf users ν β = sourcePositiveBallRatioMaximin users ν β)

/--
The corrected strictly acute high-phase construction has an actual
infinite-producer equilibrium with two distinct general-content genres.
-/
def theoremInfiniteGenreSpec : Prop :=
  ∀ {D : ℕ} {β θ : ℝ} {u v : Content D},
    NonnegativeContent u → NonnegativeContent v →
    NonzeroContent u → NonzeroContent v →
    score u v / (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
      AppliedModelingLib.FiniteDimensionalNorms.l2 v) = Real.cos θ →
    0 < θ → θ < Real.pi / 2 → twoUserPhaseThreshold θ < β →
    ∃ a C1 C2 A B φ : ℝ,
      ∃ equilibrium : CorrectedInfiniteTwoGenreGeneralContentEquilibrium
        (infiniteGenreCandidateCdf a C1 C2 β) β u v,
      equilibrium.firstGenre ≠ equilibrium.secondGenre ∧
      score (twoUserNormalizedContent u) equilibrium.firstGenre = A ∧
      score (twoUserNormalizedContent u) equilibrium.secondGenre = B ∧
      score (twoUserNormalizedContent v) equilibrium.firstGenre = B ∧
      score (twoUserNormalizedContent v) equilibrium.secondGenre = A ∧
      φ ∈ Set.Icc 0 (θ / 2) ∧
      IsMaxOn (twoUserCosPowerSum β θ) (Set.Icc 0 (θ / 2)) φ ∧
      0 < a ∧ 0 < C2 ∧ C2 < 1 ∧
      C1 = a ^ β ∧ C1 = 1 + C2 ^ β ∧
      A = Real.cos φ ∧ B = Real.cos (θ - φ) ∧ C2 = B / A

/-- Lemma `cdf`: every singleton-genre source equilibrium has the radial norm CDF. -/
def lemmaCdfSpec : Prop :=
  ∀ {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {μ : MixedContentStrategy D}
    {genre : Content D} {β z : ℝ},
    SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ →
    SourceNonzeroSupportGenres
      (SourceNorm.ofFiniteDimensionalNorm coordinates) μ = ({genre} : Set (Content D)) →
    (∀ i, NonnegativeContent (users i)) →
    (∀ i, NonzeroContent (users i)) → 0 < β → 0 ≤ z →
    Measure.map (fun p : Content D => ‖coordinates p‖) μ (Set.Iic z) =
      ENNReal.ofReal (min 1 (((z ^ β) / (N : ℝ)) ^ (((P : ℝ) - 1)⁻¹)))

/-- Corollary `beta`: the actual dual-normalized aggregate bounds the source threshold. -/
def corollaryBetaSpec : Prop :=
  ∀ {D N : ℕ} [Nonempty (Fin N)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) (users : Fin N → Content D),
    (∀ i, NonnegativeContent (users i)) → (∀ i, NonzeroContent (users i)) →
    betaStarDefinitionSpec users (SourceNorm.ofFiniteDimensionalNorm coordinates) ≤
      sourceDualBetaUpperBound N
        (sourceNormalizedDualZ (SourceNorm.ofFiniteDimensionalNorm coordinates) users)

/--
Proposition `supportrestriction`: a nondegenerate two-user L2 source
equilibrium cannot have a positive open content ball in its topological
support.  The source's arbitrary nonzero user magnitudes are retained; their
positive L2 normalization preserves both the uniform-tie Nash predicate and
score-law absolute continuity.
-/
def propositionSupportRestrictionSpec : Prop :=
  ∀ {P : ℕ} [Nonempty (Fin P)] {α β θ ε : ℝ}
    {u v p0 : Content 2} {μ : Measure (Content 2)} [IsProbabilityMeasure μ],
    1 < P →
    (∀ i : Fin 2, NonnegativeContent (if i = 0 then u else v)) →
    NonzeroContent u → NonzeroContent v →
    0 < ε →
    (∀ p : Content 2,
      (p 0 - p0 0) ^ 2 + (p 1 - p0 1) ^ 2 < ε ^ 2 → p ∈ μ.support) →
    score u v /
      (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
        AppliedModelingLib.FiniteDimensionalNorms.l2 v) = Real.cos θ →
    0 < α → 0 < β → 0 < Real.sin θ → 0 ≤ θ → θ ≤ Real.pi / 2 →
    (β ≠ 2 ∨ θ ≠ Real.pi / 2) →
    SourceSymmetricMixedNash (P := P)
      (fun i : Fin 2 => if i = 0 then u else v)
      (fun q => α * normPowerCostSpec (SourceNorm.l2 2) β q) μ →
    (∀ i : Fin 2,
      Measure.map (fun q : Content 2 => score (if i = 0 then u else v) q) μ ≪
        volume) →
    False

/--
Proposition `uniqueness` for arbitrary raw user vectors and equal populations,
with the score-law regularity required by the source proof explicit.
-/
def propositionUniquenessSpec : Prop :=
  ∀ {D K P : ℕ} [Nonempty (Fin P)] {β θ : ℝ}
    {u v : Content D} {μ : MixedContentStrategy D} [IsProbabilityMeasure μ],
    0 < K → 1 < P →
    NonzeroContent u → NonzeroContent v →
    NonnegativeContent u → NonnegativeContent v →
    score u v / (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
      AppliedModelingLib.FiniteDimensionalNorms.l2 v) = Real.cos θ →
    1 ≤ β → 0 < θ → θ ≤ Real.pi / 2 →
    SourceSymmetricMixedNash (P := P)
      (twoPopulationUsers K (fun i : Fin 2 => if i = 0 then u else v))
      (normPowerCostSpec (SourceNorm.l2 D) β) μ →
    (∀ i : Fin 2,
      (Measure.map (fun q => score (if i = 0 then u else v) q) μ).AbsolutelyContinuous volume) →
    (∀ x ∈ (Measure.map (fun q => score u q) μ).support,
      ContDiffAt ℝ 2
        (AppliedModelingLib.Probability.lowerCDFMass
          (Measure.map (fun q => score u q) μ)) x) →
    (∀ x ∈ (Measure.map (fun q => score v q) μ).support,
      ContDiffAt ℝ 2
        (AppliedModelingLib.Probability.lowerCDFMass
          (Measure.map (fun q => score v q) μ)) x) →
    β < twoUserPhaseThreshold θ →
    SourceNonzeroSupportGenres (SourceNorm.l2 D) μ =
      ({(SourceNorm.l2 D).normalizedContent
        (twoUserNormalizedContent u + twoUserNormalizedContent v)} : Set (Content D))

end Supplement

/--
Lemma `conditiongen` on an ordinary finite-dimensional norm: singleton-genre
equilibrium existence is equivalent to the printed positive-ball infimum bound.
-/
def lemmaConditionGenInfimumSpec : Prop :=
  ∀ {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E) (users : Fin N → Content D) {β : ℝ},
    let ν := SourceNorm.ofFiniteDimensionalNorm coordinates
    0 < β → (∀ i, NonnegativeContent (users i)) → (∀ i, NonzeroContent (users i)) →
    ((∃ (μ : MixedContentStrategy D) (genre : Content D),
      SourceSymmetricMixedNash (P := P) users (normRpowCost ν β) μ ∧
      SourceNonzeroSupportGenres ν μ = ({genre} : Set (Content D))) ↔
      sourcePositiveBallRatioInf users ν β ≤ (N : ℝ))

/--
Proposition `utility` with cone-dual user normalization for an arbitrary
finite-dimensional cost norm. The max--min quantity ranges over nonnegative
content directions. Every producer has positive expected profit under the
source's uniform-tie symmetric equilibrium rule.
-/
def propositionUtilityConeDualSpec : Prop :=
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

/-- At exponent one, the source equilibrium has exactly one nonzero genre. -/
def betaOneSourceSpec : Prop :=
  ∀ {D N P : ℕ} [Nonempty (Fin N)] [Nonempty (Fin P)] [Nontrivial (Fin P)]
    {users : Fin N → Content D} (ν : SourceNorm D)
    (_husers : ∀ i : Fin N, NonnegativeContent (users i))
    (_husers_nonzero : ∀ i : Fin N, NonzeroContent (users i))
    (_hcompact : SourceNormCompactSublevels ν)
    (_hconvex : SourceNormConvexSublevels ν),
    ∃ p : Content D, NonnegativeContent p ∧ ν.norm p ≤ 1 ∧
      (∀ i : Fin N, 0 < paper_inferred_user_value (users i) p) ∧
      symmetricMixedNashModelSpec (P := P) users (normPowerCostSpec ν 1)
        (singleGenreContentLaw N P 1 (SourceNorm.normalizedContent ν p)) ∧
      SourceNonzeroSupportGenres ν
        (singleGenreContentLaw N P 1 (SourceNorm.normalizedContent ν p)) =
        ({SourceNorm.normalizedContent ν p} : Set (Content D)) ∧
      (1 : WithTop ℝ) ≤ betaStarDefinitionSpec users ν

/-- Independent equal-population users have no nondegenerate support ball. -/
def supportRestrictionSourceSpec : Prop :=
  ∀ {K P : ℕ} [Nonempty (Fin P)] {β ε : ℝ}
    {u v p0 : Content 2} {μ : Measure (Content 2)} [IsProbabilityMeasure μ]
    (_hK : 0 < K) (_hP : 1 < P)
    (_hu : NonnegativeContent u) (_hv : NonnegativeContent v)
    (_hlin : LinearIndependent ℝ (fun i : Fin 2 => if i = 0 then u else v))
    (_hε : 0 < ε)
    (_hball : ∀ p : Content 2,
      (p 0 - p0 0) ^ 2 + (p 1 - p0 1) ^ 2 < ε ^ 2 → p ∈ μ.support)
    (_hβ : 1 ≤ β)
    (_hnondegenerate : β ≠ 2 ∨
      Real.arccos (score u v /
        (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
         AppliedModelingLib.FiniteDimensionalNorms.l2 v)) ≠ Real.pi / 2)
    (_hnash : SourceSymmetricMixedNash (P := P)
      (twoPopulationUsers K (fun i : Fin 2 => if i = 0 then u else v))
      (normRpowCost (SourceNorm.l2 2) β) μ)
    (_hscore_ac : ∀ i : Fin 2,
      Measure.map (fun q : Content 2 => score (if i = 0 then u else v) q) μ ≪ volume),
    False

/-- Each producer has zero expected payoff in a singleton-genre equilibrium. -/
def zeroProfitSourceSpec : Prop :=
  ∀ {D N P : ℕ} [Nonempty (Fin N)] [Nontrivial (Fin P)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coordinates : Content D ≃ₗ[ℝ] E)
    {users : Fin N → Content D} {μ : MixedContentStrategy D}
    {genre : Content D} {β : ℝ}
    (_hnash : SourceSymmetricMixedNash (P := P) users
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) μ)
    (_hgenres : SourceNonzeroSupportGenres
      (SourceNorm.ofFiniteDimensionalNorm coordinates) μ = ({genre} : Set (Content D)))
    (_husers : ∀ i, NonnegativeContent (users i))
    (_husers_nonzero : ∀ i, NonzeroContent (users i)) (_hβ : 0 < β),
    ∀ j : Fin P, (∫ q, SourceMixedPurePayoff
      (ExpectedUsersWonAgainstSymmetricMixed users j)
      (normRpowCost (SourceNorm.ofFiniteDimensionalNorm coordinates) β) q μ ∂μ) = 0

end

namespace Supplement

/-- The real-valued quality CDF is exactly the conditional law's cumulative mass. -/
theorem infiniteGenreDefinition_cdf_eq_measureReal
    {D N G : ℕ} {users : Fin N → Content D} {cost : Content D → ℝ}
    {genres : Fin G → Content D} {conditionalQuality : Fin G → Measure ℝ}
    {maximumQualityCdf : Fin G → ℝ → ℝ} {weights : Fin G → ℝ}
    (h : infiniteGenreDefinitionSpec users cost genres conditionalQuality
      maximumQualityCdf weights) (g : Fin G) (q : ℝ) :
    maximumQualityCdf g q = (conditionalQuality g).real (Set.Iic q) := by
  change maximumQualityCdf g q = (conditionalQuality g (Set.Iic q)).toReal
  rw [(h.2.1 g).2.1 q, ENNReal.toReal_ofReal ((h.2.1 g).2.2.1 q)]

theorem lemmaOptimizationProgram : lemmaOptimizationProgramSpec := by
  intro D N P _ _ E _ _ _ coordinates users β hβ husers husers_nonzero
  exact source_singleGenre_equilibrium_iff_positiveBall_minimax_of_finiteDimensionalNorm
    coordinates users (lt_of_lt_of_le zero_lt_one hβ) husers husers_nonzero

theorem lemmaOptimizationProgramRestated : lemmaOptimizationProgramRestatedSpec := by
  intro D N P _ _ E _ _ _ coordinates users β hβ husers husers_nonzero
  exact source_singleGenre_equilibrium_iff_positiveBall_minimax_of_finiteDimensionalNorm
    coordinates users (lt_of_lt_of_le zero_lt_one hβ) husers husers_nonzero

theorem theoremInfiniteGenre : theoremInfiniteGenreSpec := by
  intro D β θ u v hu_nonnegative hv_nonnegative hu_nonzero hv_nonzero hangle hθpos hθacute hphase
  exact source_infiniteTwoGenre_equilibrium_for_raw_users
    hu_nonnegative hv_nonnegative hu_nonzero hv_nonzero hangle hθpos hθacute hphase

theorem lemmaCdf : lemmaCdfSpec := by
  intro D N P _ _ E _ _ _ coordinates users μ genre β z
    hnash hgenres husers husers_nonzero hβ hz
  exact sourceEquilibrium_normCdf_of_finiteDimensionalNorm coordinates
    hnash hgenres husers husers_nonzero hβ hz

theorem corollaryBeta : corollaryBetaSpec := by
  intro D N _ E _ _ _ coordinates users husers husers_nonzero
  simpa only [betaStarDefinitionSpec, poweredScoreGeometrySpec, paper_powered_unit_image] using
    source_betaStar_le_dualThreshold_of_finiteDimensionalNorm coordinates users husers husers_nonzero

theorem propositionSupportRestriction : propositionSupportRestrictionSpec := by
  intro P _ α β θ ε u v p0 μ _ hP husers_nonnegative hu_nonzero hv_nonzero hε hcontent_ball
    hangle hα hβ
    hsin hθ_nonneg hθ_le_half_pi hnondegenerate hnash hscore_ac
  simpa [normPowerCostSpec] using
    sourceEquilibrium_noL2SupportBall_of_rawTwoUserL2Norm
      (P := P) (α := α) (β := β) (θ := θ) (ε := ε) (u := u) (v := v) (p0 := p0) (μ := μ)
      hP hu_nonzero hv_nonzero (by simpa using husers_nonnegative 0)
      (by simpa using husers_nonnegative 1) hε hcontent_ball hangle hα hβ hsin hθ_nonneg hθ_le_half_pi
      hnondegenerate hnash hscore_ac

theorem propositionUniqueness : propositionUniquenessSpec := by
  intro D K P _ β θ u v μ _ hK hP hu_nonzero hv_nonzero hu_nonnegative hv_nonnegative
    hangle hβ hθ hθupper hnash hac hdiff1 hdiff2 hphase
  exact twoPopulation_nonzeroSupportGenres_eq_singleton_of_normRpowCostNash_belowPhase_raw_users
    hK hP hu_nonzero hv_nonzero hu_nonnegative hv_nonnegative hangle hβ hθ hθupper
    hphase (by simpa only [normPowerCostSpec] using hnash) hac hdiff1 hdiff2

end Supplement

/-- The literal positive-ball infimum criterion, with norm regularity derived internally. -/
theorem lemmaConditionGenInfimum : lemmaConditionGenInfimumSpec := by
  intro D N P _ _ E _ _ _ coordinates users β
  dsimp only
  intro hβ husers husers_nonzero
  exact source_singleGenre_equilibrium_iff_positiveBallRatioInf_of_finiteDimensionalNorm
    (P := P) coordinates users hβ husers husers_nonzero

theorem propositionUtilityConeDual : propositionUtilityConeDualSpec := by
  intro D N P _ _ E _ _ _ coordinates users μ β hnash husers_nonnegative
    husers_nonzero hβ hQ j
  exact finiteDimensionalPropositionUtilityConeDual coordinates hnash
    husers_nonnegative husers_nonzero hβ hQ j

end JGS23SupplySideRecommenderSystems

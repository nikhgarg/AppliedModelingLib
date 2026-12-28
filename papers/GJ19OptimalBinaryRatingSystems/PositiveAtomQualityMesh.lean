import GJ19OptimalBinaryRatingSystems.GeneralQuestionLearning

/-!
# Questionwise learning on the positive atoms of a question law

For a fixed question, the finite representative set makes empirical response
convergence uniform over representatives. A vanishing quality mesh and the
source quality-Lipschitz condition then give uniformity in quality. Question
thresholds remain separate. The unknown-type conclusion also retains the
aggregate-score ordering obtained from the same experiment records.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Function

/-- Fixed-question interpolation reuses the finite-representative mesh
argument on a singleton question coordinate. -/
theorem questionwise_quality_mesh_of_representative_limits
    {Y : Type*}
    (estimate : (L : ℕ) → ℕ → Fin (L + 1) → Y → ℝ)
    (quality : (L : ℕ) → Fin (L + 1) → ℝ)
    (representative : (L : ℕ) → ℝ → Fin (L + 1))
    (ψ : ℝ → Y → ℝ) (y : Y)
    (hpoint : ∀ L i, Tendsto (fun N => estimate L N i y)
      atTop (nhds (ψ (quality L i) y)))
    (hmesh : ∀ δ > 0, ∀ᶠ L : ℕ in atTop,
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        dist (quality L (representative L θ)) θ < δ)
    {K : ℝ} (hK : 0 ≤ K)
    (hlipschitz : ∀ θ θ', dist (ψ θ y) (ψ θ' y) ≤ K * dist θ θ') :
    ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        dist (estimate L N (representative L θ) y) (ψ θ y) < ε := by
  have hfixed : ∀ L,
      TendstoUniformlyOn
        (fun N (p : Fin (L + 1) × Unit) => estimate L N p.1 y)
        (fun p => ψ (quality L p.1) y) atTop Set.univ := by
    intro L
    exact lemmaB2_knownTypeExperiment_finite_representatives_uniform_of_pointwise
      (fun N i (_ : Unit) => estimate L N i y)
      (fun i (_ : Unit) => ψ (quality L i) y)
      (fun i _ => hpoint L i)
  have hresult := lemmaB2_knownTypeExperiment_iterated_uniform_of_fixed_finite_uniform
    (fun L N i (_ : Unit) => estimate L N i y)
    quality representative (fun θ (_ : Unit) => ψ θ y) hfixed hmesh hK
    (fun θ θ' _ => hlipschitz θ θ')
  intro ε hε
  filter_upwards [hresult ε hε] with L hL
  filter_upwards [hL] with N hN
  exact fun θ hθ => hN θ hθ Unit.unit

/-- The known-type experiment learns each positive-mass question uniformly
in quality, with its own iterated mesh and sample thresholds. All empirical
limits are derived from the exact random-question indicators. -/
theorem knownTypeExperiment_ae_questionwise_quality_mesh_on_positive_atoms
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [DecidableEq Y]
    (P : Measure Ω) (H : Measure Y) [IsProbabilityMeasure H]
    (E : (L : ℕ) → SourceRandomQuestionExperiment Ω (Fin (L + 1)) Y)
    (quality : (L : ℕ) → Fin (L + 1) → ℝ)
    (representative : (L : ℕ) → ℝ → Fin (L + 1))
    (ψ : ℝ → Y → ℝ)
    (_hquestion_law : ∀ L (i : Fin (L + 1)) n,
      HasLaw ((E L).question i n) H P)
    (hasked_integrable : ∀ L (i : Fin (L + 1)) y,
      Integrable (sourceQuestionAskedIndicator (E L) i y 0) P)
    (hasked_indep : ∀ L (i : Fin (L + 1)) y,
      Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionAskedIndicator (E L) i y))
    (hasked_ident : ∀ L (i : Fin (L + 1)) y n,
      IdentDistrib (sourceQuestionAskedIndicator (E L) i y n)
        (sourceQuestionAskedIndicator (E L) i y 0) P P)
    (hasked_mean : ∀ L (i : Fin (L + 1)) y,
      ∫ ω, sourceQuestionAskedIndicator (E L) i y 0 ω ∂P = H.real {y})
    (hpositive_integrable : ∀ L (i : Fin (L + 1)) y,
      Integrable (sourceQuestionPositiveIndicator (E L) i y 0) P)
    (hpositive_indep : ∀ L (i : Fin (L + 1)) y,
      Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionPositiveIndicator (E L) i y))
    (hpositive_ident : ∀ L (i : Fin (L + 1)) y n,
      IdentDistrib (sourceQuestionPositiveIndicator (E L) i y n)
        (sourceQuestionPositiveIndicator (E L) i y 0) P P)
    (hpositive_mean : ∀ L (i : Fin (L + 1)) y,
      ∫ ω, sourceQuestionPositiveIndicator (E L) i y 0 ω ∂P =
        H.real {y} * ψ (quality L i) y)
    (hmesh : ∀ δ > 0, ∀ᶠ L : ℕ in atTop,
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        dist (quality L (representative L θ)) θ < δ)
    {K : ℝ} (hK : 0 ≤ K)
    (hlipschitz : ∀ θ θ' y, dist (ψ θ y) (ψ θ' y) ≤ K * dist θ θ')
    : ∀ᵐ ω ∂P, ∀ y, 0 < H {y} →
      ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          dist (sourceExperimentEmpiricalQuestionResponse
            (E L) (representative L θ) y N ω) (ψ θ y) < ε := by
  have hlimits : ∀ᵐ ω ∂P, ∀ L (i : Fin (L + 1)) y, 0 < H {y} →
      Tendsto (fun N => sourceExperimentEmpiricalQuestionResponse (E L) i y N ω)
        atTop (nhds (ψ (quality L i) y)) := by
    rw [ae_all_iff]
    intro L
    exact sourceQuestionResponse_ae_tendsto_on_positive_atoms P H (E L)
      (fun i y => ψ (quality L i) y)
      (hasked_integrable L) (hasked_indep L) (hasked_ident L) (hasked_mean L)
      (hpositive_integrable L) (hpositive_indep L) (hpositive_ident L) (hpositive_mean L)
  filter_upwards [hlimits] with ω hω
  intro y hy
  exact questionwise_quality_mesh_of_representative_limits
    (fun L N i y => sourceExperimentEmpiricalQuestionResponse (E L) i y N ω)
    quality representative ψ y (fun L i => hω L i y hy) hmesh hK
    (fun θ θ' => hlipschitz θ θ' y)

/-- The unknown-type experiment retains both eventual empirical true-order
recovery at every fixed item count and the positive-atom questionwise quality
limit. Responses and aggregate ranks use the same binary match records. -/
theorem unknownTypeExperiment_ae_questionwise_quality_mesh_and_rank_on_positive_atoms
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [DecidableEq Y]
    (P : Measure Ω) (H : Measure Y) [IsProbabilityMeasure H]
    (E : (L : ℕ) → SourceRandomQuestionExperiment Ω (Fin (L + 1)) Y)
    (quality : (L : ℕ) → Fin (L + 1) → ℝ)
    (representative : (L : ℕ) → ℝ → Fin (L + 1))
    (ψ : ℝ → Y → ℝ)
    (_hquestion_law : ∀ L (i : Fin (L + 1)) n,
      HasLaw ((E L).question i n) H P)
    (hasked_integrable : ∀ L (i : Fin (L + 1)) y,
      Integrable (sourceQuestionAskedIndicator (E L) i y 0) P)
    (hasked_indep : ∀ L (i : Fin (L + 1)) y,
      Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionAskedIndicator (E L) i y))
    (hasked_ident : ∀ L (i : Fin (L + 1)) y n,
      IdentDistrib (sourceQuestionAskedIndicator (E L) i y n)
        (sourceQuestionAskedIndicator (E L) i y 0) P P)
    (hasked_mean : ∀ L (i : Fin (L + 1)) y,
      ∫ ω, sourceQuestionAskedIndicator (E L) i y 0 ω ∂P = H.real {y})
    (hpositive_integrable : ∀ L (i : Fin (L + 1)) y,
      Integrable (sourceQuestionPositiveIndicator (E L) i y 0) P)
    (hpositive_indep : ∀ L (i : Fin (L + 1)) y,
      Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionPositiveIndicator (E L) i y))
    (hpositive_ident : ∀ L (i : Fin (L + 1)) y n,
      IdentDistrib (sourceQuestionPositiveIndicator (E L) i y n)
        (sourceQuestionPositiveIndicator (E L) i y 0) P P)
    (hpositive_mean : ∀ L (i : Fin (L + 1)) y,
      ∫ ω, sourceQuestionPositiveIndicator (E L) i y 0 ω ∂P =
        H.real {y} * ψ (quality L i) y)
    (hscore_integrable : ∀ L (i : Fin (L + 1)),
      Integrable (sourceAggregatePositiveIndicator (E L) i 0) P)
    (hscore_indep : ∀ L (i : Fin (L + 1)),
      Pairwise ((· ⟂ᵢ[P] ·) on sourceAggregatePositiveIndicator (E L) i))
    (hscore_ident : ∀ L (i : Fin (L + 1)) n,
      IdentDistrib (sourceAggregatePositiveIndicator (E L) i n)
        (sourceAggregatePositiveIndicator (E L) i 0) P P)
    (hscore_mean : ∀ L (i : Fin (L + 1)),
      ∫ ω, sourceAggregatePositiveIndicator (E L) i 0 ω ∂P =
        ∫ y, ψ (quality L i) y ∂H)
    (hscore_strict : ∀ L,
      StrictMono (fun i : Fin (L + 1) => ∫ y, ψ (quality L i) y ∂H))
    (hmesh : ∀ δ > 0, ∀ᶠ L : ℕ in atTop,
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        dist (quality L (representative L θ)) θ < δ)
    {K : ℝ} (hK : 0 ≤ K)
    (hlipschitz : ∀ θ θ' y, dist (ψ θ y) (ψ θ' y) ≤ K * dist θ θ')
    : ∀ᵐ ω ∂P,
      (∀ L, ∀ᶠ N : ℕ in atTop,
        StrictMono (fun i : Fin (L + 1) =>
          sourceExperimentEmpiricalMean (sourceAggregatePositiveIndicator (E L) i) N ω)) ∧
      ∀ y, 0 < H {y} → ∀ ε > 0,
        ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
          StrictMono (fun i : Fin (L + 1) =>
            sourceExperimentEmpiricalMean (sourceAggregatePositiveIndicator (E L) i) N ω) ∧
          ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            dist (sourceExperimentEmpiricalQuestionResponse
              (E L) (representative L θ) y N ω) (ψ θ y) < ε := by
  have hresponse := knownTypeExperiment_ae_questionwise_quality_mesh_on_positive_atoms
    P H E quality representative ψ _hquestion_law
    hasked_integrable hasked_indep hasked_ident hasked_mean
    hpositive_integrable hpositive_indep hpositive_ident hpositive_mean
    hmesh hK hlipschitz
  have hrank : ∀ᵐ ω ∂P, ∀ L, ∀ᶠ N : ℕ in atTop,
      StrictMono (fun i : Fin (L + 1) =>
        sourceExperimentEmpiricalMean (sourceAggregatePositiveIndicator (E L) i) N ω) := by
    rw [ae_all_iff]
    intro L
    exact lemmaB3_unknownTypeExperiment_ae_eventual_true_order_of_iid
      P (sourceAggregatePositiveIndicator (E L))
      (fun i => ∫ y, ψ (quality L i) y ∂H) (hscore_strict L)
      (hscore_integrable L) (hscore_indep L) (hscore_ident L) (hscore_mean L)
  filter_upwards [hresponse, hrank] with ω hresponseω hrankω
  refine ⟨hrankω, ?_⟩
  intro y hy ε hε
  filter_upwards [hresponseω y hy ε hε] with L hL
  filter_upwards [hL, hrankω L] with N hN horder
  exact ⟨horder, hN⟩

end
end GJ19OptimalBinaryRatingSystems

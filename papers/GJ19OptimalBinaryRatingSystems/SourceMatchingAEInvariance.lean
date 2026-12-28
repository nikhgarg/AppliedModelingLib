import GJ19OptimalBinaryRatingSystems.SourceObjectiveConvergence

/-!
# Actual source sampling is invariant under a.e. changes of matching

The fixed source Bernoulli laws are sampled at the actual counts
`floor(k*g(theta))`. A change of matching on a null quality set changes neither
count at almost every quality pair. It therefore preserves the conditional
finite sample experiment, its full empirical-score-gap probability law, its
signed comparison and complement error, and the actual cross-bin population
objectives. These identities are derived from the actual native sample law;
no integral identity or rate certificate is an input.

The score-gap PMF below is only the pushforward of the existing independent
finite Bernoulli sample law. Its common real carrier permits comparison of
experiments whose finite sample-function types otherwise depend on matching
counts. No new probabilistic model or law-certificate framework is introduced.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory AppliedModelingLib AppliedModelingLib.Probability

/-- The actual conditional distribution of the high-minus-low empirical
mean score, pushed forward from the existing native finite Bernoulli law.
Both zero-count averages use the same inverse-zero convention as the source
comparison kernel; no positive-count restriction is needed for invariance. -/
def sourcePopulationFloorScoreGapLaw
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : sourceQualityDomain → ℝ) (k : ℕ) (q : ℝ × ℝ) : PMF ℝ :=
  let M := binaryRatingModel (populationSourceExtension β)
    (populationSourceExtension_nonneg β hβ0) (populationSourceExtension_le_one β hβ1)
  let nHi := floorSampleCount (populationSourceExtension g) q.1 k
  let nLo := floorSampleCount (populationSourceExtension g) q.2 k
  (twoSampleRatingLaw M q.1 q.2 nHi nLo).map
    (twoSampleScoreGapSum M ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹))

/-- A.e.-equal real matching functions have a.e.-equal fixed source
extensions on the actual source quality population. Outside-domain extension
values are irrelevant because that population is supported on `[0,1]`. -/
theorem sourceMatching_populationSourceExtension_ae_eq
    (g1 g2 : ℝ → ℝ) (hg : g1 =ᵐ[populationQualityMeasure] g2) :
    populationSourceExtension (fun θ : sourceQualityDomain => g1 θ.val)
      =ᵐ[populationQualityMeasure]
        populationSourceExtension (fun θ : sourceQualityDomain => g2 θ.val) := by
  have hquality : ∀ᵐ θ ∂populationQualityMeasure, θ ∈ sourceQualityDomain :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hg, hquality] with θ hθ hqualityθ
  simp only [populationSourceExtension, dif_pos hqualityθ]
  exact hθ

/-- Both actual matching values agree at almost every sampled quality pair.
Projection invariance avoids any additional continuity or measurability
premise on the matching functions beyond the assumed a.e. identity. -/
theorem sourceMatching_pair_extensions_ae_eq
    (g1 g2 : ℝ → ℝ) (hg : g1 =ᵐ[populationQualityMeasure] g2) :
    ∀ᵐ q ∂(populationQualityMeasure.prod populationQualityMeasure),
      populationSourceExtension (fun θ : sourceQualityDomain => g1 θ.val) q.1 =
        populationSourceExtension (fun θ : sourceQualityDomain => g2 θ.val) q.1 ∧
      populationSourceExtension (fun θ : sourceQualityDomain => g1 θ.val) q.2 =
        populationSourceExtension (fun θ : sourceQualityDomain => g2 θ.val) q.2 := by
  have hext := sourceMatching_populationSourceExtension_ae_eq g1 g2 hg
  exact (Measure.quasiMeasurePreserving_fst.ae hext).and
    (Measure.quasiMeasurePreserving_snd.ae hext)

/-- Equality of the two matching values gives equality of the full actual
conditional empirical-score-gap PMF, not merely one comparison probability. -/
theorem sourcePopulationFloorScoreGapLaw_congr_matching_at_pair
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g1 g2 : sourceQualityDomain → ℝ) (k : ℕ) (q : ℝ × ℝ)
    (hhi : populationSourceExtension g1 q.1 = populationSourceExtension g2 q.1)
    (hlo : populationSourceExtension g1 q.2 = populationSourceExtension g2 q.2) :
    sourcePopulationFloorScoreGapLaw β hβ0 hβ1 g1 k q =
      sourcePopulationFloorScoreGapLaw β hβ0 hβ1 g2 k q := by
  let M := binaryRatingModel (populationSourceExtension β)
    (populationSourceExtension_nonneg β hβ0) (populationSourceExtension_le_one β hβ1)
  let law : ℕ → ℕ → PMF ℝ := fun nHi nLo =>
    (twoSampleRatingLaw M q.1 q.2 nHi nLo).map
      (twoSampleScoreGapSum M ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹))
  change law (floorSampleCount (populationSourceExtension g1) q.1 k)
      (floorSampleCount (populationSourceExtension g1) q.2 k) =
    law (floorSampleCount (populationSourceExtension g2) q.1 k)
      (floorSampleCount (populationSourceExtension g2) q.2 k)
  exact congrArg₂ law (congrArg (fun r => Nat.floor ((k : ℝ) * r)) hhi)
    (congrArg (fun r => Nat.floor ((k : ℝ) * r)) hlo)

/-- A.e. changes of matching preserve the complete actual conditional
score-gap law at every horizon. The Bernoulli function is arbitrary subject
only to its probability bounds. -/
theorem sourcePopulationFloorScoreGapLaw_ae_eq_of_matching_ae_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g1 g2 : ℝ → ℝ) (hg : g1 =ᵐ[populationQualityMeasure] g2) (k : ℕ) :
    (fun q => sourcePopulationFloorScoreGapLaw β hβ0 hβ1 (fun θ => g1 θ.val) k q)
      =ᵐ[populationQualityMeasure.prod populationQualityMeasure]
        (fun q => sourcePopulationFloorScoreGapLaw β hβ0 hβ1 (fun θ => g2 θ.val) k q) := by
  filter_upwards [sourceMatching_pair_extensions_ae_eq g1 g2 hg] with q hq
  exact sourcePopulationFloorScoreGapLaw_congr_matching_at_pair β hβ0 hβ1 _ _ k q hq.1 hq.2

/-- The actual signed floor-score comparison kernel is invariant a.e. under
an a.e. change of matching; no supplied kernel equality is used. -/
theorem sourcePopulationPkKernel_ae_eq_of_matching_ae_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g1 g2 : ℝ → ℝ) (hg : g1 =ᵐ[populationQualityMeasure] g2) (k : ℕ) :
    sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g1 θ.val) k
      =ᵐ[populationQualityMeasure.prod populationQualityMeasure]
        sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g2 θ.val) k := by
  filter_upwards [sourceMatching_pair_extensions_ae_eq g1 g2 hg] with q hq
  unfold sourcePopulationPkKernel twoSampleFloorPkObjectiveProb floorSampleCount
  simp only [hq.1, hq.2]

/-- The actual source complement-error kernel is likewise invariant a.e.,
including zero-count horizons and endpoint Bernoulli laws. -/
theorem sourcePopulationComplementErrorKernel_ae_eq_of_matching_ae_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g1 g2 : ℝ → ℝ) (hg : g1 =ᵐ[populationQualityMeasure] g2) (k : ℕ) :
    let M := binaryRatingModel (populationSourceExtension β)
      (populationSourceExtension_nonneg β hβ0) (populationSourceExtension_le_one β hβ1)
    (fun q : ℝ × ℝ => twoSampleFloorPkComplementErrorProb M
      (populationSourceExtension (fun θ => g1 θ.val)) q.1 q.2 k)
      =ᵐ[populationQualityMeasure.prod populationQualityMeasure]
        (fun q : ℝ × ℝ => twoSampleFloorPkComplementErrorProb M
          (populationSourceExtension (fun θ => g2 θ.val)) q.1 q.2 k) := by
  filter_upwards [sourceMatching_pair_extensions_ae_eq g1 g2 hg] with q hq
  unfold twoSampleFloorPkComplementErrorProb floorSampleCount
  simp only [hq.1, hq.2]

/-- Actual finite cross-bin objectives are identical at every horizon after
an a.e. change of matching. Any weight is allowed: the identity follows from
the underlying sampling kernels, not from an assumed integral equality. -/
theorem sourcePopulationCrossBinFiniteObjective_eq_of_matching_ae_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g1 g2 : ℝ → ℝ) (hg : g1 =ᵐ[populationQualityMeasure] g2)
    (w : ℝ × ℝ → ℝ) (k : ℕ) :
    sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g1 θ.val) w k =
      sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g2 θ.val) w k := by
  unfold sourcePopulationCrossBinFiniteObjective
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (sourcePopulationPkKernel_ae_eq_of_matching_ae_eq
    β hβ0 hβ1 g1 g2 hg k)] with q hq
  rw [hq]

/-- The actual cross-bin complement-error integral is identical at every
horizon after an a.e. change of matching, for the same original source law. -/
theorem sourcePopulationCrossBinError_eq_of_matching_ae_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g1 g2 : ℝ → ℝ) (hg : g1 =ᵐ[populationQualityMeasure] g2)
    (w : ℝ × ℝ → ℝ) (k : ℕ) :
    sourcePopulationCrossBinError β hβ0 hβ1 (fun θ => g1 θ.val) w k =
      sourcePopulationCrossBinError β hβ0 hβ1 (fun θ => g2 θ.val) w k := by
  unfold sourcePopulationCrossBinError
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (sourcePopulationComplementErrorKernel_ae_eq_of_matching_ae_eq
    β hβ0 hβ1 g1 g2 hg k)] with q hq
  rw [hq]

/-- The limiting value depends only on beta, so equality of the actual
finite objectives gives equality of the actual cross-bin gaps for all times. -/
theorem sourcePopulationCrossBinGap_eq_of_matching_ae_eq
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g1 g2 : ℝ → ℝ) (hg : g1 =ᵐ[populationQualityMeasure] g2)
    (w : ℝ × ℝ → ℝ) (k : ℕ) :
    sourcePopulationCrossBinLimitingObjective β w -
        sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g1 θ.val) w k =
      sourcePopulationCrossBinLimitingObjective β w -
        sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g2 θ.val) w k := by
  rw [sourcePopulationCrossBinFiniteObjective_eq_of_matching_ae_eq β hβ0 hβ1 g1 g2 hg w k]

end

end GJ19OptimalBinaryRatingSystems

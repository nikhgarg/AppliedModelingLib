import GJ19OptimalBinaryRatingSystems.SourceLexicographicDesign
import GJ19OptimalBinaryRatingSystems.SourceUniformArchiveTransfer
import GJ19OptimalBinaryRatingSystems.Assumptions
import GJ19OptimalBinaryRatingSystems.SourceRuntimeBound

/-!
# Interval quantiles and uniform subsequence limits of source rating curves

The interval quantile is the native right-cell index divided by the number
of cells. Its range and exact floor recovery follow from that definition.
Uniform optimal endpoint levels and arbitrary right-cell cut maps instantiate
Theorem B.1 without supplying representation or selector identities.

The convergence hypothesis concerns the quantiles of the very same cut
family used to construct the rating curves. No convergence condition is
transferred between different selections of primary optimizers. Pointwise
right-cell representatives, including cutpoints, are used throughout.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

/-- The printed interval quantile `i/N`, with the native right-cell convention. -/
def sourceIntervalQuantile {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (θ : ℝ) : ℝ :=
  ((sourceRatingCellIndex hN cut θ).val : ℝ) / (N : ℝ)

theorem sourceIntervalQuantile_mem_Icc {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (θ : ℝ) :
    sourceIntervalQuantile hN cut θ ∈ Icc (0 : ℝ) 1 := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨div_nonneg (Nat.cast_nonneg _) hNR.le, ?_⟩
  apply (div_le_one hNR).mpr
  exact_mod_cast (Nat.le_of_lt (sourceRatingCellIndex hN cut θ).isLt)

theorem sourceIntervalQuantile_floor {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (θ : ℝ) :
    Nat.floor ((N : ℝ) * sourceIntervalQuantile hN cut θ) =
      (sourceRatingCellIndex hN cut θ).val := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hmul : (N : ℝ) * sourceIntervalQuantile hN cut θ =
      ((sourceRatingCellIndex hN cut θ).val : ℝ) := by
    unfold sourceIntervalQuantile
    field_simp
  rw [hmul, Nat.floor_natCast]

/-- On each actual half-open source cell this quantile is literally `i/N`;
in particular, this is a pointwise identity at its lower cutpoint. -/
theorem sourceIntervalQuantile_eq_on_halfOpenCell {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (i : Fin N) {θ : ℝ} (hθ : θ ∈ Ico (cut i.castSucc) (cut i.succ)) :
    sourceIntervalQuantile hN cut θ = (i.val : ℝ) / (N : ℝ) := by
  rw [sourceIntervalQuantile, sourceRatingCellIndex_eq_on_halfOpenCell hN cut hcut i hθ]

/-- Quality one receives the last cell's quantile, consistent with the
constant right continuation of the printed half-open cells. -/
theorem sourceIntervalQuantile_eq_at_one {N : ℕ} (hN : 0 < N)
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut)
    (hone : cut (Fin.last N) = 1) :
    sourceIntervalQuantile hN cut 1 = ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
  unfold sourceIntervalQuantile
  rw [sourceRatingCellIndex_eq_last_of_lowerCut_le hN cut]
  · rfl
  · rw [← hone]
    apply hcut.monotone
    change N - 1 ≤ N
    omega

/-- Interval-quantile sequence of an arbitrary cut family with at least two
cells. The one-cell quantile is zero; the unused zero-cell index is also zero. -/
def sourceIntervalQuantileSeq
    (cut : (m : ℕ) → Fin ((m + 2) + 1) → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, θ => sourceIntervalQuantile (by omega : 0 < m + 2) (cut m) θ

/-- Right-cell curves at the unique uniform optimal endpoint levels. Proper
source partitions additionally require strict cuts with endpoints zero and one. The
one-level curve is constant; no positive finite exponent is assigned to it. -/
def sourceUniformIntervalRatingSeq
    (cut : (m : ℕ) → Fin ((m + 2) + 1) → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, θ => sourceRatingCurve (by omega : 0 < m + 2) (cut m)
      (canonicalUniformEqualizedEndpointLevels m) θ

theorem sourceUniformIntervalRatingSeq_eq_at_one
    (cut : (m : ℕ) → Fin ((m + 2) + 1) → ℝ) (m : ℕ)
    (hcut : StrictMono (cut m)) (hone : cut m (Fin.last (m + 2)) = 1) :
    sourceUniformIntervalRatingSeq cut (m + 2) 1 = 1 := by
  change sourceRatingCurve (by omega : 0 < m + 2) (cut m)
    (canonicalUniformEqualizedEndpointLevels m) 1 = 1
  rw [sourceRatingCurve_eq_at_one _ _ hcut hone]
  simpa [sourceRatingLastIndex, lastLevelIndex] using
    (canonicalUniformEqualizedEndpointLevels_levelVector m).2.1

/-- The source level constructor at any proper cut chain under positive
uniform matching is exactly the canonical uniform optimal vector. -/
theorem sourceOptimalEndpointLevels_uniform_eq_canonical {m : ℕ} (hm : 0 < m)
    (cut : Fin ((m + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (m + 2)) = 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    sourceOptimalEndpointLevels hm cut hcut hzero hone (fun _ => c)
      (SourceMatchingFunction_const hc0 hc1) =
        canonicalUniformEqualizedEndpointLevels m := by
  apply canonicalUniformEqualizedEndpointLevels_eq_of_isMaximizerOn
  have hmax := sourceOptimalEndpointLevels_isMaximizerOn hm cut hcut hzero hone
    (fun _ => c) (SourceMatchingFunction_const hc0 hc1)
  rw [sourceUniform_essentialCellCoefficients_eq_const cut hcut c] at hmax
  refine ⟨hmax.1, ?_⟩
  intro alternative halt
  have hle := hmax.2 alternative halt
  dsimp only at hle
  have hscale : ∀ xs : Fin (m + 2) → ℝ,
      binaryEndpointAwareAdjacentRateObjective xs (fun _ => c) =
        c * binaryEndpointAwareAdjacentRateObjective xs (fun _ => (1 : ℝ)) := by
    intro xs
    simpa using binaryEndpointAwareAdjacentRateObjective_mul_sampleRate hc0 xs (fun _ => 1)
  rw [hscale, hscale] at hle
  exact (mul_le_mul_iff_right₀ hc0).mp hle

/-- Theorem B.1's convergence conclusion for an arbitrary right-cell cut map
family. Uniform convergence of its interval quantiles is the only convergence
premise; uniform endpoint-level optimality,
pointwise curve representation, quantile range and floor recovery are derived.
The cut family is arbitrary, so no tie-selection assumption is introduced. -/
theorem sourceUniformIntervalRatingSeq_dyadic_uniform_convergence
    (cut : (m : ℕ) → Fin ((m + 2) + 1) → ℝ) (quantileLimit : ℝ → ℝ)
    (hquantile : TendstoUniformlyOn (sourceIntervalQuantileSeq cut) quantileLimit
      atTop (Icc (0 : ℝ) 1)) :
    ∀ C : ℕ, ∃ betaLimit : ℝ → ℝ,
      TendstoUniformlyOn
        (fun N => sourceUniformIntervalRatingSeq cut (theoremB1SubsequenceIndex C N))
        betaLimit atTop (Icc (0 : ℝ) 1) := by
  let levelIndex := fun (m : ℕ) (θ : ℝ) =>
    sourceRatingCellIndex (by omega : 0 < m + 2) (cut m) θ
  have hfloor : ∀ m θ, θ ∈ Icc (0 : ℝ) 1 →
      (levelIndex m θ).val =
        min (Nat.floor (((m + 2 : ℕ) : ℝ) *
          sourceIntervalQuantileSeq cut (m + 2) θ)) (m + 1) := by
    intro m θ _
    change (sourceRatingCellIndex (by omega : 0 < m + 2) (cut m) θ).val =
      min (Nat.floor (((m + 2 : ℕ) : ℝ) *
        sourceIntervalQuantile (by omega : 0 < m + 2) (cut m) θ)) (m + 1)
    rw [sourceIntervalQuantile_floor]
    exact (Nat.min_eq_left (by
      have hi := (sourceRatingCellIndex (by omega : 0 < m + 2) (cut m) θ).isLt
      omega)).symm
  have hprinciple :=
    theoremB1_uniform_subsequence_principle_to_of_quantile_floor_tendstoUniformlyOn_geometric_mesh
      (sourceUniformIntervalRatingSeq cut) (sourceIntervalQuantileSeq cut) quantileLimit
      canonicalUniformEqualizedEndpointLevels levelIndex
      (fun _ _ => rfl) canonicalUniformEqualizedEndpointLevels_isMaximizerOn hfloor
      (fun m θ _ => sourceIntervalQuantile_mem_Icc (by omega) (cut m) θ) hquantile
  exact hprinciple hquantile

/-- The actual greatest primary cut family obtained from the source's
positive normalized weight. Integrability is derived from normalization. -/
def sourceUniformWeightCutFamily (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (m : ℕ) : Fin ((m + 2) + 1) → ℝ :=
  sourceGreatestPartitionCut (m + 2) (by omega) w
    (sourceOrderedPairWeight_integrable_of_normalized w hnorm) hpositive

theorem sourceUniformWeightCutFamily_properties (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (m : ℕ) :
    let cut := sourceUniformWeightCutFamily w hnorm hpositive m
    StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (m + 2)) = 1 ∧
      (∀ alternative ∈ sourceClosedCutSpace (m + 2),
        sourceWeightedPartitionValue (m + 2) alternative w ≤
          sourceWeightedPartitionValue (m + 2) cut w) ∧
      ∀ alternative ∈ sourceClosedCutSpace (m + 2),
        sourceWeightedPartitionValue (m + 2) alternative w =
          sourceWeightedPartitionValue (m + 2) cut w → alternative ≤ cut :=
  sourceGreatestPartitionCut_properties (m + 2) (by omega) w
    (sourceOrderedPairWeight_integrable_of_normalized w hnorm) hpositive

/-- These actual curves maximize the primary population value against all
monotone bounded source rules with no more than the prescribed number of
interior probabilities. No primary optimizer is supplied as an input. -/
theorem sourceUniformWeightRatingSeq_primary_maximal (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (m : ℕ)
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1)
    (hcard : (β '' Ioo (0 : ℝ) 1).ncard ≤ m + 2) :
    sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
      sourcePopulationCrossBinLimitingObjective
        (fun θ => sourceUniformIntervalRatingSeq
          (sourceUniformWeightCutFamily w hnorm hpositive) (m + 2) θ.val) w := by
  let cut := sourceUniformWeightCutFamily w hnorm hpositive m
  obtain ⟨hcut, hzero, hone, hmax, _⟩ :=
    sourceUniformWeightCutFamily_properties w hnorm hpositive m
  let level := canonicalUniformEqualizedEndpointLevels m
  have hlevel := canonicalUniformEqualizedEndpointLevels_levelVector m
  let S := sourceEndpointRatingCurve_finiteCells cut hcut hzero hone level hlevel
  have hvalue := S.limiting_objective_eq_weighted_partition_value w
  change sourcePopulationCrossBinLimitingObjective
    (fun θ => sourceEndpointRatingCurve cut level θ.val) w =
      sourceWeightedPartitionValue (m + 2) cut w at hvalue
  change sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
    sourcePopulationCrossBinLimitingObjective
      (fun θ => sourceEndpointRatingCurve cut level θ.val) w
  rw [hvalue]
  exact sourceFiniteRating_limiting_value_le_partition_max cut w hmax β hβmono hβ hfinite hcard

/-- Theorem B.1 instantiated with the actual weight-selected primary cuts
and their uniform optimal levels. The quantile convergence premise is bound
to this exact constructed family, not to another primary-tie representative. -/
theorem sourceNormalizedWeight_uniform_dyadic_subsequence_convergence
    (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (quantileLimit : ℝ → ℝ)
    (hquantile : TendstoUniformlyOn
      (sourceIntervalQuantileSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      quantileLimit atTop (Icc (0 : ℝ) 1)) :
    ∀ C : ℕ, ∃ betaLimit : ℝ → ℝ,
      TendstoUniformlyOn
        (fun N => sourceUniformIntervalRatingSeq (sourceUniformWeightCutFamily w hnorm hpositive)
          (theoremB1SubsequenceIndex C N)) betaLimit atTop (Icc (0 : ℝ) 1) :=
  sourceUniformIntervalRatingSeq_dyadic_uniform_convergence
    (sourceUniformWeightCutFamily w hnorm hpositive) quantileLimit hquantile

/-- The right-endpoint quantiles tend to one for the actual proper source
cut family. This needs no regularity of the cuts or of a quantile limit. -/
theorem sourceUniformWeightQuantileSeq_tendsto_at_one (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    Tendsto (fun M => sourceIntervalQuantileSeq
      (sourceUniformWeightCutFamily w hnorm hpositive) M 1) atTop (𝓝 (1 : ℝ)) := by
  apply (tendsto_add_atTop_iff_nat 2).1
  have hbase : Tendsto (fun M : ℕ => 1 - (M : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  convert hbase.comp (tendsto_add_atTop_nat 2) using 1
  funext m
  obtain ⟨hcut, _, hone, _, _⟩ := sourceUniformWeightCutFamily_properties w hnorm hpositive m
  change sourceIntervalQuantile (by omega : 0 < m + 2)
    (sourceUniformWeightCutFamily w hnorm hpositive m) 1 = 1 - (((m + 2 : ℕ) : ℝ))⁻¹
  rw [sourceIntervalQuantile_eq_at_one _ _ hcut hone]
  have hden : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnum : ((m + 2 - 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m + 2)]
    norm_num
  rw [hnum]
  field_simp

/-- Uniform convergence on the printed half-open source domain extends to
the closed quality domain by assigning the limiting endpoint quantile one.
No assumption about the original limit's unused value at one is needed. -/
theorem sourceUniformWeightQuantileSeq_uniform_Ico_to_Icc
    (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (quantileLimit : ℝ → ℝ)
    (hquantile : TendstoUniformlyOn
      (sourceIntervalQuantileSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      quantileLimit atTop (Ico (0 : ℝ) 1)) :
    TendstoUniformlyOn
      (sourceIntervalQuantileSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      (fun θ => if θ = 1 then 1 else quantileLimit θ) atTop (Icc (0 : ℝ) 1) := by
  have hinner : TendstoUniformlyOn
      (sourceIntervalQuantileSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      (fun θ => if θ = 1 then 1 else quantileLimit θ) atTop (Ico (0 : ℝ) 1) :=
    hquantile.congr_right (by intro θ hθ; simp [ne_of_lt hθ.2])
  have hboundary : TendstoUniformlyOn
      (sourceIntervalQuantileSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      (fun θ => if θ = 1 then 1 else quantileLimit θ) atTop {(1 : ℝ)} := by
    apply tendstoUniformlyOn_singleton_iff_tendsto.mpr
    simpa using sourceUniformWeightQuantileSeq_tendsto_at_one w hnorm hpositive
  intro u hu
  filter_upwards [hinner u hu, hboundary u hu] with M hM hMone θ hθ
  by_cases hθone : θ = 1
  · exact hMone θ (by simp [hθone])
  · exact hM θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hθone⟩

/-- The same actual weight-selected rating family has B.1's closed-domain
uniform subsequence limits even when quantile convergence is stated only on
the printed half-open cells. The endpoint extension is derived internally. -/
theorem sourceNormalizedWeight_uniform_dyadic_subsequence_convergence_Ico
    (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (quantileLimit : ℝ → ℝ)
    (hquantile : TendstoUniformlyOn
      (sourceIntervalQuantileSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      quantileLimit atTop (Ico (0 : ℝ) 1)) :
    ∀ C : ℕ, ∃ betaLimit : ℝ → ℝ,
      TendstoUniformlyOn
        (fun N => sourceUniformIntervalRatingSeq (sourceUniformWeightCutFamily w hnorm hpositive)
          (theoremB1SubsequenceIndex C N)) betaLimit atTop (Icc (0 : ℝ) 1) :=
  sourceNormalizedWeight_uniform_dyadic_subsequence_convergence w hnorm hpositive
    (fun θ => if θ = 1 then 1 else quantileLimit θ)
    (sourceUniformWeightQuantileSeq_uniform_Ico_to_Icc w hnorm hpositive quantileLimit hquantile)

end
end GJ19OptimalBinaryRatingSystems

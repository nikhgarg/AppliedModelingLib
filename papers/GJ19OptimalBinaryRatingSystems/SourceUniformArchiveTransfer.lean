import GJ19OptimalBinaryRatingSystems.ArchivalThreeLevelDesign
import GJ19OptimalBinaryRatingSystems.ProofBridge
import GJ19OptimalBinaryRatingSystems.SourcePiecewiseIntegralRate

/-!
# The actual archival objective under uniform matching

Uniform matching gives equal floor counts to every quality. Two sellers with
the same assigned Bernoulli probability therefore have identical finite
sample laws and equal counts, so exchanging their samples cancels the signed
comparison at every horizon, even before positive counts are attained. The
native equal-law theorem already proves this sampling symmetry.

This module transfers the actual cross-bin objective to the original
all-strict-pairs objective for uniform matching, without restricting the
interior probabilities to fair levels. It does not transfer the unrestricted
variable-matching statements. Positive extended rates include the constant
and perfect-two-level infinite cases; they are not silently identified with
positive finite rates.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter Topology AppliedModelingLib AppliedModelingLib.Probability
open scoped BigOperators Classical

/-- A positive uniform matching coefficient at most one satisfies all
primitive source matching assumptions; half of it is a strict lower bound. -/
theorem SourceMatchingFunction_const {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    SourceMatchingFunction (fun _ : ℝ => c) := by
  refine ⟨monotone_const.monotoneOn sourceQualityDomain, fun _ _ => hc1,
    c / 2, half_pos hc0, ?_⟩
  intro θ _
  linarith

private theorem uniform_archive_source_pair_mem :
    ∀ᵐ q ∂lemmaC4SourceOrderedPairMeasure,
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain ∧ q.2 < q.1 := by
  have hquality : ∀ᵐ q ∂(populationQualityMeasure.prod populationQualityMeasure),
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain := by
    change ∀ᵐ q ∂((volume.restrict sourceQualityDomain).prod
      (volume.restrict sourceQualityDomain)), q ∈ sourceQualityDomain ×ˢ sourceQualityDomain
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [ae_restrict_of_ae hquality,
    ae_restrict_mem AppliedModelingLib.isOpen_strictUpperPairSet.measurableSet] with q hq hstrict
  exact ⟨hq.1, hq.2, hstrict⟩

/-- Equal probabilities under uniform matching cancel the actual source
signed comparison at every horizon, including horizons with zero counts.
The equal-law/equal-count symmetry is reused, not assumed as a kernel input. -/
theorem sourceUniform_same_level_Pk_zero
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (c : ℝ) (hi lo : sourceQualityDomain) (k : ℕ) (hsame : β hi = β lo) :
    twoSampleFloorPkObjectiveProb (binaryRatingModel β hβ0 hβ1)
      (fun _ => c) hi lo k = 0 :=
  ProofBridge.binaryRatingModel_twoSampleFloorPkObjectiveProb_eq_zero_of_equal_successProb_equal_sampleRate
    β hβ0 hβ1 (fun _ => c) hi lo k hsame rfl

/-- The actual all-pairs and cross-bin finite source objectives agree for
every horizon under uniform matching. No finite-range, fair-level, positive
count, or matching-positivity premise is needed for this exact law identity. -/
theorem sourceUniform_allPairsFiniteObjective_eq_cross
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβ : Measurable β) (c : ℝ) (w : ℝ × ℝ → ℝ) (k : ℕ) :
    sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun _ => c) w k =
      sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun _ => c) w k := by
  let H := {q : ℝ × ℝ | populationSourceExtension β q.1 ≠ populationSourceExtension β q.2}
  have hH : MeasurableSet H :=
    (measurableSet_eq_fun ((populationSourceExtension_measurable β hβ).comp measurable_fst)
      ((populationSourceExtension_measurable β hβ).comp measurable_snd)).compl
  have hcross : sourcePopulationCrossBinSet β = strictUpperPairSet ∩ H := by
    ext q
    rfl
  let f := fun q => w q * sourcePopulationPkKernel β hβ0 hβ1 (fun _ => c) k q
  unfold sourcePopulationAllPairsFiniteObjective sourcePopulationCrossBinFiniteObjective
  change (∫ q in strictUpperPairSet, f q ∂(populationQualityMeasure.prod populationQualityMeasure)) =
    ∫ q in sourcePopulationCrossBinSet β, f q ∂(populationQualityMeasure.prod populationQualityMeasure)
  calc
    _ = ∫ q in strictUpperPairSet, H.indicator f q
        ∂(populationQualityMeasure.prod populationQualityMeasure) := by
      apply integral_congr_ae
      filter_upwards [uniform_archive_source_pair_mem] with q hq
      by_cases hsame : populationSourceExtension β q.1 = populationSourceExtension β q.2
      · let hi : sourceQualityDomain := ⟨q.1, hq.1⟩
        let lo : sourceQualityDomain := ⟨q.2, hq.2.1⟩
        have hequal : β hi = β lo := (populationSourceExtension_apply β hi).symm.trans
          (hsame.trans (populationSourceExtension_apply β lo))
        have hkernel : sourcePopulationPkKernel β hβ0 hβ1 (fun _ => c) k q = 0 := by
          have hpair := sourcePopulationPkKernel_eq_source_sampled_pair β hβ0 hβ1 (fun _ => c) k hi lo
          simpa only [Prod.mk.eta] using hpair.trans (sourceUniform_same_level_Pk_zero β hβ0 hβ1 c hi lo k hequal)
        simp [H, f, hsame, hkernel]
      · simp [H, hsame]
    _ = _ := by rw [setIntegral_indicator hH, hcross]

/-- The actual archival finite objective converges to the limiting source
cross-bin mass for every monotone bounded source probability curve under
positive uniform matching. Only integrability is required of the weight. -/
theorem sourceUniform_allPairsFiniteObjective_tendsto
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβmono : Monotone β) (c : ℝ) (hc0 : 0 < c)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    Tendsto (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun _ => c) w)
      atTop (𝓝 (sourcePopulationCrossBinLimitingObjective β w)) := by
  have hcross : IntegrableOn w (sourcePopulationCrossBinSet β)
      (populationQualityMeasure.prod populationQualityMeasure) := by
    apply (show IntegrableOn w strictUpperPairSet
      (populationQualityMeasure.prod populationQualityMeasure) from hw).mono_set
    intro q hq
    exact hq.1
  have heq : sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun _ => c) w =
      sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun _ => c) w :=
    funext fun k => sourceUniform_allPairsFiniteObjective_eq_cross β hβ0 hβ1 hβmono.measurable c w k
  rw [heq]
  exact sourcePopulationCrossBinFiniteObjective_tendsto β hβ0 hβ1 hβmono
    (fun _ => c) measurable_const (fun _ => hc0) w hcross

/-- Under uniform matching, positive extended archival gap rate is exactly
finite source range. The actual finite experiment is the same on both sides
of the objective identity; no supplied rate certificate is introduced. -/
theorem sourceUniform_allPairs_gap_positive_extended_rate_iff_finite_range
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    (∃ r : WithTop ℝ, (0 : WithTop ℝ) < r ∧
      HasExtendedExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationAllPairsFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun _ => c) w n) r) ↔ lemmaC4FiniteRangeOnIoo β 0 1 := by
  have hmono : Monotone (fun θ : sourceQualityDomain => β θ.val) := by
    intro a b hab
    exact hβmono a.property b.property hab
  have heq : sourcePopulationAllPairsFiniteObjective (fun θ => β θ.val)
      (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2) (fun _ => c) w =
      sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
        (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2) (fun _ => c) w :=
    funext fun k => sourceUniform_allPairsFiniteObjective_eq_cross _ _ _ hmono.measurable c w k
  rw [heq]
  exact sourcePopulation_gap_positive_extended_rate_iff_finite_range β (fun _ => c)
    hβmono hβ (SourceMatchingFunction_const hc0 hc1) w hw hpositive

/-- The finite-step predicate is equivalent to finite source range for the
same monotone curve, giving the archival positive extended-rate iff in the
source's finite-step terminology. Infinite cases remain included explicitly. -/
theorem sourceUniform_allPairs_gap_positive_extended_rate_iff_finite_step
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    (∃ r : WithTop ℝ, (0 : WithTop ℝ) < r ∧
      HasExtendedExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationAllPairsFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun _ => c) w n) r) ↔ lemmaC4FiniteStepOnIoo β 0 1 := by
  exact (sourceUniform_allPairs_gap_positive_extended_rate_iff_finite_range
    β hβmono hβ c hc0 hc1 w hw hpositive).trans
    (lemmaC4FiniteStepOnIoo_iff_finiteRange_of_monotoneOn β
      (hβmono.mono Ioo_subset_Icc_self)).symm

/-- A uniform coefficient is the actual essential coefficient of every
positive-length cell. Thus no ordinary-versus-essential discrepancy remains
in this uniform matching case. No endpoint or positivity premise is needed
for the constant-image identity itself. -/
theorem sourceUniform_essentialCellCoefficients_eq_const {N : ℕ}
    (cut : Fin (N + 1) → ℝ) (hcut : StrictMono cut) (c : ℝ) :
    sourceEssentialCellCoefficients cut (fun _ => c) = (fun _ => c) := by
  funext i
  have hcell : (Ioo (cut i.castSucc) (cut i.succ)).Nonempty :=
    nonempty_Ioo.mpr (hcut (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  have himage : (fun _ : ℝ => c) '' Ioo (cut i.castSucc) (cut i.succ) = {c} := by
    ext x
    constructor
    · rintro ⟨θ, _hθ, rfl⟩
      exact mem_singleton c
    · intro hx
      obtain ⟨θ, hθ⟩ := hcell
      exact ⟨θ, hθ, (mem_singleton_iff.mp hx).symm⟩
  simp only [sourceEssentialCellCoefficients, matchingCellEssentialRate, himage, csInf_singleton]

/-- The original all-pairs archival objective of any actual endpoint-normalized
finite source design with at least three cells has the positive finite adjacent
rate evaluated at the actual uniform coefficient. No rate certificate or
constant-within-bin substitution is an input. -/
theorem sourceUniform_endpointNormalized_allPairs_gap_adjacent_rate
    {m : ℕ} {β : ℝ → ℝ} (S : SourceProperFiniteCells (m + 2) β) (hm : 0 < m)
    (hlevel : BinaryEndpointLevelVector S.level)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    0 < binaryEndpointAwareAdjacentRateObjective S.level (fun _ => c) ∧
      HasExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationAllPairsFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun _ => c) w n)
        (binaryEndpointAwareAdjacentRateObjective S.level (fun _ => c)) := by
  obtain ⟨hpos, hrate⟩ := S.source_endpointNormalized_population_gap_adjacent_rate
    hm hlevel (fun _ => c) hβmono hβ (SourceMatchingFunction_const hc0 hc1) w hw hpositive
  rw [sourceUniform_essentialCellCoefficients_eq_const S.cut S.cut_strict c] at hpos hrate
  have hmono : Monotone (fun θ : sourceQualityDomain => β θ.val) := by
    intro a b hab
    exact hβmono a.property b.property hab
  refine ⟨hpos, HasExponentialRate.congr_of_forall ?_ hrate⟩
  intro n
  rw [sourceUniform_allPairsFiniteObjective_eq_cross _ _ _ hmono.measurable c w n]

/-- A one-effective-cell source design has infinite archival extended rate
under uniform matching. This is the eventually-zero interpretation, not a
finite rate inferred from Lean's total-real logarithm at zero. -/
theorem sourceUniform_allPairs_gap_infinite_rate_of_one_cell
    {β : ℝ → ℝ} (S : SourceProperFiniteCells 1 β)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    HasExtendedExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationAllPairsFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun _ => c) w n) ⊤ := by
  have hmono : Monotone (fun θ : sourceQualityDomain => β θ.val) := by
    intro a b hab
    exact hβmono a.property b.property hab
  have hrate := sourcePopulation_gap_infinite_rate_of_one_cell S (fun _ => c)
    hβmono hβ (SourceMatchingFunction_const hc0 hc1) w hw
  cases hrate with
  | infinite hzero =>
      apply HasExtendedExponentialRate.infinite
      filter_upwards [hzero] with n hn
      rw [sourceUniform_allPairsFiniteObjective_eq_cross _ _ _ hmono.measurable c w n]
      exact hn

/-- Perfectly separated deterministic two-level designs have infinite
archival extended rate. Positivity of uniform matching eventually makes the
cross-level comparisons exact; no positive finite rate is asserted here. -/
theorem sourceUniform_allPairs_gap_infinite_rate_of_two_perfect_cells
    {β : ℝ → ℝ} (S : SourceProperFiniteCells 2 β)
    (hzero : S.level 0 = 0) (hone : S.level 1 = 1)
    (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    HasExtendedExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationAllPairsFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun _ => c) w n) ⊤ := by
  have hmono : Monotone (fun θ : sourceQualityDomain => β θ.val) := by
    intro a b hab
    exact hβmono a.property b.property hab
  have hrate := sourcePopulation_gap_infinite_rate_of_two_perfect_cells S hzero hone
    (fun _ => c) hβmono hβ (SourceMatchingFunction_const hc0 hc1) w hw
  cases hrate with
  | infinite hzero =>
      apply HasExtendedExponentialRate.infinite
      filter_upwards [hzero] with n hn
      rw [sourceUniform_allPairsFiniteObjective_eq_cross _ _ _ hmono.measurable c w n]
      exact hn

/-- Source normalization alone supplies weight integrability for the
uniform-matching archival finite-step iff. This is a primitive source endpoint,
not an assumed optimizer, rate, or cancellation certificate. -/
theorem sourceNormalizedWeight_uniform_allPairs_gap_positive_extended_rate_iff_finite_step
    (β : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    (∃ r : WithTop ℝ, (0 : WithTop ℝ) < r ∧
      HasExtendedExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationAllPairsFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun _ => c) w n) r) ↔ lemmaC4FiniteStepOnIoo β 0 1 :=
  sourceUniform_allPairs_gap_positive_extended_rate_iff_finite_step β hβmono hβ c hc0 hc1
    w (sourceOrderedPairWeight_integrable_of_normalized w hnorm) hpositive

end

end GJ19OptimalBinaryRatingSystems

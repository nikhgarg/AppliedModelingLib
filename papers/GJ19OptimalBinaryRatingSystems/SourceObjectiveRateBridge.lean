import GJ19OptimalBinaryRatingSystems.SourceObjectiveConvergence
import GJ19OptimalBinaryRatingSystems.NonfiniteSourceRate

/-!
# One source law for objective gaps and the C.4 error theorem

The population objective and the C.4 continuum kernel use different extensions
outside the realized unit quality interval. This module proves their sampling
laws agree on every realized pair and then identifies their error integrals.
The zero-rate conclusion therefore applies to the gap of the actual objective,
not a separately supplied auxiliary sequence or gap identity.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability Filter MeasureTheory Topology

private theorem source_quality_pair_mem :
    ∀ᵐ q ∂(populationQualityMeasure.prod populationQualityMeasure),
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain := by
  change ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
    (volume.restrict (Set.Icc (0 : ℝ) 1))),
      q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

/-- Changing unused real tails does not change the source floor-score law
on any pair of realized qualities. -/
theorem sourcePopulationPkKernel_eq_C4_sampled_pair
    (successProb sampleRate : ℝ → ℝ)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hi lo : sourceQualityDomain) (k : ℕ) :
    sourcePopulationPkKernel (fun θ => successProb θ.val)
        (fun θ => (hprob θ.val θ.property).1)
        (fun θ => (hprob θ.val θ.property).2)
        (fun θ => sampleRate θ.val) k (hi.val, lo.val) =
      twoSampleFloorPkObjectiveProb
        (binaryRatingModel (lemmaC4QualityExtension successProb)
          (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).1)
          (fun θ => (lemmaC4QualityExtension_probability_bounds successProb hprob θ).2))
        (lemmaC4QualityExtension sampleRate) hi.val lo.val k := by
  rw [sourcePopulationPkKernel_eq_source_sampled_pair]
  unfold twoSampleFloorPkObjectiveProb floorSampleCount
  simp only [lemmaC4QualityExtension_eq sampleRate hi.property,
    lemmaC4QualityExtension_eq sampleRate lo.property]
  unfold twoSamplePkObjectiveProb twoSampleScoreGapStrictRightProb
    twoSampleScoreGapStrictLeftProb twoSampleRatingLaw
  simp only [binaryRatingModel, realBinaryRatingLDPModel,
    lemmaC4QualityExtension_eq successProb hi.property,
    lemmaC4QualityExtension_eq successProb lo.property, twoSampleScoreGapSum]
  rfl

/-- The objective's cross-bin error is the C.4 error of exactly the same
source beta, g and weight. The unused-tail extensions and indicator versus
restricted-domain presentations are eliminated by a.e. identities. -/
theorem sourcePopulationCrossBinError_eq_C4_source_error
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (weight : ℝ × ℝ → ℝ) (k : ℕ) :
    sourcePopulationCrossBinError (fun θ => successProb θ.val)
        (fun θ => (hprob θ.val θ.property).1)
        (fun θ => (hprob θ.val θ.property).2)
        (fun θ => sampleRate θ.val) weight k =
      ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure := by
  classical
  let β : sourceQualityDomain → ℝ := fun θ => successProb θ.val
  let βe := populationSourceExtension β
  have hβmono : Monotone β := by
    intro a b hab
    exact hmono a.property b.property hab
  let different : Set (ℝ × ℝ) := {q | βe q.1 ≠ βe q.2}
  have hdifferent : MeasurableSet different := by
    have hf : Measurable (fun q : ℝ × ℝ => βe q.1) :=
      (populationSourceExtension_measurable β hβmono.measurable).comp measurable_fst
    have hs : Measurable (fun q : ℝ × ℝ => βe q.2) :=
      (populationSourceExtension_measurable β hβmono.measurable).comp measurable_snd
    exact (measurableSet_eq_fun hf hs).compl
  have hset : sourcePopulationCrossBinSet β = different ∩ strictUpperPairSet := by
    ext q
    exact and_comm
  unfold sourcePopulationCrossBinError lemmaC4SourceOrderedPairMeasure
  change (∫ q, _ ∂(populationQualityMeasure.prod populationQualityMeasure).restrict
    (sourcePopulationCrossBinSet β)) = _
  rw [hset, ← Measure.restrict_restrict hdifferent, ← integral_indicator hdifferent]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae source_quality_pair_mem] with q hq
  let hi : sourceQualityDomain := ⟨q.1, hq.1⟩
  let lo : sourceQualityDomain := ⟨q.2, hq.2⟩
  have hβHi : βe q.1 = successProb q.1 := populationSourceExtension_apply β hi
  have hβLo : βe q.2 = successProb q.2 := populationSourceExtension_apply β lo
  have hclampHi := lemmaC4QualityExtension_eq successProb hq.1
  have hclampLo := lemmaC4QualityExtension_eq successProb hq.2
  have hpk := sourcePopulationPkKernel_eq_C4_sampled_pair successProb sampleRate hprob hi lo k
  by_cases hdiff : q ∈ different
  · rw [Set.indicator_of_mem hdiff]
    unfold lemmaC4SourceCrossErrorKernel
    have hne : lemmaC4QualityExtension successProb q.1 ≠
        lemmaC4QualityExtension successProb q.2 := by
      simpa only [different, Set.mem_setOf_eq, hβHi, hβLo, hclampHi, hclampLo] using hdiff
    rw [if_neg hne, twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb,
      twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb]
    change weight q * (1 - sourcePopulationPkKernel β
      (fun θ => (hprob θ.val θ.property).1)
      (fun θ => (hprob θ.val θ.property).2)
      (fun θ => sampleRate θ.val) k q) = _
    rw [hpk]
  · rw [Set.indicator_of_notMem hdiff]
    unfold lemmaC4SourceCrossErrorKernel
    have heq : lemmaC4QualityExtension successProb q.1 =
        lemmaC4QualityExtension successProb q.2 := by
      simpa only [different, Set.mem_setOf_eq, hβHi, hβLo, hclampHi, hclampLo,
        not_not] using hdiff
    rw [if_pos heq, mul_zero]

/-- Integrability on all ordered source pairs restricts to the cross-bin
comparison domain, with no bounded-weight or continuity assumption. -/
theorem source_weight_integrableOn_crossBin
    (β : sourceQualityDomain → ℝ) (weight : ℝ × ℝ → ℝ)
    (hw : Integrable weight lemmaC4SourceOrderedPairMeasure) :
    IntegrableOn weight (sourcePopulationCrossBinSet β)
      (populationQualityMeasure.prod populationQualityMeasure) := by
  have hsub : sourcePopulationCrossBinSet β ⊆ strictUpperPairSet :=
    fun _ hq => hq.1
  have hrestrict : IntegrableOn weight (sourcePopulationCrossBinSet β)
      lemmaC4SourceOrderedPairMeasure := hw.integrableOn
  simpa only [IntegrableOn, lemmaC4SourceOrderedPairMeasure,
    Measure.restrict_restrict_of_subset hsub] using hrestrict

/-- The actual source objective gap is C.4's error integral for the same
rating function, matching function and weight. -/
theorem sourcePopulationCrossBin_gap_eq_C4_source_error
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hw : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (k : ℕ) :
    sourcePopulationCrossBinLimitingObjective (fun θ => successProb θ.val) weight -
        sourcePopulationCrossBinFiniteObjective (fun θ => successProb θ.val)
          (fun θ => (hprob θ.val θ.property).1)
          (fun θ => (hprob θ.val θ.property).2)
          (fun θ => sampleRate θ.val) weight k =
      ∫ q, weight q * lemmaC4SourceCrossErrorKernel successProb sampleRate hprob k q
        ∂lemmaC4SourceOrderedPairMeasure := by
  have hβmono : Monotone (fun θ : sourceQualityDomain => successProb θ.val) := by
    intro a b hab
    exact hmono a.property b.property hab
  rw [sourcePopulationCrossBinLimitingObjective_sub_finite_eq_error
    (fun θ => successProb θ.val) (fun θ => (hprob θ.val θ.property).1)
    (fun θ => (hprob θ.val θ.property).2) hβmono.measurable
    (fun θ => sampleRate θ.val) (sourceMatchingFunction_quality_measurable sampleRate hsample)
    weight (source_weight_integrableOn_crossBin _ weight hw) k]
  exact sourcePopulationCrossBinError_eq_C4_source_error successProb sampleRate hmono hprob weight k

/-- A nonfinite source-monotone rating function has zero decay exponent for
the gap of its actual cross-bin objective. Strict positivity comes from the
same sampling law, not from an assumed positive error or auxiliary identity. -/
theorem lemmaC4_nonfinite_sourcePopulation_objective_gap_zero_rate_certificate
    (successProb sampleRate : ℝ → ℝ)
    (hmono : MonotoneOn successProb sourceQualityDomain)
    (hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ successProb θ ∧ successProb θ ≤ 1)
    (hsample : SourceMatchingFunction sampleRate)
    (weight : ℝ × ℝ → ℝ) (hw : Integrable weight lemmaC4SourceOrderedPairMeasure)
    (hweight_pos : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < weight q)
    (hnotfinite : ¬ lemmaC4FiniteRangeOnIoo successProb 0 1) :
    ExponentialRateCertificate
      (fun k => sourcePopulationCrossBinLimitingObjective (fun θ => successProb θ.val) weight -
        sourcePopulationCrossBinFiniteObjective (fun θ => successProb θ.val)
          (fun θ => (hprob θ.val θ.property).1)
          (fun θ => (hprob θ.val θ.property).2)
          (fun θ => sampleRate θ.val) weight k) 0 := by
  have C := lemmaC4_nonfinite_sourceCrossError_zero_rate_certificate
    successProb sampleRate hmono hprob hsample weight hw hweight_pos hnotfinite
  apply ExponentialRateCertificate.congr _ C
  filter_upwards with k
  exact sourcePopulationCrossBin_gap_eq_C4_source_error successProb sampleRate
    hmono hprob hsample weight hw k

end

end GJ19OptimalBinaryRatingSystems

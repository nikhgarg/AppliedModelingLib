import GJ19OptimalBinaryRatingSystems.SourceLexicographicDesign
import GJ19OptimalBinaryRatingSystems.PopulationSpearmanBridge

/-!
# Fair three-level designs on the archival all-pairs domain

Equal assigned probabilities alone do not cancel the signed comparison when
the two sellers have unequal sample counts. The three levels `0, 1/2, 1`
are special: endpoints are deterministic, and simultaneous complementation
of both fair Bernoulli samples preserves their actual joint law and negates
their empirical-mean gap. This yields eventual all-pairs/cross-bin equality
without assuming matching is constant in a cell or right-continuous.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter Topology AppliedModelingLib AppliedModelingLib.Probability
open scoped BigOperators Classical ENNReal

/-- Simultaneous Bernoulli complementation is a bijection even when sample
counts differ. It does not exchange the sample sizes or sellers. -/
def archivalBinarySampleComplement (nHi nLo : ℕ) :
    Equiv.Perm ((Fin nHi → Bool) × (Fin nLo → Bool)) where
  toFun z := (fun i => !(z.1 i), fun i => !(z.2 i))
  invFun z := (fun i => !(z.1 i), fun i => !(z.2 i))
  left_inv z := by ext i <;> simp
  right_inv z := by ext i <;> simp

private theorem binaryScoreSum_complement {n : ℕ} (sample : Fin n → Bool) :
    finiteIidScoreSum binaryRatingScore (fun i => !(sample i)) =
      (n : ℝ) - finiteIidScoreSum binaryRatingScore sample := by
  unfold finiteIidScoreSum
  calc
    _ = ∑ i : Fin n, (1 - binaryRatingScore (sample i)) := by
      apply Finset.sum_congr rfl
      intro i _
      cases hsample : sample i <;> norm_num [binaryRatingScore, hsample]
    _ = _ := by rw [Finset.sum_sub_distrib]; simp

/-- The native product Bernoulli law is invariant under complementation of
both fair samples. No same-count assumption is used. -/
theorem archival_fair_twoSampleRatingLaw_complement_mass
    {Seller : Type*} (β : Seller → ℝ)
    (h0 : ∀ θ, 0 ≤ β θ) (h1 : ∀ θ, β θ ≤ 1)
    (hi lo : Seller) (hhi : β hi = 1 / 2) (hlo : β lo = 1 / 2)
    (nHi nLo : ℕ) (sample : (Fin nHi → Bool) × (Fin nLo → Bool)) :
    (twoSampleRatingLaw (realBinaryRatingLDPModel β h0 h1) hi lo nHi nLo
      (archivalBinarySampleComplement nHi nLo sample)).toReal =
    (twoSampleRatingLaw (realBinaryRatingLDPModel β h0 h1) hi lo nHi nLo sample).toReal := by
  have hHi : ∀ b : Bool,
      (realBernoulliPMF (β hi) (h0 hi) (h1 hi) (!b)).toReal =
        (realBernoulliPMF (β hi) (h0 hi) (h1 hi) b).toReal := by
    intro b
    cases b <;> simp [realBernoulliPMF_apply_true_toReal,
      realBernoulliPMF_apply_false_toReal, hhi] <;> norm_num
  have hLo : ∀ b : Bool,
      (realBernoulliPMF (β lo) (h0 lo) (h1 lo) (!b)).toReal =
        (realBernoulliPMF (β lo) (h0 lo) (h1 lo) b).toReal := by
    intro b
    cases b <;> simp [realBernoulliPMF_apply_true_toReal,
      realBernoulliPMF_apply_false_toReal, hlo] <;> norm_num
  simp only [twoSampleRatingLaw, pmfProd_apply_toReal, pmfProduct_apply_toReal,
    realBinaryRatingLDPModel, archivalBinarySampleComplement, Equiv.coe_fn_mk, hHi, hLo]

/-- Positive-count fair empirical means have zero signed comparison under
their actual independent finite sampling law, including unequal counts. -/
theorem archival_fair_twoSamplePkObjectiveProb_zero
    {Seller : Type*} (β : Seller → ℝ)
    (h0 : ∀ θ, 0 ≤ β θ) (h1 : ∀ θ, β θ ≤ 1)
    (hi lo : Seller) (hhi : β hi = 1 / 2) (hlo : β lo = 1 / 2)
    (nHi nLo : ℕ) (hnHi : 0 < nHi) (hnLo : 0 < nLo) :
    twoSamplePkObjectiveProb (realBinaryRatingLDPModel β h0 h1) hi lo nHi nLo
      ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) = 0 := by
  have hnHi' : (nHi : ℝ) ≠ 0 := by exact_mod_cast hnHi.ne'
  have hnLo' : (nLo : ℝ) ≠ 0 := by exact_mod_cast hnLo.ne'
  have hgap : ∀ sample : (Fin nHi → Bool) × (Fin nLo → Bool),
      twoSampleScoreGapSum (realBinaryRatingLDPModel β h0 h1)
        ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) (archivalBinarySampleComplement nHi nLo sample) =
      -twoSampleScoreGapSum (realBinaryRatingLDPModel β h0 h1)
        ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) sample := by
    intro sample
    change (nHi : ℝ)⁻¹ * finiteIidScoreSum binaryRatingScore (fun i => !(sample.1 i)) -
      (nLo : ℝ)⁻¹ * finiteIidScoreSum binaryRatingScore (fun i => !(sample.2 i)) =
      -((nHi : ℝ)⁻¹ * finiteIidScoreSum binaryRatingScore sample.1 -
        (nLo : ℝ)⁻¹ * finiteIidScoreSum binaryRatingScore sample.2)
    rw [binaryScoreSum_complement, binaryScoreSum_complement]
    field_simp
    ring
  have hstrict :
      twoSampleScoreGapStrictRightProb (realBinaryRatingLDPModel β h0 h1)
        hi lo nHi nLo ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) =
      twoSampleScoreGapStrictLeftProb (realBinaryRatingLDPModel β h0 h1)
        hi lo nHi nLo ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) := by
    unfold twoSampleScoreGapStrictRightProb twoSampleScoreGapStrictLeftProb pmfProb pmfExp
    apply Fintype.sum_equiv (archivalBinarySampleComplement nHi nLo)
    intro sample
    dsimp only
    simp only [archival_fair_twoSampleRatingLaw_complement_mass β h0 h1 hi lo hhi hlo,
      hgap, neg_lt_zero]
  unfold twoSamplePkObjectiveProb
  rw [hstrict, sub_self]

/-- The source's archival finite objective retains *all* strict ordered
quality pairs, including pairs assigned the same Bernoulli probability.
Coordinates are high first, as in the existing source score kernel. -/
def sourcePopulationAllPairsFiniteObjective
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : sourceQualityDomain → ℝ) (w : ℝ × ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ q, w q * sourcePopulationPkKernel β hβ0 hβ1 g k q
    ∂lemmaC4SourceOrderedPairMeasure

private theorem archival_source_ordered_pair_mem :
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

/-- Same-level comparisons vanish for the actual fair three-level law once
the positive source matching lower bound makes every floor count positive.
This is a uniform conclusion across qualities, not cellwise-constant matching. -/
theorem sourceFairThreeLevels_same_level_Pk_eventually_zero
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (hlevels : ∀ θ, β θ = 0 ∨ β θ = 1 / 2 ∨ β θ = 1) :
    ∀ᶠ k : ℕ in atTop, ∀ hi lo : sourceQualityDomain,
      β hi = β lo →
        twoSampleFloorPkObjectiveProb (binaryRatingModel β hβ0 hβ1)
          (fun θ => g θ.val) hi lo k = 0 := by
  obtain ⟨c, hc, hmatch⟩ := hg.2.2
  have hcounts := eventually_floorSampleCount_pos_of_uniform_lower
    (fun θ : sourceQualityDomain => g θ.val) (s := univ) hc
    (fun θ _ => (hmatch θ.val θ.property).le)
  filter_upwards [hcounts] with k hk hi lo hsame
  have hhi := hk hi (mem_univ hi)
  have hlo := hk lo (mem_univ lo)
  unfold twoSampleFloorPkObjectiveProb
  rcases hlevels hi with hz | hhalf | hone
  · exact realBinaryRatingLDPModel_twoSamplePkObjectiveProb_eq_zero_of_same_endpoint
      β hβ0 hβ1 hi lo false (by simpa using hz) (by simpa using hsame.symm.trans hz)
      _ _ hhi hlo
  · exact archival_fair_twoSamplePkObjectiveProb_zero β hβ0 hβ1 hi lo hhalf
      (hsame.symm.trans hhalf) _ _ hhi hlo
  · exact realBinaryRatingLDPModel_twoSamplePkObjectiveProb_eq_zero_of_same_endpoint
      β hβ0 hβ1 hi lo true (by simpa using hone) (by simpa using hsame.symm.trans hone)
      _ _ hhi hlo

/-- The archival all-pairs objective eventually equals the actual cross-bin
objective for `0,1/2,1`-valued source rules. Equality is proved from the native
sample laws; no same-level cancellation is assumed for other interior levels. -/
theorem sourceFairThreeLevels_allPairsFiniteObjective_eventually_eq_cross
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβ : Measurable β) (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (hlevels : ∀ θ, β θ = 0 ∨ β θ = 1 / 2 ∨ β θ = 1)
    (w : ℝ × ℝ → ℝ) :
    sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w
      =ᶠ[atTop] sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w := by
  have hzero := sourceFairThreeLevels_same_level_Pk_eventually_zero β hβ0 hβ1 g hg hlevels
  let H := {q : ℝ × ℝ | populationSourceExtension β q.1 ≠ populationSourceExtension β q.2}
  have hH : MeasurableSet H :=
    (measurableSet_eq_fun ((populationSourceExtension_measurable β hβ).comp measurable_fst)
      ((populationSourceExtension_measurable β hβ).comp measurable_snd)).compl
  have hcross : sourcePopulationCrossBinSet β = strictUpperPairSet ∩ H := by
    ext q
    rfl
  filter_upwards [hzero] with k hk
  let f := fun q => w q * sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g θ.val) k q
  unfold sourcePopulationAllPairsFiniteObjective sourcePopulationCrossBinFiniteObjective
  change (∫ q in strictUpperPairSet, f q ∂(populationQualityMeasure.prod populationQualityMeasure)) =
    ∫ q in sourcePopulationCrossBinSet β, f q ∂(populationQualityMeasure.prod populationQualityMeasure)
  calc
    _ = ∫ q in strictUpperPairSet, H.indicator f q
        ∂(populationQualityMeasure.prod populationQualityMeasure) := by
      apply integral_congr_ae
      filter_upwards [archival_source_ordered_pair_mem] with q hq
      by_cases hsame : populationSourceExtension β q.1 = populationSourceExtension β q.2
      · let hi : sourceQualityDomain := ⟨q.1, hq.1⟩
        let lo : sourceQualityDomain := ⟨q.2, hq.2.1⟩
        have hequal : β hi = β lo := by
          exact (populationSourceExtension_apply β hi).symm.trans
            (hsame.trans (populationSourceExtension_apply β lo))
        have hkernel : sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g θ.val) k q = 0 := by
          have hpair := sourcePopulationPkKernel_eq_source_sampled_pair
            β hβ0 hβ1 (fun θ => g θ.val) k hi lo
          simpa only [Prod.mk.eta] using hpair.trans (hk hi lo hequal)
        simp [H, f, hsame, hkernel]
      · simp [H, hsame]
    _ = _ := by rw [setIntegral_indicator hH, hcross]

/-- The archival population limit for a fair three-level rule is the cross-bin
mass, as a theorem of its actual finite law. Integrability alone suffices for
the source weight; no weight continuity or boundedness is required. -/
theorem sourceFairThreeLevels_allPairsFiniteObjective_tendsto
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβmono : Monotone β) (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (hlevels : ∀ θ, β θ = 0 ∨ β θ = 1 / 2 ∨ β θ = 1)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure) :
    Tendsto (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w)
      atTop (𝓝 (sourcePopulationCrossBinLimitingObjective β w)) := by
  have hcross : IntegrableOn w (sourcePopulationCrossBinSet β)
      (populationQualityMeasure.prod populationQualityMeasure) := by
    apply (show IntegrableOn w strictUpperPairSet
      (populationQualityMeasure.prod populationQualityMeasure) from hw).mono_set
    intro q hq
    exact hq.1
  have hlimit := sourcePopulationCrossBinFiniteObjective_tendsto β hβ0 hβ1 hβmono
    (fun θ => g θ.val) (sourceMatchingFunction_quality_measurable g hg)
    (fun θ => by obtain ⟨c, hc, hbound⟩ := hg.2.2; exact hc.trans (hbound θ.val θ.property)) w hcross
  exact (tendsto_congr' (sourceFairThreeLevels_allPairsFiniteObjective_eventually_eq_cross
    β hβ0 hβ1 hβmono.measurable g hg hlevels w)).2 hlimit

/-- Every value of the realized half-level curve is one of the three special
probabilities, including values at the quality cutpoints. -/
theorem sourceThreeLevelHalfRatingCurve_values (cut : Fin ((1 + 2) + 1) → ℝ) (θ : ℝ) :
    sourceEndpointRatingCurve cut binaryEndpointOneInteriorHalfLevel θ = 0 ∨
      sourceEndpointRatingCurve cut binaryEndpointOneInteriorHalfLevel θ = 1 / 2 ∨
      sourceEndpointRatingCurve cut binaryEndpointOneInteriorHalfLevel θ = 1 := by
  change binaryEndpointOneInteriorHalfLevel (sourceRatingCellIndex (by omega) cut θ) = 0 ∨
    binaryEndpointOneInteriorHalfLevel (sourceRatingCellIndex (by omega) cut θ) = 1 / 2 ∨
    binaryEndpointOneInteriorHalfLevel (sourceRatingCellIndex (by omega) cut θ) = 1
  generalize sourceRatingCellIndex (by omega : 0 < 1 + 2) cut θ = i
  fin_cases i <;> norm_num [binaryEndpointOneInteriorHalfLevel]

/-- The actual archival all-pairs gap of the half-level curve has the
essential-coefficient adjacent rate. Matching may vary arbitrarily within
each bin subject only to the primitive source matching assumptions. -/
theorem sourceThreeLevelHalfRatingCurve_allPairs_gap_has_adjacent_rate
    (cut : Fin ((1 + 2) + 1) → ℝ) (hcut : StrictMono cut)
    (hzero : cut 0 = 0) (hone : cut (Fin.last (1 + 2)) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hw : Integrable w lemmaC4SourceOrderedPairMeasure)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    let level := binaryEndpointOneInteriorHalfLevel
    let hlevel := binaryEndpointOneInteriorHalfLevel_isEndpointLevelVector
    0 < binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g) ∧
      HasExponentialRate
        (fun k => sourcePopulationCrossBinLimitingObjective
            (fun θ => sourceEndpointRatingCurve cut level θ.val) w -
          sourcePopulationAllPairsFiniteObjective
            (fun θ => sourceEndpointRatingCurve cut level θ.val)
            (fun θ => (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1)
            (fun θ => (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2)
            (fun θ => g θ.val) w k)
        (binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g)) := by
  let level := binaryEndpointOneInteriorHalfLevel
  let hlevel := binaryEndpointOneInteriorHalfLevel_isEndpointLevelVector
  obtain ⟨hpos, hrate⟩ := sourceEndpointPopulationGap_has_adjacent_rate (by norm_num : 0 < 1)
    cut hcut hzero hone level hlevel g hg w hw hpositive
  have hmono : Monotone (fun θ : sourceQualityDomain => sourceEndpointRatingCurve cut level θ.val) := by
    intro a b hab
    exact sourceEndpointRatingCurve_monotone cut level hlevel hab
  have heq := sourceFairThreeLevels_allPairsFiniteObjective_eventually_eq_cross
    (fun θ => sourceEndpointRatingCurve cut level θ.val)
    (fun θ => (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1)
    (fun θ => (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2)
    hmono.measurable g hg (fun θ => sourceThreeLevelHalfRatingCurve_values cut θ.val) w
  refine ⟨hpos, HasExponentialRate.congr ?_ hrate⟩
  filter_upwards [heq] with k hk
  exact congrArg (fun x => sourcePopulationCrossBinLimitingObjective
    (fun θ => sourceEndpointRatingCurve cut level θ.val) w - x) hk.symm

/-- Primitive normalized source data construct a greatest primary three-cell
partition and its actual fair half-level rating rule. The archival finite
objective converges to the global primary maximum and has the checked
essential-coefficient adjacent gap rate. The half vector also maximizes the
finite adjacent formula at these cuts.

The primary comparison permits *all* monotone bounded source rules with at
most three source probabilities, not just endpoint-normalized rules. No
archival rate dominance for arbitrary competitors is asserted: same-level
terms for non-fair interior probabilities need not cancel. Neither a primary
optimizer nor an objective limit nor a rate certificate is a caller input. -/
theorem sourceNormalizedWeight_archivalThreeLevelDesign_exists
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) :
    ∃ cut : Fin ((1 + 2) + 1) → ℝ,
      cut = sourceGreatestPartitionCut (1 + 2) (by omega) w
        (sourceOrderedPairWeight_integrable_of_normalized w hnorm) hpositive ∧
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (1 + 2)) = 1 ∧
      let level := binaryEndpointOneInteriorHalfLevel
      let hlevel := binaryEndpointOneInteriorHalfLevel_isEndpointLevelVector
      let β : sourceQualityDomain → ℝ := fun θ => sourceEndpointRatingCurve cut level θ.val
      let hβ0 : ∀ θ, 0 ≤ β θ := fun θ =>
        (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1
      let hβ1 : ∀ θ, β θ ≤ 1 := fun θ =>
        (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2
      Monotone (sourceEndpointRatingCurve cut level) ∧
      (∀ θ : ℝ, 0 ≤ sourceEndpointRatingCurve cut level θ ∧ sourceEndpointRatingCurve cut level θ ≤ 1) ∧
      Nonempty (SourceProperFiniteCells (1 + 2) (sourceEndpointRatingCurve cut level)) ∧
      (∀ competitor : ℝ → ℝ, ∀ _hmono : MonotoneOn competitor sourceQualityDomain,
        ∀ _hprob : ∀ θ ∈ sourceQualityDomain, 0 ≤ competitor θ ∧ competitor θ ≤ 1,
        ∀ _hfinite : lemmaC4FiniteRangeOnIoo competitor 0 1,
        (competitor '' Ioo (0 : ℝ) 1).ncard ≤ 1 + 2 →
          sourcePopulationCrossBinLimitingObjective (fun θ => competitor θ.val) w ≤
            sourcePopulationCrossBinLimitingObjective β w) ∧
      AppliedModelingLib.Optimization.IsMaximizerOn BinaryEndpointLevelVector
        (fun candidate => binaryEndpointAwareAdjacentRateObjective candidate
          (sourceEssentialCellCoefficients cut g)) level ∧
      (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w
        =ᶠ[atTop] sourcePopulationCrossBinFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w) ∧
      Tendsto (sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w)
        atTop (𝓝 (sourcePopulationCrossBinLimitingObjective β w)) ∧
      0 < binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g) ∧
      HasExponentialRate
        (fun k => sourcePopulationCrossBinLimitingObjective β w -
          sourcePopulationAllPairsFiniteObjective β hβ0 hβ1 (fun θ => g θ.val) w k)
        (binaryEndpointAwareAdjacentRateObjective level (sourceEssentialCellCoefficients cut g)) := by
  let hw := sourceOrderedPairWeight_integrable_of_normalized w hnorm
  let cut := sourceGreatestPartitionCut (1 + 2) (by omega) w hw hpositive
  obtain ⟨hcut, hzero, hone, hmax, _hgreatest⟩ :=
    sourceGreatestPartitionCut_properties (1 + 2) (by omega) w hw hpositive
  let level := binaryEndpointOneInteriorHalfLevel
  let hlevel := binaryEndpointOneInteriorHalfLevel_isEndpointLevelVector
  let β : sourceQualityDomain → ℝ := fun θ => sourceEndpointRatingCurve cut level θ.val
  let hβ0 : ∀ θ, 0 ≤ β θ := fun θ =>
    (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).1
  let hβ1 : ∀ θ, β θ ≤ 1 := fun θ =>
    (sourceEndpointRatingCurve_probability_bounds cut level hlevel θ.val).2
  let S := sourceEndpointRatingCurve_finiteCells cut hcut hzero hone level hlevel
  have hvalue := S.limiting_objective_eq_weighted_partition_value w
  have hmono : Monotone β := by
    intro a b hab
    exact sourceEndpointRatingCurve_monotone cut level hlevel hab
  have hlevels : ∀ θ, β θ = 0 ∨ β θ = 1 / 2 ∨ β θ = 1 :=
    fun θ => sourceThreeLevelHalfRatingCurve_values cut θ.val
  have hpos : ∀ i, 0 < sourceEssentialCellCoefficients cut g i :=
    fun i => (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg i).1
  have hlevelMax := binaryEndpointAwareAdjacentRateObjective_isMaximizerOn_of_pairwise_equalized
    (by norm_num : 0 < 1) (sourceEssentialCellCoefficients cut g) level hlevel
    (fun i => hpos (adjacentHighIndex i)) (fun i => hpos (adjacentLowIndex i))
    (binaryEndpointOneInteriorHalfLevel_equalizes _)
  obtain ⟨hratepos, hrate⟩ := sourceThreeLevelHalfRatingCurve_allPairs_gap_has_adjacent_rate
    cut hcut hzero hone g hg w hw hpositive
  refine ⟨cut, rfl, hcut, hzero, hone,
    sourceEndpointRatingCurve_monotone cut level hlevel,
    sourceEndpointRatingCurve_probability_bounds cut level hlevel, ⟨S⟩, ?_,
    hlevelMax,
    sourceFairThreeLevels_allPairsFiniteObjective_eventually_eq_cross β hβ0 hβ1 hmono.measurable g hg hlevels w,
    sourceFairThreeLevels_allPairsFiniteObjective_tendsto β hβ0 hβ1 hmono g hg hlevels w hw,
    hratepos, hrate⟩
  intro competitor hcompMono hcompProb hfinite hcard
  rw [hvalue]
  exact sourceFiniteRating_limiting_value_le_partition_max cut w hmax
    competitor hcompMono hcompProb hfinite hcard

end

end GJ19OptimalBinaryRatingSystems

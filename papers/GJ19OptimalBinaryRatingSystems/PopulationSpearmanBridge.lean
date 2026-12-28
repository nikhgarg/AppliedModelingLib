import GJ19OptimalBinaryRatingSystems.SourceDefinitions
import Mathlib.MeasureTheory.Integral.Prod

open scoped BigOperators

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory AppliedModelingLib AppliedModelingLib.Probability

/-- The source's unit mass of uniformly distributed item qualities. -/
def populationQualityMeasure : Measure ℝ :=
  volume.restrict sourceQualityDomain

instance : IsFiniteMeasure populationQualityMeasure := by
  unfold populationQualityMeasure sourceQualityDomain
  infer_instance

/-- Definition C.1's triple-quality objective; the third quality is unrestricted. -/
def populationSpearmanTripleObjective (K : ℝ × ℝ → ℝ) : ℝ :=
  6 * ∫ z : (ℝ × ℝ) × ℝ,
    if z.2 < z.1.1 then K z.1 else 0
    ∂((populationQualityMeasure.prod populationQualityMeasure).prod
      populationQualityMeasure)

/-- Lemma C.10's weighted objective over strictly ordered quality pairs. -/
def populationSpearmanWeightedObjective (K : ℝ × ℝ → ℝ) : ℝ :=
  6 * ∫ q in {q : ℝ × ℝ | q.2 < q.1},
    (q.1 - q.2) * K q
    ∂(populationQualityMeasure.prod populationQualityMeasure)

private theorem populationQualityPair_mem :
    ∀ᵐ q ∂(populationQualityMeasure.prod populationQualityMeasure),
      q.1 ∈ sourceQualityDomain ∧ q.2 ∈ sourceQualityDomain := by
  change ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
    (volume.restrict (Set.Icc (0 : ℝ) 1))),
      q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

private theorem populationQualityMeasure_real_Iio
    {a : ℝ} (ha : a ∈ sourceQualityDomain) :
    populationQualityMeasure.real (Set.Iio a) = a := by
  have hset : Set.Iio a ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 a := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.2.1, hx.1⟩
    · intro hx
      exact ⟨hx.2, hx.1, le_trans (le_of_lt hx.2) ha.2⟩
  unfold populationQualityMeasure sourceQualityDomain Measure.real
  rw [Measure.restrict_apply measurableSet_Iio, hset]
  simp [Real.volume_Ico, ha.1]

private theorem populationWeightedKernel_integrable
    (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hbound : ∀ q, |K q| ≤ 1) :
    Integrable (fun q : ℝ × ℝ => q.1 * K q)
        (populationQualityMeasure.prod populationQualityMeasure) ∧
      Integrable (fun q : ℝ × ℝ => q.2 * K q)
        (populationQualityMeasure.prod populationQualityMeasure) := by
  constructor
  · refine (integrable_const (1 : ℝ)).mono'
      (measurable_fst.mul hK).aestronglyMeasurable ?_
    filter_upwards [populationQualityPair_mem] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq.1.1]
    exact (mul_le_mul_of_nonneg_left (hbound q) hq.1.1).trans
      (by simpa using hq.1.2)
  · refine (integrable_const (1 : ℝ)).mono'
      (measurable_snd.mul hK).aestronglyMeasurable ?_
    filter_upwards [populationQualityPair_mem] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq.2.1]
    exact (mul_le_mul_of_nonneg_left (hbound q) hq.2.1).trans
      (by simpa using hq.2.2)

/-- Integrating the independent comparison quality in Definition C.1 gives its rank coordinate. -/
theorem populationSpearmanTripleObjective_eq_coordinate_integral
    (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hbound : ∀ q, |K q| ≤ 1) :
    populationSpearmanTripleObjective K =
      6 * ∫ q : ℝ × ℝ, q.1 * K q
        ∂(populationQualityMeasure.prod populationQualityMeasure) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    if z.2 < z.1.1 then K z.1 else 0
  have hfmeas : Measurable f := by
    exact (hK.comp measurable_fst).ite
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
      measurable_const
  have hf : Integrable f
      ((populationQualityMeasure.prod populationQualityMeasure).prod
        populationQualityMeasure) := by
    refine (integrable_const (1 : ℝ)).mono' hfmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun z => by
      dsimp [f]
      split_ifs
      · simpa only [Real.norm_eq_abs] using hbound z.1
      · norm_num)
  unfold populationSpearmanTripleObjective
  change 6 * ∫ z, f z
      ∂((populationQualityMeasure.prod populationQualityMeasure).prod
        populationQualityMeasure) = _
  rw [integral_prod _ hf]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [populationQualityPair_mem] with q hq
  have hinner :
      (∫ b : ℝ, f (q, b) ∂populationQualityMeasure) =
        populationQualityMeasure.real (Set.Iio q.1) * K q := by
    simpa only [f, Set.indicator, Set.mem_Iio, smul_eq_mul] using
      (integral_indicator_const (μ := populationQualityMeasure)
        (K q) (s := Set.Iio q.1) measurableSet_Iio)
  rw [hinner, populationQualityMeasure_real_Iio hq.1]

/-- Antisymmetry converts the rank coordinate to the quality-distance weight. -/
theorem populationSpearman_coordinate_integral_eq_weighted_integral
    (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hbound : ∀ q, |K q| ≤ 1)
    (hanti : ∀ q, K q.swap = -K q) :
    6 * (∫ q : ℝ × ℝ, q.1 * K q
      ∂(populationQualityMeasure.prod populationQualityMeasure)) =
      3 * ∫ q : ℝ × ℝ, (q.1 - q.2) * K q
        ∂(populationQualityMeasure.prod populationQualityMeasure) := by
  rcases populationWeightedKernel_integrable K hK hbound with ⟨hfst, hsnd⟩
  have hswap := integral_prod_swap
    (μ := populationQualityMeasure) (ν := populationQualityMeasure)
    (fun q : ℝ × ℝ => q.1 * K q)
  have hrel :
      -(∫ q : ℝ × ℝ, q.2 * K q
        ∂(populationQualityMeasure.prod populationQualityMeasure)) =
        ∫ q : ℝ × ℝ, q.1 * K q
          ∂(populationQualityMeasure.prod populationQualityMeasure) := by
    simpa only [Prod.fst_swap, hanti, mul_neg, integral_neg] using hswap
  have hsub :
      (∫ q : ℝ × ℝ, (q.1 - q.2) * K q
          ∂(populationQualityMeasure.prod populationQualityMeasure)) =
        (∫ q : ℝ × ℝ, q.1 * K q
          ∂(populationQualityMeasure.prod populationQualityMeasure)) -
        ∫ q : ℝ × ℝ, q.2 * K q
          ∂(populationQualityMeasure.prod populationQualityMeasure) := by
    simp_rw [sub_mul]
    exact integral_sub hfst hsnd
  rw [hsub]
  linarith

/-- The symmetric distance-weighted integrand has equal mass in the two strict triangles. -/
theorem populationSpearman_weighted_integral_eq_ordered_integral
    (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hbound : ∀ q, |K q| ≤ 1)
    (hanti : ∀ q, K q.swap = -K q) :
    3 * (∫ q : ℝ × ℝ, (q.1 - q.2) * K q
      ∂(populationQualityMeasure.prod populationQualityMeasure)) =
      populationSpearmanWeightedObjective K := by
  let f : ℝ × ℝ → ℝ := fun q => (q.1 - q.2) * K q
  let U : Set (ℝ × ℝ) := {q | q.2 < q.1}
  let L : Set (ℝ × ℝ) := {q | q.1 < q.2}
  have hU : MeasurableSet U := measurableSet_lt measurable_snd measurable_fst
  have hL : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  rcases populationWeightedKernel_integrable K hK hbound with ⟨hfst, hsnd⟩
  have hf : Integrable f (populationQualityMeasure.prod populationQualityMeasure) := by
    simpa only [f, sub_mul] using hfst.sub hsnd
  have hsym : ∀ q : ℝ × ℝ, f q.swap = f q := by
    intro q
    dsimp [f]
    rw [hanti]
    ring
  have hsplit : ∀ q, f q = U.indicator f q + L.indicator f q := by
    intro q
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · simp [U, L, Set.indicator, h, not_lt.mpr h.le]
    · simp [U, L, Set.indicator, h, f]
    · simp [U, L, Set.indicator, h, not_lt.mpr h.le]
  have hsw : (fun q : ℝ × ℝ => U.indicator f q.swap) = L.indicator f := by
    funext q
    simp only [Set.indicator, U, L, Set.mem_setOf_eq, Prod.fst_swap,
      Prod.snd_swap, hsym]
    rfl
  have hequal :
      (∫ q, L.indicator f q
        ∂(populationQualityMeasure.prod populationQualityMeasure)) =
        ∫ q, U.indicator f q
          ∂(populationQualityMeasure.prod populationQualityMeasure) := by
    rw [← hsw]
    exact integral_prod_swap (μ := populationQualityMeasure)
      (ν := populationQualityMeasure) (U.indicator f)
  have hfull :
      (∫ q, f q ∂(populationQualityMeasure.prod populationQualityMeasure)) =
        2 * ∫ q, U.indicator f q
          ∂(populationQualityMeasure.prod populationQualityMeasure) := by
    calc
      _ = ∫ q, U.indicator f q + L.indicator f q
          ∂(populationQualityMeasure.prod populationQualityMeasure) :=
        integral_congr_ae (Filter.Eventually.of_forall hsplit)
      _ = _ := by
        rw [integral_add (hf.indicator hU) (hf.indicator hL), hequal]
        ring
  unfold populationSpearmanWeightedObjective
  change 3 * (∫ q, f q ∂(populationQualityMeasure.prod populationQualityMeasure)) =
    6 * ∫ q in U, f q ∂(populationQualityMeasure.prod populationQualityMeasure)
  rw [← integral_indicator hU, hfull]
  ring

/-- Definition C.1 reduces to Lemma C.10 for a bounded measurable antisymmetric comparison kernel. -/
theorem populationSpearmanTripleObjective_eq_weightedObjective
    (K : ℝ × ℝ → ℝ) (hK : Measurable K)
    (hbound : ∀ q, |K q| ≤ 1)
    (hanti : ∀ q, K q.swap = -K q) :
    populationSpearmanTripleObjective K = populationSpearmanWeightedObjective K := by
  rw [populationSpearmanTripleObjective_eq_coordinate_integral K hK hbound]
  exact (populationSpearman_coordinate_integral_eq_weighted_integral K hK hbound hanti).trans
    (populationSpearman_weighted_integral_eq_ordered_integral K hK hbound hanti)

open Classical in
private theorem pmfProb_prod_swap
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ : PMF α) (ν : PMF β) (p : α × β → Prop) :
    pmfProb (pmfProd μ ν) p =
      pmfProb (pmfProd ν μ) (fun z => p z.swap) := by
  classical
  unfold pmfProb
  rw [pmfExp_pmfProd_eq_pairExp, pmfExp_pmfProd_eq_pairExp, pmfPairExp_swap]
  rfl

/-- Swapping the two sampled sellers negates the strict signed comparison, including score ties. -/
theorem population_twoSamplePkObjectiveProb_swap
    {Seller Rating : Type*} [Fintype Rating] [DecidableEq Rating]
    (M : FiniteRatingLDPModel Seller Rating) (a b : Seller)
    (na nb : ℕ) (ca cb : ℝ) :
    twoSamplePkObjectiveProb M b a nb na cb ca =
      -twoSamplePkObjectiveProb M a b na nb ca cb := by
  have hright : twoSampleScoreGapStrictRightProb M b a nb na cb ca =
      twoSampleScoreGapStrictLeftProb M a b na nb ca cb := by
    unfold twoSampleScoreGapStrictRightProb twoSampleScoreGapStrictLeftProb
      twoSampleRatingLaw
    rw [pmfProb_prod_swap]
    apply pmfProb_congr
    intro z
    simp only [twoSampleScoreGapSum, Prod.fst_swap, Prod.snd_swap, sub_pos, sub_neg]
  have hleft : twoSampleScoreGapStrictLeftProb M b a nb na cb ca =
      twoSampleScoreGapStrictRightProb M a b na nb ca cb := by
    unfold twoSampleScoreGapStrictRightProb twoSampleScoreGapStrictLeftProb
      twoSampleRatingLaw
    rw [pmfProb_prod_swap]
    apply pmfProb_congr
    intro z
    simp only [twoSampleScoreGapSum, Prod.fst_swap, Prod.snd_swap, sub_pos, sub_neg]
  unfold twoSamplePkObjectiveProb
  rw [hright, hleft]
  ring

/-- The actual floor-count score comparison kernel is antisymmetric. -/
theorem population_twoSampleFloorPkObjectiveProb_swap
    {Seller Rating : Type*} [Fintype Rating] [DecidableEq Rating]
    (M : FiniteRatingLDPModel Seller Rating) (g : Seller → ℝ)
    (a b : Seller) (k : ℕ) :
    twoSampleFloorPkObjectiveProb M g b a k =
      -twoSampleFloorPkObjectiveProb M g a b k := by
  unfold twoSampleFloorPkObjectiveProb
  exact population_twoSamplePkObjectiveProb_swap M a b _ _ _ _

/-- Actual sampled `P_k` is measurable, by the checked complement-error formula. -/
theorem population_binaryFloorPk_measurable
    (β g : ℝ → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβ : Measurable β) (hg : Measurable g) (k : ℕ) :
    Measurable (fun q : ℝ × ℝ =>
      twoSampleFloorPkObjectiveProb (binaryRatingModel β hβ0 hβ1) g q.1 q.2 k) := by
  have herror := realBinaryRatingLDPModel_twoSampleFloorPkComplementErrorProb_measurable
    β g hβ0 hβ1 hβ hg k
  convert (measurable_const (a := (1 : ℝ))).sub herror using 1
  funext q
  rw [twoSampleFloorPkComplementErrorProb_eq_one_sub_pkObjectiveProb]
  ring

/-- Lemma C.10 for the fixed source Bernoulli rating law and actual floor-count scores. -/
theorem lemmaC10_population_binary_floor_score_reduction
    (β g : ℝ → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβ : Measurable β) (hg : Measurable g) (k : ℕ) :
    populationSpearmanTripleObjective
        (fun q => twoSampleFloorPkObjectiveProb
          (binaryRatingModel β hβ0 hβ1) g q.1 q.2 k) =
      populationSpearmanWeightedObjective
        (fun q => twoSampleFloorPkObjectiveProb
          (binaryRatingModel β hβ0 hβ1) g q.1 q.2 k) := by
  apply populationSpearmanTripleObjective_eq_weightedObjective
  · exact population_binaryFloorPk_measurable β g hβ0 hβ1 hβ hg k
  · intro q
    exact twoSampleFloorPkObjectiveProb_abs_le_one _ _ _ _ _
  · intro q
    exact population_twoSampleFloorPkObjectiveProb_swap _ _ _ _ _

/-- The actual finite sample average agrees with the source empirical reputation score. -/
theorem sourceEmpiricalReputationScore_eq_binary_sample_average
    (rating : ℕ → Bool) (n : ℕ) :
    sourceEmpiricalReputationScore rating n =
      (n : ℝ)⁻¹ * finiteIidScoreSum binaryRatingScore
        (fun i : Fin n => rating i.val) := by
  by_cases hn : n = 0
  · subst n
    simp [sourceEmpiricalReputationScore]
  · unfold sourceEmpiricalReputationScore finiteIidScoreSum
    rw [if_neg hn]
    have hsum :
        (∑ i : Fin n, binaryRatingScore (rating i.val)) =
          ∑ j ∈ Finset.range n, if rating j then (1 : ℝ) else 0 := by
      simpa only [binaryRatingScore] using
        Fin.sum_univ_eq_sum_range (fun j : ℕ => binaryRatingScore (rating j)) n
    rw [hsum]
    simp only [div_eq_mul_inv, mul_comm]

open Classical in
/-- A source-domain function has a fixed zero extension outside the quality interval. -/
def populationSourceExtension (f : sourceQualityDomain → ℝ) (θ : ℝ) : ℝ :=
  if hθ : θ ∈ sourceQualityDomain then f ⟨θ, hθ⟩ else 0

theorem populationSourceExtension_apply
    (f : sourceQualityDomain → ℝ) (θ : sourceQualityDomain) :
    populationSourceExtension f θ.val = f θ := by
  simp only [populationSourceExtension, dif_pos θ.property]

theorem populationSourceExtension_measurable
    (f : sourceQualityDomain → ℝ) (hf : Measurable f) :
    Measurable (populationSourceExtension f) := by
  classical
  exact hf.dite measurable_const measurableSet_Icc

theorem populationSourceExtension_nonneg
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) :
    ∀ θ, 0 ≤ populationSourceExtension β θ := by
  intro θ
  unfold populationSourceExtension
  split_ifs with hθ
  · exact hβ0 ⟨θ, hθ⟩
  · norm_num

theorem populationSourceExtension_le_one
    (β : sourceQualityDomain → ℝ) (hβ1 : ∀ θ, β θ ≤ 1) :
    ∀ θ, populationSourceExtension β θ ≤ 1 := by
  intro θ
  unfold populationSourceExtension
  split_ifs with hθ
  · exact hβ1 ⟨θ, hθ⟩
  · norm_num

/-- The source score-comparison kernel, formed from its fixed Bernoulli rating and matching functions. -/
def sourcePopulationPkKernel
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : sourceQualityDomain → ℝ) (k : ℕ) (q : ℝ × ℝ) : ℝ :=
  twoSampleFloorPkObjectiveProb
    (binaryRatingModel (populationSourceExtension β)
      (populationSourceExtension_nonneg β hβ0)
      (populationSourceExtension_le_one β hβ1))
    (populationSourceExtension g) q.1 q.2 k

/-- On actual source qualities, the extension kernel is exactly the original sampled score law. -/
theorem sourcePopulationPkKernel_eq_source_sampled_pair
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : sourceQualityDomain → ℝ) (k : ℕ) (a b : sourceQualityDomain) :
    sourcePopulationPkKernel β hβ0 hβ1 g k (a.val, b.val) =
      twoSampleFloorPkObjectiveProb (binaryRatingModel β hβ0 hβ1) g a b k := by
  unfold sourcePopulationPkKernel twoSampleFloorPkObjectiveProb floorSampleCount
  simp only [populationSourceExtension_apply]
  unfold twoSamplePkObjectiveProb twoSampleScoreGapStrictRightProb
    twoSampleScoreGapStrictLeftProb twoSampleRatingLaw
  simp only [binaryRatingModel, realBinaryRatingLDPModel, populationSourceExtension_apply,
    twoSampleScoreGapSum]
  rfl

/-- Lemma C.10 for all measurable source-domain binary rating and matching functions. -/
theorem lemmaC10_source_domain_population_score_reduction
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : sourceQualityDomain → ℝ) (hβ : Measurable β) (hg : Measurable g)
    (k : ℕ) :
    populationSpearmanTripleObjective (sourcePopulationPkKernel β hβ0 hβ1 g k) =
      populationSpearmanWeightedObjective (sourcePopulationPkKernel β hβ0 hβ1 g k) := by
  exact lemmaC10_population_binary_floor_score_reduction
    (populationSourceExtension β) (populationSourceExtension g)
    (populationSourceExtension_nonneg β hβ0)
    (populationSourceExtension_le_one β hβ1)
    (populationSourceExtension_measurable β hβ)
    (populationSourceExtension_measurable g hg) k

/-- Source matching monotonicity supplies the required measurability on the quality domain. -/
theorem sourceMatchingFunction_quality_measurable
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) :
    Measurable (fun θ : sourceQualityDomain => g θ.val) := by
  have hmono : Monotone (fun θ : sourceQualityDomain => g θ.val) := by
    intro a b hab
    exact hg.1 a.property b.property hab
  exact hmono.measurable

/-- Lemma C.10 under the source matching model; neither ranks nor tie-breaking are supplied. -/
theorem lemmaC10_source_matching_population_score_reduction
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβ : Measurable β) (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (k : ℕ) :
    populationSpearmanTripleObjective
        (sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g θ.val) k) =
      populationSpearmanWeightedObjective
        (sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g θ.val) k) := by
  exact lemmaC10_source_domain_population_score_reduction β hβ0 hβ1
    (fun θ => g θ.val) hβ (sourceMatchingFunction_quality_measurable g hg) k

/-- For the source's monotone rating designs, both measurability inputs follow from model monotonicity. -/
theorem lemmaC10_source_monotone_rating_population_score_reduction
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβ : Monotone β) (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (k : ℕ) :
    populationSpearmanTripleObjective
        (sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g θ.val) k) =
      populationSpearmanWeightedObjective
        (sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g θ.val) k) := by
  exact lemmaC10_source_matching_population_score_reduction β hβ0 hβ1
    hβ.measurable g hg k

end

end GJ19OptimalBinaryRatingSystems

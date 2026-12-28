import GJ19OptimalBinaryRatingSystems.SourceRightLimitMatching
import GJ19OptimalBinaryRatingSystems.SourceAdaptivePopulationSearch
import GJ19OptimalBinaryRatingSystems.SourceAllLevelContracts
import GJ19OptimalBinaryRatingSystems.ProofBridge
import GJ19OptimalBinaryRatingSystems.PairwiseBoundaryRates
import GJ19OptimalBinaryRatingSystems.PopulationSpearmanBridge
import GJ19OptimalBinaryRatingSystems.EquispacedAttainment
import GJ19OptimalBinaryRatingSystems.SourceRuntimeBound
import GJ19OptimalBinaryRatingSystems.SourceBernoulliEndpointBoundary
import GJ19OptimalBinaryRatingSystems.SourceComplementRates
import GJ19OptimalBinaryRatingSystems.SourceLexicographicDesign
import GJ19OptimalBinaryRatingSystems.SourceGeneralLexicographicDesign
import GJ19OptimalBinaryRatingSystems.EssentialSourceRuntimeBound
import GJ19OptimalBinaryRatingSystems.SourceFiniteStepAdjacentRate
import GJ19OptimalBinaryRatingSystems.SourceUnshiftedUniformConvergence
import GJ19OptimalBinaryRatingSystems.SourceGeneralQuestionDesign
import GJ19OptimalBinaryRatingSystems.SourceStateEvolution

import GJ19OptimalBinaryRatingSystems.LiteralCellInfimumRefutation

namespace GJ19OptimalBinaryRatingSystems

namespace PaperInterface

open AppliedModelingLib.Probability
open Filter
open Topology
open MeasureTheory
open GJ19OptimalBinaryRatingSystems.ProofBridge
open scoped BigOperators
open scoped Function
open scoped ProbabilityTheory
noncomputable section

/-- Source-facing semantic target for `definition_bernoulli_kl_formula`. -/
def definition_bernoulli_kl_formulaSpec (a b : ℝ) : Prop :=
  paperBernoulliKL a b =
    a * Real.log (a / b) +
      (1 - a) * Real.log ((1 - a) / (1 - b))

/-- Source-facing semantic target for `lemma31_closed_adjacent_rate_formula`. -/
def lemma31_closed_adjacent_rate_formulaSpec
    (gLo gHi tLo tHi : ℝ) : Prop :=
  paperAdjacentBinaryClosedRate gLo gHi tLo tHi =
    -(gLo + gHi) *
      Real.log
        (((1 - tLo) ^ (gLo / (gLo + gHi))) *
            ((1 - tHi) ^ (gHi / (gLo + gHi))) +
          (tLo ^ (gLo / (gLo + gHi))) *
            (tHi ^ (gHi / (gLo + gHi))))

/-- Source-facing semantic target for `paper_corollaryC2_uniform_equalized_last_rate_tendsto_zero`. -/
def paper_corollaryC2_uniform_equalized_last_rate_tendsto_zeroSpec
    (levels : (N : ℕ) → Fin ((N + 1) + 2) → ℝ)
    (hlevels : ∀ N : ℕ, BinaryEndpointLevelVector (levels N))
    (heq : ∀ N : ℕ,
      BinaryEndpointAwareAdjacentRatesEqualize (levels N)
        (fun _ : Fin ((N + 1) + 2) => (1 : ℝ))) : Prop :=
  Tendsto
    (fun N : ℕ =>
      binaryEndpointAwareAdjacentRate (levels N)
        (fun _ : Fin ((N + 1) + 2) => (1 : ℝ))
        (lastAdjacentIndex : Fin ((N + 1) + 1)))
    atTop (nhds 0)

/-- Source-facing semantic target for `paper_corollaryC2_uniform_equalized_adjacent_mesh_tendsto_zero`. -/
def paper_corollaryC2_uniform_equalized_adjacent_mesh_tendsto_zeroSpec
    (levels : (N : ℕ) → Fin ((N + 1) + 2) → ℝ)
    (hlevels : ∀ N : ℕ, BinaryEndpointLevelVector (levels N))
    (heq : ∀ N : ℕ,
      BinaryEndpointAwareAdjacentRatesEqualize (levels N)
        (fun _ : Fin ((N + 1) + 2) => (1 : ℝ))) : Prop :=
  Tendsto
    (fun N : ℕ =>
      binaryEndpointAdjacentMaxWidth (m := N + 1) (levels N))
    atTop (nhds 0)

/-- Source-facing semantic target for `lemmaC7_uniform_doubled_objective_rate_ge_one_fifth_old_objective`. -/
def lemmaC7_uniform_doubled_objective_rate_ge_one_fifth_old_objectiveSpec
    {m : ℕ} (hm : 0 < m)
    {oldLevels : Fin (m + 2) → ℝ}
    (holdLevels : BinaryEndpointLevelVector oldLevels)
    (holdEq :
      BinaryEndpointAwareAdjacentRatesEqualize oldLevels
        (fun _ : Fin (m + 2) => (1 : ℝ))) : Prop :=
  (1 / 5 : ℝ) *
      binaryEndpointAwareAdjacentRateObjective oldLevels
        (fun _ : Fin (m + 2) => (1 : ℝ)) ≤
    binaryEndpointAwareAdjacentRateObjective
      (lemmaC5_uniform_doubled_endpoint_levels oldLevels)
      (fun _ : Fin ((2 * m + 1) + 2) => (1 : ℝ))

/-- Source-facing semantic target for `corollaryC3_monotone_scaled_first_level_ge_half_inv_adjacent_count_sq`. -/
def corollaryC3_monotone_scaled_first_level_ge_half_inv_adjacent_count_sqSpec
    (levels sampleRate : (m : ℕ) → Fin (m + 2) → ℝ)
    (hlevels : ∀ m : ℕ, 0 < m → BinaryEndpointLevelVector (levels m))
    (heq : ∀ m : ℕ, 0 < m →
      BinaryEndpointAwareAdjacentRatesEqualize (levels m) (sampleRate m))
    (hsample_pos : ∀ m : ℕ, 0 < m →
      ∀ idx : Fin (m + 2), 0 < sampleRate m idx)
    (hsample_mono : ∀ m : ℕ, 0 < m →
      ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → sampleRate m a ≤ sampleRate m b)
    (hfirst_sample : ∀ m : ℕ, 0 < m →
      sampleRate m (adjacentHighIndex (firstAdjacentIndex : Fin (m + 1))) = 1) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    C / (((m + 2 : ℕ) : ℝ) ^ 3) ≤
      levels m (adjacentHighIndex (firstAdjacentIndex : Fin (m + 1)))

/-- Source-facing semantic target for `paper_theoremB1_uniform_subsequence_principle_to_of_quantile_floor_tendstoUniformlyOn_geometric_mesh`. -/
def paper_theoremB1_uniform_subsequence_principle_to_of_quantile_floor_tendstoUniformlyOn_geometric_meshSpec
    (betaSeq quantileSeq : ℕ → ℝ → ℝ)
    (quantileLimit : ℝ → ℝ)
    (levels : (m : ℕ) → Fin (m + 2) → ℝ)
    (levelIndex : (m : ℕ) → ℝ → Fin (m + 2))
    (hrepr : ∀ (m : ℕ) (θ : ℝ), betaSeq (m + 2) θ = levels m (levelIndex m θ))
    (hoptimal :
      ∀ m : ℕ,
        AppliedModelingLib.Optimization.IsMaximizerOn BinaryEndpointLevelVector
          (fun xs => binaryEndpointAwareAdjacentRateObjective xs (fun _ => (1 : ℝ)))
          (levels m))
    (hlevelIndex_val :
      ∀ m : ℕ, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (levelIndex m θ).val =
          min ⌊((m + 2 : ℕ) : ℝ) * quantileSeq (m + 2) θ⌋₊ (m + 1))
    (hquantile_range :
      ∀ m : ℕ, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        quantileSeq (m + 2) θ ∈ Set.Icc (0 : ℝ) 1)
    (hquantile :
      TendstoUniformlyOn quantileSeq quantileLimit Filter.atTop
        (Set.Icc (0 : ℝ) 1)) : Prop :=
  theoremB1UniformOptimalSubsequencePrincipleTo betaSeq quantileSeq quantileLimit

/-- Definition C.1's Kendall population objective under the actual independent
floor-count Bernoulli sample law. Ties contribute zero to the signed comparison. -/
def sourceKendallPopulationObjective
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  2 * ∫ q in {q : ℝ × ℝ | q.2 < q.1},
    sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g θ.val) k q
    ∂(populationQualityMeasure.prod populationQualityMeasure)

/-- Definition C.1's Spearman population objective under the same sampled law.
Only the first and second qualities are ordered; the third quality is free. -/
def sourceSpearmanPopulationObjective
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  populationSpearmanTripleObjective
    (sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g θ.val) k)

/-- C.10: the source triple-quality population objective reduces to the
ordered-pair objective with weight equal to the quality difference. -/
def paper_lemmaC10_spearman_linear_weight_ordered_pair_interval_objective_eq_gap_objectiveSpec
    (β : sourceQualityDomain → ℝ) (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (hβ : Monotone β) (g : ℝ → ℝ) (hg : SourceMatchingFunction g) (k : ℕ) : Prop :=
  sourceSpearmanPopulationObjective β hβ0 hβ1 g k =
    populationSpearmanWeightedObjective
      (sourcePopulationPkKernel β hβ0 hβ1 (fun θ => g θ.val) k)

/-- C.11: exactly the equispaced finite feasible partitions maximize the
constant-weight cell-integral objective of equation (27). -/
def paper_lemmaC11_kendall_constant_weight_ordered_pair_interval_objective_le_equispacedSpec
    {M : ℕ} (hM : 0 < M) (s : ℕ → ℝ) : Prop :=
  AppliedModelingLib.Optimization.IsMaximizerOn
      (finiteIntervalPartitionFeasible M) (kendallCellIntegralObjective M) s ↔
    ∀ k : ℕ, k ≤ M → s k = equispacedIntervalCutpoint M k

/-- C.12: the same equispaced finite feasible partitions maximize the
quality-difference-weighted cell-integral objective of equation (28). -/
def paper_lemmaC12_spearman_linear_weight_ordered_pair_interval_objective_le_equispacedSpec
    {M : ℕ} (hM : 0 < M) (s : ℕ → ℝ) : Prop :=
  AppliedModelingLib.Optimization.IsMaximizerOn
      (finiteIntervalPartitionFeasible M) (spearmanCellIntegralObjective M) s ↔
    ∀ k : ℕ, k ≤ M → s k = equispacedIntervalCutpoint M k

/-- Source-facing semantic target for the bundled definition `source_quality_domain`. -/
def source_quality_domainSpec : Prop :=
  (GJ19OptimalBinaryRatingSystems.ProofBridge.source_quality_domain = GJ19OptimalBinaryRatingSystems.sourceQualityDomain)

/-- Source-facing semantic target for the bundled definition `source_matching_function`. -/
def source_matching_functionSpec : Prop :=
  (GJ19OptimalBinaryRatingSystems.ProofBridge.source_matching_function = GJ19OptimalBinaryRatingSystems.SourceMatchingFunction)

/-- Source-facing semantic target for the bundled definition `source_matching_count`. -/
def source_matching_countSpec : Prop :=
  (GJ19OptimalBinaryRatingSystems.ProofBridge.source_matching_count = GJ19OptimalBinaryRatingSystems.sourceMatchingCount)

/-- Source-facing semantic target for the bundled definition `source_empirical_reputation_score`. -/
def source_empirical_reputation_scoreSpec : Prop :=
  (GJ19OptimalBinaryRatingSystems.ProofBridge.source_empirical_reputation_score = GJ19OptimalBinaryRatingSystems.sourceEmpiricalReputationScore)

/-- Source-facing semantic target for the bundled definition `source_system_state`. -/
def source_system_stateSpec : Prop :=
  (GJ19OptimalBinaryRatingSystems.ProofBridge.source_system_state = GJ19OptimalBinaryRatingSystems.SourceSystemState)

/-- Source-facing semantic target for the bundled definition `appendixB1_active_set`. -/
def appendixB1_active_setSpec : Prop :=
  (GJ19OptimalBinaryRatingSystems.ProofBridge.appendixB1_active_set = GJ19OptimalBinaryRatingSystems.sourceAppendixBActiveSet)

/-- Source-facing semantic target for the bundled definition `appendixB1_transition_kernel`. -/
def appendixB1_transition_kernelSpec : Prop :=
  (GJ19OptimalBinaryRatingSystems.ProofBridge.appendixB1_transition_kernel = GJ19OptimalBinaryRatingSystems.sourceAppendixBTransitionKernel)

/--
The one-time source state obeys the atomic forward rectangle law.
The state is the uniform-quality mixture of its conditional empirical-score laws.
The source readings use exactly `n` ratings, zero score for an empty sample,
and the `k` to `k+1` active set with the queried quality restriction.
Measurability is required only for the probability function on source qualities;
this statement makes no multitime or pathwise population assertion.
-/
def appendixB1_state_updateSpec : Prop :=
  ∀ (k : ℕ) (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (β : sourceQualityDomain → ℝ) (hβ : Measurable β)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (Θ X : Set ℝ), MeasurableSet Θ → MeasurableSet X →
    sourceActualSystemState (k + 1) g hg β hβ hβ0 hβ1 (Set.prod Θ X) =
      sourceAppendixBStateUpdateMass k g (populationSourceExtension β)
        (sourceActualSystemState k g hg β hβ hβ0 hβ1) Θ X

/-- Source-facing semantic target for `SourceQuestionDistribution`. -/
def section4_question_distributionSpec {Y : Type*} [Fintype Y] (H : Y → ℝ) : Prop :=
  GJ19OptimalBinaryRatingSystems.ProofBridge.section4_question_distribution H =
    ((∀ y : Y, 0 ≤ H y) ∧ ∑ y : Y, H y = 1)

/-- Source-facing semantic target for `sourceInducedBinaryResponse`. -/
def section4_induced_binary_responseSpec {Y : Type*} [Fintype Y]
    (ψ : ℝ → Y → ℝ) (H : Y → ℝ) (θ : ℝ) : Prop :=
  GJ19OptimalBinaryRatingSystems.sourceInducedBinaryResponse (Y := Y) (ψ := ψ) (H := H) (θ := θ) =
    ∑ y : Y, ψ θ y * H y

/-- Source-facing semantic target for `sourceQuestionDesignL1Objective`. -/
def section4_l1_design_objectiveSpec
    {Representative Y : Type*} [Fintype Representative] [Fintype Y]
    (quality : Representative → ℝ) (β : ℝ → ℝ)
    (ψHat : Representative → Y → ℝ) (H : Y → ℝ) : Prop :=
  GJ19OptimalBinaryRatingSystems.sourceQuestionDesignL1Objective (Representative := Representative) (Y := Y) (quality := quality) (β := β) (ψHat := ψHat) (H := H) =
    ∑ i : Representative,
        |β (quality i) - ∑ y : Y, ψHat i y * H y|

/-- Equation (5) minimizes empirical L1 discrepancy over probability laws.
Measurable probability-valued response estimates give defined expectations
for every competing law; no optimizer-existence or solver claim is asserted. -/
def section4_general_question_designSpec
    {Representative Y : Type*} [Fintype Representative] [MeasurableSpace Y]
    (quality : Representative → ℝ) (β : ℝ → ℝ)
    (ψHat : Representative → Y → ℝ)
    (hψ : ∀ i, Measurable (ψHat i))
    (hzero : ∀ i y, 0 ≤ ψHat i y) (hone : ∀ i y, ψHat i y ≤ 1)
    (H : MeasureTheory.ProbabilityMeasure Y) : Prop :=
  SourceQuestionLawFeasible ψHat H ∧
    (SourceGeneralQuestionDesignSolution quality β ψHat H ↔
      ∀ other : MeasureTheory.ProbabilityMeasure Y,
        sourceGeneralQuestionDesignL1Objective quality β ψHat H ≤
          sourceGeneralQuestionDesignL1Objective quality β ψHat other)

/-- Source-facing semantic target for `SourceQuestionDesignSolution`. -/
def section4_question_design_solutionSpec
    {Representative Y : Type*} [Fintype Representative] [Fintype Y]
    (quality : Representative → ℝ) (β : ℝ → ℝ)
    (ψHat : Representative → Y → ℝ) (H : Y → ℝ) : Prop :=
  GJ19OptimalBinaryRatingSystems.ProofBridge.section4_question_design_solution
      quality β ψHat H =
    AppliedModelingLib.Optimization.IsMinimizerOn
      (SourceQuestionDistribution : (Y → ℝ) → Prop)
      (sourceQuestionDesignL1Objective quality β ψHat) H

/-- Source-facing field-level semantic target for `SourceRandomQuestionExperiment`. -/
def appendixB5_random_question_experimentSpec
    (Ω Item Y : Type*) : Prop :=
  ∀ value : GJ19OptimalBinaryRatingSystems.SourceRandomQuestionExperiment Ω Item Y,
    ∃ question : Item → ℕ → Ω → Y,
    ∃ positiveResponse : Item → ℕ → Ω → Bool,
      value.question = question ∧
      value.positiveResponse = positiveResponse

/-- Source-facing field-level semantic target for `SourceKnownTypeExperiment`. -/
def appendixB5_known_type_experimentSpec
    (Representative Y : Type*) [Fintype Representative] [Fintype Y] : Prop :=
  ∀ value : GJ19OptimalBinaryRatingSystems.SourceKnownTypeExperiment Representative Y,
    ∃ quality : Representative → ℝ,
    ∃ empiricalResponse : ℕ → Representative → Y → ℝ,
      value.quality = quality ∧
      value.empiricalResponse = empiricalResponse

/-- Source-facing field-level semantic target for `SourceUnknownTypeExperiment`. -/
def appendixB5_unknown_type_experimentSpec
    (Item Y : Type*) [Fintype Item] [Fintype Y] : Prop :=
  ∀ value : GJ19OptimalBinaryRatingSystems.SourceUnknownTypeExperiment Item Y,
    ∃ trueQuality : Item → ℝ,
    ∃ empiricalResponse : ℕ → Item → Y → ℝ,
    ∃ empiricalAverageScore : ℕ → Item → ℝ,
    ∃ rankedItem : ℕ → Item → Item,
      value.trueQuality = trueQuality ∧
      value.empiricalResponse = empiricalResponse ∧
      value.empiricalAverageScore = empiricalAverageScore ∧
      value.rankedItem = rankedItem

/-- Source-facing semantic target for `sourceExperimentEmpiricalQuestionResponse`. -/
def appendixB5_empirical_question_responseSpec
    {Ω Item Y : Type*} [DecidableEq Y]
    (E : SourceRandomQuestionExperiment Ω Item Y)
    (i : Item) (y : Y) (N : ℕ) (ω : Ω) : Prop :=
  GJ19OptimalBinaryRatingSystems.sourceExperimentEmpiricalQuestionResponse (Ω := Ω) (Item := Item) (Y := Y) (E := E) (i := i) (y := y) (N := N) (ω := ω) =
    sourceExperimentPositiveQuestionCount E i y N ω /
        sourceExperimentQuestionCount E i y N ω

/-- Source-facing semantic target for `theorem31_source_cell_matching_rate_eq_lower_cutpoint`. -/
def theorem31_source_cell_matching_rate_eq_lower_cutpointSpec
    {m : ℕ} (cut : ℕ → ℝ) (g : ℝ → ℝ) (i : Fin (m + 2))
    (hcut : cut i.val ≤ cut (i.val + 1))
    (hg : MonotoneOn g (Set.Icc (cut i.val) (cut (i.val + 1)))) : Prop :=
  sourceCellMatchingRate cut g i = g (cut i.val)

/-- Under the source's essential-infimum clarification, a proper interval
cell's coefficient is the original matching function's right limit at its lower
cutpoint. This identifies the coefficient; population-rate and optimizer claims
remain separate. No continuity premise or change to the sampling law is used. -/
def theorem31_source_cell_essential_rate_at_cutpointSpec
    {n : ℕ} (cut : Fin (n + 1) → ℝ) (g : ℝ → ℝ) (i : Fin n)
    (hcut : StrictMono cut) (hzero : cut 0 = 0)
    (hone : cut (Fin.last n) = 1)
    (hg : MonotoneOn g sourceQualityDomain) : Prop :=
  sourceEssentialCellCoefficients cut g i =
    sourceRightLimitMatching g (cut i.castSucc)

/-- The existing source-model bridge supplies the clarified coefficient formula. -/
theorem theorem31_source_cell_essential_rate_at_cutpoint
    {n : ℕ} (cut : Fin (n + 1) → ℝ) (g : ℝ → ℝ) (i : Fin n)
    (hcut : StrictMono cut) (hzero : cut 0 = 0)
    (hone : cut (Fin.last n) = 1)
    (hg : MonotoneOn g sourceQualityDomain) :
    theorem31_source_cell_essential_rate_at_cutpointSpec cut g i hcut hzero hone hg :=
  congrFun (sourceEssentialCellCoefficients_eq_rightLimitMatching
    cut hcut hzero hone g hg) i

/-- Theorem 3.1 formula optimization for strict source partitions with at least
three cells. Matching-rate infima and value integrals use the same disjoint cells;
the identification with the exponent of `W - W_k` remains separate. -/
def theorem31_source_matching_function_lexicographic_formulaSpec {m : ℕ} (hm : 0 < m)
    (weight : ℝ × ℝ → ℝ)
    (hweight_pos : ∀ q ∈ sourceOrderedQualityPairs, 0 < weight q)
    (hweight_norm : ∫ q in sourceOrderedQualityPairs, weight q ∂(volume.prod volume) = 1)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) : Prop :=
  ∃ s : Fin ((m + 2) + 1) → ℝ, ∃ levels : Fin (m + 2) → ℝ,
      s ∈ sourceStrictCutpointSet (m + 2) ∧
      BinaryEndpointLevelVector levels ∧
      BinaryEndpointAwareAdjacentRatesEqualize levels (sourceFiniteSampleRate g s) ∧
      AppliedModelingLib.Optimization.IsLexicographicMaximizerOn
        (fun design : (Fin ((m + 2) + 1) → ℝ) × (Fin (m + 2) → ℝ) =>
          design.1 ∈ sourceStrictCutpointSet (m + 2) ∧ BinaryEndpointLevelVector design.2)
        (fun design => sourceAllCrossCellValue weight design.1)
        (fun design => binaryEndpointAwareAdjacentRateObjective design.2
          (sourceFiniteSampleRate g design.1)) (s, levels)

/-- Theorem 3.1: primitive source data give a value-then-rate optimal actual
rating curve for every positive level budget. Both comparisons use the
cross-bin population objectives, with the zero-gap endpoints included. -/
def source_theorem31_crossBin_lexicographicDesignSpec (M : ℕ) (hM : 0 < M)
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) : Prop :=
    ∃ βstar : ℝ → ℝ,
      ∃ hβstar : ∀ θ ∈ sourceQualityDomain, 0 ≤ βstar θ ∧ βstar θ ≤ 1,
      Monotone βstar ∧ lemmaC4FiniteRangeOnIoo βstar 0 1 ∧
      (βstar '' Set.Ioo (0 : ℝ) 1).ncard ≤ M ∧
      ∃ rate : WithTop ℝ, (0 : WithTop ℝ) < rate ∧
        HasExtendedExponentialRate
          (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => βstar θ.val) w -
            sourcePopulationCrossBinFiniteObjective (fun θ => βstar θ.val)
              (fun θ => (hβstar θ.val θ.property).1) (fun θ => (hβstar θ.val θ.property).2)
              (fun θ => g θ.val) w n) rate ∧
        (∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
          ∀ _hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
          ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
          (β '' Set.Ioo (0 : ℝ) 1).ncard ≤ M →
            sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w ≤
              sourcePopulationCrossBinLimitingObjective (fun θ => βstar θ.val) w) ∧
        ∀ β : ℝ → ℝ, ∀ _hβmono : MonotoneOn β sourceQualityDomain,
          ∀ hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1,
          ∀ _hfinite : lemmaC4FiniteRangeOnIoo β 0 1,
          (β '' Set.Ioo (0 : ℝ) 1).ncard ≤ M →
          sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w =
            sourcePopulationCrossBinLimitingObjective (fun θ => βstar θ.val) w →
          ∃ competitorRate : WithTop ℝ, (0 : WithTop ℝ) < competitorRate ∧
            HasExtendedExponentialRate
              (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
                sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
                  (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
                  (fun θ => g θ.val) w n) competitorRate ∧
            competitorRate ≤ rate

/-- Source-facing semantic target for `lemmaB1_matching_rate_shift`. -/
def lemmaB1_matching_rate_shiftSpec
    {m k : ℕ} (hk0 : 0 < k) (hkm : k < m + 1)
    (sampleRate shiftedRate : Fin (m + 2) → ℝ)
    (levels shiftedLevels : Fin (m + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels)
    (hshiftedLevels : BinaryEndpointLevelVector shiftedLevels)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate)
    (hshiftedEq :
      BinaryEndpointAwareAdjacentRatesEqualize shiftedLevels shiftedRate)
    (hsample_pos : ∀ i : Fin (m + 2), 0 < sampleRate i)
    (hshifted_pos : ∀ i : Fin (m + 2), 0 < shiftedRate i)
    (habove :
      ∀ i : Fin (m + 2), k < i.val → shiftedRate i ≤ sampleRate i)
    (hbelow :
      ∀ i : Fin (m + 2), i.val < k → sampleRate i ≤ shiftedRate i)
    (hpivot :
      sampleRate ⟨k, by omega⟩ = shiftedRate ⟨k, by omega⟩) : Prop :=
  shiftedLevels ⟨k, by omega⟩ ≤ levels ⟨k, by omega⟩

/-- Source-facing semantic target for `lemmaB2_knownTypeExperiment_random_question_slln`. -/
def lemmaB2_knownTypeExperiment_random_question_sllnSpec
    {Ω Representative Y : Type*} [MeasurableSpace Ω]
    [Fintype Representative] [Fintype Y] [DecidableEq Y]
    (P : Measure Ω)
    (E : SourceRandomQuestionExperiment Ω Representative Y)
    (quality : Representative → ℝ) (ψ : ℝ → Y → ℝ) (H : Y → ℝ)
    (hHpos : ∀ y : Y, 0 < H y)
    (hasked_integrable :
      ∀ i : Representative, ∀ y : Y,
        Integrable (sourceQuestionAskedIndicator E i y 0) P)
    (hasked_indep :
      ∀ i : Representative, ∀ y : Y,
        Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionAskedIndicator E i y))
    (hasked_ident :
      ∀ i : Representative, ∀ y : Y, ∀ n : ℕ,
        ProbabilityTheory.IdentDistrib
          (sourceQuestionAskedIndicator E i y n)
          (sourceQuestionAskedIndicator E i y 0) P P)
    (hasked_mean :
      ∀ i : Representative, ∀ y : Y,
        ∫ ω, sourceQuestionAskedIndicator E i y 0 ω ∂P = H y)
    (hpositive_integrable :
      ∀ i : Representative, ∀ y : Y,
        Integrable (sourceQuestionPositiveIndicator E i y 0) P)
    (hpositive_indep :
      ∀ i : Representative, ∀ y : Y,
        Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionPositiveIndicator E i y))
    (hpositive_ident :
      ∀ i : Representative, ∀ y : Y, ∀ n : ℕ,
        ProbabilityTheory.IdentDistrib
          (sourceQuestionPositiveIndicator E i y n)
          (sourceQuestionPositiveIndicator E i y 0) P P)
    (hpositive_mean :
      ∀ i : Representative, ∀ y : Y,
        ∫ ω, sourceQuestionPositiveIndicator E i y 0 ω ∂P =
          H y * ψ (quality i) y) : Prop :=
  ∀ᵐ ω ∂P, ∀ i : Representative, ∀ y : Y,
    Tendsto
      (fun N : ℕ =>
        sourceExperimentEmpiricalQuestionResponse E i y N ω)
      atTop (nhds (ψ (quality i) y))

/-- Source-facing semantic target for `lemmaB3_unknownTypeExperiment_random_question_response_and_rank`. -/
def lemmaB3_unknownTypeExperiment_random_question_response_and_rankSpec
    {Ω Y : Type*} {L : ℕ} [MeasurableSpace Ω]
    [Fintype Y] [DecidableEq Y]
    (P : Measure Ω)
    (E : SourceRandomQuestionExperiment Ω (Fin L) Y)
    (quality : Fin L → ℝ) (ψ : ℝ → Y → ℝ) (H : Y → ℝ)
    (hHpos : ∀ y : Y, 0 < H y)
    (hasked_integrable :
      ∀ i : Fin L, ∀ y : Y,
        Integrable (sourceQuestionAskedIndicator E i y 0) P)
    (hasked_indep :
      ∀ i : Fin L, ∀ y : Y,
        Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionAskedIndicator E i y))
    (hasked_ident :
      ∀ i : Fin L, ∀ y : Y, ∀ n : ℕ,
        ProbabilityTheory.IdentDistrib
          (sourceQuestionAskedIndicator E i y n)
          (sourceQuestionAskedIndicator E i y 0) P P)
    (hasked_mean :
      ∀ i : Fin L, ∀ y : Y,
        ∫ ω, sourceQuestionAskedIndicator E i y 0 ω ∂P = H y)
    (hpositive_integrable :
      ∀ i : Fin L, ∀ y : Y,
        Integrable (sourceQuestionPositiveIndicator E i y 0) P)
    (hpositive_indep :
      ∀ i : Fin L, ∀ y : Y,
        Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionPositiveIndicator E i y))
    (hpositive_ident :
      ∀ i : Fin L, ∀ y : Y, ∀ n : ℕ,
        ProbabilityTheory.IdentDistrib
          (sourceQuestionPositiveIndicator E i y n)
          (sourceQuestionPositiveIndicator E i y 0) P P)
    (hpositive_mean :
      ∀ i : Fin L, ∀ y : Y,
        ∫ ω, sourceQuestionPositiveIndicator E i y 0 ω ∂P =
          H y * ψ (quality i) y)
    (hscore_integrable :
      ∀ i : Fin L, Integrable (sourceAggregatePositiveIndicator E i 0) P)
    (hscore_indep :
      ∀ i : Fin L,
        Pairwise ((· ⟂ᵢ[P] ·) on sourceAggregatePositiveIndicator E i))
    (hscore_ident :
      ∀ i : Fin L, ∀ n : ℕ,
        ProbabilityTheory.IdentDistrib
          (sourceAggregatePositiveIndicator E i n)
          (sourceAggregatePositiveIndicator E i 0) P P)
    (hscore_mean :
      ∀ i : Fin L,
        ∫ ω, sourceAggregatePositiveIndicator E i 0 ω ∂P =
          sourceExpectedAggregateScore ψ H (quality i))
    (hscore_strict :
      StrictMono (fun i : Fin L =>
        sourceExpectedAggregateScore ψ H (quality i))) : Prop :=
  ∀ᵐ ω ∂P,
    TendstoUniformlyOn
      (fun N : ℕ => fun p : Fin L × Y =>
        sourceExperimentEmpiricalQuestionResponse E p.1 p.2 N ω)
      (fun p : Fin L × Y => ψ (quality p.1) p.2)
      atTop Set.univ ∧
    (∀ᶠ N : ℕ in atTop,
      StrictMono (fun i : Fin L =>
        sourceExperimentEmpiricalMean
          (sourceAggregatePositiveIndicator E i) N ω))

/-- Source-facing semantic target for `lemmaC6_monotone_matching_penultimate_level_bound`. -/
def lemmaC6_monotone_matching_penultimate_level_boundSpec
    {m : ℕ} (hm : 0 < m)
    {levels sampleRate : Fin (m + 2) → ℝ}
    (hlevels : BinaryEndpointLevelVector levels)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate)
    (hsample_pos : ∀ idx : Fin (m + 2), 0 < sampleRate idx)
    (hsample_mono :
      ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b) : Prop :=
  1 - 1 / ((m + 1 : ℕ) : ℝ) ≤
    levels (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1)))

/-- Source-facing semantic target for `theorem32WeightedNestedBisectionOutput`. -/
def theorem32_weighted_nested_bisection_outputSpec
    (m outerSteps innerSteps : ℕ)
    (sampleRate : Fin (m + 2) → ℝ) (grid : ℝ) : Prop :=
  GJ19OptimalBinaryRatingSystems.theorem32WeightedNestedBisectionOutput (m := m) (outerSteps := outerSteps) (innerSteps := innerSteps) (sampleRate := sampleRate) (grid := grid) =
    let gLast : ℝ :=
        sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1)))
      let candidate : ℝ → Fin (m + 2) → ℝ := fun lastLow =>
        theorem32WeightedBackwardGridRateBisectionLevels
          m innerSteps sampleRate grid (gLast * (-Real.log lastLow)) lastLow
      let above : ℝ → Bool := fun lastLow =>
        theorem32OuterSourceWeightedRateAbove (candidate lastLow) sampleRate
      let lastLow : ℝ :=
        (AppliedModelingLib.Optimization.realBisectionRun above outerSteps
          (1 - 1 / ((m + 1 : ℕ) : ℝ)) (1 - grid)).2
      candidate lastLow

/-- Theorem 3.2's literal NestedBisection runner has one complexity constant
for each fixed source matching function, uniform in finite discretizations
with at least three levels and positive tolerances. The optimized quantity here
is the finite adjacent-rate formula;
this statement does not identify it with the variable-matching population
objective's exponent in equation (3). The logarithm uses the working tolerance
`min eps 1`, agreeing with `log₂(M / eps)` on the small-error domain. -/
def theorem32_weighted_nested_bisection_loss_and_runtimeSpec
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_hm : 0 < m) (cut : Fin (m + 3) → ℝ),
      cut 0 = 0 → cut (Fin.last (m + 2)) = 1 → Monotone cut →
      ∀ eps : ℝ, 0 < eps →
        let cutNat : ℕ → ℝ := fun k =>
          cut ⟨min k (m + 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
          BinaryEndpointLevelVector
            (theorem32WeightedNestedBisectionOutput m (L + 1) L
              (sourceCellMatchingRate cutNat g) grid) ∧
          (∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
            binaryEndpointAwareAdjacentRateObjective levels (sourceCellMatchingRate cutNat g) -
              binaryEndpointAwareAdjacentRateObjective
                (theorem32WeightedNestedBisectionOutput m (L + 1) L
                  (sourceCellMatchingRate cutNat g) grid) (sourceCellMatchingRate cutNat g) ≤ eps) ∧
          ((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
            ((m + 2 : ℕ) : ℝ) * C *
              (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2

/-- Theorem 3.2: the literal level-search runner approximates the actual
cross-bin gap rate at fixed proper source cuts. A single constant depends
only on the source matching function. Primary-cut search and coefficient
evaluation are not included in the operation count. -/
def source_theorem32_crossBin_level_searchSpec
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (hm : 0 < m) (cut : Fin ((m + 2) + 1) → ℝ),
      StrictMono cut → cut 0 = 0 → cut (Fin.last (m + 2)) = 1 →
      ∀ eps : ℝ, 0 < eps →
        ∃ grid : ℝ, 0 < grid ∧ ∃ L : ℕ,
          let returned := theorem32WeightedNestedBisectionOutput m (L + 1) L
            (sourceEssentialCellCoefficients cut g) grid
          ∃ hreturned : BinaryEndpointLevelVector returned,
            (((nestedBisectionOperationCount (m + 2) (L + 1) L : ℕ) : ℝ) ≤
              ((m + 2 : ℕ) : ℝ) * C *
                (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2) ∧
            ∀ (w : ℝ × ℝ → ℝ),
              (∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1) →
              (∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
                q.2 < q.1 → 0 < w q) →
              0 < binaryEndpointAwareAdjacentRateObjective returned
                (sourceEssentialCellCoefficients cut g) ∧
              HasExponentialRate (sourceEndpointPopulationGap cut returned hreturned g w)
                (binaryEndpointAwareAdjacentRateObjective returned
                  (sourceEssentialCellCoefficients cut g)) ∧
              ∀ (levels : Fin (m + 2) → ℝ) (hlevels : BinaryEndpointLevelVector levels),
                HasExponentialRate (sourceEndpointPopulationGap cut levels hlevels g w)
                  (binaryEndpointAwareAdjacentRateObjective levels
                    (sourceEssentialCellCoefficients cut g)) ∧
                binaryEndpointAwareAdjacentRateObjective levels (sourceEssentialCellCoefficients cut g) -
                  binaryEndpointAwareAdjacentRateObjective returned (sourceEssentialCellCoefficients cut g) ≤ eps

/-- Source-facing semantic target for the bundled definition `source_definition_pairwise_accuracy_eq1`. -/
def source_definition_pairwise_accuracy_eq1Spec : Prop :=
  (∀ (probabilityCorrect probabilityIncorrect : ℝ), GJ19OptimalBinaryRatingSystems.ProofBridge.source_definition_pairwise_accuracy_eq1 (probabilityCorrect := probabilityCorrect) (probabilityIncorrect := probabilityIncorrect) = probabilityCorrect - probabilityIncorrect)

/-- Source-facing semantic target for the bundled definition `source_definition_weighted_objective_eq2`. -/
def source_definition_weighted_objective_eq2Spec : Prop :=
  (∀ (weight pairwiseAccuracy : ℝ → ℝ → ℝ) (Wk : ℝ),
    GJ19OptimalBinaryRatingSystems.ProofBridge.source_definition_weighted_objective_eq2
      (weight := weight) (pairwiseAccuracy := pairwiseAccuracy) (Wk := Wk) =
      ((∀ θ1 ∈ Set.Icc (0 : ℝ) 1, ∀ θ2 ∈ Set.Ico (0 : ℝ) θ1,
          0 < weight θ1 θ2) ∧
        (∫ θ1 in Set.Icc (0 : ℝ) 1,
          ∫ θ2 in Set.Ico (0 : ℝ) θ1, weight θ1 θ2) = 1 ∧
        Wk = ∫ θ1 in Set.Icc (0 : ℝ) 1,
          ∫ θ2 in Set.Ico (0 : ℝ) θ1,
            weight θ1 θ2 * pairwiseAccuracy θ1 θ2))

/-- Source-facing semantic target for the bundled definition `source_definition_large_deviation_rate`. -/
def source_definition_large_deviation_rateSpec : Prop :=
  (∀ (W : ℝ) (Wk : ℕ → ℝ) (rate : ℝ), GJ19OptimalBinaryRatingSystems.ProofBridge.source_definition_large_deviation_rate (W := W) (Wk := Wk) (rate := rate) = HasExponentialRate (fun k : ℕ => W - Wk k) rate)

/--
Project-approved clarification of the Equation-(2) large-deviation target:
only pairs in different rating bins are evaluated.  The Appendix-C cross-bin
error rate then governs the gap between the corresponding limiting and finite
objectives without a same-bin cancellation condition.
-/
def source_clarified_crossBin_objective_rate_from_appendixCSpec
    {μ : Measure ℝ} {sameLevel : ℝ × ℝ → Prop} [DecidablePred sameLevel]
    (model : SourceStrictUpperPairCrossBinObjectiveRealization μ sameLevel)
    {rate : ℝ}
    (haux : HasExponentialRate
      (sourceStrictUpperPairWeightedSeparatedRawError μ model.weight sameLevel
        model.pairwiseAccuracy) rate) : Prop :=
  source_definition_large_deviation_rate model.W model.Wk rate

/--
The same project-approved clarification phrased with the exact tie-erased
`Wbar_k` sequence displayed and analyzed in Appendix C.  Its kernel is zero
on same-bin pairs and is `1 - P_k` on cross-bin pairs.
-/
def source_clarified_crossBin_objective_rate_from_tieErasedSourceWbarSpec
    {μ : Measure ℝ} {sameLevel : ℝ × ℝ → Prop} [DecidablePred sameLevel]
    (model : SourceStrictUpperPairCrossBinObjectiveRealization μ sameLevel)
    {rate : ℝ}
    (haux : HasExponentialRate
      (lemmaC4TieErasedSourceWbar μ model.weight
        (fun k q => if sameLevel q then 0 else 1 - model.pairwiseAccuracy k q))
      rate) : Prop :=
  source_definition_large_deviation_rate model.W model.Wk rate

/-- Source-facing semantic target for the bundled definition `source_definition_step_rule_partition_levels`. -/
def source_definition_step_rule_partition_levelsSpec : Prop :=
  (∀ (m : ℕ) (cutpoints : Fin ((m + 2) + 1) → ℝ) (levels : Fin (m + 2) → ℝ),
    GJ19OptimalBinaryRatingSystems.ProofBridge.source_definition_step_rule_partition_levels
      (m := m) (cutpoints := cutpoints) (levels := levels) =
        (cutpoints ∈ sourceStrictCutpointSet (m + 2) ∧
          BinaryEndpointLevelVector levels))

def source_definition_lexicographic_optimalitySpec {α : Type*} (feasible : α → Prop) (primary secondary : α → ℝ) (x : α) : Prop :=
  GJ19OptimalBinaryRatingSystems.ProofBridge.source_definition_lexicographic_optimality
      feasible primary secondary x =
    (feasible x ∧ ∀ y, feasible y →
      primary y < primary x ∨
        (primary y = primary x ∧ secondary y ≤ secondary x))

/-- Source-facing semantic target for `source_theorem31_adjacent_rate_eq3`. -/
def source_theorem31_adjacent_rate_eq3Spec
    {m : ℕ} (cutpoints : ℕ → ℝ) (g : ℝ → ℝ)
    (j : Fin (m + 1)) (hcut : Monotone cutpoints) (hg : Monotone g)
    (tHi tLo : ℝ) : Prop :=
  sourceCellMatchingRate cutpoints g (adjacentLowIndex j) =
      g (cutpoints (adjacentLowIndex j).val) ∧
    sourceCellMatchingRate cutpoints g (adjacentHighIndex j) =
      g (cutpoints (adjacentHighIndex j).val) ∧
    paperAdjacentBinaryRatingRate
        (sourceCellMatchingRate cutpoints g (adjacentHighIndex j))
        (sourceCellMatchingRate cutpoints g (adjacentLowIndex j))
        tHi tLo =
      sInf (Set.range fun a : ℝ =>
        sourceCellMatchingRate cutpoints g (adjacentHighIndex j) *
            paperBernoulliKL a tHi +
          sourceCellMatchingRate cutpoints g (adjacentLowIndex j) *
            paperBernoulliKL a tLo)

/-- Lemma 3.1: the feasible equalizer is unique, and precisely the feasible
maximizers equalize all adjacent rates. -/
def source_lemma31_equalization_eq4Spec
    {m : ℕ} (hm : 0 < m)
    (sampleRate : Fin (m + 2) → ℝ)
    (hsample_pos :
      ∀ k : ℕ, k < m + 2 → 0 < binaryEndpointSampleRateNat sampleRate k) : Prop :=
  (∃! levels : Fin (m + 2) → ℝ,
    BinaryEndpointLevelVector levels ∧
      BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate) ∧
  ∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
    (AppliedModelingLib.Optimization.IsMaximizerOn
        (BinaryEndpointLevelVector : (Fin (m + 2) → ℝ) → Prop)
        (fun xs : Fin (m + 2) → ℝ =>
          binaryEndpointAwareAdjacentRateObjective xs sampleRate)
        levels ↔ BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate)

/-- Source-facing semantic target for the bundled definition `source_theoremB1_quantile_representation`. -/
def source_theoremB1_quantile_representationSpec : Prop :=
  (∀ (M : ℕ) (cellIndex : ℝ → Fin M) (levels : Fin M → ℝ)
    (quantile beta : ℝ → ℝ),
    GJ19OptimalBinaryRatingSystems.ProofBridge.source_theoremB1_quantile_representation
      (M := M) (cellIndex := cellIndex) (levels := levels)
      (quantile := quantile) (beta := beta) =
      ((∀ θ : ℝ, quantile θ = ((cellIndex θ).val : ℝ) / (M : ℝ)) ∧
        ∀ θ : ℝ, beta θ = levels (cellIndex θ)))

/-- Source-facing semantic target for `paper_lemmaB2_knownTypeExperiment_uniform_convergence_of_lipschitz_tracking`. -/
def paper_lemmaB2_knownTypeExperiment_uniform_convergence_of_lipschitz_trackingSpec
    {Ω Y : Type*} [MeasurableSpace Ω]
    [Fintype Y] [DecidableEq Y]
    (P : Measure Ω)
    (E : (L : ℕ) → SourceRandomQuestionExperiment Ω (Fin (L + 1)) Y)
    (quality : (L : ℕ) → Fin (L + 1) → ℝ)
    (representative : (L : ℕ) → ℝ → Fin (L + 1))
    (psi : ℝ → Y → ℝ) (H : Y → ℝ)
    (hHpos : ∀ y : Y, 0 < H y)
    (hasked_integrable :
      ∀ L (i : Fin (L + 1)) (y : Y),
        Integrable (sourceQuestionAskedIndicator (E L) i y 0) P)
    (hasked_indep :
      ∀ L (i : Fin (L + 1)) (y : Y),
        Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionAskedIndicator (E L) i y))
    (hasked_ident :
      ∀ L (i : Fin (L + 1)) (y : Y) (n : ℕ),
        ProbabilityTheory.IdentDistrib
          (sourceQuestionAskedIndicator (E L) i y n)
          (sourceQuestionAskedIndicator (E L) i y 0) P P)
    (hasked_mean :
      ∀ L (i : Fin (L + 1)) (y : Y),
        ∫ ω, sourceQuestionAskedIndicator (E L) i y 0 ω ∂P = H y)
    (hpositive_integrable :
      ∀ L (i : Fin (L + 1)) (y : Y),
        Integrable (sourceQuestionPositiveIndicator (E L) i y 0) P)
    (hpositive_indep :
      ∀ L (i : Fin (L + 1)) (y : Y),
        Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionPositiveIndicator (E L) i y))
    (hpositive_ident :
      ∀ L (i : Fin (L + 1)) (y : Y) (n : ℕ),
        ProbabilityTheory.IdentDistrib
          (sourceQuestionPositiveIndicator (E L) i y n)
          (sourceQuestionPositiveIndicator (E L) i y 0) P P)
    (hpositive_mean :
      ∀ L (i : Fin (L + 1)) (y : Y),
        ∫ ω, sourceQuestionPositiveIndicator (E L) i y 0 ω ∂P =
          H y * psi (quality L i) y)
    (hmesh :
      ∀ δ > 0,
        ∀ᶠ L : ℕ in atTop,
          ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            dist (quality L (representative L θ)) θ < δ)
    {K : ℝ} (hK : 0 ≤ K)
    (hlipschitz :
      ∀ (θ θ' : ℝ) (y : Y),
        dist (psi θ y) (psi θ' y) ≤ K * dist θ θ') : Prop :=
  ∀ᵐ ω ∂P,
    ∀ ε > 0,
      ∀ᶠ L : ℕ in atTop,
        ∀ᶠ N : ℕ in atTop,
          ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ y : Y,
            dist
                (sourceExperimentEmpiricalQuestionResponse
                  (E L) (representative L θ) y N ω)
                (psi θ y) < ε

/-- Source-facing semantic target for `paper_lemmaB3_unknownTypeExperiment_uniform_convergence_of_ranking_tracking`. -/
def paper_lemmaB3_unknownTypeExperiment_uniform_convergence_of_ranking_trackingSpec
    {Ω Y : Type*} [MeasurableSpace Ω]
    [Fintype Y] [DecidableEq Y]
    (P : Measure Ω)
    (E : (L : ℕ) → SourceRandomQuestionExperiment Ω (Fin (L + 1)) Y)
    (quality : (L : ℕ) → Fin (L + 1) → ℝ)
    (rankRepresentative : (L : ℕ) → ℝ → Fin (L + 1))
    (psi : ℝ → Y → ℝ) (H : Y → ℝ)
    (hHpos : ∀ y : Y, 0 < H y)
    (hasked_integrable :
      ∀ L (i : Fin (L + 1)) (y : Y),
        Integrable (sourceQuestionAskedIndicator (E L) i y 0) P)
    (hasked_indep :
      ∀ L (i : Fin (L + 1)) (y : Y),
        Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionAskedIndicator (E L) i y))
    (hasked_ident :
      ∀ L (i : Fin (L + 1)) (y : Y) (n : ℕ),
        ProbabilityTheory.IdentDistrib
          (sourceQuestionAskedIndicator (E L) i y n)
          (sourceQuestionAskedIndicator (E L) i y 0) P P)
    (hasked_mean :
      ∀ L (i : Fin (L + 1)) (y : Y),
        ∫ ω, sourceQuestionAskedIndicator (E L) i y 0 ω ∂P = H y)
    (hpositive_integrable :
      ∀ L (i : Fin (L + 1)) (y : Y),
        Integrable (sourceQuestionPositiveIndicator (E L) i y 0) P)
    (hpositive_indep :
      ∀ L (i : Fin (L + 1)) (y : Y),
        Pairwise ((· ⟂ᵢ[P] ·) on sourceQuestionPositiveIndicator (E L) i y))
    (hpositive_ident :
      ∀ L (i : Fin (L + 1)) (y : Y) (n : ℕ),
        ProbabilityTheory.IdentDistrib
          (sourceQuestionPositiveIndicator (E L) i y n)
          (sourceQuestionPositiveIndicator (E L) i y 0) P P)
    (hpositive_mean :
      ∀ L (i : Fin (L + 1)) (y : Y),
        ∫ ω, sourceQuestionPositiveIndicator (E L) i y 0 ω ∂P =
          H y * psi (quality L i) y)
    (hscore_integrable :
      ∀ L (i : Fin (L + 1)),
        Integrable (sourceAggregatePositiveIndicator (E L) i 0) P)
    (hscore_indep :
      ∀ L (i : Fin (L + 1)),
        Pairwise ((· ⟂ᵢ[P] ·) on sourceAggregatePositiveIndicator (E L) i))
    (hscore_ident :
      ∀ L (i : Fin (L + 1)) (n : ℕ),
        ProbabilityTheory.IdentDistrib
          (sourceAggregatePositiveIndicator (E L) i n)
          (sourceAggregatePositiveIndicator (E L) i 0) P P)
    (hscore_mean :
      ∀ L (i : Fin (L + 1)),
        ∫ ω, sourceAggregatePositiveIndicator (E L) i 0 ω ∂P =
          sourceExpectedAggregateScore psi H (quality L i))
    (hscore_strict :
      ∀ L : ℕ,
        StrictMono (fun i : Fin (L + 1) =>
          sourceExpectedAggregateScore psi H (quality L i)))
    (hmesh :
      ∀ δ > 0,
        ∀ᶠ L : ℕ in atTop,
          ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            dist (quality L (rankRepresentative L θ)) θ < δ)
    {K : ℝ} (hK : 0 ≤ K)
    (hlipschitz :
      ∀ (θ θ' : ℝ) (y : Y),
        dist (psi θ y) (psi θ' y) ≤ K * dist θ θ') : Prop :=
  ∀ᵐ ω ∂P,
    ∀ ε > 0,
      ∀ᶠ L : ℕ in atTop,
        ∀ᶠ N : ℕ in atTop,
          StrictMono (fun i : Fin (L + 1) =>
            sourceExperimentEmpiricalMean
              (sourceAggregatePositiveIndicator (E L) i) N ω) ∧
            ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ y : Y,
              dist
                  (sourceExperimentEmpiricalQuestionResponse
                    (E L) (rankRepresentative L θ) y N ω)
                  (psi θ y) < ε

/-- C.1: the actual empirical score-gap left tail has the support-safe
Legendre threshold rate for every source-admissible ordered quality pair,
including degenerate Bernoulli endpoint laws. -/
def source_lemmaC1_pairwise_error_rate_from_derivativesSpec
    (successProb : sourceQualityDomain → ℝ)
    (hprob0 : ∀ θ, 0 ≤ successProb θ)
    (hprob1 : ∀ θ, successProb θ ≤ 1)
    (hprob_mono : Monotone successProb)
    (sampleRate : ℝ → ℝ) (hsample : SourceMatchingFunction sampleRate)
    (hi lo : sourceQualityDomain) (horder : lo < hi) : Prop :=
  HasExtendedExponentialRate
    (twoSampleFloorScoreGapLeftTailProb (binaryRatingModel successProb hprob0 hprob1)
      (fun θ => sampleRate θ.val) hi lo)
    (pairwiseSellerThresholdRateTop (binaryRatingModel successProb hprob0 hprob1)
      (fun θ => sampleRate θ.val) hi lo)

/-- Interior Bernoulli complement rate in its analytic closed form. -/
def source_lemmaC2_binary_complement_rate_interiorSpec
    {Seller : Type*}
    (successProb : Seller → ℝ)
    (hprob0 : ∀ θ, 0 ≤ successProb θ)
    (hprob1 : ∀ θ, successProb θ ≤ 1)
    (sampleRate : Seller → ℝ) (hi lo : Seller)
    (hgHi : 0 < sampleRate hi) (hgLo : 0 < sampleRate lo)
    (hpHi0 : 0 < successProb hi) (hpHi1 : successProb hi < 1)
    (hpLo0 : 0 < successProb lo) (hpLo1 : successProb lo < 1)
    (hpLo_le_hi : successProb lo ≤ successProb hi) : Prop :=
  ExponentialRateCertificate
    (twoSampleFloorPkComplementErrorProb
      (binaryRatingModel successProb hprob0 hprob1) sampleRate hi lo)
    (weightedBernoulliClosedThresholdRate
      (sampleRate hi) (sampleRate lo)
      (successProb hi) (successProb lo))

/-- The actual source comparison complement has the weighted Bernoulli
law rate, with deterministic probabilities and impossible events included. -/
def source_lemmaC2_binary_complement_rateSpec
    (successProb : sourceQualityDomain → ℝ)
    (hprob0 : ∀ θ, 0 ≤ successProb θ)
    (hprob1 : ∀ θ, successProb θ ≤ 1)
    (hprob_mono : Monotone successProb)
    (sampleRate : ℝ → ℝ) (hsample : SourceMatchingFunction sampleRate)
    (hi lo : sourceQualityDomain) (horder : lo < hi) : Prop :=
  HasExtendedExponentialRate
    (twoSampleFloorPkComplementErrorProb
      (binaryRatingModel successProb hprob0 hprob1)
      (fun θ => sampleRate θ.val) hi lo)
    (sInf (Set.range fun a : ℝ =>
      withTopRealScale (sampleRate hi.val)
        (sourceBernoulliLawRate a (successProb hi) (hprob0 hi) (hprob1 hi)) +
      withTopRealScale (sampleRate lo.val)
        (sourceBernoulliLawRate a (successProb lo) (hprob0 lo) (hprob1 lo))))

/-- Source-facing semantic target for `source_theoremC1_laplace_principle`. -/
def source_theoremC1_laplace_principleSpec
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (phiSeq : ℕ → Ω → ℝ) (phi : Ω → ℝ) {rate : ℝ}
    (hintegrable :
      ∀ k : ℕ, Integrable
        (fun x : Ω => Real.exp (-(k : ℝ) * (phiSeq k x))) μ)
    (hess : HasAEEssentialInfimum μ phi rate)
    (huniform : ∀ ε > 0,
      ∀ᶠ k : ℕ in atTop,
        ∀ x : Ω, |phiSeq k x - phi x| ≤ ε) : Prop :=
  HasExponentialRate
    (fun k : ℕ => ∫ x, Real.exp (-(k : ℝ) * (phiSeq k x)) ∂μ)
    rate

/-- Source-facing semantic target for `source_remarkC1_full_square_application_under_explicit_conditions`. -/
def source_remarkC1_full_square_application_under_explicit_conditionsSpec
    (weight : (ℝ × ℝ) → ℝ)
    (phiSeq : ℕ → (ℝ × ℝ) → ℝ) (phi : (ℝ × ℝ) → ℝ)
    {rate W : ℝ}
    (hintegrable :
      ∀ k : ℕ, MeasureTheory.Integrable
        (fun x : ℝ × ℝ =>
          weight x * Real.exp (-(k : ℝ) * (phiSeq k x)))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))))
    (hWpos : 0 < W)
    (hweight_nonneg :
      ∀ᵐ x ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))), 0 ≤ weight x)
    (hweight_bound :
      ∀ᵐ x ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))), weight x ≤ W)
    (hess :
      HasAEEssentialInfimum
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))) phi rate)
    (hweighted_near :
      HasPositiveWeightNearAEEssentialInfimum
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))) weight phi rate)
    (huniform : ∀ ε > 0,
      ∀ᶠ k : ℕ in Filter.atTop,
        ∀ x : ℝ × ℝ, |phiSeq k x - phi x| ≤ ε) : Prop :=
  HasExponentialRate
    (fun k : ℕ =>
      ∫ x, weight x * Real.exp (-(k : ℝ) * (phiSeq k x))
        ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))))
    rate

/-- Source-facing semantic target for `paper_lemmaC3_partition_integral_hasExponentialRate_of_min_component_uniform_logRate`. -/
def paper_lemmaC3_partition_integral_hasExponentialRate_of_min_component_uniform_logRateSpec
    {Ω Component : Type*} [MeasurableSpace Ω]
    [Fintype Component] [DecidableEq Component] [Nonempty Component]
    (μ : Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (P : FiniteMeasurableSetPartition μ Component)
    (weight : Ω → ℝ) (kernel : ℕ → Ω → ℝ)
    (phi : Component → Ω → ℝ) (rate W : Component → ℝ)
    (hkernel_int :
      ∀ k component,
        MeasureTheory.IntegrableOn (fun x : Ω => weight x * kernel k x)
          (P.pieceSet component) μ)
    (hweight_int :
      ∀ component, MeasureTheory.IntegrableOn weight (P.pieceSet component) μ)
    (hWpos : ∀ component, 0 < W component)
    (hweight_nonneg :
      ∀ component, ∀ᵐ x ∂μ.restrict (P.pieceSet component), 0 ≤ weight x)
    (hweight_bound :
      ∀ component, ∀ᵐ x ∂μ.restrict (P.pieceSet component), weight x ≤ W component)
    (hess :
      ∀ component,
        HasAEEssentialInfimum
          (μ.restrict (P.pieceSet component)) (phi component) (rate component))
    (hweighted_near :
      ∀ component,
        HasPositiveWeightNearAEEssentialInfimum
          (μ.restrict (P.pieceSet component)) weight (phi component) (rate component))
    (hkernel_pos : ∀ k x, 0 < kernel k x)
    (huniform_log :
      ∀ component, ∀ ε > 0,
        ∀ᶠ k : ℕ in Filter.atTop,
          ∀ x : Ω,
            |(-Real.log (kernel k x) / (k : ℝ)) - phi component x| ≤ ε) : Prop :=
  ∃ minComponent : Component,
    (∀ component, rate minComponent ≤ rate component) ∧
      HasExponentialRate
        (fun k : ℕ =>
          ∫ x in P.support, weight x * kernel k x ∂μ)
        (rate minComponent)

/-- C.3: primitive finite-step data determine the exact adjacent extended
rate of the actual cross-bin population gap, including every effective
level count and deterministic endpoint probabilities. -/
def source_lemmaC3_crossBin_adjacent_rateSpec
    (β g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) : Prop :=
    (0 : WithTop ℝ) < sourceFiniteStepAdjacentExtendedRate β g hβmono hβ hfinite ∧
      HasExtendedExponentialRate
        (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
          sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
            (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
            (fun θ => g θ.val) w n)
        (sourceFiniteStepAdjacentExtendedRate β g hβmono hβ hfinite)

/-- Equation (3): the actual finite-step population gap has the adjacent
rate, using the same source rule, floor samples and essential cell coefficients. -/
def source_theorem31_crossBin_adjacent_rateSpec
    (β g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hfinite : lemmaC4FiniteRangeOnIoo β 0 1) (hg : SourceMatchingFunction g)
    (w : ℝ × ℝ → ℝ) (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) : Prop :=
  source_lemmaC3_crossBin_adjacent_rateSpec β g hβmono hβ hfinite hg w hnorm hpositive

/-- Source-facing semantic target for `paper_lemmaC4_finite_selected_pullback_positive_rate_and_nonfiniteStep_source_zero_rate`. -/
def paper_lemmaC4_finite_selected_pullback_positive_rate_and_nonfiniteStep_source_zero_rateSpec
    (μ : Measure ℝ) [SFinite μ] [MeasureTheory.IsFiniteMeasure (μ.prod μ)]
    [(μ.prod μ).IsOpenPosMeasure]
    {m : ℕ} (hm : 0 < m)
    (cut : ℕ → ℝ) (hmono : Monotone cut)
    (hcut_strict : ∀ i : ℕ, i < m + 2 → cut i < cut (i + 1))
    (levels sampleRate : Fin (m + 2) → ℝ)
    (hlevels : BinaryEndpointLevelVector levels)
    (hsample_pos : ∀ idx, 0 < sampleRate idx)
    (hsample_mono :
      ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b)
    (weight : ℝ × ℝ → ℝ)
    (hweight_int :
      ∀ component,
        IntegrableOn weight
          ((theorem31_ordered_quality_pair_partition μ (m + 2) cut hmono
            (theorem31OrderedNontrivialPairSelected (m := m))).pieceSet component)
          (μ.prod μ))
    (hweight_nonneg :
      ∀ component,
        ∀ᵐ x ∂(μ.prod μ).restrict
            ((theorem31_ordered_quality_pair_partition μ (m + 2) cut hmono
              (theorem31OrderedNontrivialPairSelected (m := m))).pieceSet component),
          0 ≤ weight x)
    (hweight_cont : Continuous weight)
    (hweight_midpoint_pos :
      ∀ component : theorem31OrderedNontrivialPairComponent m,
        0 < weight
          (theorem31_ordered_quality_pair_component_midpoint (m := m) cut
            component))
    (lo hi : ℝ)
    (R : assumption_lemmaC4_positive_support_interval_model μ)
    (hnot_finiteStep :
      ¬ lemmaC4FiniteStepOnIoo R.successProb R.lo R.hi) : Prop :=
  ((lemmaC4FiniteRangeOnIoo (cutpointStepSuccessProb cut levels) lo hi ∧
    (∃ rate : ℝ,
        0 < rate ∧
          AppliedModelingLib.Probability.ExponentialRateCertificate
            (lemmaC4TieErasedSourceWbar μ
              (theorem31SelectedPullbackSourceWeight weight)
              (theorem31SelectedPullbackSourceKernel μ (m := m) cut hmono
                sampleRate levels hlevels)) rate)) ∧
    (HasExponentialRate
        (lemmaC4TieErasedSourceWbar μ R.weight
          (lemmaC4RawSourcePbarKernel R)) 0 ∧
      ∀ rate : ℝ, 0 < rate →
        ¬ AppliedModelingLib.Probability.ExponentialRateCertificate
          (lemmaC4TieErasedSourceWbar μ R.weight
            (lemmaC4RawSourcePbarKernel R)) rate))

/-- C.4: one source rating rule has a positive extended convergence rate
exactly when it is a finite step rule. The objectives compare different
rating bins; an eventually zero gap has rate `⊤`. -/
def source_lemmaC4_crossBin_positive_rate_iff_stepSpec
    (β g : ℝ → ℝ) (hβmono : MonotoneOn β sourceQualityDomain)
    (hβ : ∀ θ ∈ sourceQualityDomain, 0 ≤ β θ ∧ β θ ≤ 1)
    (hg : SourceMatchingFunction g) (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) : Prop :=
  (∃ r : WithTop ℝ, (0 : WithTop ℝ) < r ∧
    HasExtendedExponentialRate
      (fun n => sourcePopulationCrossBinLimitingObjective (fun θ => β θ.val) w -
        sourcePopulationCrossBinFiniteObjective (fun θ => β θ.val)
          (fun θ => (hβ θ.val θ.property).1) (fun θ => (hβ θ.val θ.property).2)
          (fun θ => g θ.val) w n) r) ↔ lemmaC4FiniteStepOnIoo β 0 1

/-- Source-facing semantic target for `source_remarkC2_weighted_kl_separation_monotonicity`. -/
def source_remarkC2_weighted_kl_separation_monotonicitySpec
    {gHi gLo pLo pHi : ℝ}
    (hgHi : 0 < gHi) (hgLo : 0 < gLo)
    (hpLo0 : 0 < pLo) (hpLo_lt_hi : pLo < pHi) (hpHi1 : pHi < 1) : Prop :=
  ContinuousAt
      (fun q : ℝ × ℝ =>
        weightedBernoulliClosedThresholdRate gHi gLo q.1 q.2)
      (pHi, pLo) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      weightedBernoulliClosedThresholdRate gHi gLo p p = 0) ∧
    0 < weightedBernoulliClosedThresholdRate gHi gLo pHi pLo ∧
    StrictMonoOn
      (fun x : ℝ =>
        weightedBernoulliClosedThresholdRate gHi gLo x pLo)
      (Set.Icc pLo pHi) ∧
    StrictAntiOn
      (fun x : ℝ =>
        weightedBernoulliClosedThresholdRate gHi gLo pHi x)
      (Set.Icc pLo pHi)

/-- Source-facing semantic target for `binaryEndpointAwareAdjacentRate`. -/
def source_appendixC5_rate_notation_eq23Spec {m : ℕ}
    (successProb sampleRate : Fin (m + 2) → ℝ)
    (i : Fin (m + 1)) : Prop :=
  GJ19OptimalBinaryRatingSystems.binaryEndpointAwareAdjacentRate (m := m) (successProb := successProb) (sampleRate := sampleRate) (i := i) =
    if i.val = 0 then
        sampleRate (adjacentHighIndex i) *
          (-Real.log (1 - successProb (adjacentHighIndex i)))
      else if i.val = m then
        sampleRate (adjacentLowIndex i) *
          (-Real.log (successProb (adjacentLowIndex i)))
      else
        weightedBernoulliClosedThresholdRate
          (sampleRate (adjacentHighIndex i))
          (sampleRate (adjacentLowIndex i))
          (successProb (adjacentHighIndex i))
          (successProb (adjacentLowIndex i))

/-- Source-facing semantic target for `source_lemmaC5_uniform_doubled_chain`. -/
def source_lemmaC5_uniform_doubled_chainSpec
    {m : ℕ} (hm : 0 < m)
    {oldLevels : Fin (m + 2) → ℝ}
    (holdLevels : BinaryEndpointLevelVector oldLevels)
    (holdEq :
      BinaryEndpointAwareAdjacentRatesEqualize oldLevels
        (fun _ : Fin (m + 2) => (1 : ℝ))) : Prop :=
  BinaryEndpointLevelVector (uniformDoubledEndpointLevels oldLevels) ∧
    BinaryEndpointAwareAdjacentRatesEqualize
      (uniformDoubledEndpointLevels oldLevels)
      (fun _ : Fin ((2 * m + 1) + 2) => (1 : ℝ)) ∧
    AppliedModelingLib.Optimization.IsMaximizerOn
      (BinaryEndpointLevelVector :
        (Fin ((2 * m + 1) + 2) → ℝ) → Prop)
      (fun xs : Fin ((2 * m + 1) + 2) → ℝ =>
        binaryEndpointAwareAdjacentRateObjective xs (fun _ => (1 : ℝ)))
      (uniformDoubledEndpointLevels oldLevels)

def source_lemmaC5_refinement_equations24_25Spec : Prop :=
  (∀ {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (oldLevels : Fin (m + 2) → ℝ),
    uniformDoubledEndpointLevels oldLevels
        (⟨2 * k + 1, by omega⟩ : Fin ((2 * m + 1) + 2)) =
      bernoulliInteriorEqualSplit
        (oldLevels ⟨k, by omega⟩)
        (oldLevels ⟨k + 1, by omega⟩)) ∧
  (∀ {pLo pHi : ℝ} (hpLo0 : 0 ≤ pLo) (hpHi1 : pHi ≤ 1) (hlt : pLo < pHi),
    weightedBernoulliClosedThresholdRate 1 1
        (bernoulliInteriorEqualSplit pLo pHi) pLo =
      weightedBernoulliClosedThresholdRate 1 1 pHi
        (bernoulliInteriorEqualSplit pLo pHi)) ∧
  (∀ {pLo pHi : ℝ} (hpLo0 : 0 ≤ pLo) (hpHi1 : pHi ≤ 1) (hlt : pLo < pHi),
    (bernoulliHellingerBase (bernoulliInteriorEqualSplit pLo pHi) pHi) ^ 2 =
      (1 + bernoulliHellingerBase pLo pHi) / 2)


/-- Source-facing semantic target for `source_lemmaC8_uniform_first_level_polynomial_lower_bound`. -/
def source_lemmaC8_uniform_first_level_polynomial_lower_boundSpec
    (levels : (m : ℕ) → Fin (m + 2) → ℝ)
    (hlevels : ∀ m : ℕ, 0 < m → BinaryEndpointLevelVector (levels m))
    (heq : ∀ m : ℕ, 0 < m →
      BinaryEndpointAwareAdjacentRatesEqualize (levels m)
        (fun _ : Fin (m + 2) => (1 : ℝ))) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    C / (((m + 2 : ℕ) : ℝ) ^ 3) ≤
      levels m (adjacentHighIndex (firstAdjacentIndex : Fin (m + 1)))

/-- The quadratic first-level certificate proves the source's weaker uniform
`C M⁻³` bound once `M` is represented by the endpoint-vector size `m + 2`. -/
private lemma source_cubic_first_level_bound_of_quadratic
    (m : ℕ) (x : ℝ)
    (hquadratic : ((1 / ((m + 1 : ℕ) : ℝ)) ^ 2) / 2 ≤ x) :
    (1 / 2 : ℝ) / (((m + 2 : ℕ) : ℝ) ^ 3) ≤ x := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsmall : 0 < (((m + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hdenom : (((m + 1 : ℕ) : ℝ) ^ 2) ≤ (((m + 2 : ℕ) : ℝ) ^ 3) := by
    norm_num [Nat.cast_add, Nat.cast_one]
    nlinarith [pow_nonneg hm0 3]
  calc
    (1 / 2 : ℝ) / (((m + 2 : ℕ) : ℝ) ^ 3) ≤
        (1 / 2 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hsmall hdenom
    _ = ((1 / ((m + 1 : ℕ) : ℝ)) ^ 2) / 2 := by
      field_simp [ne_of_gt hsmall]
    _ ≤ x := hquadratic

/-- Corollary C.3 in its printed uniform-polynomial form. The stronger
quadratic certificate is used only to establish this source claim. -/
theorem corollaryC3_monotone_scaled_first_level_ge_half_inv_adjacent_count_sq
    (levels sampleRate : (m : ℕ) → Fin (m + 2) → ℝ)
    (hlevels : ∀ m : ℕ, 0 < m → BinaryEndpointLevelVector (levels m))
    (heq : ∀ m : ℕ, 0 < m →
      BinaryEndpointAwareAdjacentRatesEqualize (levels m) (sampleRate m))
    (hsample_pos : ∀ m : ℕ, 0 < m →
      ∀ idx : Fin (m + 2), 0 < sampleRate m idx)
    (hsample_mono : ∀ m : ℕ, 0 < m →
      ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → sampleRate m a ≤ sampleRate m b)
    (hfirst_sample : ∀ m : ℕ, 0 < m →
      sampleRate m (adjacentHighIndex (firstAdjacentIndex : Fin (m + 1))) = 1) :
    corollaryC3_monotone_scaled_first_level_ge_half_inv_adjacent_count_sqSpec
      levels sampleRate hlevels heq hsample_pos hsample_mono hfirst_sample := by
  refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
  intro m hm
  apply source_cubic_first_level_bound_of_quadratic
  exact ProofBridge.corollaryC3_monotone_scaled_first_level_ge_half_inv_adjacent_count_sq
    hm (hlevels m hm) (heq m hm) (hsample_pos m hm) (hsample_mono m hm)
    (hfirst_sample m hm)

/-- Lemma C.8 in its printed uniform-polynomial form. -/
theorem source_lemmaC8_uniform_first_level_polynomial_lower_bound
    (levels : (m : ℕ) → Fin (m + 2) → ℝ)
    (hlevels : ∀ m : ℕ, 0 < m → BinaryEndpointLevelVector (levels m))
    (heq : ∀ m : ℕ, 0 < m →
      BinaryEndpointAwareAdjacentRatesEqualize (levels m)
        (fun _ : Fin (m + 2) => (1 : ℝ))) :
    source_lemmaC8_uniform_first_level_polynomial_lower_boundSpec levels hlevels heq := by
  refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
  intro m hm
  apply source_cubic_first_level_bound_of_quadratic
  exact ProofBridge.source_lemmaC8_uniform_first_level_polynomial_lower_bound
    hm (hlevels m hm) (heq m hm)

/-- Source-facing semantic target for `source_lemmaC9_nested_bisection_runtime_log_squared`. -/
def source_lemmaC9_nested_bisection_runtime_log_squaredSpec
    {M : ℕ} (hM : 0 < M) {delta : ℝ} (hdelta : 0 < delta) : Prop :=
  ∃ L : ℕ,
    (1 : ℝ) ≤ delta * (2 : ℝ) ^ L ∧
      ((L + 1 : ℕ) : ℝ) ≤
        Real.logb 2 (max 1 (1 / delta)) + 2 ∧
      ((nestedBisectionOperationCount M (L + 1) L : ℕ) : ℝ) ≤
        (M : ℝ) * (Real.logb 2 (max 1 (1 / delta)) + 2) ^ 2

/-- Source-facing semantic target for `source_theoremB1_proof_selector_nesting`. -/
def source_theoremB1_proof_selector_nestingSpec
    {M q : ℕ} (hM : 0 < M) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : Prop :=
  let old := Nat.floor ((M : ℝ) * θ)
  let refined :=
    Nat.floor (((theoremB1SourceDoubledIndexIterate M q : ℕ) : ℝ) * θ)
  refined ≤ 2 ^ q * old + 2 ^ q ∧
    2 ^ q * old ≤ refined + 2 ^ q

/-- Source-facing semantic target for `source_corollaryC4_kendall_spearman_subsequence`. -/
def source_corollaryC4_kendall_spearman_subsequenceSpec
    (C : ℕ) : Prop :=
  (∀ M : ℕ, Nonempty (Fin M) → 0 < M →
    AppliedModelingLib.Optimization.IsLexicographicMaximizerOn
      (theorem31KendallFiniteDesignFeasible M)
      (theorem31KendallFiniteDesignValue M)
      (theorem31FiniteDesignEndpointRate M)
      (theorem31CanonicalUniformEndpointDesign M)) ∧
    (∀ M : ℕ, Nonempty (Fin M) → 0 < M →
      AppliedModelingLib.Optimization.IsLexicographicMaximizerOn
        (theorem31SpearmanFiniteDesignFeasible M)
        (theorem31SpearmanFiniteDesignValue M)
        (theorem31FiniteDesignEndpointRate M)
        (theorem31CanonicalUniformEndpointDesign M)) ∧
    ∃ betaLimit : ℝ → ℝ,
      TendstoUniformlyOn
        (fun N : ℕ => fun θ : ℝ =>
          canonicalUniformEqualizedClampedFloorBetaSeq
            (2 ^ N) θ)
        betaLimit atTop (Set.Icc (0 : ℝ) 1)

/-- Lemma 3.1 for every M=m+2≥2: the feasible equalizer is unique and the
maximizers of the extended source rate are exactly the feasible equalizers.
The two-level rate is infinite, rather than the real-logarithm value at zero. -/
def source_lemma31_all_levels_equalization_eq4Spec
    {m : ℕ} (sampleRate : Fin (m + 2) → ℝ)
    (hsample_pos : ∀ k : ℕ, k < m + 2 →
      0 < binaryEndpointSampleRateNat sampleRate k) : Prop :=
  (∃! levels : Fin (m + 2) → ℝ,
    BinaryEndpointLevelVector levels ∧
      BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate) ∧
  ∀ levels : Fin (m + 2) → ℝ, BinaryEndpointLevelVector levels →
    ((∀ alt : Fin (m + 2) → ℝ, BinaryEndpointLevelVector alt →
        sourceEndpointExtendedAdjacentRate alt sampleRate ≤
          sourceEndpointExtendedAdjacentRate levels sampleRate) ↔
      BinaryEndpointAwareAdjacentRatesEqualize levels sampleRate)

/-- Theorem 3.2 for every M=m+2≥2 at fixed proper cuts. The literal runner
uses zero outer/inner search steps at two levels, and the existing nested
iteration schedule otherwise. Its actual cross-bin gap has the displayed
extended rate. The additive comparison is ordered addition, so perfect
separation is stated as exact top-rate optimality without subtracting tops.
The count concerns search/comparison calls, not writing the output vector. -/
def source_theorem32_crossBin_all_levels_searchSpec
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (cut : Fin ((m + 2) + 1) → ℝ),
      StrictMono cut → cut 0 = 0 → cut (Fin.last (m + 2)) = 1 →
      ∀ eps : ℝ, 0 < eps →
        ∃ grid : ℝ, 0 < grid ∧ ∃ outerSteps innerSteps : ℕ,
          let returned := theorem32WeightedNestedBisectionOutput m outerSteps innerSteps
            (sourceEssentialCellCoefficients cut g) grid
          ∃ hreturned : BinaryEndpointLevelVector returned,
            (m = 0 → outerSteps = 0 ∧ innerSteps = 0) ∧
            (0 < m → outerSteps = innerSteps + 1) ∧
            (((nestedBisectionOperationCount (m + 2) outerSteps innerSteps : ℕ) : ℝ) ≤
              ((m + 2 : ℕ) : ℝ) * C *
                (Real.logb 2 (((m + 2 : ℕ) : ℝ) / min eps 1)) ^ 2) ∧
            ∀ (w : ℝ × ℝ → ℝ),
              (∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1) →
              (∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
                q.2 < q.1 → 0 < w q) →
              (0 : WithTop ℝ) <
                sourceEndpointExtendedAdjacentRate returned (sourceEssentialCellCoefficients cut g) ∧
              HasExtendedExponentialRate (sourceEndpointPopulationGap cut returned hreturned g w)
                (sourceEndpointExtendedAdjacentRate returned (sourceEssentialCellCoefficients cut g)) ∧
              ∀ (levels : Fin (m + 2) → ℝ) (hlevels : BinaryEndpointLevelVector levels),
                HasExtendedExponentialRate (sourceEndpointPopulationGap cut levels hlevels g w)
                  (sourceEndpointExtendedAdjacentRate levels (sourceEssentialCellCoefficients cut g)) ∧
                sourceEndpointExtendedAdjacentRate levels (sourceEssentialCellCoefficients cut g) ≤
                  sourceEndpointExtendedAdjacentRate returned (sourceEssentialCellCoefficients cut g) +
                    (eps : WithTop ℝ)

end

/-- Theorem 3.2 for the adaptive first-width-exit procedure: one pair of
calibration and runtime constants controls the actual sampled population
rate for every proper source partition and positive requested tolerance. -/
def source_theorem32_crossBin_adaptive_searchSpec
    (g : ℝ → ℝ) (hg : SourceMatchingFunction g) : Prop :=
  SourceAdaptivePopulationAccuracyAndRuntime g hg

end PaperInterface
end GJ19OptimalBinaryRatingSystems

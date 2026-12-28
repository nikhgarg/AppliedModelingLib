import GJ19OptimalBinaryRatingSystems.ArchivalMatchingInfimumBoundary
import GJ19OptimalBinaryRatingSystems.SourceOptimalLevels
import GJ19OptimalBinaryRatingSystems.ProofBridge

/-!
# A finite-horizon same-level contribution to the archival objective

Two ratings versus one rating can give nonzero signed ranking accuracy even
when the Bernoulli probability is identical. The source instance below places
that comparison on a positive-area rectangle inside one rating bin. Quality
pair coordinates here are `(low, high)`, so the sampled score kernel evaluates
the second coordinate against the first.

This is a finite-law discrepancy between all-pairs and cross-bin objectives.
No asymptotic decay-rate conclusion is inferred from the finite discrepancy.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory Set AppliedModelingLib AppliedModelingLib.Probability
open scoped BigOperators Classical ENNReal

private theorem archivalTwoOneExpectation {Seller : Type*}
    (β : Seller → ℝ) (h0 : ∀ θ, 0 ≤ β θ) (h1 : ∀ θ, β θ ≤ 1)
    (hi lo : Seller) (f : (Fin 2 → Bool) × (Fin 1 → Bool) → ℝ) :
    pmfExp (twoSampleRatingLaw (realBinaryRatingLDPModel β h0 h1) hi lo 2 1) f =
      ∑ t : (Bool × Bool) × Bool,
        (realBernoulliPMF (β hi) (h0 hi) (h1 hi) t.1.1).toReal *
        (realBernoulliPMF (β hi) (h0 hi) (h1 hi) t.1.2).toReal *
        (realBernoulliPMF (β lo) (h0 lo) (h1 lo) t.2).toReal *
        f (![t.1.1, t.1.2], fun _ : Fin 1 => t.2) := by
  let e := (finTwoArrowEquiv Bool).prodCongr (Equiv.funUnique (Fin 1) Bool)
  unfold pmfExp
  apply Fintype.sum_equiv e
  intro x
  have hrecon : (![x.1 0, x.1 1], fun _ : Fin 1 => x.2 0) = x := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i
      rfl
  change (twoSampleRatingLaw (realBinaryRatingLDPModel β h0 h1) hi lo 2 1 x).toReal * f x =
    (realBernoulliPMF (β hi) (h0 hi) (h1 hi) (x.1 0)).toReal *
    (realBernoulliPMF (β hi) (h0 hi) (h1 hi) (x.1 1)).toReal *
    (realBernoulliPMF (β lo) (h0 lo) (h1 lo) (x.2 0)).toReal *
    f (![x.1 0, x.1 1], fun _ : Fin 1 => x.2 0)
  rw [hrecon]
  simp [twoSampleRatingLaw, realBinaryRatingLDPModel, Fin.prod_univ_two, mul_assoc]

/-- Exact native two-rating versus one-rating signed comparison law. -/
theorem archivalTwoOneComparison_formula {Seller : Type*}
    (β : Seller → ℝ) (h0 : ∀ θ, 0 ≤ β θ) (h1 : ∀ θ, β θ ≤ 1)
    (hi lo : Seller) :
    twoSamplePkObjectiveProb (realBinaryRatingLDPModel β h0 h1) hi lo 2 1
        (2 : ℝ)⁻¹ (1 : ℝ)⁻¹ =
      (1 - β lo) * (2 * β hi - (β hi)^2) - β lo * (1 - (β hi)^2) := by
  unfold twoSamplePkObjectiveProb twoSampleScoreGapStrictRightProb
    twoSampleScoreGapStrictLeftProb pmfProb
  rw [archivalTwoOneExpectation, archivalTwoOneExpectation]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only [twoSampleScoreGapSum, finiteIidScoreSum, realBinaryRatingLDPModel, binaryRatingScore]
  norm_num [Fin.sum_univ_two, Fin.sum_univ_one]
  have htt : ({i : Fin 2 | ![true, true] i = true} : Finset (Fin 2)).card = 2 := by decide
  have htf : ({i : Fin 2 | ![true, false] i = true} : Finset (Fin 2)).card = 1 := by decide
  have hft : ({i : Fin 2 | ![false, true] i = true} : Finset (Fin 2)).card = 1 := by decide
  have hff : ({i : Fin 2 | ![false, false] i = true} : Finset (Fin 2)).card = 0 := by decide
  have httn : ({i : Fin 2 | ![true, true] i = true} : Finset (Fin 2)).Nonempty := by decide
  have htfn : ({i : Fin 2 | ![true, false] i = true} : Finset (Fin 2)).Nonempty := by decide
  have hftn : ({i : Fin 2 | ![false, true] i = true} : Finset (Fin 2)).Nonempty := by decide
  have hffn : ¬ ({i : Fin 2 | ![false, false] i = true} : Finset (Fin 2)).Nonempty := by decide
  norm_num [htt, htf, hft, hff, httn, htfn, hftn, hffn]
  ring

/-- Equal Bernoulli levels do not by themselves cancel unequal-count signed
accuracy. The law is derived from independent native finite samples. -/
theorem archivalSameLevel_two_one_signed_probability {Seller : Type*}
    (β : Seller → ℝ) (h0 : ∀ θ, 0 ≤ β θ) (h1 : ∀ θ, β θ ≤ 1)
    (hi lo : Seller) (hsame : β hi = β lo) :
    twoSamplePkObjectiveProb (realBinaryRatingLDPModel β h0 h1) hi lo 2 1
        (2 : ℝ)⁻¹ (1 : ℝ)⁻¹ = β hi * (1 - β hi) * (1 - 2 * β hi) := by
  rw [archivalTwoOneComparison_formula, ← hsame]
  ring

/-- Strict normalized three-level source curve with equispaced quality bins. -/
def archivalSameLevelProbability (θ : ℝ) : ℝ :=
  if θ < 1 / 3 then 0 else if θ < 2 / 3 then 1 / 3 else 1

theorem archivalSameLevelProbability_bounds (θ : ℝ) :
    0 ≤ archivalSameLevelProbability θ ∧ archivalSameLevelProbability θ ≤ 1 := by
  unfold archivalSameLevelProbability
  split_ifs <;> norm_num

theorem archivalSameLevelProbability_monotone : Monotone archivalSameLevelProbability := by
  intro x y hxy
  unfold archivalSameLevelProbability
  split_ifs <;> norm_num
  all_goals linarith

/-- Matching jumps halfway through the middle rating bin. -/
def archivalSameLevelMatching (θ : ℝ) : ℝ := if θ ≤ 1 / 2 then 1 / 2 else 1

theorem archivalSameLevelMatching_monotone : Monotone archivalSameLevelMatching := by
  intro x y hxy
  unfold archivalSameLevelMatching
  split_ifs <;> norm_num
  all_goals linarith

theorem archivalSameLevelMatching_source : SourceMatchingFunction archivalSameLevelMatching := by
  refine ⟨archivalSameLevelMatching_monotone.monotoneOn sourceQualityDomain, ?_, 1 / 4, ?_, ?_⟩
  · intro θ _
    unfold archivalSameLevelMatching
    split_ifs <;> norm_num
  · norm_num
  · intro θ _
    unfold archivalSameLevelMatching
    split_ifs <;> norm_num

def archivalSameLevelModel : FiniteRatingLDPModel ℝ Bool :=
  realBinaryRatingLDPModel archivalSameLevelProbability
    (fun θ => (archivalSameLevelProbability_bounds θ).1)
    (fun θ => (archivalSameLevelProbability_bounds θ).2)

/-- Low-first source quality coordinates. -/
def archivalSameLevelAccuracy (k : ℕ) (q : ℝ × ℝ) : ℝ :=
  twoSampleFloorPkObjectiveProb archivalSameLevelModel archivalSameLevelMatching q.2 q.1 k

/-- The positive-area same-bin unequal-count rectangle in low-first coordinates. -/
def archivalSameLevelRectangle : Set (ℝ × ℝ) :=
  Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Ioo (1 / 2 : ℝ) (2 / 3)

/-- Every pair in this rectangle has identical assigned probabilities but
two high-quality samples versus one low-quality sample at horizon two. -/
theorem archivalSameLevelRectangle_accuracy (q : ℝ × ℝ) (hq : q ∈ archivalSameLevelRectangle) :
    archivalSameLevelProbability q.1 = archivalSameLevelProbability q.2 ∧
      archivalSameLevelAccuracy 2 q = (2 / 27 : ℝ) := by
  have hlo : archivalSameLevelProbability q.1 = 1 / 3 := by
    simp only [archivalSameLevelProbability]
    rw [if_neg (not_lt.mpr hq.1.1), if_pos (by linarith [hq.1.2])]
  have hhi : archivalSameLevelProbability q.2 = 1 / 3 := by
    simp only [archivalSameLevelProbability]
    rw [if_neg (by linarith [hq.2.1]), if_pos hq.2.2]
  refine ⟨by rw [hlo, hhi], ?_⟩
  have hgLo : archivalSameLevelMatching q.1 = 1 / 2 := by
    rw [archivalSameLevelMatching, if_pos hq.1.2]
  have hgHi : archivalSameLevelMatching q.2 = 1 := by
    rw [archivalSameLevelMatching, if_neg (not_le.mpr hq.2.1)]
  have hcountLo : floorSampleCount archivalSameLevelMatching q.1 2 = 1 := by
    norm_num [floorSampleCount, hgLo]
  have hcountHi : floorSampleCount archivalSameLevelMatching q.2 2 = 2 := by
    norm_num [floorSampleCount, hgHi]
  unfold archivalSameLevelAccuracy twoSampleFloorPkObjectiveProb
  rw [hcountLo, hcountHi]
  have h := archivalTwoOneComparison_formula archivalSameLevelProbability
    (fun θ => (archivalSameLevelProbability_bounds θ).1)
    (fun θ => (archivalSameLevelProbability_bounds θ).2) q.2 q.1
  norm_num [archivalSameLevelModel, hlo, hhi] at h ⊢
  exact h

/-- Equal assigned probability and equal matching genuinely give zero signed accuracy. -/
theorem archivalSameLevelAccuracy_zero_of_equal_matching (k : ℕ) (q : ℝ × ℝ)
    (hβ : archivalSameLevelProbability q.1 = archivalSameLevelProbability q.2)
    (hg : archivalSameLevelMatching q.1 = archivalSameLevelMatching q.2) :
    archivalSameLevelAccuracy k q = 0 :=
  ProofBridge.binaryRatingModel_twoSampleFloorPkObjectiveProb_eq_zero_of_equal_successProb_equal_sampleRate
    archivalSameLevelProbability (fun θ => (archivalSameLevelProbability_bounds θ).1)
    (fun θ => (archivalSameLevelProbability_bounds θ).2)
    archivalSameLevelMatching q.2 q.1 k hβ.symm hg.symm

/-- At horizon two, this rectangle is the whole support of the same-bin
signed contribution among ordered qualities, including boundary representatives. -/
theorem archivalSameLevel_same_bin_contribution_support (q : ℝ × ℝ) (horder : q.1 < q.2) :
    (if archivalSameLevelProbability q.1 = archivalSameLevelProbability q.2
      then 2 * archivalSameLevelAccuracy 2 q else 0) =
      archivalSameLevelRectangle.indicator (fun _ => (4 / 27 : ℝ)) q := by
  by_cases hβ : archivalSameLevelProbability q.1 = archivalSameLevelProbability q.2
  · rw [if_pos hβ]
    by_cases hlo : q.1 ≤ 1 / 2
    · by_cases hhi : q.2 ≤ 1 / 2
      · have hg : archivalSameLevelMatching q.1 = archivalSameLevelMatching q.2 := by
          simp only [archivalSameLevelMatching, if_pos hlo, if_pos hhi]
        have hn : q ∉ archivalSameLevelRectangle := by
          intro hq
          exact (not_lt_of_ge hhi) hq.2.1
        rw [archivalSameLevelAccuracy_zero_of_equal_matching 2 q hβ hg,
          Set.indicator_of_notMem hn]
        norm_num
      · have hhi_first : ¬ q.2 < 1 / 3 := by linarith
        have hlo_lower : 1 / 3 ≤ q.1 := by
          by_contra hn
          have hlow_first : q.1 < 1 / 3 := lt_of_not_ge hn
          have heq := hβ
          unfold archivalSameLevelProbability at heq
          rw [if_pos hlow_first, if_neg hhi_first] at heq
          split_ifs at heq <;> norm_num at heq
        have hlo_middle : q.1 < 2 / 3 := by linarith
        have hhi_middle : q.2 < 2 / 3 := by
          by_contra hn
          have heq := hβ
          unfold archivalSameLevelProbability at heq
          rw [if_neg (not_lt.mpr hlo_lower), if_pos hlo_middle,
            if_neg hhi_first, if_neg hn] at heq
          norm_num at heq
        have hq : q ∈ archivalSameLevelRectangle :=
          ⟨⟨hlo_lower, hlo⟩, ⟨lt_of_not_ge hhi, hhi_middle⟩⟩
        rw [(archivalSameLevelRectangle_accuracy q hq).2, Set.indicator_of_mem hq]
        norm_num
    · have hhi : ¬ q.2 ≤ 1 / 2 := by linarith
      have hg : archivalSameLevelMatching q.1 = archivalSameLevelMatching q.2 := by
        simp only [archivalSameLevelMatching, if_neg hlo, if_neg hhi]
      have hn : q ∉ archivalSameLevelRectangle := by
        intro hq
        exact hlo hq.1.2
      rw [archivalSameLevelAccuracy_zero_of_equal_matching 2 q hβ hg,
        Set.indicator_of_notMem hn]
      norm_num
  · rw [if_neg hβ]
    have hn : q ∉ archivalSameLevelRectangle := by
      intro hq
      exact hβ (archivalSameLevelRectangle_accuracy q hq).1
    rw [Set.indicator_of_notMem hn]

theorem archivalSameLevelRectangle_subset_ordered :
    archivalSameLevelRectangle ⊆ matchingInfimumOrderedQualityDomain := by
  intro q hq
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]

/-- Exact positive-area contribution with the normalized source weight two. -/
theorem archivalSameLevelRectangle_integral :
    (∫ q in archivalSameLevelRectangle, 2 * archivalSameLevelAccuracy 2 q
      ∂(volume.prod volume)) = (1 / 243 : ℝ) := by
  calc
    _ = ∫ _q in archivalSameLevelRectangle, (4 / 27 : ℝ) ∂(volume.prod volume) := by
      apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioo)
      intro q hq
      change 2 * archivalSameLevelAccuracy 2 q = 4 / 27
      rw [(archivalSameLevelRectangle_accuracy q hq).2]
      norm_num
    _ = _ := by
      simp [integral_const, archivalSameLevelRectangle, Measure.real, Measure.prod_prod]
      norm_num

def archivalSameLevelCrossDomain : Set (ℝ × ℝ) :=
  matchingInfimumOrderedQualityDomain ∩
    {q | archivalSameLevelProbability q.1 ≠ archivalSameLevelProbability q.2}

/-- Fixed archival all-pairs signed objective in low-first quality coordinates. -/
def archivalSameLevelFiniteValue (k : ℕ) : ℝ :=
  ∫ q in matchingInfimumOrderedQualityDomain, 2 * archivalSameLevelAccuracy k q ∂(volume.prod volume)

/-- Fixed cross-bin objective with exactly the same native sampled score law. -/
def archivalSameLevelCrossFiniteValue (k : ℕ) : ℝ :=
  ∫ q in archivalSameLevelCrossDomain, 2 * archivalSameLevelAccuracy k q ∂(volume.prod volume)

private theorem archivalSameLevel_ordered_measurable : MeasurableSet matchingInfimumOrderedQualityDomain := by
  have heq : matchingInfimumOrderedQualityDomain =
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {q : ℝ × ℝ | q.1 < q.2} := by
    ext q
    simp only [matchingInfimumOrderedQualityDomain, mem_setOf_eq, mem_inter_iff,
      mem_prod, and_assoc]
  rw [heq]
  exact (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt measurable_fst measurable_snd)

private theorem archivalSameLevel_cross_measurable :
    MeasurableSet {q : ℝ × ℝ | archivalSameLevelProbability q.1 ≠ archivalSameLevelProbability q.2} :=
  (measurableSet_eq_fun (archivalSameLevelProbability_monotone.measurable.comp measurable_fst)
    (archivalSameLevelProbability_monotone.measurable.comp measurable_snd)).compl

private theorem archivalSameLevelAccuracy_measurable (k : ℕ) :
    Measurable (archivalSameLevelAccuracy k) := by
  change Measurable ((fun q : ℝ × ℝ => twoSampleFloorPkObjectiveProb
    (realBinaryRatingLDPModel archivalSameLevelProbability
      (fun θ => (archivalSameLevelProbability_bounds θ).1)
      (fun θ => (archivalSameLevelProbability_bounds θ).2))
    archivalSameLevelMatching q.1 q.2 k) ∘ Prod.swap)
  exact (realBinaryRatingLDPModel_twoSampleFloorPkObjectiveProb_measurable
    archivalSameLevelProbability archivalSameLevelMatching
    (fun θ => (archivalSameLevelProbability_bounds θ).1)
    (fun θ => (archivalSameLevelProbability_bounds θ).2)
    archivalSameLevelProbability_monotone.measurable archivalSameLevelMatching_monotone.measurable k).comp
    (measurable_snd.prodMk measurable_fst)

private theorem archivalSameLevelFiniteValue_integrable (k : ℕ) :
    IntegrableOn (fun q => 2 * archivalSameLevelAccuracy k q)
      matchingInfimumOrderedQualityDomain (volume.prod volume) := by
  have hfinite : (volume.prod volume) matchingInfimumOrderedQualityDomain ≠ ∞ := by
    apply measure_ne_top_of_subset (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    · intro q hq
      exact ⟨hq.1, hq.2.1⟩
    · rw [Measure.prod_prod]
      norm_num
  have hkernel : Measurable (archivalSameLevelAccuracy k) := archivalSameLevelAccuracy_measurable k
  have hweighted : Measurable (fun q : ℝ × ℝ => 2 * archivalSameLevelAccuracy k q) :=
    (measurable_const : Measurable (fun _ : ℝ × ℝ => (2 : ℝ))).mul hkernel
  apply (integrableOn_const hfinite : IntegrableOn (fun _ : ℝ × ℝ => (2 : ℝ))
    matchingInfimumOrderedQualityDomain (volume.prod volume)).mono'
      hweighted.aestronglyMeasurable
  filter_upwards with q
  have hb := twoSampleFloorPkObjectiveProb_abs_le_one archivalSameLevelModel
    archivalSameLevelMatching q.2 q.1 k
  change |2 * archivalSameLevelAccuracy k q| ≤ 2
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- Exact whole-objective discrepancy at horizon two. All other same-bin
pairs cancel by their equal laws and equal actual counts. -/
theorem archivalSameLevelFiniteValue_sub_cross_at_two :
    archivalSameLevelFiniteValue 2 - archivalSameLevelCrossFiniteValue 2 = (1 / 243 : ℝ) := by
  let H := {q : ℝ × ℝ | archivalSameLevelProbability q.1 ≠ archivalSameLevelProbability q.2}
  let f : ℝ × ℝ → ℝ := fun q => 2 * archivalSameLevelAccuracy 2 q
  have hH : MeasurableSet H := archivalSameLevel_cross_measurable
  have hf := archivalSameLevelFiniteValue_integrable 2
  have hR : MeasurableSet archivalSameLevelRectangle := measurableSet_Icc.prod measurableSet_Ioo
  have hinter : matchingInfimumOrderedQualityDomain ∩ archivalSameLevelRectangle =
      archivalSameLevelRectangle := inter_eq_right.mpr archivalSameLevelRectangle_subset_ordered
  unfold archivalSameLevelFiniteValue archivalSameLevelCrossFiniteValue archivalSameLevelCrossDomain
  change (∫ q in matchingInfimumOrderedQualityDomain, f q ∂(volume.prod volume)) -
    (∫ q in matchingInfimumOrderedQualityDomain ∩ H, f q ∂(volume.prod volume)) = _
  rw [← setIntegral_indicator hH, ← integral_sub hf (hf.indicator hH)]
  calc
    _ = ∫ q in matchingInfimumOrderedQualityDomain,
        archivalSameLevelRectangle.indicator (fun _ => (4 / 27 : ℝ)) q ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem archivalSameLevel_ordered_measurable] with q hq
      have hs := archivalSameLevel_same_bin_contribution_support q hq.2.2
      by_cases hβ : archivalSameLevelProbability q.1 = archivalSameLevelProbability q.2
      · simpa [H, f, Set.indicator, hβ] using hs
      · simpa [H, f, Set.indicator, hβ] using hs
    _ = ∫ _q in archivalSameLevelRectangle, (4 / 27 : ℝ) ∂(volume.prod volume) := by
      rw [setIntegral_indicator hR, hinter]
    _ = _ := by
      simp [integral_const, archivalSameLevelRectangle, Measure.real, Measure.prod_prod]
      norm_num

theorem archivalSameLevelFiniteValue_ne_cross_at_two :
    archivalSameLevelFiniteValue 2 ≠ archivalSameLevelCrossFiniteValue 2 := by
  have h := archivalSameLevelFiniteValue_sub_cross_at_two
  intro heq
  rw [heq, sub_self] at h
  norm_num at h

theorem archivalSameLevelWeight_normalized :
    (∫ _q in matchingInfimumOrderedQualityDomain, (2 : ℝ) ∂(volume.prod volume)) = 1 :=
  matchingInfimumSourceWeight_normalized

/-- The primitive source partition has three equal positive-length cells. -/
def archivalSameLevelCuts (i : Fin (3 + 1)) : ℝ := (i.val : ℝ) / 3

def archivalSameLevelLevels (i : Fin (1 + 2)) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 1 / 3 else 1

theorem archivalSameLevelLevels_feasible : BinaryEndpointLevelVector archivalSameLevelLevels := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [archivalSameLevelLevels]
  · norm_num [archivalSameLevelLevels]
  · intro i
    fin_cases i <;> norm_num [archivalSameLevelLevels, adjacentLowIndex, adjacentHighIndex]

/-- The displayed beta is an actual proper three-cell source design, not a
caller-supplied population or rate representation. -/
def archivalSameLevelFiniteCells : SourceProperFiniteCells 3 archivalSameLevelProbability where
  cut := archivalSameLevelCuts
  cut_strict := by
    intro i j hij
    change (i.val : ℝ) / 3 < (j.val : ℝ) / 3
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)
  cut_zero := by norm_num [archivalSameLevelCuts]
  cut_last := by norm_num [archivalSameLevelCuts]
  level := archivalSameLevelLevels
  level_strict := sourceEndpointLevels_strictMono archivalSameLevelLevels_feasible
  level_bounds := sourceEndpointLevels_probability_bounds archivalSameLevelLevels_feasible
  beta_cell := by
    intro i θ hθ
    fin_cases i
    · have hhi : θ < 1 / 3 := by simpa [archivalSameLevelCuts] using hθ.2
      simp only [archivalSameLevelProbability, if_pos hhi]
      norm_num [archivalSameLevelLevels]
    · have hlo : 1 / 3 < θ := by simpa [archivalSameLevelCuts] using hθ.1
      have hhi : θ < 2 / 3 := by simpa [archivalSameLevelCuts] using hθ.2
      simp only [archivalSameLevelProbability, if_neg (not_lt.mpr hlo.le), if_pos hhi]
      norm_num [archivalSameLevelLevels]
    · have hlo : 2 / 3 < θ := by simpa [archivalSameLevelCuts] using hθ.1
      have hlo_first : ¬ θ < 1 / 3 := by linarith
      simp only [archivalSameLevelProbability, if_neg hlo_first, if_neg (not_lt.mpr hlo.le)]
      norm_num [archivalSameLevelLevels]

/-- Equality of assigned bins depends on the same quality cuts, not on the
particular interior probability chosen for the bin. -/
theorem archivalSameLevel_same_bin_iff_matchingInfimum (a b : ℝ) :
    archivalSameLevelProbability a = archivalSameLevelProbability b ↔
      matchingInfimumThreeLevelProbability a = matchingInfimumThreeLevelProbability b := by
  unfold archivalSameLevelProbability matchingInfimumThreeLevelProbability
  split_ifs <;> norm_num

theorem archivalSameLevelCrossDomain_eq_matchingInfimum :
    archivalSameLevelCrossDomain = matchingInfimumCrossBinDomain := by
  ext q
  change ((q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 < q.2) ∧
      ¬ archivalSameLevelProbability q.1 = archivalSameLevelProbability q.2) ↔
    q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 < q.2 ∧
      ¬ matchingInfimumThreeLevelProbability q.1 = matchingInfimumThreeLevelProbability q.2
  rw [archivalSameLevel_same_bin_iff_matchingInfimum]
  tauto

/-- Cross-bin mass of the fixed source design. -/
def archivalSameLevelCrossLimitingValue : ℝ :=
  ∫ _q in archivalSameLevelCrossDomain, (2 : ℝ) ∂(volume.prod volume)

/-- The source's level-dependent limiting functional: equal assigned levels
contribute zero and different assigned levels contribute the pair weight.
This definition does not assert a new all-pairs convergence theorem. -/
def archivalSameLevelSourceLevelValue : ℝ :=
  ∫ q in matchingInfimumOrderedQualityDomain,
    (if archivalSameLevelProbability q.1 = archivalSameLevelProbability q.2
      then (0 : ℝ) else 2) ∂(volume.prod volume)

theorem archivalSameLevelSourceLevelValue_eq_cross :
    archivalSameLevelSourceLevelValue = archivalSameLevelCrossLimitingValue := by
  let H := {q : ℝ × ℝ | archivalSameLevelProbability q.1 ≠ archivalSameLevelProbability q.2}
  have hH : MeasurableSet H := archivalSameLevel_cross_measurable
  unfold archivalSameLevelSourceLevelValue archivalSameLevelCrossLimitingValue archivalSameLevelCrossDomain
  calc
    _ = ∫ q in matchingInfimumOrderedQualityDomain, H.indicator (fun _ => (2 : ℝ)) q
        ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards with q
      by_cases hβ : archivalSameLevelProbability q.1 = archivalSameLevelProbability q.2 <;>
        simp [H, Set.indicator, hβ]
    _ = _ := by rw [setIntegral_indicator hH]

theorem archivalSameLevelCrossLimitingValue_eq_two_thirds :
    archivalSameLevelCrossLimitingValue = (2 / 3 : ℝ) := by
  have heq : archivalSameLevelCrossLimitingValue = matchingInfimumSourceCrossBinLimitingValue := by
    unfold archivalSameLevelCrossLimitingValue matchingInfimumSourceCrossBinLimitingValue
    rw [archivalSameLevelCrossDomain_eq_matchingInfimum]
  rw [heq, ← archivalMatchingInfimumLimitingValue_eq_cross]
  exact archivalMatchingInfimumLimitingValue_eq_two_thirds

theorem archivalSameLevelSourceLevelValue_eq_two_thirds :
    archivalSameLevelSourceLevelValue = (2 / 3 : ℝ) := by
  rw [archivalSameLevelSourceLevelValue_eq_cross, archivalSameLevelCrossLimitingValue_eq_two_thirds]

end

end GJ19OptimalBinaryRatingSystems

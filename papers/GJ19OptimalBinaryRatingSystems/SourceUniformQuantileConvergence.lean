import GJ19OptimalBinaryRatingSystems.SourceUnshiftedUniformConvergence

/-!
# Uniform limits determined by the source interval quantiles

For `M=m+2` cells, the actual right-cell index `i` determines the rating
`sin² ((pi/2) * i/(m+1))` and the interval quantile `i/(m+2)`.
Their normalized coordinates differ by at most `1/(m+1)`, independently of
the cut locations. Uniform quantile convergence therefore determines the
uniform limit of the whole integer sequence of uniform optimal ratings.
-/

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

/-- The two normalizations of any actual cell index differ by one mesh unit. -/
theorem sourceCellIndex_normalized_dist_le (m : ℕ) (i : Fin (m + 2)) :
    dist ((i.val : ℝ) / ((m + 1 : ℕ) : ℝ))
      ((i.val : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
  have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcells : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hquantile : 0 ≤ (i.val : ℝ) / ((m + 2 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hcells.le
  have hquantile_le : (i.val : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hcells).2
    exact_mod_cast (Nat.le_of_lt i.isLt)
  have hshift : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have hdiff : (i.val : ℝ) / ((m + 1 : ℕ) : ℝ) -
      (i.val : ℝ) / ((m + 2 : ℕ) : ℝ) =
        ((i.val : ℝ) / ((m + 2 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
    field_simp
    rw [hshift]
    ring
  rw [Real.dist_eq, hdiff, abs_of_nonneg (div_nonneg hquantile hden.le)]
  exact (div_le_div_iff_of_pos_right hden).2 hquantile_le

/-- The actual rating is uniformly close to the sine-square of its own quantile.
This estimate requires neither a proper partition nor equispaced cuts. -/
theorem sourceUniformIntervalRatingSeq_dist_quantile_sine_le
    (cut : (m : ℕ) → Fin ((m + 2) + 1) → ℝ) (m : ℕ) (θ : ℝ) :
    dist (sourceUniformIntervalRatingSeq cut (m + 2) θ)
      (sourceUniformSineLimit (sourceIntervalQuantileSeq cut (m + 2) θ)) ≤
        Real.pi / ((m + 1 : ℕ) : ℝ) := by
  let i := sourceRatingCellIndex (by omega : 0 < m + 2) (cut m) θ
  change dist (canonicalUniformEqualizedEndpointLevels m i)
    (sourceUniformSineLimit ((i.val : ℝ) / ((m + 2 : ℕ) : ℝ))) ≤ _
  rw [canonicalUniformEqualizedEndpointLevels_eq_sine]
  have hrepr : sourceUniformSineLevels m i =
      sourceUniformSineLimit ((i.val : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    unfold sourceUniformSineLevels sourceUniformSineLimit sourceUniformAngleStep
    congr 2
    ring
  rw [hrepr]
  calc
    _ ≤ Real.pi * dist ((i.val : ℝ) / ((m + 1 : ℕ) : ℝ))
        ((i.val : ℝ) / ((m + 2 : ℕ) : ℝ)) := sourceUniformSineLimit_dist_le _ _
    _ ≤ Real.pi * (1 / ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (sourceCellIndex_normalized_dist_le m i) Real.pi_pos.le
    _ = _ := by ring

/-- Uniform convergence of the same cut family's interval quantiles determines
the explicit uniform limit of its whole integer sequence of optimal levels. -/
theorem sourceUniformIntervalRatingSeq_tendstoUniformlyOn_quantile_sine
    (cut : (m : ℕ) → Fin ((m + 2) + 1) → ℝ) (quantileLimit : ℝ → ℝ)
    (hquantile : TendstoUniformlyOn (sourceIntervalQuantileSeq cut) quantileLimit
      atTop (Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (sourceUniformIntervalRatingSeq cut)
      (fun θ => sourceUniformSineLimit (quantileLimit θ)) atTop (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hδ : 0 < ε / (2 * Real.pi) := div_pos hε (by positivity)
  have hq := Metric.tendstoUniformlyOn_iff.mp hquantile (ε / (2 * Real.pi)) hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi / ε + 3)
  filter_upwards [hq, eventually_ge_atTop (max K 2)] with M hqM hM
  intro θ hθ
  have hM2 : 2 ≤ M := (le_max_right _ _).trans hM
  let m := M - 2
  have hrepr : m + 2 = M := Nat.sub_add_cancel hM2
  have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hrepr
    push_cast at h ⊢
    linarith
  have hKM : (K : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast ((le_max_left K 2).trans hM)
  have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hmesh : Real.pi / ((m + 1 : ℕ) : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hden).2
    have hratio : 2 * Real.pi / ε < ((m + 1 : ℕ) : ℝ) := by linarith
    have h := (div_lt_iff₀ hε).1 hratio
    nlinarith
  have hquantile_dist :
      dist (sourceIntervalQuantileSeq cut M θ) (quantileLimit θ) < ε / (2 * Real.pi) := by
    simpa only [dist_comm] using hqM θ hθ
  have hsine : dist (sourceUniformSineLimit (sourceIntervalQuantileSeq cut M θ))
      (sourceUniformSineLimit (quantileLimit θ)) < ε / 2 := by
    calc
      _ ≤ Real.pi * dist (sourceIntervalQuantileSeq cut M θ) (quantileLimit θ) :=
        sourceUniformSineLimit_dist_le _ _
      _ < Real.pi * (ε / (2 * Real.pi)) :=
        mul_lt_mul_of_pos_left hquantile_dist Real.pi_pos
      _ = _ := by field_simp
  have hfirst : dist (sourceUniformIntervalRatingSeq cut M θ)
      (sourceUniformSineLimit (sourceIntervalQuantileSeq cut M θ)) < ε / 2 := by
    simpa only [hrepr] using
      (sourceUniformIntervalRatingSeq_dist_quantile_sine_le cut m θ).trans_lt hmesh
  have htotal : dist (sourceUniformIntervalRatingSeq cut M θ)
      (sourceUniformSineLimit (quantileLimit θ)) < ε := by
    calc
      _ ≤ dist (sourceUniformIntervalRatingSeq cut M θ)
            (sourceUniformSineLimit (sourceIntervalQuantileSeq cut M θ)) +
          dist (sourceUniformSineLimit (sourceIntervalQuantileSeq cut M θ))
            (sourceUniformSineLimit (quantileLimit θ)) := dist_triangle _ _ _
      _ < ε := by linarith
  simpa only [dist_comm] using htotal

/-- The whole sequence for the actual weight-selected primary cut family has
the same explicit limit whenever its own interval quantiles converge uniformly. -/
theorem sourceNormalizedWeight_uniform_sequence_convergence
    (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (quantileLimit : ℝ → ℝ)
    (hquantile : TendstoUniformlyOn
      (sourceIntervalQuantileSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      quantileLimit atTop (Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn
      (sourceUniformIntervalRatingSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      (fun θ => sourceUniformSineLimit (quantileLimit θ)) atTop (Icc (0 : ℝ) 1) :=
  sourceUniformIntervalRatingSeq_tendstoUniformlyOn_quantile_sine
    (sourceUniformWeightCutFamily w hnorm hpositive) quantileLimit hquantile

/-- The source half-open-domain premise suffices: the existing endpoint bridge
assigns quantile one at quality one before applying whole-sequence convergence. -/
theorem sourceNormalizedWeight_uniform_sequence_convergence_Ico
    (w : ℝ × ℝ → ℝ)
    (hnorm : ∫ q, w q ∂lemmaC4SourceOrderedPairMeasure = 1)
    (hpositive : ∀ q : ℝ × ℝ, q.1 ∈ sourceQualityDomain → q.2 ∈ sourceQualityDomain →
      q.2 < q.1 → 0 < w q) (quantileLimit : ℝ → ℝ)
    (hquantile : TendstoUniformlyOn
      (sourceIntervalQuantileSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      quantileLimit atTop (Ico (0 : ℝ) 1)) :
    TendstoUniformlyOn
      (sourceUniformIntervalRatingSeq (sourceUniformWeightCutFamily w hnorm hpositive))
      (fun θ => sourceUniformSineLimit (if θ = 1 then 1 else quantileLimit θ))
      atTop (Icc (0 : ℝ) 1) :=
  sourceNormalizedWeight_uniform_sequence_convergence w hnorm hpositive
    (fun θ => if θ = 1 then 1 else quantileLimit θ)
    (sourceUniformWeightQuantileSeq_uniform_Ico_to_Icc w hnorm hpositive quantileLimit hquantile)

end
end GJ19OptimalBinaryRatingSystems

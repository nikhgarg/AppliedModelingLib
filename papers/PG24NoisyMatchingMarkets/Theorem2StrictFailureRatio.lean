import PG24NoisyMatchingMarkets.Theorem2TwoScaleFailureRatioBridge

/-! Strict failure ratios for the large block. -/

open Filter Topology MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v

/--
The source's strict product estimate needs a strict per-college failure-ratio
floor.  A non-strict floor at a smaller tail scale supplies it after enlarging
the exponent by a fixed factor.  This is the slack implicit in the appendix's
"for sufficiently large `C`" calculation, made explicit so atom-safe failure
probabilities can feed the strict finite-product lemma.
-/
theorem theorem2_eventually_largeFailureRatio_strict_of_longTailed_unboundedCutoffGeometry
    {Admissible : ℕ → Type u}
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    {large : ∀ C : ℕ, Admissible C → Finset (Fin (C + 1))}
    {cutoff : ∀ C : ℕ, Admissible C → Fin (C + 1) → ℝ}
    {vLow vHigh epsilon sigma : ℝ}
    (hv : vLow < vHigh) (hepsilon_pos : 0 < epsilon) (hepsilon_le_one : epsilon ≤ 1)
    (hsigma_pos : 0 < sigma)
    (hcutoff_atTop :
      ∀ B : ℝ, ∀ᶠ C : ℕ in atTop,
        ∀ a : Admissible C, ∀ c ∈ large C a, B ≤ cutoff C a c)
    (hhigh_le_sigma_div :
      ∀ᶠ C : ℕ in atTop,
        ∀ a : Admissible C, ∀ c ∈ large C a,
          AppliedModelingLib.Probability.upperTailMass noiseLaw
              (cutoff C a c - vHigh) ≤
            sigma / ((C + 1 : ℕ) : ℝ)) :
    ∀ᶠ C : ℕ in atTop,
      ∀ a : Admissible C, ∀ c ∈ large C a,
        Real.exp (-(4 * epsilon * sigma / ((C + 1 : ℕ) : ℝ))) <
            (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
              (cutoff C a c - vHigh)) /
              (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
                (cutoff C a c - vLow)) ∧
          0 < 1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
            (cutoff C a c - vLow) ∧
          1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
            (cutoff C a c - vLow) ≤ 1 := by
  have hweak :=
    theorem2_eventually_largeFailureRatio_of_longTailed_unboundedCutoffGeometry
      (Admissible := Admissible) (large := large) (cutoff := cutoff)
      noiseLaw hlong hv hepsilon_pos hepsilon_le_one hsigma_pos.le
      hcutoff_atTop hhigh_le_sigma_div
  filter_upwards [hweak] with C hweakC a c hc
  have hC := hweakC a c hc
  have hden_pos : 0 < ((C + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos C
  have hscale_pos : 0 < epsilon * sigma / ((C + 1 : ℕ) : ℝ) := by
    exact div_pos (mul_pos hepsilon_pos hsigma_pos) hden_pos
  refine ⟨?_, hC.2.1, hC.2.2⟩
  apply lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) hC.1
  calc
    -(4 * epsilon * sigma / ((C + 1 : ℕ) : ℝ)) =
        -4 * (epsilon * sigma / ((C + 1 : ℕ) : ℝ)) := by ring
    _ < -2 * (epsilon * sigma / ((C + 1 : ℕ) : ℝ)) := by
      linarith
    _ = -(2 * epsilon * sigma / ((C + 1 : ℕ) : ℝ)) := by ring

end

end PG24NoisyMatchingMarkets

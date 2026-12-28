import GKP26LinearRepresentationHypothesis.SourceOriginalRegimeBounds
import GKP26LinearRepresentationHypothesis.SourceTwoSparseThresholdBounds

/-! Pointwise threshold and activation bounds for the source sparsity range. -/

namespace GKP26LinearRepresentationHypothesis

/-- The threshold source scale is bounded pointwise for `k ≥ 2` and `k² < m`. -/
theorem threshold_source_scale_le_of_k_ge_two {m k : ℕ}
    (hk : 2 ≤ k) (hm : (k : ℝ)^2 < (m : ℝ)) :
    thresholdActivationLowerSourceLogScale (m,k) ≤
      12288 * (thresholdSeparationDimension m k : ℝ) := by
  by_cases htwo : k = 2
  · subst k
    have h := k2_threshold_dimension_pointwise hm
    have hn : (0 : ℝ) ≤ thresholdSeparationDimension m 2 := by positivity
    exact h.trans (by nlinarith)
  · have hk3 : 3 ≤ k := by omega
    exact threshold_source_scale_le_of_k_ge_three hk3 hm

/-- The same bound holds for monotone activation with bias. -/
theorem activation_source_scale_le_of_k_ge_two {m k : ℕ}
    (hk : 2 ≤ k) (hm : (k : ℝ)^2 < (m : ℝ)) :
    thresholdActivationLowerSourceLogScale (m,k) ≤
      12288 * (activationSeparationDimension m k : ℝ) := by
  by_cases htwo : k = 2
  · subst k
    have h := k2_activation_dimension_pointwise hm
    have hn : (0 : ℝ) ≤ activationSeparationDimension m 2 := by positivity
    exact h.trans (by nlinarith)
  · have hk3 : 3 ≤ k := by omega
    exact activation_source_scale_le_of_k_ge_three hk3 hm

end GKP26LinearRepresentationHypothesis

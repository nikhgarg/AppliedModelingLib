import GKP26LinearRepresentationHypothesis.MainTheorems

/-!
# Norm-ordered correlation bounds for Proposition 11

For each pair of columns, order the same-family norms and choose the
corresponding diagonal probe. Its diagonal norm product then lower-bounds
the needed cross norm product. This recovers the printed correlation bounds
when the recovery tolerance is below one, without requiring that every
cross norm product satisfy that lower bound.
-/

noncomputable section
namespace GKP26LinearRepresentationHypothesis.SourceGeometryCorrelationRecovery
open AppliedModelingLib.Math.LinearCompressedSensing

/-- Choosing the diagonal pivot at the smaller same-family vector makes
its cross norm product at least its diagonal norm product. -/
theorem ordered_correlation_le
    {d : ℕ} (x y probe : ColumnVector d) {t epsilon gamma : ℝ}
    (ht : 0 < t) (hgamma : 0 < gamma)
    (hdiag : t < inner probe x) (hcross : |inner probe y| ≤ epsilon)
    (horder : columnNorm x ≤ columnNorm y)
    (hxNorm : columnNorm x ≤ gamma) (hpNorm : columnNorm probe ≤ gamma) :
    columnCorrelation x y ≤ epsilon / t + Real.sqrt (1 - (t / gamma ^ 2) ^ 2) := by
  have hpPos : 0 < columnNorm probe :=
    (div_pos ht hgamma).trans (vectorNorm_lower_bound_of_inner_gt_of_vectorNorm_le ht hdiag hxNorm hgamma)
  have hdiagComm : t < inner x probe := by simpa only [inner_comm] using hdiag
  have hxPos : 0 < columnNorm x :=
    (div_pos ht hgamma).trans (vectorNorm_lower_bound_of_inner_gt_of_vectorNorm_le ht hdiagComm hpNorm hgamma)
  have hyPos : 0 < columnNorm y := hxPos.trans_le horder
  have hdiagProduct : t < columnNorm probe * columnNorm x := hdiag.trans_le (inner_le_vectorNorm_mul_vectorNorm _ _)
  have hcrossProduct : t ≤ columnNorm probe * columnNorm y :=
    hdiagProduct.le.trans (mul_le_mul_of_nonneg_left horder hpPos.le)
  have hcrossNorm : |columnCorrelation probe y| ≤ epsilon / t :=
    abs_vectorCorrelation_le_of_abs_inner_le_of_norm_product_ge hpPos hyPos hcross hcrossProduct ht
  have hcrossSymm : |columnCorrelation y probe| ≤ epsilon / t := by
    rw [columnCorrelation_comm y probe]
    exact hcrossNorm
  have hnormProduct : columnNorm x * columnNorm probe ≤ gamma ^ 2 := by
    simpa only [pow_two] using mul_le_mul hxNorm hpNorm hpPos.le hgamma.le
  have hself : t / gamma ^ 2 ≤ columnCorrelation x probe :=
    vectorCorrelation_ge_of_inner_ge_of_norm_product_le hxPos hpPos hdiagComm.le ht.le hnormProduct
  have hunit (z : ColumnVector d) (hz : 0 < columnNorm z) :
      AppliedModelingLib.FiniteDimensionalNorms.l2 (normalizedColumn z) = 1 :=
    vectorNorm_normalizedVector_eq_one_of_pos hz
  have h := AppliedModelingLib.FiniteDimensionalNorms.dot_le_abs_cross_add_sqrt_one_sub_sq_of_l2_unit
    (alpha := t / gamma ^ 2) (beta := epsilon / t)
    (hunit x hxPos) (hunit y hyPos) (hunit probe hpPos)
    (by simpa only [columnCorrelation_eq_dot_normalized] using hself)
    (div_nonneg ht.le (sq_nonneg gamma))
    (by simpa only [columnCorrelation_eq_dot_normalized] using hcrossSymm)
  exact h

/-- Full sparse-box recovery gives the stronger first term epsilon/(1-epsilon)
for representation correlations. The pivot is chosen separately for each pair
by ordering the representation norms. -/
theorem representation_correlation_le
    {m d k : ℕ} {epsilon gamma : ℝ} {A B : FeatureMatrix m d}
    (hk : 1 ≤ k) (hepsilon : epsilon < 1) (hgamma : 0 < gamma)
    (hrec : linearRecoveryCondition A B k epsilon)
    (hAnorm : ∀ i, columnNorm (A i) ≤ gamma) (hBnorm : ∀ i, columnNorm (B i) ≤ gamma)
    {i j : Fin m} (hij : i ≠ j) :
    columnCorrelation (A i) (A j) ≤ epsilon / (1 - epsilon) +
      Real.sqrt (1 - ((1 - epsilon) / gamma ^ 2) ^ 2) := by
  have hordered (i j : Fin m) (hij : i ≠ j) (horder : columnNorm (A i) ≤ columnNorm (A j)) :=
    ordered_correlation_le (A i) (A j) (B i) (t := 1 - epsilon) (epsilon := epsilon) (gamma := gamma)
      (by linarith) hgamma
      (one_sub_epsilon_lt_diagonal_of_linearRecoveryCondition hk hrec i)
      (offdiag_abs_lt_of_linearRecoveryCondition hk hrec hij).le horder (hAnorm i) (hBnorm i)
  rcases le_total (columnNorm (A i)) (columnNorm (A j)) with h | h
  · exact hordered i j hij h
  · rw [columnCorrelation_comm (A i) (A j)]
    exact hordered j i (Ne.symm hij) h

/-- The same norm-ordering argument for probe columns uses the corresponding
representation as pivot and the opposite directed recovery entry. -/
theorem probe_correlation_le
    {m d k : ℕ} {epsilon gamma : ℝ} {A B : FeatureMatrix m d}
    (hk : 1 ≤ k) (hepsilon : epsilon < 1) (hgamma : 0 < gamma)
    (hrec : linearRecoveryCondition A B k epsilon)
    (hAnorm : ∀ i, columnNorm (A i) ≤ gamma) (hBnorm : ∀ i, columnNorm (B i) ≤ gamma)
    {i j : Fin m} (hij : i ≠ j) :
    columnCorrelation (B i) (B j) ≤ epsilon / (1 - epsilon) +
      Real.sqrt (1 - ((1 - epsilon) / gamma ^ 2) ^ 2) := by
  have hordered (i j : Fin m) (hij : i ≠ j) (horder : columnNorm (B i) ≤ columnNorm (B j)) :
      columnCorrelation (B i) (B j) ≤ epsilon / (1 - epsilon) +
        Real.sqrt (1 - ((1 - epsilon) / gamma ^ 2) ^ 2) := by
    apply ordered_correlation_le (B i) (B j) (A i) (by linarith) hgamma
    · simpa only [inner_comm] using one_sub_epsilon_lt_diagonal_of_linearRecoveryCondition hk hrec i
    · simpa only [inner_comm] using (offdiag_abs_lt_of_linearRecoveryCondition hk hrec (Ne.symm hij)).le
    · exact horder
    · exact hBnorm i
    · exact hAnorm i
  rcases le_total (columnNorm (B i)) (columnNorm (B j)) with h | h
  · exact hordered i j hij h
  · rw [columnCorrelation_comm (B i) (B j)]
    exact hordered j i (Ne.symm hij) h

/-- Proposition 11(ii)'s printed denominator is valid throughout the positive
normalization regime, under the full original sparse-box recovery condition. -/
theorem proposition11_representation_printed_bound
    {m d k : ℕ} {epsilon gamma : ℝ} {A B : FeatureMatrix m d}
    (hk : 1 ≤ k) (hepsilonPos : 0 < epsilon) (hepsilon : epsilon < 1) (hgamma : 1 ≤ gamma)
    (hrec : linearRecoveryCondition A B k epsilon)
    (hAnorm : ∀ i, columnNorm (A i) ≤ gamma) (hBnorm : ∀ i, columnNorm (B i) ≤ gamma)
    {i j : Fin m} (hij : i ≠ j) :
    columnCorrelation (A i) (A j) ≤ epsilon * gamma ^ 2 / (1 - epsilon) +
      Real.sqrt (1 - ((1 - epsilon) / gamma ^ 2) ^ 2) := by
  have h := representation_correlation_le hk hepsilon (by linarith) hrec hAnorm hBnorm hij
  have hfirst : epsilon / (1 - epsilon) ≤ epsilon * gamma ^ 2 / (1 - epsilon) :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (gamma - 1)]) (by linarith)
  exact h.trans (add_le_add hfirst le_rfl)

/-- Proposition 11(iii)'s printed denominator follows by the same pairwise
pivot choice, retaining both directed off-diagonal recovery constraints. -/
theorem proposition11_probe_printed_bound
    {m d k : ℕ} {epsilon gamma : ℝ} {A B : FeatureMatrix m d}
    (hk : 1 ≤ k) (hepsilonPos : 0 < epsilon) (hepsilon : epsilon < 1) (hgamma : 1 ≤ gamma)
    (hrec : linearRecoveryCondition A B k epsilon)
    (hAnorm : ∀ i, columnNorm (A i) ≤ gamma) (hBnorm : ∀ i, columnNorm (B i) ≤ gamma)
    {i j : Fin m} (hij : i ≠ j) :
    columnCorrelation (B i) (B j) ≤ epsilon * gamma ^ 2 / (1 - epsilon) +
      Real.sqrt (1 - ((1 - epsilon) / gamma ^ 2) ^ 2) := by
  have h := probe_correlation_le hk hepsilon (by linarith) hrec hAnorm hBnorm hij
  have hfirst : epsilon / (1 - epsilon) ≤ epsilon * gamma ^ 2 / (1 - epsilon) :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (gamma - 1)]) (by linarith)
  exact h.trans (add_le_add hfirst le_rfl)

/-- The printed tolerance range epsilon>0 also includes epsilon=2. Even the
identity representation/probe matrices then violate both printed bounds.
This boundary is separate from the valid denominator recovery for epsilon<1. -/
theorem unrestricted_tolerance_counterexample :
    ∃ (epsilon gamma : ℝ) (A B : FeatureMatrix 2 2),
      0 < epsilon ∧ 1 ≤ gamma ∧ linearRecoveryCondition A B 1 epsilon ∧
      (∀ i, columnNorm (A i) ≤ gamma) ∧ (∀ i, columnNorm (B i) ≤ gamma) ∧
      ¬ (columnCorrelation (A 0) (A 1) ≤ epsilon * gamma ^ 2 / (1 - epsilon) +
        Real.sqrt (1 - ((1 - epsilon) / gamma ^ 2) ^ 2)) ∧
      ¬ (columnCorrelation (B 0) (B 1) ≤ epsilon * gamma ^ 2 / (1 - epsilon) +
        Real.sqrt (1 - ((1 - epsilon) / gamma ^ 2) ^ 2)) := by
  let A := identityFeatureMatrix 2
  have hnorm (i : Fin 2) : columnNorm (A i) = 1 := by
    have hsq := vectorNorm_sq_eq_inner_self (A i)
    have hnonneg := vectorNorm_nonneg (A i)
    simp only [A,identityFeatureMatrix,inner_featureIdentityMatrix,if_true] at hsq
    change columnNorm (A i) ^ 2 = 1 at hsq
    nlinarith
  have hcorr : columnCorrelation (A 0) (A 1) = 0 := by
    change vectorCorrelation (A 0) (A 1) = 0
    rw [vectorCorrelation_eq_inner_div_norm_mul_norm_of_pos
      (x := A 0) (y := A 1)
      (by change 0 < columnNorm (A 0); rw [hnorm]; norm_num)
      (by change 0 < columnNorm (A 1); rw [hnorm]; norm_num)]
    simp [A,identityFeatureMatrix]
  refine ⟨2,1,A,A,by norm_num,le_rfl,linearRecoveryCondition_identityFeatureMatrix (by norm_num),
    fun i => (hnorm i).le,fun i => (hnorm i).le,?_,?_⟩ <;>
    norm_num [hcorr]

/-- The printed Proposition 11 sparse-box premise permits `k = 0`.  In that
case recovery is vacuous, so duplicated nonzero columns give a counterexample
even in the positive small-tolerance regime. -/
theorem zero_sparsity_counterexample :
    ∃ (epsilon gamma : ℝ) (A B : FeatureMatrix 2 2),
      0 < epsilon ∧ 1 ≤ gamma ∧ linearRecoveryCondition A B 0 epsilon ∧
      (∀ i, columnNorm (A i) ≤ gamma) ∧ (∀ i, columnNorm (B i) ≤ gamma) ∧
      ¬ (columnCorrelation (A 0) (A 1) ≤ epsilon * gamma ^ 2 / (1 - epsilon) +
        Real.sqrt (1 - ((1 - epsilon) / gamma ^ 2) ^ 2)) ∧
      ¬ (columnCorrelation (B 0) (B 1) ≤ epsilon * gamma ^ 2 / (1 - epsilon) +
        Real.sqrt (1 - ((1 - epsilon) / gamma ^ 2) ^ 2)) := by
  let A : FeatureMatrix 2 2 := fun _ => identityFeatureMatrix 2 (0 : Fin 2)
  have hnorm (i : Fin 2) : columnNorm (A i) = 1 := by
    have hsq := vectorNorm_sq_eq_inner_self (A i)
    have hnonneg := vectorNorm_nonneg (A i)
    simp only [A, inner_featureIdentityMatrix, if_true] at hsq
    change columnNorm (A i) ^ 2 = 1 at hsq
    nlinarith
  have hcorr : columnCorrelation (A (0 : Fin 2)) (A (1 : Fin 2)) = 1 := by
    have hnorm0 : vectorNorm (A (0 : Fin 2)) = 1 := hnorm (0 : Fin 2)
    have hnorm1 : vectorNorm (A (1 : Fin 2)) = 1 := hnorm (1 : Fin 2)
    change vectorCorrelation (A (0 : Fin 2)) (A (1 : Fin 2)) = 1
    rw [vectorCorrelation_eq_inner_div_norm_mul_norm_of_pos
      (x := A (0 : Fin 2)) (y := A (1 : Fin 2))
      (by rw [hnorm0]; norm_num)
      (by rw [hnorm1]; norm_num)]
    rw [hnorm0]
    simp [A]
  have hrec : linearRecoveryCondition A A 0 (1 / 10 : ℝ) := by
    intro z hz _
    have hcard : (support z).card = 0 := Nat.eq_zero_of_le_zero hz
    have hsupp : support z = ∅ := Finset.card_eq_zero.mp hcard
    have hzero : z = fun _ => 0 := by
      funext i
      exact not_mem_support_iff.mp (by rw [hsupp]; simp)
    subst z
    simp [SupErrorLt, linearProbe]
  have hsqrt : Real.sqrt (19 : ℝ) < 8 := by
    have hsquare : (Real.sqrt (19 : ℝ)) ^ 2 = 19 := by
      rw [Real.sq_sqrt]
      norm_num
    have hnonneg : 0 ≤ Real.sqrt (19 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨1 / 10, 1, A, A, by norm_num, le_rfl, hrec,
    fun i => (hnorm i).le, fun i => (hnorm i).le, ?_, ?_⟩ <;>
    rw [hcorr]
  · norm_num
    nlinarith [hsqrt]
  · norm_num
    nlinarith [hsqrt]

/-- The same zero-sparsity boundary invalidates the printed self-correlation
lower bound: nonzero orthogonal representation and probe columns still satisfy
vacuous zero-sparse recovery. -/
theorem zero_sparsity_self_counterexample :
    ∃ (epsilon gamma : ℝ) (A B : FeatureMatrix 2 2),
      0 < epsilon ∧ 1 ≤ gamma ∧ linearRecoveryCondition A B 0 epsilon ∧
      (∀ i, columnNorm (A i) ≤ gamma) ∧ (∀ i, columnNorm (B i) ≤ gamma) ∧
      ¬ ((1 - epsilon) / gamma ^ 2 ≤ columnCorrelation (B 0) (A 0)) := by
  let A : FeatureMatrix 2 2 := fun _ => identityFeatureMatrix 2 (0 : Fin 2)
  let B : FeatureMatrix 2 2 := fun _ => identityFeatureMatrix 2 (1 : Fin 2)
  have hAnorm (i : Fin 2) : columnNorm (A i) = 1 := by
    have hsq := vectorNorm_sq_eq_inner_self (A i)
    have hnonneg := vectorNorm_nonneg (A i)
    simp only [A, inner_featureIdentityMatrix, if_true] at hsq
    change columnNorm (A i) ^ 2 = 1 at hsq
    nlinarith
  have hBnorm (i : Fin 2) : columnNorm (B i) = 1 := by
    have hsq := vectorNorm_sq_eq_inner_self (B i)
    have hnonneg := vectorNorm_nonneg (B i)
    simp only [B, inner_featureIdentityMatrix, if_true] at hsq
    change columnNorm (B i) ^ 2 = 1 at hsq
    nlinarith
  have hcorr : columnCorrelation (B (0 : Fin 2)) (A (0 : Fin 2)) = 0 := by
    have hBnorm0 : vectorNorm (B (0 : Fin 2)) = 1 := hBnorm (0 : Fin 2)
    have hAnorm0 : vectorNorm (A (0 : Fin 2)) = 1 := hAnorm (0 : Fin 2)
    change vectorCorrelation (B (0 : Fin 2)) (A (0 : Fin 2)) = 0
    rw [vectorCorrelation_eq_inner_div_norm_mul_norm_of_pos
      (x := B (0 : Fin 2)) (y := A (0 : Fin 2))
      (by rw [hBnorm0]; norm_num)
      (by rw [hAnorm0]; norm_num)]
    rw [hBnorm0]
    simp [A, B]
  have hrec : linearRecoveryCondition A B 0 (1 / 10 : ℝ) := by
    intro z hz _
    have hcard : (support z).card = 0 := Nat.eq_zero_of_le_zero hz
    have hsupp : support z = ∅ := Finset.card_eq_zero.mp hcard
    have hzero : z = fun _ => 0 := by
      funext i
      exact not_mem_support_iff.mp (by rw [hsupp]; simp)
    subst z
    simp [SupErrorLt, linearProbe]
  refine ⟨1 / 10, 1, A, B, by norm_num, le_rfl, hrec,
    fun i => (hAnorm i).le, fun i => (hBnorm i).le, ?_⟩
  norm_num [hcorr]

end GKP26LinearRepresentationHypothesis.SourceGeometryCorrelationRecovery

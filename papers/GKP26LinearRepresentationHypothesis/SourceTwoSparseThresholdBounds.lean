import GKP26LinearRepresentationHypothesis.MainTheorems


/-! Pointwise bounds for the two-sparse threshold and activation models. -/

namespace GKP26LinearRepresentationHypothesis

open GKP26LinearRepresentationHypothesis
open AppliedModelingLib.Math.LinearCompressedSensing

/-- Pairwise positive examples constrain every off-diagonal entry. -/
private theorem k2_row_lower {m d : ℕ} {A B : FeatureMatrix m d}
    {threshold : Fin m → ℝ} (hsep : thresholdSeparationCondition A B threshold 2)
    (i j : Fin m) (hij : i ≠ j) :
    threshold i - inner (B i) (A i) < inner (B i) (A j) := by
  have h := threshold_lt_diag_add_row_sum_of_thresholdSeparationCondition hsep i
    (T := {j}) (by simpa using hij) (by simp)
  simp only [Finset.sum_singleton] at h
  linarith

/-- Two negative examples constrain their sum. -/
private theorem k2_row_pair_upper {m d : ℕ} {A B : FeatureMatrix m d}
    {threshold : Fin m → ℝ} (hsep : thresholdSeparationCondition A B threshold 2)
    (i j l : Fin m) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    inner (B i) (A j) + inner (B i) (A l) ≤ threshold i := by
  have h := row_sum_le_threshold_of_thresholdSeparationCondition hsep i
    (T := {j,l}) (by simp [hij,hil]) (by simp [hjl])
  simpa [hjl] using h

/-- Each row has at most one off-diagonal entry above half its threshold. -/
private theorem k2_exception_unique {m d : ℕ} {A B : FeatureMatrix m d}
    {threshold : Fin m → ℝ} (hsep : thresholdSeparationCondition A B threshold 2)
    (i j l : Fin m) (hij : i ≠ j) (hil : i ≠ l)
    (hj : threshold i / 2 < inner (B i) (A j))
    (hl : threshold i / 2 < inner (B i) (A l)) : j = l := by
  by_contra hn
  have h := k2_row_pair_upper hsep i j l hij hil hn
  linarith

/-- Affine row centering places all nonexceptional entries in [-1/3, 1/3]. -/
private theorem k2_centering (t x : ℝ) (ht1 : t < 1)
    (hlow : t - 1 < x) (hhigh : x ≤ t / 2) :
    |(x - (3*t/4 - 1/2)) / (3/2 - 3*t/4)| ≤ 1/3 := by
  have hden : 0 < 3/2 - 3*t/4 := by linarith
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ hden).2
    linarith
  · apply (div_le_iff₀ hden).2
    linarith


private noncomputable def k2_augmented_A {m d : ℕ} (A : FeatureMatrix m d) : FeatureMatrix m (d+1) :=
  fun j => Fin.snoc (A j) 1

private noncomputable def k2_augmented_B {m d : ℕ} (B : FeatureMatrix m d)
    (t : Fin m → ℝ) : FeatureMatrix m (d+1) :=
  fun i => Fin.snoc (fun r => B i r / (3/2 - 3*t i/4))
    (-(3*t i/4 - 1/2) / (3/2 - 3*t i/4))

private theorem k2_augmented_inner {m d : ℕ} (A B : FeatureMatrix m d)
    (t : Fin m → ℝ) (i j : Fin m) :
    inner (k2_augmented_B B t i) (k2_augmented_A A j) =
      (inner (B i) (A j) - (3*t i/4 - 1/2)) / (3/2 - 3*t i/4) := by
  unfold AppliedModelingLib.Math.LinearCompressedSensing.inner k2_augmented_A k2_augmented_B
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  ring

/-- The augmented representation has diagonal one. -/
private theorem k2_augmented_diagonal {m d : ℕ} (A B : FeatureMatrix m d)
    (t : Fin m → ℝ) (hdiag : ∀ i, inner (B i) (A i) = 1)
    (ht : ∀ i, t i < 1) (i : Fin m) :
    inner (k2_augmented_B B t i) (k2_augmented_A A i) = 1 := by
  rw [k2_augmented_inner, hdiag i]
  have hd : 3/2 - 3*t i/4 ≠ 0 := by linarith [ht i]
  apply (div_eq_one_iff_eq hd).2
  ring


/-- A large centered entry is necessarily its row's positive exception. -/
private theorem k2_augmented_large_exception {m d : ℕ} {A B : FeatureMatrix m d}
    {t : Fin m → ℝ} (hsep : thresholdSeparationCondition A B t 2)
    (hdiag : ∀ i, inner (B i) (A i) = 1) (i j : Fin m) (hij : i ≠ j)
    (hlarge : (1/3 : ℝ) < |inner (k2_augmented_B B t i) (k2_augmented_A A j)|) :
    t i / 2 < inner (B i) (A j) := by
  by_contra hn
  have ht : t i < 1 := by
    have h := threshold_lt_diag_of_thresholdSeparates (by norm_num) hsep i
    simpa [hdiag i] using h
  have hl : t i - 1 < inner (B i) (A j) := by
    simpa [hdiag i] using k2_row_lower hsep i j hij
  have hc := k2_centering (t i) (inner (B i) (A j)) ht hl (le_of_not_gt hn)
  rw [← k2_augmented_inner] at hc
  linarith

/-- The transformed matrix has at most one large entry in each row. -/
private theorem k2_augmented_row_card_le_one {m d : ℕ} {A B : FeatureMatrix m d}
    {t : Fin m → ℝ} (hsep : thresholdSeparationCondition A B t 2)
    (hdiag : ∀ i, inner (B i) (A i) = 1) (i : Fin m) :
    (largeOffdiagRowFinset (k2_augmented_A A) (k2_augmented_B B t) (1/3) i).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro j hj l hl
  have hj' := mem_largeOffdiagRowFinset.mp hj
  have hl' := mem_largeOffdiagRowFinset.mp hl
  exact k2_exception_unique hsep i j l hj'.1 hl'.1
    (k2_augmented_large_exception hsep hdiag i j hj'.1 hj'.2)
    (k2_augmented_large_exception hsep hdiag i l hl'.1 hl'.2)

/-- Finite polynomial/Turán obstruction for normalized 2-sparse separation. -/
private theorem k2_finite_obstruction {m d s p : ℕ} {A B : FeatureMatrix m d}
    {t : Fin m → ℝ} (hsep : thresholdSeparationCondition A B t 2)
    (hdiag : ∀ i, inner (B i) (A i) = 1)
    (hs : 1 < s)
    (hsmall : (s : ℝ) * (1/3 : ℝ) ^ (2*p) ≤ 1)
    (hdim : 2 * (Fintype.card (Sym (Sum (Fin (d+1)) (Fin (d+1))) p) : ℝ) < s)
    (havg : (m : ℝ) * 1 < (m : ℝ)^2 / (2 * ((s-1 : ℕ) : ℝ)) - (m : ℝ)/2) :
    False := by
  have ht : ∀ i, t i < 1 := by
    intro i
    have h := threshold_lt_diag_of_thresholdSeparates (by norm_num) hsep i
    simpa [hdiag i] using h
  have hprincipal := every_principalSubmatrix_has_largeOffdiag_of_symmetricPower_obstruction
    (A := k2_augmented_A A) (B := k2_augmented_B B t) (s := s) (power := p)
    (eta := (1/3 : ℝ)) (k2_augmented_diagonal A B t hdiag ht) (by norm_num)
    (by intro u hu; simpa [Fintype.card_coe, hu] using hsmall)
    (by intro u hu; simpa [Fintype.card_coe, hu] using hdim)
  have hgraph := forall_finset_exists_largeOffdiagGraph_adj_of_forall_principalSubmatrix_exists_largeOffdiag hprincipal
  obtain ⟨i, hi⟩ := exists_largeOffdiagRow_card_gt_of_real_card_mul_lt_coarse_turan_of_forall_finset_exists_graph_adj
    (A := k2_augmented_A A) (B := k2_augmented_B B t) (η := (1/3 : ℝ))
    (q := 1) hs hgraph (by simpa using havg)
  exact (not_lt_of_ge (k2_augmented_row_card_le_one hsep hdiag i)) hi


/-- The finite obstruction applies to the original, unnormalized model. -/
private theorem k2_finite_obstruction_original {m d s p : ℕ} {A B : FeatureMatrix m d}
    {t : Fin m → ℝ} (hsep : thresholdSeparationCondition A B t 2)
    (hs : 1 < s)
    (hsmall : (s : ℝ) * (1/3 : ℝ) ^ (2*p) ≤ 1)
    (hdim : 2 * (Fintype.card (Sym (Sum (Fin (d+1)) (Fin (d+1))) p) : ℝ) < s)
    (havg : (m : ℝ) * 1 < (m : ℝ)^2 / (2 * ((s-1 : ℕ) : ℝ)) - (m : ℝ)/2) :
    False := by
  let B' := diagonalNormalizedProbes A B
  let t' := diagonalNormalizedThreshold A B t
  have hsep' : thresholdSeparationCondition A B' t' 2 :=
    thresholdSeparates_diagonalNormalized (by norm_num) hsep
  have hdiag' : ∀ i, inner (B' i) (A i) = 1 := by
    intro i
    apply inner_diagonalNormalizedProbes_self
    exact ne_of_gt (diag_pos_of_thresholdSeparates (by norm_num) hsep i)
  exact k2_finite_obstruction hsep' hdiag' hs hsmall hdim havg


open AppliedModelingLib.Math.RankBounds
open AppliedModelingLib.Math.MatrixRankInequalities

private theorem k2_small_base {d p : ℕ} (hp : 0 < p) (hd : (d : ℝ) ≤ (p : ℝ) / 16) :
    Real.exp 1 * ((2 * d + p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ 27 / 8 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hex : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hexpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hnat : ((2 * d + p - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) + p := by
    exact_mod_cast (Nat.sub_le (2*d+p) 1)
  have hlin : ((2 * d + p - 1 : ℕ) : ℝ) ≤ 9 * (p : ℝ) / 8 := by linarith
  apply (div_le_iff₀ hp').2
  have hprod := mul_le_mul_of_nonneg_left hlin hexpos.le
  nlinarith

private theorem k2_small_hdim {d p q : ℕ} (hp : 6 ≤ p) (hq : 2 ≤ q)
    (hd : (d : ℝ) ≤ (p : ℝ) / 16) :
    2 * (Real.exp 1 * ((2 * d + p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ p <
      (q : ℝ) ^ (2 * p) := by
  have hb := k2_small_base (by omega : 0 < p) hd
  have hbpos : 0 ≤ Real.exp 1 * ((2 * d + p - 1 : ℕ) : ℝ) / (p : ℝ) := by positivity
  have hpw : (Real.exp 1 * ((2 * d + p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ p ≤ (27/8 : ℝ) ^ p :=
    pow_le_pow_left₀ hbpos hb p
  have hratio : (27 / 32 : ℝ) ^ p ≤ (27 / 32 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
  have hsmall : 2 * (27 / 32 : ℝ) ^ p < 1 := by
    have : 2 * (27 / 32 : ℝ) ^ 6 < 1 := by norm_num
    nlinarith
  have hf : 2 * (27 / 8 : ℝ) ^ p < (4 : ℝ) ^ p := by
    have hfour : 0 < (4 : ℝ)^p := by positivity
    have hh := mul_lt_mul_of_pos_right hsmall hfour
    have hre : (27 / 8 : ℝ)^p = (27 / 32 : ℝ)^p * (4 : ℝ)^p := by
      rw [← mul_pow]
      norm_num
    rw [hre]
    nlinarith
  have hq4 : (4 : ℝ) ≤ (q : ℝ)^2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hqpow : (4 : ℝ) ^ p ≤ (q : ℝ) ^ (2 * p) := by
    calc
      (4 : ℝ) ^ p ≤ ((q : ℝ)^2)^p := pow_le_pow_left₀ (by norm_num) hq4 p
      _ = (q : ℝ) ^ (2*p) := by rw [pow_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpw (by norm_num)) (lt_of_lt_of_le hf hqpow)


private theorem k2_power_bound {m d p : ℕ} {A B : FeatureMatrix m d}
    {t : Fin m → ℝ} (hsep : thresholdSeparationCondition A B t 2)
    (hp : 6 ≤ p) (hm : 6 * 4^p ≤ m) :
    (p : ℝ) < 16 * (d+1 : ℕ) := by
  by_contra hnot
  have hd : ((d+1 : ℕ) : ℝ) ≤ (p : ℝ) / 16 := by push_neg at hnot; linarith
  let s := 4^p
  have hs : 1 < s := by
    dsimp [s]
    exact one_lt_pow' (by norm_num) (by omega)
  have hspow : (s : ℝ) ≤ (3 : ℝ) ^ (2*p) := by
    have hpw : (4 : ℝ)^p ≤ (9 : ℝ)^p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
    simpa [s, pow_mul, show (3 : ℝ)^2 = 9 by norm_num] using hpw
  have hsmall : (s : ℝ) * (1/3 : ℝ) ^ (2*p) ≤ 1 := by
    simpa using source_eta_small_of_s_le_q_pow (s := s) (q := 3) (power := p) (by omega) hspow
  have hexp : 2 * (Real.exp 1 * ((2*(d+1)+p-1 : ℕ):ℝ) / (p:ℝ))^p < (s:ℝ) := by
    simpa [s, pow_mul, show (2 : ℝ)^2 = 4 by norm_num] using k2_small_hdim hp (q := 2) (by omega) hd
  have hfact := two_mul_pow_div_factorial_lt_of_two_mul_exp_mul_div_pow_lt (by omega : 0 < p) hexp
  have hchoose := two_mul_choose_sum_fin_lt_of_two_mul_pow_div_factorial_lt (d := d+1) (t := p) hfact
  have hdim : 2 * (Fintype.card (Sym (Sum (Fin (d+1)) (Fin (d+1))) p) : ℝ) < s := by
    simpa [card_sym_sum_fin_eq_choose] using hchoose
  have hsreal : (1 : ℝ) < s := by exact_mod_cast hs
  have hmreal : (6 : ℝ) * s ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hsub : (((s-1 : ℕ) : ℝ)) = (s : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ s)]
  have hden : 0 < 2 * (((s-1 : ℕ) : ℝ)) := by rw [hsub]; linarith
  have havg : (m : ℝ) * 1 < (m : ℝ)^2 / (2 * (((s-1 : ℕ) : ℝ))) - (m : ℝ)/2 := by
    have hprod : (3 * (m : ℝ) / 2) * (2 * (((s-1 : ℕ) : ℝ))) < (m : ℝ)^2 := by
      rw [hsub]
      nlinarith [mul_pos hmpos (show (0:ℝ) < (m:ℝ) - 3*((s:ℝ)-1) by linarith)]
    have := (lt_div_iff₀ hden).2 hprod
    linarith
  exact k2_finite_obstruction_original hsep hs hsmall hdim havg


private theorem k2_dimension_pos {m d : ℕ} {A B : FeatureMatrix m d}
    {t : Fin m → ℝ} (hm : 0 < m)
    (hsep : thresholdSeparationCondition A B t 2) : 0 < d := by
  by_contra hn
  have hd : d = 0 := by omega
  subst d
  have h := diag_pos_of_thresholdSeparates (by norm_num : 1 ≤ 2) hsep (⟨0,hm⟩ : Fin m)
  simp [AppliedModelingLib.Math.LinearCompressedSensing.inner] at h

private theorem k2_pointwise {m d : ℕ} {A B : FeatureMatrix m d}
    {t : Fin m → ℝ} (hm : (2 : ℝ)^2 < m)
    (hsep : thresholdSeparationCondition A B t 2) :
    thresholdActivationLowerSourceLogScale (m,2) ≤ 1536 * d := by
  have hmpos : (0 : ℝ) < m := by nlinarith
  have hmnat : 0 < m := by exact_mod_cast hmpos
  have hd := k2_dimension_pos hmnat hsep
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let s : ℕ := Nat.floor ((m : ℝ) / 6)
  have hfloorup : (m : ℝ) / 6 < (s : ℝ) + 1 := by
    simpa [s] using Nat.lt_floor_add_one ((m : ℝ)/6)
  have hfloorlo : (s : ℝ) ≤ (m : ℝ) / 6 := by
    exact Nat.floor_le (by positivity)
  by_cases hs : 4 ≤ s
  · let p := Nat.floor (Real.log (s : ℝ) / (2 * Real.log (2 : ℝ)))
    have hsreal : (4 : ℝ) ≤ s := by exact_mod_cast hs
    have hsone : (1 : ℝ) ≤ s := by linarith
    have hspos : (0 : ℝ) < s := by linarith
    have hsone_nat : 1 ≤ s := by omega
    have hpow : (4 : ℝ)^p ≤ s := by
      have h := AppliedModelingLib.Math.pow_two_mul_nat_floor_log_div_le (k := 2) (s := s) (by omega) hsone_nat
      simpa [p, pow_mul, show (2:ℝ)^2 = 4 by norm_num] using h
    have hpowernat : 6 * 4^p ≤ m := by
      have hh : (6 : ℝ) * (4 : ℝ)^p ≤ m := by nlinarith
      exact_mod_cast hh
    have hlogflo : Real.log (s : ℝ) / (4 * Real.log (2 : ℝ)) ≤ p := by
      have h := AppliedModelingLib.Math.half_log_div_le_nat_floor_log_div_of_sq_le
        (k := 2) (s := s) (by omega) (by norm_num; exact hs)
      simpa [p] using h
    have hlogbound : Real.log (s : ℝ) / Real.log 2 ≤ 4 * p := by
      have : Real.log (s : ℝ) / Real.log 2 = 4 * (Real.log (s : ℝ) / (4 * Real.log 2)) := by ring
      rw [this]; linarith
    have hcube : 3 * ((s : ℝ) + 1) ≤ (s : ℝ)^3 := by
      nlinarith [sq_nonneg ((s : ℝ)-4), mul_nonneg (show 0 ≤ (s : ℝ)-4 by linarith) (show 0 ≤ (s : ℝ)^2 + 4*(s : ℝ) + 16 by positivity)]
    have hml : (m : ℝ) / 2 ≤ (s : ℝ)^3 := by nlinarith
    have hlog : Real.log ((m : ℝ)/2) ≤ 3 * Real.log (s : ℝ) := by
      have h := Real.log_le_log (by positivity : 0 < (m : ℝ)/2) hml
      simpa [Real.log_pow] using h
    have hratio : Real.log ((m : ℝ)/2) / Real.log 2 ≤ 3 * (Real.log (s : ℝ)/Real.log 2) := by
      have h := div_le_div_of_nonneg_right hlog hlog2.le
      convert h using 1 <;> ring
    have hsource : thresholdActivationLowerSourceLogScale (m,2) ≤ 48 * p := by
      change (2 : ℝ)^2 * (Real.log ((m : ℝ)/2) / Real.log 2) ≤ 48 * p
      nlinarith
    by_cases hp : 6 ≤ p
    · have hpbound := k2_power_bound hsep hp hpowernat
      have hpbound' : (p : ℝ) < 32 * d := by
        norm_num at hpbound
        linarith
      linarith
    · have hp5 : p ≤ 5 := by omega
      have hp5r : (p : ℝ) ≤ 5 := by exact_mod_cast hp5
      linarith
  · have hslt : s < 4 := by omega
    have hsreal : (s : ℝ) ≤ 3 := by exact_mod_cast (show s ≤ 3 by omega)
    have hmle : (m : ℝ) / 2 ≤ (16 : ℝ) := by linarith
    have hlog : Real.log ((m : ℝ)/2) ≤ 4 * Real.log 2 := by
      have h := Real.log_le_log (by positivity : 0 < (m : ℝ)/2) hmle
      have h16 : (16 : ℝ) = 2^4 := by norm_num
      rw [h16, Real.log_pow] at h
      simpa using h
    have hratio : Real.log ((m : ℝ)/2) / Real.log 2 ≤ 4 := by
      rw [div_le_iff₀ hlog2]
      linarith
    change (2 : ℝ)^2 * (Real.log ((m : ℝ)/2) / Real.log 2) ≤ 1536 * d
    nlinarith


/-- Pointwise source scale at k = 2 for the minimum threshold dimension. -/
theorem k2_threshold_dimension_pointwise {m : ℕ} (hm : (2 : ℝ)^2 < m) :
    thresholdActivationLowerSourceLogScale (m,2) ≤
      1536 * (thresholdSeparationDimension m 2 : ℝ) := by
  obtain ⟨A, B, t, hsep⟩ := (thresholdSeparationDimension_spec m 2).1
  exact k2_pointwise hm hsep

/-- Pointwise source scale at k = 2 for the minimum monotone activation dimension. -/
theorem k2_activation_dimension_pointwise {m : ℕ} (hm : (2 : ℝ)^2 < m) :
    thresholdActivationLowerSourceLogScale (m,2) ≤
      1536 * (activationSeparationDimension m 2 : ℝ) := by
  obtain ⟨A, W, bias, sigma, hmono, hact⟩ := (activationSeparationDimension_spec m 2).1
  have hsep := thresholdSeparationCondition_of_monotone_activationSeparationCondition hmono hact
  exact k2_pointwise hm hsep


end GKP26LinearRepresentationHypothesis

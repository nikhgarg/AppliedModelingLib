import GKP26LinearRepresentationHypothesis.MainTheorems
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Pointwise threshold and activation lower bounds on the source scale. -/

open Filter Topology

namespace GKP26LinearRepresentationHypothesis

private theorem concrete_large_k {k : ℕ} (hk : 6 ≤ k) :
    Real.exp 1 ≤ (1 / 8) * ((k - 1 : ℕ) : ℝ) ^ 2 := by
  have hq : (5 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 5 ≤ k - 1 by omega)
  have he := Real.exp_one_lt_three
  nlinarith

private theorem uniform_of_bounds
    (dimension : ℕ × ℕ → ℝ)
    (hdim_nonneg : ∀ p, 0 ≤ dimension p)
    (hlarge : ∀ {m k : ℕ},
      3 ≤ k →
      (((4 * (k - 1) + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2) < (m : ℝ) →
      Real.exp 1 ≤ (1 / 8) * ((k - 1 : ℕ) : ℝ) ^ 2 →
      (1 / (64 * Real.exp 1)) *
          thresholdActivationLowerFloorLogScale (m, k) < dimension (m, k))
    (hsmall : ∀ {m k : ℕ},
      3 ≤ k → (k : ℝ) ^ 2 < (m : ℝ) →
      (k : ℝ) ^ 2 ≤ 42 * dimension (m, k))
    {m k : ℕ} (hk : 6 ≤ k) (hmsq : (k : ℝ) ^ 2 < (m : ℝ)) :
    thresholdActivationLowerSourceLogScale (m, k) ≤
      (512 * Real.exp 1) * dimension (m, k) := by
  let C : ℝ := 512 * Real.exp 1
  change thresholdActivationLowerSourceLogScale (m, k) ≤ C * dimension (m, k)
  have hk_five : 5 ≤ k := by omega
  have hk_three : 3 ≤ k := by omega
  have hq_large := concrete_large_k hk
  by_cases hsize :
      (((4 * (k - 1) + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2) <
        (m : ℝ)
  · have hcorrected : thresholdActivationCorrectedSourceRegime (m, k) :=
      ⟨hk_three, hsize⟩
    have hfour :
        thresholdActivationLowerSourceLogScale (m, k) ≤
          4 * (((k - 1 : ℕ) : ℝ) ^ 2 *
            (Real.log ((m : ℝ) / ((k - 1 : ℕ) : ℝ)) /
              Real.log (((k - 1 : ℕ) : ℝ)))) :=
      thresholdActivationLowerSourceLogScale_le_four_q_source_log_scale
        hk_five hcorrected
    have htwo :
        (((k - 1 : ℕ) : ℝ) ^ 2 *
            (Real.log ((m : ℝ) / ((k - 1 : ℕ) : ℝ)) /
              Real.log (((k - 1 : ℕ) : ℝ)))) ≤
          2 * thresholdActivationLowerFloorLogScale (m, k) :=
      thresholdActivationLowerQSourceLogScale_le_two_floor_logScale
        hk_five hcorrected
    have hsource_floor :
        thresholdActivationLowerSourceLogScale (m, k) ≤
          8 * thresholdActivationLowerFloorLogScale (m, k) := by
      calc
        thresholdActivationLowerSourceLogScale (m, k) ≤
            4 * (((k - 1 : ℕ) : ℝ) ^ 2 *
              (Real.log ((m : ℝ) / ((k - 1 : ℕ) : ℝ)) /
                Real.log (((k - 1 : ℕ) : ℝ)))) := hfour
        _ ≤ 4 * (2 * thresholdActivationLowerFloorLogScale (m, k)) :=
          mul_le_mul_of_nonneg_left htwo (by norm_num)
        _ = 8 * thresholdActivationLowerFloorLogScale (m, k) := by ring
    have hfinite :
        (1 / (64 * Real.exp 1)) *
            thresholdActivationLowerFloorLogScale (m, k) <
          dimension (m, k) :=
      hlarge hk_three hsize hq_large
    have hscale_pos : 0 < 64 * Real.exp 1 := by positivity
    have hfloor_lt :
        thresholdActivationLowerFloorLogScale (m, k) <
          (64 * Real.exp 1) * dimension (m, k) := by
      calc
        thresholdActivationLowerFloorLogScale (m, k) =
            (64 * Real.exp 1) *
              ((1 / (64 * Real.exp 1)) *
                thresholdActivationLowerFloorLogScale (m, k)) := by
                  field_simp [(Real.exp_pos 1).ne']
        _ < (64 * Real.exp 1) * dimension (m, k) :=
          mul_lt_mul_of_pos_left hfinite hscale_pos
    have hsource_lt :
        thresholdActivationLowerSourceLogScale (m, k) <
          C * dimension (m, k) := by
      calc
        thresholdActivationLowerSourceLogScale (m, k) ≤
            8 * thresholdActivationLowerFloorLogScale (m, k) :=
          hsource_floor
        _ < 8 * ((64 * Real.exp 1) * dimension (m, k)) :=
          mul_lt_mul_of_pos_left hfloor_lt (by norm_num)
        _ = C * dimension (m, k) := by
          dsimp [C]
          ring
    exact le_of_lt hsource_lt
  · have hsource_four :
        thresholdActivationLowerSourceLogScale (m, k) ≤
          4 * (k : ℝ) ^ 2 :=
      thresholdActivationLowerSourceLogScale_le_four_k_sq_of_not_corrected
        hk_five ⟨hk_three, hmsq⟩ hsize
    have hk_sq :
        (k : ℝ) ^ 2 ≤ 42 * dimension (m, k) :=
      hsmall hk_three hmsq
    have h168 :
        thresholdActivationLowerSourceLogScale (m, k) ≤
          168 * dimension (m, k) := by
      calc
        thresholdActivationLowerSourceLogScale (m, k) ≤
            4 * (k : ℝ) ^ 2 := hsource_four
        _ ≤ 4 * (42 * dimension (m, k)) :=
          mul_le_mul_of_nonneg_left hk_sq (by norm_num)
        _ = 168 * dimension (m, k) := by ring
    have hexp_one : (1 : ℝ) ≤ Real.exp 1 :=
      Real.one_le_exp (by norm_num)
    have hconst : (168 : ℝ) ≤ C := by
      dsimp [C]
      nlinarith
    exact h168.trans <|
      mul_le_mul_of_nonneg_right hconst (hdim_nonneg (m, k))

private theorem uniform_threshold {m k : ℕ} (hk : 6 ≤ k)
    (hm : (k : ℝ) ^ 2 < (m : ℝ)) :
    thresholdActivationLowerSourceLogScale (m, k) ≤
      (512 * Real.exp 1) * (thresholdSeparationDimension m k : ℝ) := by
  apply uniform_of_bounds (fun p => (thresholdSeparationDimension p.1 p.2 : ℝ))
  · intro p; exact Nat.cast_nonneg _
  · intro m k hk_three hsize hq_large
    simpa [thresholdActivationLowerFloorLogScale, mul_assoc, mul_comm, mul_left_comm] using
      thresholdSeparationDimensionValue_real_gt_log_floor_selector_source_size
        hk_three hsize hq_large (thresholdSeparationDimension_spec m k)
  · intro m k hk_three hmsq
    exact thresholdSeparationDimensionValue_k_sq_le_42_mul
      hk_three hmsq (thresholdSeparationDimension_spec m k)
  · exact hk
  · exact hm

private theorem uniform_activation {m k : ℕ} (hk : 6 ≤ k)
    (hm : (k : ℝ) ^ 2 < (m : ℝ)) :
    thresholdActivationLowerSourceLogScale (m, k) ≤
      (512 * Real.exp 1) * (activationSeparationDimension m k : ℝ) := by
  apply uniform_of_bounds (fun p => (activationSeparationDimension p.1 p.2 : ℝ))
  · intro p; exact Nat.cast_nonneg _
  · intro m k hk_three hsize hq_large
    simpa [thresholdActivationLowerFloorLogScale, mul_assoc, mul_comm, mul_left_comm] using
      activationSeparationDimensionValue_real_gt_log_floor_selector_source_size
        hk_three hsize hq_large (activationSeparationDimension_spec m k)
  · intro m k hk_three hmsq
    exact activationSeparationDimensionValue_k_sq_le_42_mul
      hk_three hmsq (activationSeparationDimension_spec m k)
  · exact hk
  · exact hm

private theorem small_base {d p : ℕ} (hp : 0 < p) (hd : (d : ℝ) ≤ (p : ℝ) / 16) :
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

private theorem small_hdim {d p q : ℕ} (hp : 6 ≤ p) (hq : 2 ≤ q)
    (hd : (d : ℝ) ≤ (p : ℝ) / 16) :
    2 * (Real.exp 1 * ((2 * d + p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ p <
      (q : ℝ) ^ (2 * p) := by
  have hb := small_base (by omega : 0 < p) hd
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


private theorem small_large_power {m d k : ℕ}
    {A B : FeatureMatrix m d} {threshold : Fin m → ℝ}
    (hk : 3 ≤ k)
    (hsize : (((4 * (k - 1) + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)^2) < m)
    (hsep : thresholdSeparationCondition A B threshold k) :
    let q := k - 1
    let s0 := Nat.floor ((m : ℝ) / ((4*q+1 : ℕ) : ℝ))
    let p := Nat.floor (Real.log (s0 : ℝ) / (2 * Real.log (q : ℝ)))
    6 ≤ p → (p : ℝ) < 16 * d := by
  let q : ℕ := k - 1
  let s0 : ℕ := Nat.floor ((m : ℝ) / ((4 * q + 1 : ℕ) : ℝ))
  let p : ℕ := Nat.floor (Real.log (s0 : ℝ) / (2 * Real.log (q : ℝ)))
  let s : ℕ := q ^ (2*p)
  change 6 ≤ p → (p : ℝ) < 16 * d
  intro hp
  by_contra hnot
  have hd : (d : ℝ) ≤ (p : ℝ) / 16 := by push Not at hnot; linarith
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hsel : (q : ℝ)^2 ≤ (s0 : ℝ) := by
    simpa [q, s0] using source_threshold_floor_selector_sq_le (m := m) (k := k) hk hsize
  have hs0 : 1 ≤ s0 := by
    have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have : (1 : ℝ) ≤ s0 := by nlinarith
    exact_mod_cast this
  have hs0pow : q ^ (2*p) ≤ s0 := by
    have h := AppliedModelingLib.Math.pow_two_mul_nat_floor_log_div_le (k := q) (s := s0) (by omega : 1 < q) hs0
    exact_mod_cast (show (q : ℝ)^(2*p) ≤ s0 by simpa [p] using h)
  have hs : 1 < s := by
    have hne : 2*p ≠ 0 := by omega
    simpa [s] using (one_lt_pow' (by omega : 1 < q) hne)
  have hm : 0 < m := by
    have hqpos : (0 : ℝ) < ((k-1:ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k-1)
    have hcoef : (0 : ℝ) < ((4*(k-1)+1:ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4*(k-1)+1)
    have : (0 : ℝ) < m := lt_trans (mul_pos hcoef (sq_pos_of_pos hqpos)) hsize
    exact_mod_cast this
  have hturan : (((4*q+1:ℕ):ℝ) * ((s-1:ℕ):ℝ)) < m := by
    have hsub : (((s-1:ℕ):ℝ)) ≤ ((s0-1:ℕ):ℝ) := by
      exact_mod_cast (Nat.sub_le_sub_right (by simpa [s] using hs0pow) 1)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsub (by positivity))
      (by simpa [q,s0] using source_turan_floor_selector_mul_sub_one_lt (m := m) (q := q) hm)
  have hdim : 2 * (Real.exp 1 * ((2*d+p-1:ℕ):ℝ) / (p:ℝ))^p < (s:ℝ) := by
    simpa [s] using small_hdim hp hq hd
  exact false_of_thresholdSeparationCondition_and_symmetricPower_source_eta_exp_card_of_s_le_q_pow_source_turan
    (A := A) (B := B) (threshold := threshold) (s := s) (k := k) (q := q) (power := p)
    (by omega) hsep (by simp [s]) (by omega) hdim (by omega) (by dsimp [q]; omega) hs hm hturan


private theorem small_qsource_le_three_floor
    {m k : ℕ}
    (hsource : thresholdActivationCorrectedSourceRegime (m, k)) :
    let q : ℕ := k - 1
    (q : ℝ) ^ 2 *
      (Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ)) ≤
        3 * thresholdActivationLowerFloorLogScale (m, k) := by
  rcases hsource with ⟨hk_three, hsize⟩
  let q : ℕ := k - 1
  let s : ℕ := Nat.floor ((m : ℝ) / ((4 * q + 1 : ℕ) : ℝ))
  have hk_four_q : 2 ≤ q := by omega
  have hsq : (q : ℝ) ^ 2 ≤ (s : ℝ) := by
    simpa [q, s] using
      source_threshold_floor_selector_sq_le
        (m := m) (k := k) hk_three hsize
  have hq_real_pos : 0 < (q : ℝ) := by
    exact_mod_cast (by omega : 0 < q)
  have hq_log_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hq_sq_ge_four : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hq_two_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk_four_q
    nlinarith
  have hs_four : (4 : ℝ) ≤ (s : ℝ) := le_trans hq_sq_ge_four hsq
  have hs_one : (1 : ℝ) ≤ (s : ℝ) := by linarith
  have hs_pos : 0 < (s : ℝ) := lt_of_lt_of_le zero_lt_one hs_one
  have hm_pos : 0 < (m : ℝ) := by
    have hcoef_pos :
        0 < ((4 * q + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 4 * q + 1)
    have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hleft_pos :
        0 < (((4 * q + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2) :=
      mul_pos hcoef_pos (pow_pos hq_pos _)
    have hsize' :
        (((4 * q + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2) < (m : ℝ) := by
      simpa [q] using hsize
    exact lt_trans hleft_pos hsize'
  have hden_pos : 0 < (((4 * q + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (by omega : 0 < 4 * q + 1)
  have hcoef_le :
      (((4 * q + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ 5 := by
    rw [div_le_iff₀ hq_real_pos]
    norm_num
    have hq_one_real : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ q)
    nlinarith
  have hfloor_upper :
      (m : ℝ) / (((4 * q + 1 : ℕ) : ℝ)) ≤ (s : ℝ) + 1 := by
    exact le_of_lt (by
      simpa [s] using
        Nat.lt_floor_add_one
          ((m : ℝ) / (((4 * q + 1 : ℕ) : ℝ))))
  have hfloor_arg_nonneg :
      0 ≤ (m : ℝ) / (((4 * q + 1 : ℕ) : ℝ)) :=
    div_nonneg hm_pos.le hden_pos.le
  have hmul_bound :
      (((4 * q + 1 : ℕ) : ℝ) / (q : ℝ)) *
          ((m : ℝ) / (((4 * q + 1 : ℕ) : ℝ))) ≤
        5 * ((s : ℝ) + 1) :=
    mul_le_mul hcoef_le hfloor_upper hfloor_arg_nonneg
      (by norm_num : (0 : ℝ) ≤ 5)
  have hm_div_decomp :
      (m : ℝ) / (q : ℝ) =
        (((4 * q + 1 : ℕ) : ℝ) / (q : ℝ)) *
          ((m : ℝ) / (((4 * q + 1 : ℕ) : ℝ))) := by
    field_simp [hq_real_pos.ne', hden_pos.ne']
  have hm_div_le_ten_s :
      (m : ℝ) / (q : ℝ) ≤ 10 * (s : ℝ) := by
    calc
      (m : ℝ) / (q : ℝ) =
          (((4 * q + 1 : ℕ) : ℝ) / (q : ℝ)) *
            ((m : ℝ) / (((4 * q + 1 : ℕ) : ℝ))) := hm_div_decomp
      _ ≤ 5 * ((s : ℝ) + 1) := hmul_bound
      _ ≤ 10 * (s : ℝ) := by nlinarith [hs_one]
  have hten_s_le_sq : 10 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by
    have hs_sq : (16 : ℝ) ≤ (s : ℝ)^2 := by nlinarith [hs_four]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ s by positivity) (show (0 : ℝ) ≤ (s : ℝ)^2-10 by linarith)]
  have hm_div_le_sq :
      (m : ℝ) / (q : ℝ) ≤ (s : ℝ) ^ 3 :=
    le_trans hm_div_le_ten_s hten_s_le_sq
  have hm_div_pos : 0 < (m : ℝ) / (q : ℝ) :=
    div_pos hm_pos hq_real_pos
  have hlog_le_sq :
      Real.log ((m : ℝ) / (q : ℝ)) ≤ Real.log ((s : ℝ) ^ 3) :=
    Real.log_le_log hm_div_pos hm_div_le_sq
  have hlog_sq :
      Real.log ((s : ℝ) ^ 3) = 3 * Real.log (s : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have hlog_le :
      Real.log ((m : ℝ) / (q : ℝ)) ≤ 3 * Real.log (s : ℝ) := by
    simpa [hlog_sq] using hlog_le_sq
  have hratio_le :
      Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ) ≤
        3 * (Real.log (s : ℝ) / Real.log (q : ℝ)) := by
    calc
      Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ)
          ≤ (3 * Real.log (s : ℝ)) / Real.log (q : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hq_log_pos.le
      _ = 3 * (Real.log (s : ℝ) / Real.log (q : ℝ)) := by ring
  have hscaled :=
    mul_le_mul_of_nonneg_left hratio_le (sq_nonneg (q : ℝ))
  simpa [thresholdActivationLowerFloorLogScale, s, q, mul_assoc, mul_comm,
    mul_left_comm] using hscaled


private theorem small_source_le_four_qsource
    {m k : ℕ}
    (hsource : thresholdActivationCorrectedSourceRegime (m, k)) :
    let q : ℕ := k - 1
    thresholdActivationLowerSourceLogScale (m, k) ≤
      4 * ((q : ℝ) ^ 2 *
        (Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ))) := by
  rcases hsource with ⟨hk_three, hsize⟩
  let q : ℕ := k - 1
  let s0 : ℕ := Nat.floor ((m : ℝ) / ((4 * q + 1 : ℕ) : ℝ))
  have hselector : (q : ℝ) ^ 2 ≤ (s0 : ℝ) := by
    simpa [q, s0] using
      source_threshold_floor_selector_sq_le
        (m := m) (k := k) hk_three hsize
  have hq_one : 1 < q := by omega
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hq_sq_ge_q : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hq_one_real : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ q)
    nlinarith
  have hfloor_le_arg :
      (s0 : ℝ) ≤ (m : ℝ) / ((4 * q + 1 : ℕ) : ℝ) :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg m)
      (by exact_mod_cast (by omega : 0 ≤ 4 * q + 1)))
  have hq_le_div : (q : ℝ) ≤ (m : ℝ) / ((4 * q + 1 : ℕ) : ℝ) :=
    le_trans hq_sq_ge_q (le_trans hselector hfloor_le_arg)
  have hden_pos : 0 < (((4 * q + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (by omega : 0 < 4 * q + 1)
  have hm_lower :=
    (le_div_iff₀ hden_pos).1 hq_le_div
  have hm_pos : 0 < (m : ℝ) := by
    have hleft_pos : 0 < (q : ℝ) * ((4 * q + 1 : ℕ) : ℝ) :=
      mul_pos hq_pos hden_pos
    exact lt_of_lt_of_le hleft_pos hm_lower
  have hk_le_qfactor :
      (k : ℝ) ≤ (q : ℝ) * ((4 * q + 1 : ℕ) : ℝ) := by
    have hk_eq : (k : ℝ) = (q : ℝ) + 1 := by
      simp [q]
      exact_mod_cast (by omega : k = k - 1 + 1)
    have hfactor_ge_two : (2 : ℝ) ≤ ((4 * q + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 4 * q + 1)
    nlinarith
  have hk_le_m : (k : ℝ) ≤ (m : ℝ) := le_trans hk_le_qfactor hm_lower
  have hmk_pos : 0 < (m : ℝ) / (k : ℝ) := div_pos hm_pos hk_pos
  have hmq_pos : 0 < (m : ℝ) / (q : ℝ) := div_pos hm_pos hq_pos
  have hmk_le_hmq : (m : ℝ) / (k : ℝ) ≤ (m : ℝ) / (q : ℝ) := by
    exact div_le_div_of_nonneg_left hm_pos.le hq_pos (by exact_mod_cast (by omega : q ≤ k))
  have hlog_mk_le_mq :
      Real.log ((m : ℝ) / (k : ℝ)) ≤ Real.log ((m : ℝ) / (q : ℝ)) :=
    Real.log_le_log hmk_pos hmk_le_hmq
  have hratio_mq_nonneg :
      0 ≤ Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ) := by
    have hq_le_m : (q : ℝ) ≤ (m : ℝ) := by
      exact le_trans (by exact_mod_cast (by omega : q ≤ k)) hk_le_m
    have hmq_ge_one : (1 : ℝ) ≤ (m : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      simpa using hq_le_m
    exact div_nonneg (Real.log_nonneg hmq_ge_one)
      (Real.log_pos (by exact_mod_cast hq_one)).le
  have hlogq_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq_one)
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogq_le_logk : Real.log (q : ℝ) ≤ Real.log (k : ℝ) := by
    exact Real.log_le_log hq_pos (by exact_mod_cast (by omega : q ≤ k))
  have hratio_le :
      Real.log ((m : ℝ) / (k : ℝ)) / Real.log (k : ℝ) ≤
        Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ) := by
    calc
      Real.log ((m : ℝ) / (k : ℝ)) / Real.log (k : ℝ)
          ≤ Real.log ((m : ℝ) / (q : ℝ)) / Real.log (k : ℝ) :=
            div_le_div_of_nonneg_right hlog_mk_le_mq hlogk_pos.le
      _ ≤ Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ) :=
            div_le_div_of_nonneg_left
              (by
                have hq_le_m : (q : ℝ) ≤ (m : ℝ) := by
                  exact le_trans (by exact_mod_cast (by omega : q ≤ k)) hk_le_m
                have hmq_ge_one : (1 : ℝ) ≤ (m : ℝ) / (q : ℝ) := by
                  rw [le_div_iff₀ hq_pos]
                  simpa using hq_le_m
                exact Real.log_nonneg hmq_ge_one)
              hlogq_pos hlogq_le_logk
  have hk_sq_le : (k : ℝ) ^ 2 ≤ 4 * (q : ℝ) ^ 2 := by
    have hk_eq : (k : ℝ) = (q : ℝ) + 1 := by
      simp [q]
      exact_mod_cast (by omega : k = k - 1 + 1)
    have hq_one_real : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ q)
    nlinarith
  calc
    thresholdActivationLowerSourceLogScale (m, k)
        ≤ (k : ℝ) ^ 2 *
            (Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hratio_le (sq_nonneg (k : ℝ))
    _ ≤ (4 * (q : ℝ) ^ 2) *
            (Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hk_sq_le hratio_mq_nonneg
    _ = 4 * ((q : ℝ) ^ 2 *
            (Real.log ((m : ℝ) / (q : ℝ)) / Real.log (q : ℝ))) := by ring



private theorem small_threshold_large_case {m k d : ℕ} (hk : 3 ≤ k) (hk5 : k ≤ 5)
    (hsize : (((4 * (k - 1) + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)^2) < m)
    (hval : thresholdSeparationDimensionValue m k d) :
    let q := k - 1
    let s0 := Nat.floor ((m : ℝ) / ((4*q+1 : ℕ) : ℝ))
    let p := Nat.floor (Real.log (s0 : ℝ) / (2 * Real.log (q : ℝ)))
    6 ≤ p → thresholdActivationLowerSourceLogScale (m,k) ≤ 12288 * d := by
  let q : ℕ := k - 1
  let s0 : ℕ := Nat.floor ((m : ℝ) / ((4*q+1 : ℕ) : ℝ))
  let p : ℕ := Nat.floor (Real.log (s0 : ℝ) / (2 * Real.log (q : ℝ)))
  change 6 ≤ p → thresholdActivationLowerSourceLogScale (m,k) ≤ 12288 * d
  intro hp
  have hv := hval.1
  rcases hv with ⟨A,B,t,hsep⟩
  have hd : (p : ℝ) < 16 * (d : ℝ) := by
    simpa [q,s0,p] using small_large_power hk hsize hsep hp
  have hsel : (q : ℝ)^2 ≤ (s0 : ℝ) := by
    simpa [q,s0] using source_threshold_floor_selector_sq_le (m := m) (k := k) hk hsize
  have hfloor : Real.log (s0 : ℝ) / (4 * Real.log (q : ℝ)) ≤ p := by
    simpa [p] using AppliedModelingLib.Math.half_log_div_le_nat_floor_log_div_of_sq_le
      (k := q) (s := s0) (by dsimp [q]; omega) hsel
  have hqmax : (q : ℝ)^2 ≤ 16 := by
    have hq : (q : ℝ) ≤ 4 := by exact_mod_cast (show q ≤ 4 by dsimp [q]; omega)
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith
  have hlogp : Real.log (s0 : ℝ) / Real.log (q : ℝ) ≤ 4 * p := by
    calc
      Real.log (s0 : ℝ) / Real.log (q : ℝ) = 4 * (Real.log (s0 : ℝ) / (4 * Real.log (q : ℝ))) := by ring
      _ ≤ 4 * p := by linarith
  have hlognonneg : 0 ≤ Real.log (s0 : ℝ) / Real.log (q : ℝ) := by
    have hq : 1 < q := by dsimp [q]; omega
    have hs : 1 ≤ s0 := by
      have hqr : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by dsimp [q]; omega)
      have : (1 : ℝ) ≤ s0 := by nlinarith
      exact_mod_cast this
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hs)) (Real.log_pos (by exact_mod_cast hq)).le
  have hfloor_bound : thresholdActivationLowerFloorLogScale (m,k) ≤ 64 * p := by
    change (q : ℝ)^2 * (Real.log (s0 : ℝ) / Real.log (q : ℝ)) ≤ 64 * p
    calc
      _ ≤ 16 * (Real.log (s0 : ℝ) / Real.log (q : ℝ)) := mul_le_mul_of_nonneg_right hqmax hlognonneg
      _ ≤ 16 * (4 * p) := mul_le_mul_of_nonneg_left hlogp (by norm_num)
      _ = 64 * p := by ring
  have hsource : thresholdActivationLowerSourceLogScale (m,k) ≤ 12 * thresholdActivationLowerFloorLogScale (m,k) := by
    have a := small_source_le_four_qsource (m := m) (k := k) ⟨hk,hsize⟩
    have b := small_qsource_le_three_floor (m := m) (k := k) ⟨hk,hsize⟩
    change thresholdActivationLowerSourceLogScale (m,k) ≤ 4 * ((q:ℝ)^2 * (Real.log ((m:ℝ)/(q:ℝ))/Real.log (q:ℝ))) at a
    change (q:ℝ)^2 * (Real.log ((m:ℝ)/(q:ℝ))/Real.log (q:ℝ)) ≤ 3 * thresholdActivationLowerFloorLogScale (m,k) at b
    linarith
  linarith

private theorem small_source_of_not_corrected
    {m k : ℕ} (hk_three : 3 ≤ k)
    (hsource : thresholdActivationOriginalSourceRegime (m, k))
    (hnot_corrected :
      ¬ (((4 * (k - 1) + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2) <
          (m : ℝ)) :
    thresholdActivationLowerSourceLogScale (m, k) ≤ 4 * (k : ℝ) ^ 2 := by
  rcases hsource with ⟨_hk_three, hmsq⟩
  let q : ℕ := k - 1
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_log_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hm_pos : 0 < (m : ℝ) :=
    lt_trans (sq_pos_of_pos hk_pos) hmsq
  have hq_le_k : q ≤ k := by dsimp [q]; omega
  have hcoef_le : (4 * q + 1 : ℕ) ≤ 5 * k := by
    dsimp [q]
    omega
  have hq_sq_le : (q : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have hcast : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq_le_k
    exact pow_le_pow_left₀ (Nat.cast_nonneg q) hcast 2
  have hsize_le :
      (m : ℝ) ≤ ((4 * q + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 := by
    simpa [q] using le_of_not_gt hnot_corrected
  have hcoef_real_le :
      (((4 * q + 1 : ℕ) : ℝ)) ≤ 5 * (k : ℝ) := by
    exact_mod_cast hcoef_le
  have hupper : (m : ℝ) ≤ 5 * (k : ℝ) ^ 3 := by
    calc
      (m : ℝ) ≤ ((4 * q + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 := hsize_le
      _ ≤ (5 * (k : ℝ)) * (k : ℝ) ^ 2 :=
        mul_le_mul hcoef_real_le hq_sq_le (sq_nonneg _) (by positivity)
      _ = 5 * (k : ℝ) ^ 3 := by ring
  have hmk_pos : 0 < (m : ℝ) / (k : ℝ) := div_pos hm_pos hk_pos
  have hmk_le : (m : ℝ) / (k : ℝ) ≤ 5 * (k : ℝ) ^ 2 := by
    rw [div_le_iff₀ hk_pos]
    nlinarith
  have hk_sq_ge_five : (5 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk_three_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_three
    nlinarith
  have hfive_ksq_le_kfour :
      5 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
    nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 5)]
  have hmk_le_kfour : (m : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ 4 :=
    hmk_le.trans hfive_ksq_le_kfour
  have hlog_le :
      Real.log ((m : ℝ) / (k : ℝ)) ≤ 4 * Real.log (k : ℝ) := by
    have := Real.log_le_log hmk_pos hmk_le_kfour
    simpa [Real.log_pow] using this
  have hratio_le :
      Real.log ((m : ℝ) / (k : ℝ)) / Real.log (k : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hk_log_pos]
    simpa [mul_comm] using hlog_le
  simpa [thresholdActivationLowerSourceLogScale, mul_comm] using
    (mul_le_mul_of_nonneg_left hratio_le (sq_nonneg (k : ℝ)))



private theorem small_threshold_all {m k d : ℕ} (hk : 3 ≤ k) (hk5 : k ≤ 5)
    (hm : (k : ℝ)^2 < m) (hval : thresholdSeparationDimensionValue m k d) :
    thresholdActivationLowerSourceLogScale (m,k) ≤ 12288 * d := by
  have hkdim := thresholdSeparationDimensionValue_k_sq_le_42_mul hk hm hval
  have hd1 : (1 : ℝ) ≤ d := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hdpos : (0 : ℝ) < d := by nlinarith [sq_pos_of_pos hkpos]
    have : 0 < d := by exact_mod_cast hdpos
    exact_mod_cast this
  by_cases hsize : (((4 * (k - 1) + 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)^2) < m
  · let q : ℕ := k - 1
    let s0 : ℕ := Nat.floor ((m : ℝ) / ((4*q+1 : ℕ) : ℝ))
    let p : ℕ := Nat.floor (Real.log (s0 : ℝ) / (2 * Real.log (q : ℝ)))
    by_cases hp : 6 ≤ p
    · exact small_threshold_large_case hk hk5 hsize hval hp
    · have hq : 2 ≤ q := by dsimp [q]; omega
      have hqmax : (q : ℝ)^2 ≤ 16 := by
        have hqr : (q : ℝ) ≤ 4 := by exact_mod_cast (show q ≤ 4 by dsimp [q]; omega)
        have hq0 : (0 : ℝ) ≤ q := by positivity
        nlinarith
      have hqlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
      have hsel : (q : ℝ)^2 ≤ s0 := by
        simpa [q,s0] using source_threshold_floor_selector_sq_le (m := m) (k := k) hk hsize
      have hs : (1 : ℝ) ≤ s0 := by
        have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
        nlinarith
      have harglt : Real.log (s0 : ℝ) / (2 * Real.log (q : ℝ)) < 6 := by
        have hh := Nat.lt_floor_add_one (Real.log (s0 : ℝ) / (2 * Real.log (q : ℝ)))
        have hp5 : p + 1 ≤ 6 := by omega
        have hp5r : ((p+1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hp5
        exact lt_of_lt_of_le (by simpa [p] using hh) hp5r
      have hlog12 : Real.log (s0 : ℝ) / Real.log (q : ℝ) < 12 := by
        have heq : Real.log (s0 : ℝ) / Real.log (q : ℝ) = 2 * (Real.log (s0 : ℝ) / (2 * Real.log (q : ℝ))) := by ring
        rw [heq]; linarith
      have hlognonneg : 0 ≤ Real.log (s0 : ℝ) / Real.log (q : ℝ) :=
        div_nonneg (Real.log_nonneg hs) hqlog.le
      have hfloor : thresholdActivationLowerFloorLogScale (m,k) ≤ 192 := by
        change (q:ℝ)^2 * (Real.log (s0:ℝ) / Real.log (q:ℝ)) ≤ 192
        have hmul := mul_le_mul hqmax (le_of_lt hlog12) hlognonneg (by norm_num : (0:ℝ) ≤ 16)
        norm_num at hmul ⊢
        exact hmul
      have hsource : thresholdActivationLowerSourceLogScale (m,k) ≤ 12 * thresholdActivationLowerFloorLogScale (m,k) := by
        have a := small_source_le_four_qsource (m := m) (k := k) ⟨hk,hsize⟩
        have b := small_qsource_le_three_floor (m := m) (k := k) ⟨hk,hsize⟩
        change thresholdActivationLowerSourceLogScale (m,k) ≤ 4 * ((q:ℝ)^2 * (Real.log ((m:ℝ)/(q:ℝ))/Real.log (q:ℝ))) at a
        change (q:ℝ)^2 * (Real.log ((m:ℝ)/(q:ℝ))/Real.log (q:ℝ)) ≤ 3 * thresholdActivationLowerFloorLogScale (m,k) at b
        linarith
      linarith
  · have hsource := small_source_of_not_corrected hk ⟨hk,hm⟩ hsize
    linarith

private theorem small_threshold {m k : ℕ} (hk : 3 ≤ k) (hk5 : k ≤ 5)
    (hm : (k : ℝ)^2 < m) :
    thresholdActivationLowerSourceLogScale (m,k) ≤ 12288 * thresholdSeparationDimension m k :=
  small_threshold_all hk hk5 hm (thresholdSeparationDimension_spec m k)

private theorem small_activation {m k : ℕ} (hk : 3 ≤ k) (hk5 : k ≤ 5)
    (hm : (k : ℝ)^2 < m) :
    thresholdActivationLowerSourceLogScale (m,k) ≤ 12288 * activationSeparationDimension m k := by
  have hval := activationSeparationDimension_spec m k
  rcases hval.1 with ⟨A,W,bias,sigma,hmono,hact⟩
  have hsep : thresholdSeparationCondition A W (activationDerivedThresholds A W bias k) k :=
    thresholdSeparationCondition_of_monotone_activationSeparationCondition hmono hact
  have hle : thresholdSeparationDimension m k ≤ activationSeparationDimension m k :=
    (thresholdSeparationDimension_spec m k).2 _ ⟨A,W,_,hsep⟩
  have hler : (thresholdSeparationDimension m k : ℝ) ≤ activationSeparationDimension m k := by exact_mod_cast hle
  exact (small_threshold hk hk5 hm).trans (mul_le_mul_of_nonneg_left hler (by norm_num))

/-- The source scale is bounded for every `k ≥ 3` with `k² < m`. -/
theorem threshold_source_scale_le_of_k_ge_three {m k : ℕ} (hk : 3 ≤ k)
    (hm : (k : ℝ)^2 < (m : ℝ)) :
    thresholdActivationLowerSourceLogScale (m,k) ≤
      12288 * (thresholdSeparationDimension m k : ℝ) := by
  by_cases h : k ≤ 5
  · exact small_threshold hk h hm
  · have hk6 : 6 ≤ k := by omega
    have hh := uniform_threshold hk6 hm
    have hconst : (512 : ℝ) * Real.exp 1 ≤ 12288 := by
      have he := Real.exp_one_lt_three
      linarith
    have hdim : (0 : ℝ) ≤ thresholdSeparationDimension m k := by positivity
    exact hh.trans (mul_le_mul_of_nonneg_right hconst hdim)

/-- The same bound holds for monotone activation and bias separation. -/
theorem activation_source_scale_le_of_k_ge_three {m k : ℕ} (hk : 3 ≤ k)
    (hm : (k : ℝ)^2 < (m : ℝ)) :
    thresholdActivationLowerSourceLogScale (m,k) ≤
      12288 * (activationSeparationDimension m k : ℝ) := by
  by_cases h : k ≤ 5
  · exact small_activation hk h hm
  · have hk6 : 6 ≤ k := by omega
    have hh := uniform_activation hk6 hm
    have hconst : (512 : ℝ) * Real.exp 1 ≤ 12288 := by
      have he := Real.exp_one_lt_three
      linarith
    have hdim : (0 : ℝ) ≤ activationSeparationDimension m k := by positivity
    exact hh.trans (mul_le_mul_of_nonneg_right hconst hdim)

end GKP26LinearRepresentationHypothesis

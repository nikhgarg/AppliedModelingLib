import GKP26LinearRepresentationHypothesis.MainTheorems
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
namespace GKP26LinearRepresentationHypothesis

open GKP26LinearRepresentationHypothesis
open AppliedModelingLib.Math.LinearCompressedSensing

private theorem signed_pair_gap {m d k : ℕ} {epsilon : ℝ}
    {A B : FeatureMatrix m d} (hk : 2 ≤ k)
    (hrec : linearRecoveryCondition A B k epsilon)
    {i j : Fin m} (hij : i ≠ j) :
    1 - epsilon < inner (B i) (A i) - inner (B i) (A j) := by
  classical
  let x : FeatureVector m := finsetIndicator {i}
  let y : FeatureVector m := finsetIndicator {j}
  let z : FeatureVector m := fun t => x t - y t
  have hx : KSparse 1 x := kSparse_finsetIndicator_of_card_le (by simp)
  have hy : KSparse 1 y := kSparse_finsetIndicator_of_card_le (by simp)
  have hz : kSparse k z := (kSparse_sub_of_kSparse hx hy).trans (by omega)
  have hb : inUnitBox z := by
    intro t
    by_cases hti : t = i <;> by_cases htj : t = j <;>
      simp [z,x,y, finsetIndicator, hti,htj,hij,Ne.symm hij]
  have hval := hrec z hz hb i
  have hzi : z i = 1 := by simp [z,x,y,finsetIndicator,hij]
  have hp : linearProbe A B z i = inner (B i) (A i) - inner (B i) (A j) := by
    simp [z,x,y,linearProbe,finsetIndicator, sub_mul, Finset.sum_sub_distrib]
  rw [hp,hzi] at hval
  have := (abs_lt.mp hval).1
  linarith



open Metric Set Module MeasureTheory Filter Fin
open scoped ENNReal Topology Function

private theorem general_finite_packing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset E) {R delta : ℝ} (hR : 0 ≤ R) (hd : 0 < delta)
    (hs : ∀ c ∈ s, ‖c‖ ≤ R)
    (hsep : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → delta ≤ ‖c-d‖) :
    (s.card : ℝ) ≤ ((R + delta/2) / (delta/2)) ^ finrank ℝ E := by
  classical
  borelize E
  let μ : Measure E := Measure.addHaar
  let r : ℝ := delta / 2
  let rho : ℝ := R + r
  have hr : 0 < r := by dsimp [r]; linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  set U := ⋃ c ∈ s, ball (c : E) r with hU
  have hdis : Set.Pairwise (s : Set E) (Disjoint on fun c => ball (c : E) r) := by
    rintro c hc d hd' hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have h := hsep c hc d hd' hcd
    dsimp [r]
    linarith
  have hsub : U ⊆ ball (0 : E) rho := by
    refine iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    calc
      r + dist x 0 ≤ r + R := by rw [dist_zero_right]; exact add_le_add le_rfl (hs x hx)
      _ = rho := by dsimp [rho]; ring
  have hi :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) ≤
        ENNReal.ofReal (rho ^ finrank ℝ E) * μ (ball 0 1) := by
    calc
      (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) = μ U := by
        rw [hU, measure_biUnion_finset hdis fun c _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ hr]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) rho) := measure_mono hsub
      _ = ENNReal.ofReal (rho ^ finrank ℝ E) * μ (ball 0 1) := by
        simp only [μ.addHaar_ball_of_pos _ hrho]
  have hj : (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ finrank ℝ E) ≤ ENNReal.ofReal (rho ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 hi
  have hk : (s.card : ℝ) ≤ (rho / r) ^ finrank ℝ E := by
    have h := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hrho.le _) hj
    have hp : (0 : ℝ) < r ^ finrank ℝ E := pow_pos hr _
    have hreal : (s.card : ℝ) * r ^ finrank ℝ E ≤ rho ^ finrank ℝ E := by
      simpa [ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using h
    rw [div_pow, le_div_iff₀ hp]
    exact hreal
  simpa [rho,r] using hk

private theorem compressed_sensing_packing {m d k : ℕ} {epsilon : ℝ}
    {A B : FeatureMatrix m d} (hk : 2 ≤ k) (he : 0 < epsilon) (he1 : epsilon < 1)
    (hrec : linearRecoveryCondition A B k epsilon) :
    (m : ℝ) ≤ ((1 + epsilon + (1-epsilon)/2) / ((1-epsilon)/2)) ^ d := by
  classical
  let F : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' (fun i r => B i r)
  let V := LinearMap.range F
  let col : Fin m → V := fun j => ⟨F (A j), ⟨A j, rfl⟩⟩
  have hcol : ∀ i j, (col j : (Fin m → ℝ)) i = inner (B i) (A j) := by
    intro i j
    simp [col, F, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      AppliedModelingLib.Math.LinearCompressedSensing.inner]
  have hsep : ∀ i j, i ≠ j → 1-epsilon ≤ ‖col i - col j‖ := by
    intro i j hij
    have hgap := signed_pair_gap hk hrec hij
    have hi := norm_le_pi_norm ((col i - col j : V) : Fin m → ℝ) i
    have hcoord : ((col i - col j : V) : Fin m → ℝ) i = inner (B i) (A i) - inner (B i) (A j) := by
      simp only [Submodule.coe_sub, Pi.sub_apply, hcol]
    rw [hcoord, Real.norm_eq_abs] at hi
    have ha : inner (B i) (A i) - inner (B i) (A j) ≤ |inner (B i) (A i) - inner (B i) (A j)| := le_abs_self _
    calc
      1-epsilon ≤ inner (B i) (A i) - inner (B i) (A j) := le_of_lt hgap
      _ ≤ |inner (B i) (A i) - inner (B i) (A j)| := ha
      _ ≤ ‖col i - col j‖ := by simpa using hi
  have hinj : Function.Injective col := by
    intro i j hij
    by_contra hne
    have h := hsep i j hne
    rw [hij, sub_self, norm_zero] at h
    linarith
  have hbound : ∀ j, ‖col j‖ ≤ 1+epsilon := by
    intro j
    change ‖(col j : Fin m → ℝ)‖ ≤ 1+epsilon
    apply (pi_norm_le_iff_of_nonneg (by linarith : (0:ℝ) ≤ 1+epsilon)).2
    intro i
    rw [hcol, Real.norm_eq_abs]
    by_cases hij : i = j
    · subst j
      have hh := diagonal_abs_sub_one_lt_of_linearRecoveryCondition (by omega : 1 ≤ k) hrec i
      have hright := (abs_lt.mp hh).2
      have hleft := (abs_lt.mp hh).1
      rw [abs_le]
      constructor <;> linarith
    · have hh := offdiag_abs_lt_of_linearRecoveryCondition (by omega : 1 ≤ k) hrec hij
      linarith
  have hrank : finrank ℝ V ≤ d := by
    have h := LinearMap.finrank_range_le F
    simpa [V, Module.finrank_pi] using h
  let s : Finset V := Finset.univ.image col
  have hs_card : s.card = m := by simpa [s] using Finset.card_image_of_injective Finset.univ hinj
  have hs_bound : ∀ c ∈ s, ‖c‖ ≤ 1+epsilon := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact hbound j
  have hs_sep : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 1-epsilon ≤ ‖c-d‖ := by
    intro c hc d hd hcd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact hsep i j (by intro h; subst j; contradiction)
  have hp := general_finite_packing s (by linarith : (0:ℝ) ≤ 1+epsilon)
    (by linarith : (0:ℝ) < 1-epsilon) hs_bound hs_sep
  rw [hs_card] at hp
  have hbase : (1:ℝ) ≤ (1 + epsilon + (1-epsilon)/2) / ((1-epsilon)/2) := by
    rw [le_div_iff₀ (by linarith : 0 < (1-epsilon)/2)]
    linarith
  exact hp.trans (pow_le_pow_right₀ hbase hrank)

private noncomputable def packingBase (epsilon : ℝ) : ℝ :=
  (1 + epsilon + (1-epsilon)/2) / ((1-epsilon)/2)

private theorem packingBase_gt_one {epsilon : ℝ} (he : 0 < epsilon) (he1 : epsilon < 1) :
    1 < packingBase epsilon := by
  dsimp [packingBase]
  rw [lt_div_iff₀ (by linarith : (0:ℝ) < (1-epsilon)/2)]
  linarith

private theorem compressed_sensing_log_bound {m d k : ℕ} {epsilon : ℝ}
    {A B : FeatureMatrix m d} (hk : 2 ≤ k) (he : 0 < epsilon) (he1 : epsilon < 1)
    (hm : 1 ≤ m) (hrec : linearRecoveryCondition A B k epsilon) :
    Real.log (m : ℝ) ≤ (d : ℝ) * Real.log (packingBase epsilon) := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 1 < packingBase epsilon := packingBase_gt_one he he1
  have hp : (m : ℝ) ≤ (packingBase epsilon)^d := by
    simpa [packingBase] using compressed_sensing_packing hk he he1 hrec
  have hh := Real.log_le_log hmpos hp
  simpa [Real.log_pow, mul_comm] using hh

private theorem compressed_sensing_bounded_k_source {m d k K : ℕ} {epsilon : ℝ}
    {A B : FeatureMatrix m d} (hk : 2 ≤ k) (hkK : k ≤ K)
    (he : 0 < epsilon) (he1 : epsilon < 1)
    (hm : 1 ≤ m) (hrec : linearRecoveryCondition A B k epsilon) :
    linearCompressedSensingLowerSourceLogScale (m,k) ≤
      ((K : ℝ)^2 / Real.log 2 * Real.log (packingBase epsilon)) * d := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmone : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkone : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hK : (k:ℝ) ≤ K := by exact_mod_cast hkK
  have hk_sq : (k:ℝ)^2 ≤ (K:ℝ)^2 := by nlinarith [sq_nonneg ((K:ℝ)-(k:ℝ))]
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlogk : Real.log (2:ℝ) ≤ Real.log (k:ℝ) := Real.log_le_log (by norm_num) hk2
  have hlogm : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg hmone
  have hdiv : (m:ℝ)/(k:ℝ) ≤ m := by
    rw [div_le_iff₀ hkpos]
    nlinarith
  have hlogdiv : Real.log ((m:ℝ)/(k:ℝ)) ≤ Real.log (m:ℝ) :=
    Real.log_le_log (div_pos hmpos hkpos) hdiv
  have hratio : Real.log ((m:ℝ)/(k:ℝ)) / Real.log (k:ℝ) ≤
      Real.log (m:ℝ) / Real.log 2 := by
    calc
      _ ≤ Real.log (m:ℝ) / Real.log (k:ℝ) :=
        div_le_div_of_nonneg_right hlogdiv (le_trans hlog2.le hlogk)
      _ ≤ Real.log (m:ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_left hlogm hlog2 hlogk
  have hratio0 : 0 ≤ Real.log (m:ℝ) / Real.log 2 := div_nonneg hlogm hlog2.le
  have hscale : linearCompressedSensingLowerSourceLogScale (m,k) ≤
      (K:ℝ)^2 * (Real.log (m:ℝ) / Real.log 2) := by
    change (k:ℝ)^2 * (Real.log ((m:ℝ)/(k:ℝ)) / Real.log (k:ℝ)) ≤ _
    exact (mul_le_mul_of_nonneg_left hratio (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hk_sq hratio0)
  have hlog := compressed_sensing_log_bound hk he he1 hm hrec
  have hdivlog := div_le_div_of_nonneg_right hlog hlog2.le
  calc
    _ ≤ (K:ℝ)^2 * (Real.log (m:ℝ) / Real.log 2) := hscale
    _ ≤ (K:ℝ)^2 * (((d:ℝ) * Real.log (packingBase epsilon)) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hdivlog (sq_nonneg _)
    _ = ((K:ℝ)^2 / Real.log 2 * Real.log (packingBase epsilon)) * d := by ring

private theorem compressed_sensing_bounded_k_dimension {m k K : ℕ} {epsilon : ℝ}
    (hk : 2 ≤ k) (hkK : k ≤ K) (he : 0 < epsilon) (he1 : epsilon < 1)
    (hregime : 5 * (k : ℝ)^3 < epsilon^2 * (m : ℝ)) :
    linearCompressedSensingLowerSourceLogScale (m,k) ≤
      ((K : ℝ)^2 / Real.log 2 * Real.log (packingBase epsilon)) *
        (linearCompressedSensingDimension m k epsilon : ℝ) := by
  have hm : 1 ≤ m := by
    by_contra hnot
    have hmzero : m = 0 := by omega
    subst m
    have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hpositive : (0:ℝ) < 5*(k:ℝ)^3 := by positivity
    norm_num at hregime
    linarith
  have hval := linearCompressedSensingDimension_spec m k he
  rcases hval.1 with ⟨A,B,hrec⟩
  exact compressed_sensing_bounded_k_source hk hkK he he1 hm hrec


open GKP26LinearRepresentationHypothesis

private noncomputable def gkpRatio (ε : ℝ) : ℝ := (1 - ε) / (1 + ε)
private noncomputable def gkpK (ε : ℝ) : ℕ := max 4 (Nat.ceil (8 / gkpRatio ε))

private theorem gkpRatio_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : 0 < gkpRatio ε := by
  unfold gkpRatio
  apply div_pos <;> linarith

private theorem gkpK_side {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk : gkpK ε ≤ k) :
    4 ≤ k ∧ Real.exp 1 ≤ (1 / 8) * (gkpRatio ε) ^ 2 * (k : ℝ) ^ 2 := by
  have hb : 0 < gkpRatio ε := gkpRatio_pos hε hε1
  have hk4 : 4 ≤ k := (le_max_left 4 _).trans hk
  have hkceil : Nat.ceil (8 / gkpRatio ε) ≤ k := (le_max_right 4 _).trans hk
  have hkreal : (Nat.ceil (8 / gkpRatio ε) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkceil
  have hdiv : 8 / gkpRatio ε ≤ (k : ℝ) := (Nat.le_ceil _).trans hkreal
  have hprod : 8 ≤ (gkpRatio ε) * (k : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hb).mp hdiv
  have hsq : 64 ≤ (gkpRatio ε) ^ 2 * (k : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (gkpRatio ε * (k : ℝ) - 8)]
  have he := Real.exp_one_lt_three
  constructor
  · exact hk4
  · nlinarith

private theorem gkp_pointwise {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m k : ℕ} (hk : gkpK ε ≤ k)
    (hregime : 5 * (k : ℝ) ^ 3 < ε ^ 2 * (m : ℝ)) :
    linearCompressedSensingLowerSourceLogScale (m, k) ≤
      (128 * Real.exp 1 / (gkpRatio ε) ^ 2) *
        (linearCompressedSensingDimension m k ε : ℝ) := by
  have hb : 0 < gkpRatio ε := gkpRatio_pos hε hε1
  have hc : 0 < (gkpRatio ε) ^ 2 / (64 * Real.exp 1) := by positivity
  have hC : 0 < 128 * Real.exp 1 / (gkpRatio ε) ^ 2 := by positivity
  obtain ⟨hk4, hklarge⟩ := gkpK_side hε hε1 hk
  have hk2 : 2 ≤ k := by omega
  have hsource : linearCompressedSensingLowerSourceRegime ε (m, k) :=
    ⟨hk2, le_of_lt hε, hε1, hregime⟩
  have hscale := linearCompressedSensingLowerSourceLogScale_le_two_floor_logScale hk4 hsource
  have hfinite :
      ((gkpRatio ε) ^ 2 / (64 * Real.exp 1)) *
        linearCompressedSensingLowerFloorLogScale (m, k) <
          (linearCompressedSensingDimension m k ε : ℝ) := by
    simpa [gkpRatio, linearCompressedSensingLowerFloorLogScale, mul_assoc] using
      linearCompressedSensingDimensionValue_real_gt_log_floor_selector_source_regime
        hk2 (le_of_lt hε) hε1 hregime (by simpa [gkpRatio] using hklarge)
        (linearCompressedSensingDimension_spec m k hε)
  have hid : (128 * Real.exp 1 / (gkpRatio ε) ^ 2) *
      ((gkpRatio ε) ^ 2 / (64 * Real.exp 1)) = 2 := by
    field_simp [(ne_of_gt hb), (Real.exp_pos 1).ne']
    ring
  calc
    linearCompressedSensingLowerSourceLogScale (m, k) ≤
        2 * linearCompressedSensingLowerFloorLogScale (m, k) := hscale
    _ = (128 * Real.exp 1 / (gkpRatio ε) ^ 2) *
          (((gkpRatio ε) ^ 2 / (64 * Real.exp 1)) *
            linearCompressedSensingLowerFloorLogScale (m, k)) := by rw [← mul_assoc, hid]
    _ ≤ (128 * Real.exp 1 / (gkpRatio ε) ^ 2) *
        (linearCompressedSensingDimension m k ε : ℝ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hfinite) hC.le


private theorem gkp_pointwise_all_k {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m k : ℕ} (hk : 2 ≤ k)
    (hregime : 5 * (k : ℝ) ^ 3 < ε ^ 2 * (m : ℝ)) :
    linearCompressedSensingLowerSourceLogScale (m,k) ≤
      (max ((gkpK ε : ℝ)^2 / Real.log 2 * Real.log (packingBase ε))
        (128 * Real.exp 1 / (gkpRatio ε)^2)) *
          (linearCompressedSensingDimension m k ε : ℝ) := by
  by_cases hl : gkpK ε ≤ k
  · exact (gkp_pointwise hε hε1 hl hregime).trans <|
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  · have hks : k ≤ gkpK ε := by omega
    exact (compressed_sensing_bounded_k_dimension hk hks hε hε1 hregime).trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)

/-- The source lower-bound scale is bounded pointwise with a constant depending
only on `epsilon`, for every `k ≥ 2` in the printed size regime. -/
theorem linearCompressedSensing_source_scale_le_all_k {epsilon : ℝ}
    (he : 0 < epsilon) (he1 : epsilon < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m k : ℕ, 2 ≤ k →
      5 * (k : ℝ)^3 < epsilon^2 * (m : ℝ) →
      linearCompressedSensingLowerSourceLogScale (m,k) ≤
        C * (linearCompressedSensingDimension m k epsilon : ℝ) := by
  let C : ℝ := max (((gkpK epsilon : ℝ)^2 / Real.log 2) * Real.log (packingBase epsilon))
    (128 * Real.exp 1 / (gkpRatio epsilon)^2)
  refine ⟨C, ?_, ?_⟩
  · have hratio : 0 < gkpRatio epsilon := gkpRatio_pos he he1
    have hlarge : 0 < 128 * Real.exp 1 / (gkpRatio epsilon)^2 := by positivity
    exact lt_of_lt_of_le hlarge (le_max_right _ _)
  · intro m k hk hregime
    exact gkp_pointwise_all_k he he1 hk hregime

end GKP26LinearRepresentationHypothesis

import GJ19OptimalBinaryRatingSystems.SourceComplementRates

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open AppliedModelingLib AppliedModelingLib.Probability Filter Topology
open scoped BigOperators

/-- A uniform positive lower sampling rate makes all floor counts exceed any
fixed threshold at the same sufficiently large horizon. -/
theorem eventually_floor_mul_ge_of_uniform_lower
    {α : Type*} (r : α → ℝ) {s : Set α} {c : ℝ}
    (hc : 0 < c) (hlower : ∀ x ∈ s, c ≤ r x) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ s, N ≤ Nat.floor ((n : ℝ) * r x) := by
  have H := (AppliedModelingLib.Math.tendsto_nat_floor_mul_const_atTop hc).eventually
    (eventually_ge_atTop N)
  filter_upwards [H] with n hn x hx
  exact hn.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (hlower x hx) (Nat.cast_nonneg n)))

/-- A scalar exact rate remains uniform after floor-count sampling over
`[c,1]`. The scalar error is evaluated at counts at least `floor(n c)`, and
the normalized floor count differs from its sampling rate by less than `1/n`. -/
def uniformNormalizedLogRateCertificateOn_floor_sampling
    {α : Type*} {q : ℕ → ℝ} {R : ℝ}
    (C : ExponentialRateCertificate q R)
    (r : α → ℝ) {s : Set α} {c : ℝ}
    (hc : 0 < c) (hr : ∀ x ∈ s, c ≤ r x ∧ r x ≤ 1) :
    UniformNormalizedLogRateCertificateOn
      (fun n x => q (Nat.floor ((n : ℝ) * r x))) (fun x => r x * R) s := by
  have hlow : ∀ x ∈ s, c ≤ r x := fun x hx => (hr x hx).1
  refine ⟨?_, ?_⟩
  · rcases eventually_atTop.1 C.eventually_pos with ⟨N, hN⟩
    filter_upwards [eventually_floor_mul_ge_of_uniform_lower r hc hlow N]
      with n hn x hx
    exact hN _ (hn x hx)
  · intro ε hε
    have hεhalf : 0 < ε / 2 := by linarith
    have hscalar : ∀ᶠ m in atTop, |logDecay q m - R| ≤ ε / 2 := by
      rcases (Metric.tendsto_atTop.1 C.has_rate) (ε / 2) hεhalf with ⟨N, hN⟩
      exact eventually_atTop.2 ⟨N, fun m hm =>
        (by simpa [Real.dist_eq] using (hN m hm).le)⟩
    rcases eventually_atTop.1 hscalar with ⟨N, hN⟩
    have hsmall : ∀ᶠ n : ℕ in atTop, (|R| + 1) / (n : ℝ) < ε / 2 :=
      (tendsto_const_div_atTop_nhds_zero_nat (|R| + 1)).eventually
        (eventually_lt_nhds hεhalf)
    filter_upwards [eventually_floor_mul_ge_of_uniform_lower r hc hlow (max N 1),
      hsmall, eventually_gt_atTop 0] with n hn hsmalln hnpos x hx
    let m := Nat.floor ((n : ℝ) * r x)
    have hmN : N ≤ m := (le_max_left N 1).trans (hn x hx)
    have hmpos : 0 < m := (le_max_right N 1).trans (hn x hx)
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have hmreal : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hmpos
    have hr0 : 0 ≤ r x := (hc.trans_le (hr x hx).1).le
    have hcoeff0 : 0 ≤ (m : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg m) hnreal.le
    have hcoeff1 : (m : ℝ) / (n : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hnreal).2
      exact (Nat.floor_le (mul_nonneg hnreal.le hr0)).trans
        (by simpa using mul_le_mul_of_nonneg_left (hr x hx).2 hnreal.le)
    have hfloor := AppliedModelingLib.Math.nat_floor_mul_div_sub_abs_lt_inv hnpos hr0
    have heq : normalizedLogKernelRate
        (fun n x => q (Nat.floor ((n : ℝ) * r x))) n x =
          ((m : ℝ) / (n : ℝ)) * logDecay q m := by
      rw [normalizedLogKernelRate_eq_logDecay_at_of_ne (Nat.ne_of_gt hnpos)]
      unfold logDecay
      dsimp only
      change -((n : ℝ)⁻¹) * Real.log (q m) = _
      field_simp [hmreal, hnreal.ne']
    rw [heq]
    have halgebra : ((m : ℝ) / (n : ℝ)) * logDecay q m - r x * R =
        ((m : ℝ) / (n : ℝ)) * (logDecay q m - R) +
          ((m : ℝ) / (n : ℝ) - r x) * R := by ring
    rw [halgebra]
    have hfirst : |((m : ℝ) / (n : ℝ)) * (logDecay q m - R)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg hcoeff0]
      exact (mul_le_mul_of_nonneg_left (hN m hmN) hcoeff0).trans
        (by nlinarith)
    have hsecond : |((m : ℝ) / (n : ℝ) - r x) * R| ≤ ε / 2 := by
      rw [abs_mul]
      have H : |(m : ℝ) / (n : ℝ) - r x| ≤ 1 / (n : ℝ) := hfloor.le
      calc
        |(m : ℝ) / (n : ℝ) - r x| * |R| ≤ (1 / (n : ℝ)) * |R| :=
          mul_le_mul_of_nonneg_right H (abs_nonneg R)
        _ ≤ (|R| + 1) / (n : ℝ) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          nlinarith [inv_pos.mpr hnreal]
        _ ≤ ε / 2 := hsmalln.le
    exact (abs_add_le _ _).trans (by linarith)

/-- Uniform normalized-log certificates are invariant under equality that
holds simultaneously for every parameter at all sufficiently large horizons. -/
def uniformNormalizedLogRateCertificateOn_congr
    {α : Type*} {F G : ℕ → α → ℝ} {rate : α → ℝ} {s : Set α}
    (C : UniformNormalizedLogRateCertificateOn F rate s)
    (heq : ∀ᶠ n in atTop, ∀ x ∈ s, F n x = G n x) :
    UniformNormalizedLogRateCertificateOn G rate s := by
  refine ⟨?_, ?_⟩
  · filter_upwards [C.eventually_pos, heq] with n hn hEq x hx
    rw [← hEq x hx]
    exact hn x hx
  · intro ε hε
    filter_upwards [C.uniform ε hε, heq] with n hn hEq x hx
    simpa only [normalizedLogKernelRate, hEq x hx] using hn x hx

/-- Sampling-rate parameters are independent of the seller's binary label. -/
def compactSamplingSuccessProb (pHi pLo : ℝ) (seller : (ℝ × ℝ) × Bool) : ℝ :=
  if seller.2 then pHi else pLo

/-- The high and low labels select the two coordinates of a sampling-rate pair. -/
def compactSamplingPairRate (seller : (ℝ × ℝ) × Bool) : ℝ :=
  if seller.2 then seller.1.1 else seller.1.2

/-- The compact parameter domain allows both sampling rates to vary separately. -/
def compactSamplingRateBox (c : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc c 1 ×ˢ Set.Icc c 1

/-- Fixed Bernoulli laws with a parameterized pair of selected sampling rates. -/
def compactSamplingBinaryModel (pHi pLo : ℝ)
    (hHi0 : 0 ≤ pHi) (hHi1 : pHi ≤ 1) (hLo0 : 0 ≤ pLo) (hLo1 : pLo ≤ 1) :
    FiniteRatingLDPModel ((ℝ × ℝ) × Bool) Bool :=
  binaryRatingModel (compactSamplingSuccessProb pHi pLo)
    (fun θ => by cases h : θ.2 <;> simp [compactSamplingSuccessProb, h, hHi0, hLo0])
    (fun θ => by cases h : θ.2 <;> simp [compactSamplingSuccessProb, h, hHi1, hLo1])

/-- Actual floor-count nonpositive sample-average gap for a rate pair. -/
def compactSamplingLeftTail (pHi pLo : ℝ)
    (hHi0 : 0 ≤ pHi) (hHi1 : pHi ≤ 1) (hLo0 : 0 ≤ pLo) (hLo1 : pLo ≤ 1)
    (n : ℕ) (r : ℝ × ℝ) : ℝ :=
  twoSampleFloorScoreGapLeftTailProb
    (compactSamplingBinaryModel pHi pLo hHi0 hHi1 hLo0 hLo1)
    compactSamplingPairRate (r, true) (r, false) n

/-- Actual floor-count signed-comparison complement error for a rate pair. -/
def compactSamplingComplementError (pHi pLo : ℝ)
    (hHi0 : 0 ≤ pHi) (hHi1 : pHi ≤ 1) (hLo0 : 0 ≤ pLo) (hLo1 : pLo ≤ 1)
    (n : ℕ) (r : ℝ × ℝ) : ℝ :=
  twoSampleFloorPkComplementErrorProb
    (compactSamplingBinaryModel pHi pLo hHi0 hHi1 hLo0 hLo1)
    compactSamplingPairRate (r, true) (r, false) n

/-- A uniform left-tail rate gives the same uniform rate for `1 - P_k` by
the native factor-two sandwich, without any regularity of the matching function. -/
def compactSamplingComplement_uniform_of_leftTail
    {pHi pLo c : ℝ}
    (hHi0 : 0 ≤ pHi) (hHi1 : pHi ≤ 1) (hLo0 : 0 ≤ pLo) (hLo1 : pLo ≤ 1)
    (C : UniformNormalizedLogRateCertificateOn
      (compactSamplingLeftTail pHi pLo hHi0 hHi1 hLo0 hLo1)
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 pHi pLo)
      (compactSamplingRateBox c)) :
    UniformNormalizedLogRateCertificateOn
      (compactSamplingComplementError pHi pLo hHi0 hHi1 hLo0 hLo1)
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 pHi pLo)
      (compactSamplingRateBox c) :=
  (twoSampleFloorPkComplementError_uniformExponentialRateCertificateOn_of_leftTail
    (compactSamplingBinaryModel pHi pLo hHi0 hHi1 hLo0 hLo1)
    compactSamplingPairRate (fun r => (r, true)) (fun r => (r, false))
    C.toUniformExponentialRateCertificateOn).toUniformNormalizedLogRateCertificateOn

/-- The closed weighted rate at a degenerate low law is the high all-failure rate. -/
theorem weightedBernoulliClosedThresholdRate_low_zero
    {gHi gLo pHi : ℝ} (hgHi : 0 < gHi) (hgLo : 0 < gLo) (hHi1 : pHi < 1) :
    weightedBernoulliClosedThresholdRate gHi gLo pHi 0 = gHi * (-Real.log (1 - pHi)) := by
  have hG : 0 < gHi + gLo := add_pos hgHi hgLo
  have hexp : gLo / (gHi + gLo) ≠ 0 := (div_pos hgLo hG).ne'
  simp only [weightedBernoulliClosedThresholdRate, weightedBernoulliClosedRateBase,
    weightedBernoulliFailureBase, weightedBernoulliSuccessBase, sub_zero,
    Real.one_rpow, one_mul, Real.zero_rpow hexp, zero_mul, add_zero]
  rw [Real.log_rpow (sub_pos.mpr hHi1)]
  field_simp [hG.ne']

/-- The closed weighted rate at a degenerate high law is the low all-success rate. -/
theorem weightedBernoulliClosedThresholdRate_high_one
    {gHi gLo pLo : ℝ} (hgHi : 0 < gHi) (hgLo : 0 < gLo) (hLo0 : 0 < pLo) :
    weightedBernoulliClosedThresholdRate gHi gLo 1 pLo = gLo * (-Real.log pLo) := by
  have hG : 0 < gHi + gLo := add_pos hgHi hgLo
  have hexp : gHi / (gHi + gLo) ≠ 0 := (div_pos hgHi hG).ne'
  simp only [weightedBernoulliClosedThresholdRate, weightedBernoulliClosedRateBase,
    weightedBernoulliFailureBase, weightedBernoulliSuccessBase, sub_self,
    Real.one_rpow, mul_one, Real.zero_rpow hexp, mul_zero, zero_add]
  rw [Real.log_rpow hLo0]
  field_simp [hG.ne']

/-- A positive geometric probability sequence has its exact scalar log rate. -/
def positivePower_exponentialRateCertificate {p : ℝ} (hp : 0 < p) :
    ExponentialRateCertificate (fun n : ℕ => p ^ n) (-Real.log p) := by
  have heq : ∀ n : ℕ, 1 * Real.exp (-(n : ℝ) * (-Real.log p)) = p ^ n := by
    intro n
    rw [one_mul]
    have H : -(n : ℝ) * (-Real.log p) = (n : ℝ) * Real.log p := by ring
    rw [H, Real.exp_nat_mul, Real.exp_log hp]
  exact ⟨Eventually.of_forall fun n => pow_pos hp n,
    HasExponentialRate.congr_of_forall heq
      (exponentialRateCertificate_const_mul_exp (C := 1) (rate := -Real.log p)
        (by norm_num)).has_rate⟩

/-- At the low-zero boundary, a nonempty high sample can fail to outrank the
low sample precisely when every high draw is a failure. -/
theorem compactSamplingLeftTail_low_zero_eq_pow
    {pHi : ℝ} (hHi0 : 0 ≤ pHi) (hHi1 : pHi ≤ 1) (n : ℕ) (r : ℝ × ℝ)
    (hnHi : 0 < Nat.floor ((n : ℝ) * r.1)) :
    compactSamplingLeftTail pHi 0 hHi0 hHi1 (by norm_num) (by norm_num) n r =
      (1 - pHi) ^ Nat.floor ((n : ℝ) * r.1) := by
  let M := compactSamplingBinaryModel pHi 0 hHi0 hHi1 (by norm_num) (by norm_num)
  have hscore : ∀ b : Bool, 0 ≤ M.score b := by
    intro b
    cases b <;> norm_num [M, compactSamplingBinaryModel, binaryRatingModel,
      realBinaryRatingLDPModel, binaryRatingScore]
  have hlo : pmfProb (M.typeLaw (r, false)) (fun b => M.score b = 0) = 1 := by
    simpa [M, compactSamplingBinaryModel, compactSamplingSuccessProb, binaryRatingModel,
      realBinaryRatingLDPModel] using
      realBernoulliPMF_binaryRatingScore_zero_prob 0 (by norm_num) (by norm_num)
  have hhi : pmfProb (M.typeLaw (r, true)) (fun b => M.score b = 0) = 1 - pHi := by
    exact realBernoulliPMF_binaryRatingScore_zero_prob pHi hHi0 hHi1
  have hloTail : finiteIidScoreLeftTailProb (M.typeLaw (r, false)) M.score 0
      (Nat.floor ((n : ℝ) * r.2)) = 1 := by
    rw [finiteIidScoreLeftTailProb_eq_zero_score_prob_pow_of_support_nonneg
      _ _ (fun b _ => hscore b), hlo]
    simp
  have H := twoSampleScoreGapLeftTailProb_eq_hi_leftTail_of_lo_nonneg_leftTail_prob_one
    M (r, true) (r, false) (Nat.floor ((n : ℝ) * r.1)) (Nat.floor ((n : ℝ) * r.2))
    (((Nat.floor ((n : ℝ) * r.1) : ℕ) : ℝ)⁻¹)
    (((Nat.floor ((n : ℝ) * r.2) : ℕ) : ℝ)⁻¹)
    (inv_pos.mpr (by exact_mod_cast hnHi)) hscore hloTail
  change twoSampleScoreGapLeftTailProb M (r, true) (r, false)
    (Nat.floor ((n : ℝ) * r.1)) (Nat.floor ((n : ℝ) * r.2))
    (((Nat.floor ((n : ℝ) * r.1) : ℕ) : ℝ)⁻¹)
    (((Nat.floor ((n : ℝ) * r.2) : ℕ) : ℝ)⁻¹) = _
  rw [H, finiteIidScoreLeftTailProb_eq_zero_score_prob_pow_of_support_nonneg
    _ _ (fun b _ => hscore b), hhi]

/-- At the high-one boundary, the error is the probability that every low
draw is a success, once both empirical averages use nonempty samples. -/
theorem compactSamplingLeftTail_high_one_eq_pow
    {pLo : ℝ} (hLo0 : 0 ≤ pLo) (hLo1 : pLo ≤ 1) (n : ℕ) (r : ℝ × ℝ)
    (hnHi : 0 < Nat.floor ((n : ℝ) * r.1))
    (hnLo : 0 < Nat.floor ((n : ℝ) * r.2)) :
    compactSamplingLeftTail 1 pLo (by norm_num) (by norm_num) hLo0 hLo1 n r =
      pLo ^ Nat.floor ((n : ℝ) * r.2) := by
  let M := compactSamplingBinaryModel 1 pLo (by norm_num) (by norm_num) hLo0 hLo1
  have hscore : ∀ b : Bool, M.score b ≤ 1 := by
    intro b
    cases b <;> norm_num [M, compactSamplingBinaryModel, binaryRatingModel,
      realBinaryRatingLDPModel, binaryRatingScore]
  have hhi : pmfProb (M.typeLaw (r, true)) (fun b => 1 - M.score b = 0) = 1 := by
    exact realBernoulliPMF_one_sub_binaryRatingScore_zero_prob 1 (by norm_num) (by norm_num)
  have hlo : pmfProb (M.typeLaw (r, false)) (fun b => 1 - M.score b = 0) = pLo := by
    exact realBernoulliPMF_one_sub_binaryRatingScore_zero_prob pLo hLo0 hLo1
  have hhiTail : finiteIidScoreLeftTailProb (M.typeLaw (r, true))
      (fun b => 1 - M.score b) 0 (Nat.floor ((n : ℝ) * r.1)) = 1 := by
    rw [finiteIidScoreLeftTailProb_eq_zero_score_prob_pow_of_support_nonneg
      _ _ (fun b _ => sub_nonneg.mpr (hscore b)), hhi]
    simp
  have H := twoSampleScoreGapLeftTailProb_eq_lo_complement_leftTail_of_hi_complement_leftTail_prob_one
    M (r, true) (r, false) (Nat.floor ((n : ℝ) * r.1)) (Nat.floor ((n : ℝ) * r.2))
    (((Nat.floor ((n : ℝ) * r.1) : ℕ) : ℝ)⁻¹)
    (((Nat.floor ((n : ℝ) * r.2) : ℕ) : ℝ)⁻¹) hnHi hnLo rfl rfl hscore hhiTail
  change twoSampleScoreGapLeftTailProb M (r, true) (r, false)
    (Nat.floor ((n : ℝ) * r.1)) (Nat.floor ((n : ℝ) * r.2))
    (((Nat.floor ((n : ℝ) * r.1) : ℕ) : ℝ)⁻¹)
    (((Nat.floor ((n : ℝ) * r.2) : ℕ) : ℝ)⁻¹) = _
  rw [H, finiteIidScoreLeftTailProb_eq_zero_score_prob_pow_of_support_nonneg
    _ _ (fun b _ => sub_nonneg.mpr (hscore b)), hlo]

/-- The actual low-zero boundary law has a uniform closed weighted rate on
the compact sampling-rate box, with no continuity premise for quality matching. -/
def compactSamplingLeftTail_low_zero_uniform
    {pHi c : ℝ} (hHi0 : 0 ≤ pHi) (hHi1 : pHi < 1) (hc : 0 < c) :
    UniformNormalizedLogRateCertificateOn
      (compactSamplingLeftTail pHi 0 hHi0 hHi1.le (by norm_num) (by norm_num))
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 pHi 0)
      (compactSamplingRateBox c) := by
  have hrl : ∀ r ∈ compactSamplingRateBox c, c ≤ r.1 ∧ r.1 ≤ 1 := fun r hr => hr.1
  let C := uniformNormalizedLogRateCertificateOn_floor_sampling
    (positivePower_exponentialRateCertificate (sub_pos.mpr hHi1))
    (fun r : ℝ × ℝ => r.1) hc hrl
  have heq : ∀ᶠ n in atTop, ∀ r ∈ compactSamplingRateBox c,
      compactSamplingLeftTail pHi 0 hHi0 hHi1.le (by norm_num) (by norm_num) n r =
        (1 - pHi) ^ Nat.floor ((n : ℝ) * r.1) := by
    filter_upwards [eventually_floor_mul_ge_of_uniform_lower
      (s := compactSamplingRateBox c)
      (fun r : ℝ × ℝ => r.1) hc (fun r hr => hr.1.1) 1]
      with n hn r hr
    exact compactSamplingLeftTail_low_zero_eq_pow hHi0 hHi1.le n r (hn r hr)
  refine ⟨?_, ?_⟩
  · filter_upwards [C.eventually_pos, heq] with n hn hEq r hr
    rw [hEq r hr]
    exact hn r hr
  · intro ε hε
    filter_upwards [C.uniform ε hε, heq] with n hn hEq r hr
    rw [weightedBernoulliClosedThresholdRate_low_zero
      (hc.trans_le hr.1.1) (hc.trans_le hr.2.1) hHi1]
    simpa only [normalizedLogKernelRate, hEq r hr] using hn r hr

/-- The actual high-one boundary law has a uniform closed weighted rate on
the compact sampling-rate box. -/
def compactSamplingLeftTail_high_one_uniform
    {pLo c : ℝ} (hLo0 : 0 < pLo) (hLo1 : pLo ≤ 1) (hc : 0 < c) :
    UniformNormalizedLogRateCertificateOn
      (compactSamplingLeftTail 1 pLo (by norm_num) (by norm_num) hLo0.le hLo1)
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 1 pLo)
      (compactSamplingRateBox c) := by
  have hrl : ∀ r ∈ compactSamplingRateBox c, c ≤ r.2 ∧ r.2 ≤ 1 := fun r hr => hr.2
  let C := uniformNormalizedLogRateCertificateOn_floor_sampling
    (positivePower_exponentialRateCertificate hLo0) (fun r : ℝ × ℝ => r.2) hc hrl
  have heq : ∀ᶠ n in atTop, ∀ r ∈ compactSamplingRateBox c,
      compactSamplingLeftTail 1 pLo (by norm_num) (by norm_num) hLo0.le hLo1 n r =
        pLo ^ Nat.floor ((n : ℝ) * r.2) := by
    filter_upwards [eventually_floor_mul_ge_of_uniform_lower
      (s := compactSamplingRateBox c)
      (fun r : ℝ × ℝ => r.1) hc (fun r hr => hr.1.1) 1,
      eventually_floor_mul_ge_of_uniform_lower
      (s := compactSamplingRateBox c)
      (fun r : ℝ × ℝ => r.2) hc (fun r hr => hr.2.1) 1]
      with n hnHi hnLo r hr
    exact compactSamplingLeftTail_high_one_eq_pow hLo0.le hLo1 n r (hnHi r hr) (hnLo r hr)
  refine ⟨?_, ?_⟩
  · filter_upwards [C.eventually_pos, heq] with n hn hEq r hr
    rw [hEq r hr]
    exact hn r hr
  · intro ε hε
    filter_upwards [C.uniform ε hε, heq] with n hn hEq r hr
    rw [weightedBernoulliClosedThresholdRate_high_one
      (hc.trans_le hr.1.1) (hc.trans_le hr.2.1) hLo0]
    simpa only [normalizedLogKernelRate, hEq r hr] using hn r hr

/-- C.2's complement error has the same compact-uniform low-zero boundary rate. -/
def compactSamplingComplement_low_zero_uniform
    {pHi c : ℝ} (hHi0 : 0 ≤ pHi) (hHi1 : pHi < 1) (hc : 0 < c) :
    UniformNormalizedLogRateCertificateOn
      (compactSamplingComplementError pHi 0 hHi0 hHi1.le (by norm_num) (by norm_num))
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 pHi 0)
      (compactSamplingRateBox c) :=
  compactSamplingComplement_uniform_of_leftTail hHi0 hHi1.le (by norm_num) (by norm_num)
    (compactSamplingLeftTail_low_zero_uniform hHi0 hHi1 hc)

/-- C.2's complement error has the same compact-uniform high-one boundary rate. -/
def compactSamplingComplement_high_one_uniform
    {pLo c : ℝ} (hLo0 : 0 < pLo) (hLo1 : pLo ≤ 1) (hc : 0 < c) :
    UniformNormalizedLogRateCertificateOn
      (compactSamplingComplementError 1 pLo (by norm_num) (by norm_num) hLo0.le hLo1)
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 1 pLo)
      (compactSamplingRateBox c) :=
  compactSamplingComplement_uniform_of_leftTail (by norm_num) (by norm_num) hLo0.le hLo1
    (compactSamplingLeftTail_high_one_uniform hLo0 hLo1 hc)

/-- Perfectly separated Bernoulli laws have uniformly zero comparison error
on every positive compact sampling-rate box. This is the infinite-rate regime,
not a finite normalized-log certificate. -/
theorem compactSampling_perfect_eventually_zero {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ r ∈ compactSamplingRateBox c,
      compactSamplingLeftTail 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) n r = 0 ∧
      compactSamplingComplementError 1 0 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) n r = 0 := by
  filter_upwards [eventually_floor_mul_ge_of_uniform_lower
    (s := compactSamplingRateBox c) (fun r : ℝ × ℝ => r.1) hc
    (fun r hr => hr.1.1) 1] with n hn r hr
  have hzero : compactSamplingLeftTail 1 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) n r = 0 := by
    rw [compactSamplingLeftTail_low_zero_eq_pow (by norm_num) (by norm_num) n r (hn r hr)]
    simp [Nat.ne_of_gt (hn r hr)]
  refine ⟨hzero, ?_⟩
  have H := twoSampleFloorPkComplementErrorProb_sandwich_leftTail
    (compactSamplingBinaryModel 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    compactSamplingPairRate (r, true) (r, false) n
  change compactSamplingLeftTail _ _ _ _ _ _ _ _ ≤
      compactSamplingComplementError _ _ _ _ _ _ _ _ ∧
    compactSamplingComplementError _ _ _ _ _ _ _ _ ≤
      2 * compactSamplingLeftTail _ _ _ _ _ _ _ _ at H
  exact le_antisymm (by simpa [hzero] using H.2) (by simpa [hzero] using H.1)

private theorem pmfProb_scaled_le_of_injective_event_map
    {A B : Type*} [Fintype A] [Fintype B]
    (μ : PMF A) (ν : PMF B) (f : A → B) (hinj : Function.Injective f)
    (p : A → Prop) (q : B → Prop) [DecidablePred p] [DecidablePred q]
    {C : ℝ} (hmass : ∀ a, C * (μ a).toReal ≤ (ν (f a)).toReal)
    (hevent : ∀ a, p a → q (f a)) :
    C * pmfProb μ p ≤ pmfProb ν q := by
  classical
  let w : B → ℝ := fun b => (ν b).toReal * (if q b then 1 else 0)
  have hw : ∀ b, 0 ≤ w b := by
    intro b
    dsimp [w]
    positivity
  unfold pmfProb pmfExp
  rw [Finset.mul_sum]
  calc
    ∑ a : A, C * ((μ a).toReal * (if p a then 1 else 0)) ≤
        ∑ a : A, w (f a) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : p a
      · simpa [w, ha, hevent a ha] using hmass a
      · simp [ha, hw]
    _ = ∑ b ∈ Finset.univ.image f, w b := by
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    _ ≤ ∑ b : B, w b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun b _ _ => hw b)

private theorem pmfProduct_append_const_mass
    (μ : PMF Bool) {n : ℕ} (sample : Fin n → Bool) (b : Bool) (d : ℕ) :
    (pmfProduct (Fin (n + d)) Bool μ (Fin.append sample (fun _ => b))).toReal =
      (pmfProduct (Fin n) Bool μ sample).toReal * (μ b).toReal ^ d := by
  rw [pmfProduct_apply_toReal, Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- The fixed-law count kernel underlying the parameterized floor samples. -/
def compactSamplingCountLeftTail (pHi pLo : ℝ)
    (hHi0 : 0 ≤ pHi) (hHi1 : pHi ≤ 1) (hLo0 : 0 ≤ pLo) (hLo1 : pLo ≤ 1)
    (nHi nLo : ℕ) : ℝ :=
  twoSampleScoreGapLeftTailProb
    (compactSamplingBinaryModel pHi pLo hHi0 hHi1 hLo0 hLo1)
    ((0, 0), true) ((0, 0), false) nHi nLo ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹)

/-- The floor kernel is exactly the fixed-law count kernel at its two counts. -/
theorem compactSamplingLeftTail_eq_count_kernel
    (pHi pLo : ℝ) (hHi0 : 0 ≤ pHi) (hHi1 : pHi ≤ 1) (hLo0 : 0 ≤ pLo) (hLo1 : pLo ≤ 1)
    (n : ℕ) (r : ℝ × ℝ) :
    compactSamplingLeftTail pHi pLo hHi0 hHi1 hLo0 hLo1 n r =
      compactSamplingCountLeftTail pHi pLo hHi0 hHi1 hLo0 hLo1
        (Nat.floor ((n : ℝ) * r.1)) (Nat.floor ((n : ℝ) * r.2)) := by
  rfl

/-- Padding the high sample with failures and the low sample with successes
preserves every nonpositive average-gap event. The iid cost is the product
of the corresponding endpoint-atom probabilities. -/
theorem compactSamplingCountLeftTail_padding_lower_bound
    (pHi pLo : ℝ) (hHi0 : 0 ≤ pHi) (hHi1 : pHi ≤ 1) (hLo0 : 0 ≤ pLo) (hLo1 : pLo ≤ 1)
    (nHi nLo dHi dLo : ℕ) (hnHi : 0 < nHi) (hnLo : 0 < nLo) :
    ((1 - pHi) ^ dHi * pLo ^ dLo) *
        compactSamplingCountLeftTail pHi pLo hHi0 hHi1 hLo0 hLo1 nHi nLo ≤
      compactSamplingCountLeftTail pHi pLo hHi0 hHi1 hLo0 hLo1 (nHi + dHi) (nLo + dLo) := by
  classical
  let M := compactSamplingBinaryModel pHi pLo hHi0 hHi1 hLo0 hLo1
  let hi : (ℝ × ℝ) × Bool := ((0, 0), true)
  let lo : (ℝ × ℝ) × Bool := ((0, 0), false)
  let pad : (Fin nHi → Bool) × (Fin nLo → Bool) →
      (Fin (nHi + dHi) → Bool) × (Fin (nLo + dLo) → Bool) :=
    fun sample => (Fin.append sample.1 (fun _ => false), Fin.append sample.2 (fun _ => true))
  have hinj : Function.Injective pad := by
    intro x y hxy
    apply Prod.ext
    · funext i
      simpa [pad] using congrArg (fun z => z.1 (Fin.castAdd dHi i)) hxy
    · funext i
      simpa [pad] using congrArg (fun z => z.2 (Fin.castAdd dLo i)) hxy
  apply pmfProb_scaled_le_of_injective_event_map
    (twoSampleRatingLaw M hi lo nHi nLo)
    (twoSampleRatingLaw M hi lo (nHi + dHi) (nLo + dLo)) pad hinj
    (fun sample => twoSampleScoreGapSum M ((nHi : ℝ)⁻¹) ((nLo : ℝ)⁻¹) sample ≤ 0)
    (fun sample => twoSampleScoreGapSum M (((nHi + dHi : ℕ) : ℝ)⁻¹)
      (((nLo + dLo : ℕ) : ℝ)⁻¹) sample ≤ 0)
  · intro sample
    have hhiAtom : (M.typeLaw hi false).toReal = 1 - pHi := by
      simp [M, hi, compactSamplingBinaryModel, compactSamplingSuccessProb,
        binaryRatingModel, realBinaryRatingLDPModel]
    have hloAtom : (M.typeLaw lo true).toReal = pLo := by
      simp [M, lo, compactSamplingBinaryModel, compactSamplingSuccessProb,
        binaryRatingModel, realBinaryRatingLDPModel]
    simp only [twoSampleRatingLaw, pmfProd_apply_toReal]
    dsimp only [pad]
    rw [pmfProduct_append_const_mass, pmfProduct_append_const_mass, hhiAtom, hloAtom]
    exact le_of_eq (by ring)
  · intro sample hsample
    have hscore0 : ∀ b : Bool, 0 ≤ M.score b := by
      intro b
      cases b <;> norm_num [M, compactSamplingBinaryModel, binaryRatingModel,
        realBinaryRatingLDPModel, binaryRatingScore]
    have hscore1 : ∀ b : Bool, M.score b ≤ 1 := by
      intro b
      cases b <;> norm_num [M, compactSamplingBinaryModel, binaryRatingModel,
        realBinaryRatingLDPModel, binaryRatingScore]
    have hHiSum0 : 0 ≤ finiteIidScoreSum M.score sample.1 :=
      Finset.sum_nonneg (fun i _ => hscore0 (sample.1 i))
    have hLoSum1 : finiteIidScoreSum M.score sample.2 ≤ (nLo : ℝ) := by
      exact (Finset.sum_le_sum (fun i _ => hscore1 (sample.2 i))).trans_eq (by simp)
    have hhiPad : finiteIidScoreSum M.score (pad sample).1 =
        finiteIidScoreSum M.score sample.1 := by
      change (∑ i : Fin (nHi + dHi), M.score (Fin.append sample.1 (fun _ => false) i)) = _
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have hfalse : M.score false = 0 := rfl
      simp only [hfalse, Finset.sum_const_zero, add_zero]
      rfl
    have hloPad : finiteIidScoreSum M.score (pad sample).2 =
        finiteIidScoreSum M.score sample.2 + (dLo : ℝ) := by
      change (∑ i : Fin (nLo + dLo), M.score (Fin.append sample.2 (fun _ => true) i)) = _
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have htrue : M.score true = 1 := rfl
      simp only [htrue, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rfl
    have hnHiR : 0 < (nHi : ℝ) := by exact_mod_cast hnHi
    have hnLoR : 0 < (nLo : ℝ) := by exact_mod_cast hnLo
    have hnHiAdd : 0 < (nHi : ℝ) + (dHi : ℝ) := by positivity
    have hnLoAdd : 0 < (nLo : ℝ) + (dLo : ℝ) := by positivity
    have hhiMean : finiteIidScoreSum M.score sample.1 / ((nHi : ℝ) + (dHi : ℝ)) ≤
        finiteIidScoreSum M.score sample.1 / (nHi : ℝ) :=
      div_le_div_of_nonneg_left hHiSum0 hnHiR (le_add_of_nonneg_right (Nat.cast_nonneg dHi))
    have hloMean : finiteIidScoreSum M.score sample.2 / (nLo : ℝ) ≤
        (finiteIidScoreSum M.score sample.2 + (dLo : ℝ)) /
          ((nLo : ℝ) + (dLo : ℝ)) := by
      rw [div_le_div_iff₀ hnLoR hnLoAdd]
      nlinarith [mul_nonneg (sub_nonneg.mpr hLoSum1) (Nat.cast_nonneg dLo)]
    have hmean : finiteIidScoreSum M.score sample.1 / (nHi : ℝ) ≤
        finiteIidScoreSum M.score sample.2 / (nLo : ℝ) := by
      simpa [twoSampleScoreGapSum, div_eq_mul_inv, mul_comm, sub_nonpos] using hsample
    have H := hhiMean.trans (hmean.trans hloMean)
    simpa [twoSampleScoreGapSum, hhiPad, hloPad, Nat.cast_add,
      div_eq_mul_inv, mul_comm, sub_nonpos] using H

/-- Interior Bernoulli laws put positive mass on the all-failure sample, so
every count kernel is genuinely positive. -/
theorem compactSamplingCountLeftTail_pos
    {pHi pLo : ℝ} (hHi0 : 0 ≤ pHi) (hHi1 : pHi < 1) (hLo0 : 0 ≤ pLo) (hLo1 : pLo < 1)
    (nHi nLo : ℕ) :
    0 < compactSamplingCountLeftTail pHi pLo hHi0 hHi1.le hLo0 hLo1.le nHi nLo := by
  apply twoSampleScoreGapLeftTailProb_pos_of_zero_score_atoms
    (compactSamplingBinaryModel pHi pLo hHi0 hHi1.le hLo0 hLo1.le)
    ((0, 0), true) ((0, 0), false) nHi nLo _ _ false false
  · simpa [compactSamplingBinaryModel, compactSamplingSuccessProb, binaryRatingModel,
      realBinaryRatingLDPModel] using sub_pos.mpr hHi1
  · simpa [compactSamplingBinaryModel, compactSamplingSuccessProb, binaryRatingModel,
      realBinaryRatingLDPModel] using sub_pos.mpr hLo1
  · rfl
  · rfl

/-- The closed weighted Bernoulli rate is continuous in the two positive
sampling rates. No continuity of a quality-dependent rate function is asserted. -/
theorem compactSampling_closed_rate_continuousAt
    {pHi pLo : ℝ} (hHi0 : 0 < pHi) (hHi1 : pHi < 1) (hLo0 : 0 < pLo) (hLo1 : pLo < 1)
    (x : ℝ × ℝ) (hxHi : 0 < x.1) (hxLo : 0 < x.2) :
    ContinuousAt (fun r : ℝ × ℝ => weightedBernoulliClosedThresholdRate r.1 r.2 pHi pLo) x := by
  have hG : x.1 + x.2 ≠ 0 := (add_pos hxHi hxLo).ne'
  have hα : ContinuousAt (fun r : ℝ × ℝ => r.2 / (r.1 + r.2)) x :=
    continuousAt_snd.div (continuousAt_fst.add continuousAt_snd) hG
  have hβ : ContinuousAt (fun r : ℝ × ℝ => r.1 / (r.1 + r.2)) x :=
    continuousAt_fst.div (continuousAt_fst.add continuousAt_snd) hG
  have hF : ContinuousAt (fun r : ℝ × ℝ => weightedBernoulliFailureBase r.1 r.2 pHi pLo) x :=
    ((Real.continuous_const_rpow (sub_pos.mpr hLo1).ne').continuousAt.comp hα).mul
      ((Real.continuous_const_rpow (sub_pos.mpr hHi1).ne').continuousAt.comp hβ)
  have hS : ContinuousAt (fun r : ℝ × ℝ => weightedBernoulliSuccessBase r.1 r.2 pHi pLo) x :=
    ((Real.continuous_const_rpow hLo0.ne').continuousAt.comp hα).mul
      ((Real.continuous_const_rpow hHi0.ne').continuousAt.comp hβ)
  have hB : ContinuousAt (fun r : ℝ × ℝ => weightedBernoulliClosedRateBase r.1 r.2 pHi pLo) x :=
    hF.add hS
  exact (continuousAt_fst.add continuousAt_snd).neg.mul
    (hB.log (weightedBernoulliClosedRateBase_pos hHi0 hHi1 hLo0 hLo1).ne')

/-- Fixed positive sampling rates instantiate the checked interior pointwise LDP. -/
def compactSamplingLeftTail_interior_pointwise_certificate
    {pHi pLo : ℝ} (hHi0 : 0 < pHi) (hHi1 : pHi < 1) (hLo0 : 0 < pLo) (hLo1 : pLo < 1)
    (horder : pLo ≤ pHi) (x : ℝ × ℝ) (hxHi : 0 < x.1) (hxLo : 0 < x.2) :
    ExponentialRateCertificate
      (fun n => compactSamplingLeftTail pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le n x)
      (weightedBernoulliClosedThresholdRate x.1 x.2 pHi pLo) := by
  exact binaryRatingModel_floorScoreGapLeftTail_exponentialRateCertificate_of_weighted_common_threshold_pair
    (compactSamplingSuccessProb pHi pLo)
    (fun θ => by cases h : θ.2 <;> simp [compactSamplingSuccessProb, h, hHi0.le, hLo0.le])
    (fun θ => by cases h : θ.2 <;> simp [compactSamplingSuccessProb, h, hHi1.le, hLo1.le])
    compactSamplingPairRate (x, true) (x, false) hxHi hxLo hHi0 hHi1 hLo0 hLo1 horder

/-- Count padding gives a one-sided normalized-log comparison of ordered
sampling-rate pairs. Its floor error is explicit and vanishes as `1/n`. -/
theorem compactSampling_normalizedLog_le_of_rates_le
    {pHi pLo : ℝ} (hHi0 : 0 < pHi) (hHi1 : pHi < 1) (hLo0 : 0 < pLo) (hLo1 : pLo < 1)
    (n : ℕ) (hn : 0 < n) (r s : ℝ × ℝ)
    (hrHi : 0 < r.1) (hrLo : 0 < r.2) (hHi : r.1 ≤ s.1) (hLo : r.2 ≤ s.2)
    (hnHi : 0 < Nat.floor ((n : ℝ) * r.1)) (hnLo : 0 < Nat.floor ((n : ℝ) * r.2)) :
    normalizedLogKernelRate (compactSamplingLeftTail pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le) n s ≤
      normalizedLogKernelRate (compactSamplingLeftTail pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le) n r +
        (s.1 - r.1 + 1 / (n : ℝ)) * (-Real.log (1 - pHi)) +
        (s.2 - r.2 + 1 / (n : ℝ)) * (-Real.log pLo) := by
  let aHi := Nat.floor ((n : ℝ) * r.1)
  let aLo := Nat.floor ((n : ℝ) * r.2)
  let bHi := Nat.floor ((n : ℝ) * s.1)
  let bLo := Nat.floor ((n : ℝ) * s.2)
  have hcountHi : aHi ≤ bHi := Nat.floor_mono (mul_le_mul_of_nonneg_left hHi (Nat.cast_nonneg n))
  have hcountLo : aLo ≤ bLo := Nat.floor_mono (mul_le_mul_of_nonneg_left hLo (Nat.cast_nonneg n))
  have H := compactSamplingCountLeftTail_padding_lower_bound pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le
    aHi aLo (bHi - aHi) (bLo - aLo) hnHi hnLo
  rw [Nat.add_sub_of_le hcountHi, Nat.add_sub_of_le hcountLo] at H
  have hposA := compactSamplingCountLeftTail_pos hHi0.le hHi1 hLo0.le hLo1 aHi aLo
  have hfactor : 0 < (1 - pHi) ^ (bHi - aHi) * pLo ^ (bLo - aLo) :=
    mul_pos (pow_pos (sub_pos.mpr hHi1) _) (pow_pos hLo0 _)
  have hlog := Real.log_le_log (mul_pos hfactor hposA) H
  rw [Real.log_mul hfactor.ne' hposA.ne',
    Real.log_mul (pow_pos (sub_pos.mpr hHi1) _).ne' (pow_pos hLo0 _).ne',
    Real.log_pow, Real.log_pow] at hlog
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfloorDiff : ∀ (u v : ℝ), 0 < u → u ≤ v →
      ((Nat.floor ((n : ℝ) * v) - Nat.floor ((n : ℝ) * u) : ℕ) : ℝ) / (n : ℝ) ≤
        v - u + 1 / (n : ℝ) := by
    intro u v hu huv
    have hle : Nat.floor ((n : ℝ) * u) ≤ Nat.floor ((n : ℝ) * v) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left huv hnR.le)
    rw [Nat.cast_sub hle]
    apply (div_le_iff₀ hnR).2
    have hV := Nat.floor_le (mul_nonneg hnR.le (hu.trans_le huv).le)
    have hU := Nat.lt_floor_add_one ((n : ℝ) * u)
    have halg : (v - u + 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * (v - u) + 1 := by
      field_simp [hnR.ne']
    rw [halg]
    linarith
  have hHiLog : 0 ≤ -Real.log (1 - pHi) :=
    neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hHi1).le (by linarith))
  have hLoLog : 0 ≤ -Real.log pLo := neg_nonneg.mpr (Real.log_nonpos hLo0.le hLo1.le)
  have hHiBound := mul_le_mul_of_nonneg_right (hfloorDiff r.1 s.1 hrHi hHi) hHiLog
  have hLoBound := mul_le_mul_of_nonneg_right (hfloorDiff r.2 s.2 hrLo hLo) hLoLog
  have hraw :
      -Real.log (compactSamplingCountLeftTail pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le bHi bLo) / (n : ℝ) ≤
        -Real.log (compactSamplingCountLeftTail pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le aHi aLo) / (n : ℝ) +
          ((bHi - aHi : ℕ) : ℝ) / (n : ℝ) * (-Real.log (1 - pHi)) +
          ((bLo - aLo : ℕ) : ℝ) / (n : ℝ) * (-Real.log pLo) := by
    simp only [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hnR.le)]
  simp only [normalizedLogKernelRate, if_neg (Nat.ne_of_gt hn), compactSamplingLeftTail_eq_count_kernel]
  apply hraw.trans
  dsimp only [aHi, aLo, bHi, bLo] at hHiBound hLoBound ⊢
  linarith

/-- Fixed-law padding bounds sandwich nearby rate pairs between two fixed
positive pairs. Pointwise LDP convergence at those pairs and continuity of
the closed rate therefore give local uniform convergence, even though every
finite-horizon kernel is a step function of the sampling rates. -/
theorem compactSamplingLeftTail_interior_locally_uniform
    {pHi pLo c : ℝ} (hHi0 : 0 < pHi) (hHi1 : pHi < 1) (hLo0 : 0 < pLo) (hLo1 : pLo < 1)
    (horder : pLo ≤ pHi) (hc : 0 < c)
    (x : ℝ × ℝ) (hx : x ∈ compactSamplingRateBox c) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ᶠ n in atTop, ∀ y ∈ compactSamplingRateBox c, y ∈ U →
        |normalizedLogKernelRate
            (compactSamplingLeftTail pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le) n y -
          weightedBernoulliClosedThresholdRate y.1 y.2 pHi pLo| ≤ ε := by
  let F := compactSamplingLeftTail pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le
  let R : ℝ × ℝ → ℝ := fun r => weightedBernoulliClosedThresholdRate r.1 r.2 pHi pLo
  let A : ℝ := -Real.log (1 - pHi)
  let B : ℝ := -Real.log pLo
  let C : ℝ := A + B
  have hA : 0 ≤ A := neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hHi1).le (by linarith))
  have hB : 0 ≤ B := neg_nonneg.mpr (Real.log_nonpos hLo0.le hLo1.le)
  have hC : 0 ≤ C := add_nonneg hA hB
  have hxHi : 0 < x.1 := hc.trans_le hx.1.1
  have hxLo : 0 < x.2 := hc.trans_le hx.2.1
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨η, hη, hRnear⟩ := Metric.continuousAt_iff.mp
    (compactSampling_closed_rate_continuousAt hHi0 hHi1 hLo0 hLo1 x hxHi hxLo) (ε / 4) hε4
  have hden : 0 < 16 * (C + 1) := by positivity
  have hmin : 0 < min x.1 (min x.2 (min η (ε / (16 * (C + 1))))) :=
    lt_min hxHi (lt_min hxLo (lt_min hη (div_pos hε hden)))
  obtain ⟨t, ht, htsmall⟩ := exists_between hmin
  obtain ⟨htHi, htsmall⟩ := lt_min_iff.mp htsmall
  obtain ⟨htLo, htsmall⟩ := lt_min_iff.mp htsmall
  obtain ⟨htη, htC⟩ := lt_min_iff.mp htsmall
  have hcost : 2 * t * C ≤ ε / 8 := by
    have H := (lt_div_iff₀ hden).mp htC
    nlinarith only [H, ht]
  let L : ℝ × ℝ := (x.1 - t, x.2 - t)
  let V : ℝ × ℝ := (x.1 + t, x.2 + t)
  have hLHi : 0 < L.1 := sub_pos.mpr htHi
  have hLLo : 0 < L.2 := sub_pos.mpr htLo
  have hVHi : 0 < V.1 := by dsimp [V]; positivity
  have hVLo : 0 < V.2 := by dsimp [V]; positivity
  have hLdist : dist L x = t := by
    change max |x.1 - t - x.1| |x.2 - t - x.2| = t
    have H1 : x.1 - t - x.1 = -t := by ring
    have H2 : x.2 - t - x.2 = -t := by ring
    rw [H1, H2, abs_neg, abs_of_pos ht, max_self]
  have hVdist : dist V x = t := by
    change max |x.1 + t - x.1| |x.2 + t - x.2| = t
    have H1 : x.1 + t - x.1 = t := by ring
    have H2 : x.2 + t - x.2 = t := by ring
    rw [H1, H2, abs_of_pos ht, max_self]
  have hRL : |R L - R x| ≤ ε / 4 := by
    simpa only [Real.dist_eq] using (hRnear (hLdist ▸ htη)).le
  have hRV : |R V - R x| ≤ ε / 4 := by
    simpa only [Real.dist_eq] using (hRnear (hVdist ▸ htη)).le
  have hpoint : ∀ r : ℝ × ℝ, 0 < r.1 → 0 < r.2 →
      ∀ᶠ n in atTop, |normalizedLogKernelRate F n r - R r| ≤ ε / 4 := by
    intro r hrHi hrLo
    have H := normalizedLogKernelRate_tendsto_of_exponentialRateCertificate
      (compactSamplingLeftTail_interior_pointwise_certificate
        hHi0 hHi1 hLo0 hLo1 horder r hrHi hrLo)
    rcases (Metric.tendsto_atTop.1 H) (ε / 4) hε4 with ⟨N, hN⟩
    exact eventually_atTop.2 ⟨N, fun n hn => by simpa [Real.dist_eq] using (hN n hn).le⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) < ε / 8 :=
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually
      (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 8))
  have hnLHi : ∀ᶠ n : ℕ in atTop, 0 < Nat.floor ((n : ℝ) * L.1) :=
    (AppliedModelingLib.Math.tendsto_nat_floor_mul_const_atTop hLHi).eventually
      (eventually_gt_atTop 0)
  have hnLLo : ∀ᶠ n : ℕ in atTop, 0 < Nat.floor ((n : ℝ) * L.2) :=
    (AppliedModelingLib.Math.tendsto_nat_floor_mul_const_atTop hLLo).eventually
      (eventually_gt_atTop 0)
  refine ⟨Metric.ball x t, Metric.isOpen_ball, Metric.mem_ball_self ht, ?_⟩
  filter_upwards [hpoint L hLHi hLLo, hpoint V hVHi hVLo, hsmall, hnLHi, hnLLo,
    eventually_floor_mul_ge_of_uniform_lower (s := compactSamplingRateBox c)
      (fun r : ℝ × ℝ => r.1) hc (fun r hr => hr.1.1) 1,
    eventually_floor_mul_ge_of_uniform_lower (s := compactSamplingRateBox c)
      (fun r : ℝ × ℝ => r.2) hc (fun r hr => hr.2.1) 1,
    eventually_gt_atTop 0]
    with n hnL hnV hsmalln hnLHi hnLLo hnYHi hnYLo hn y hy hyU
  have hydist : dist y x < t := Metric.mem_ball.1 hyU
  have hyCoord : |y.1 - x.1| < t ∧ |y.2 - x.2| < t := by
    simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hydist
  have hLYHi : L.1 ≤ y.1 := by dsimp [L]; linarith only [(abs_lt.mp hyCoord.1).1]
  have hLYLo : L.2 ≤ y.2 := by dsimp [L]; linarith only [(abs_lt.mp hyCoord.2).1]
  have hYVHi : y.1 ≤ V.1 := by dsimp [V]; linarith only [(abs_lt.mp hyCoord.1).2]
  have hYVLo : y.2 ≤ V.2 := by dsimp [V]; linarith only [(abs_lt.mp hyCoord.2).2]
  have hRy : |R y - R x| ≤ ε / 4 := by
    simpa only [Real.dist_eq] using (hRnear (hydist.trans htη)).le
  have hupper := compactSampling_normalizedLog_le_of_rates_le
    hHi0 hHi1 hLo0 hLo1 n hn L y hLHi hLLo hLYHi hLYLo hnLHi hnLLo
  have hlower := compactSampling_normalizedLog_le_of_rates_le
    hHi0 hHi1 hLo0 hLo1 n hn y V (hc.trans_le hy.1.1) (hc.trans_le hy.2.1)
      hYVHi hYVLo (hnYHi y hy) (hnYLo y hy)
  have hcostLY : (y.1 - L.1 + 1 / (n : ℝ)) * A +
      (y.2 - L.2 + 1 / (n : ℝ)) * B ≤ ε / 4 := by
    have hHiWidth : y.1 - L.1 ≤ 2 * t := by dsimp [L]; linarith only [(abs_lt.mp hyCoord.1).2]
    have hLoWidth : y.2 - L.2 ≤ 2 * t := by dsimp [L]; linarith only [(abs_lt.mp hyCoord.2).2]
    have HHi := mul_le_mul_of_nonneg_right (add_le_add_right hHiWidth (1 / (n : ℝ))) hA
    have HLo := mul_le_mul_of_nonneg_right (add_le_add_right hLoWidth (1 / (n : ℝ))) hB
    have Hcost : (2 * t + 1 / (n : ℝ)) * (A + B) ≤ ε / 4 := by
      have Heq : (2 * t + 1 / (n : ℝ)) * (A + B) = 2 * t * C + C / (n : ℝ) := by
        dsimp [C]
        ring
      rw [Heq]
      linarith only [hcost, hsmalln]
    nlinarith only [HHi, HLo, Hcost]
  have hcostYV : (V.1 - y.1 + 1 / (n : ℝ)) * A +
      (V.2 - y.2 + 1 / (n : ℝ)) * B ≤ ε / 4 := by
    have hHiWidth : V.1 - y.1 ≤ 2 * t := by dsimp [V]; linarith only [(abs_lt.mp hyCoord.1).1]
    have hLoWidth : V.2 - y.2 ≤ 2 * t := by dsimp [V]; linarith only [(abs_lt.mp hyCoord.2).1]
    have HHi := mul_le_mul_of_nonneg_right (add_le_add_right hHiWidth (1 / (n : ℝ))) hA
    have HLo := mul_le_mul_of_nonneg_right (add_le_add_right hLoWidth (1 / (n : ℝ))) hB
    have Hcost : (2 * t + 1 / (n : ℝ)) * (A + B) ≤ ε / 4 := by
      have Heq : (2 * t + 1 / (n : ℝ)) * (A + B) = 2 * t * C + C / (n : ℝ) := by
        dsimp [C]
        ring
      rw [Heq]
      linarith only [hcost, hsmalln]
    nlinarith only [HHi, HLo, Hcost]
  change |normalizedLogKernelRate F n y - R y| ≤ ε
  change normalizedLogKernelRate F n y ≤ normalizedLogKernelRate F n L +
    (y.1 - L.1 + 1 / (n : ℝ)) * A + (y.2 - L.2 + 1 / (n : ℝ)) * B at hupper
  change normalizedLogKernelRate F n V ≤ normalizedLogKernelRate F n y +
    (V.1 - y.1 + 1 / (n : ℝ)) * A + (V.2 - y.2 + 1 / (n : ℝ)) * B at hlower
  rw [abs_sub_le_iff] at hnL hnV hRL hRV hRy ⊢
  constructor <;> linarith only [hupper, hlower, hcostLY, hcostYV,
    hnL.1, hnL.2, hnV.1, hnV.2, hRL.1, hRL.2, hRV.1, hRV.2, hRy.1, hRy.2]

/-- The actual interior Bernoulli comparison law has a uniform normalized-log
rate on the compact two-dimensional sampling-rate box. -/
def compactSamplingLeftTail_interior_uniform
    {pHi pLo c : ℝ} (hHi0 : 0 < pHi) (hHi1 : pHi < 1) (hLo0 : 0 < pLo) (hLo1 : pLo < 1)
    (horder : pLo ≤ pHi) (hc : 0 < c) :
    UniformNormalizedLogRateCertificateOn
      (compactSamplingLeftTail pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le)
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 pHi pLo)
      (compactSamplingRateBox c) := by
  apply UniformNormalizedLogRateCertificateOn.of_locally_uniform_on_compact_superset
    (show IsCompact (compactSamplingRateBox c) from isCompact_Icc.prod isCompact_Icc) (Set.Subset.rfl)
  · exact Eventually.of_forall fun n r _ => by
      rw [compactSamplingLeftTail_eq_count_kernel]
      exact compactSamplingCountLeftTail_pos hHi0.le hHi1 hLo0.le hLo1 _ _
  · exact compactSamplingLeftTail_interior_locally_uniform hHi0 hHi1 hLo0 hLo1 horder hc

/-- The actual interior signed-comparison complement has the same compact-uniform rate. -/
def compactSamplingComplement_interior_uniform
    {pHi pLo c : ℝ} (hHi0 : 0 < pHi) (hHi1 : pHi < 1) (hLo0 : 0 < pLo) (hLo1 : pLo < 1)
    (horder : pLo ≤ pHi) (hc : 0 < c) :
    UniformNormalizedLogRateCertificateOn
      (compactSamplingComplementError pHi pLo hHi0.le hHi1.le hLo0.le hLo1.le)
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 pHi pLo)
      (compactSamplingRateBox c) :=
  compactSamplingComplement_uniform_of_leftTail hHi0.le hHi1.le hLo0.le hLo1.le
    (compactSamplingLeftTail_interior_uniform hHi0 hHi1 hLo0 hLo1 horder hc)

/-- Every nonperfect strictly ordered Bernoulli pair has its finite closed
weighted rate uniformly on the compact sampling-rate box. The complementary
perfect pair is the uniformly eventually-zero infinite-rate regime. -/
def compactSamplingLeftTail_ordered_nonperfect_uniform
    {pHi pLo c : ℝ} (hLo0 : 0 ≤ pLo) (hHi1 : pHi ≤ 1) (horder : pLo < pHi)
    (hfinite : pHi < 1 ∨ 0 < pLo) (hc : 0 < c) :
    UniformNormalizedLogRateCertificateOn
      (compactSamplingLeftTail pHi pLo (hLo0.trans horder.le) hHi1 hLo0 (horder.le.trans hHi1))
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 pHi pLo)
      (compactSamplingRateBox c) := by
  by_cases hlo : pLo = 0
  · subst pLo
    have hhi : pHi < 1 := hfinite.resolve_right (lt_irrefl 0)
    exact compactSamplingLeftTail_low_zero_uniform horder.le hhi hc
  · have hloPos : 0 < pLo := lt_of_le_of_ne hLo0 (Ne.symm hlo)
    by_cases hhi : pHi = 1
    · subst pHi
      exact compactSamplingLeftTail_high_one_uniform hloPos horder.le hc
    · exact compactSamplingLeftTail_interior_uniform
        (hloPos.trans horder) (lt_of_le_of_ne hHi1 hhi)
        hloPos (horder.trans_le hHi1) horder.le hc

/-- The actual signed-comparison complement for every nonperfect ordered pair
has the same finite compact-uniform closed rate. -/
def compactSamplingComplement_ordered_nonperfect_uniform
    {pHi pLo c : ℝ} (hLo0 : 0 ≤ pLo) (hHi1 : pHi ≤ 1) (horder : pLo < pHi)
    (hfinite : pHi < 1 ∨ 0 < pLo) (hc : 0 < c) :
    UniformNormalizedLogRateCertificateOn
      (compactSamplingComplementError pHi pLo
        (hLo0.trans horder.le) hHi1 hLo0 (horder.le.trans hHi1))
      (fun r => weightedBernoulliClosedThresholdRate r.1 r.2 pHi pLo)
      (compactSamplingRateBox c) :=
  compactSamplingComplement_uniform_of_leftTail
    (hLo0.trans horder.le) hHi1 hLo0 (horder.le.trans hHi1)
    (compactSamplingLeftTail_ordered_nonperfect_uniform hLo0 hHi1 horder hfinite hc)

/-- Selecting the two source sellers gives exactly the parameterized kernel;
unrelated seller laws and matching rates do not enter the sampled probability. -/
theorem compactSamplingLeftTail_eq_selected_source_pair
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller) (n : ℕ) :
    compactSamplingLeftTail (β hi) (β lo) (hβ0 hi) (hβ1 hi) (hβ0 lo) (hβ1 lo)
        n (g hi, g lo) =
      twoSampleFloorScoreGapLeftTailProb (binaryRatingModel β hβ0 hβ1) g hi lo n := by
  rfl

/-- The same pair-selection identity holds for the source complement error. -/
theorem compactSamplingComplementError_eq_selected_source_pair
    {Seller : Type*} (β : Seller → ℝ)
    (hβ0 : ∀ θ, 0 ≤ β θ) (hβ1 : ∀ θ, β θ ≤ 1)
    (g : Seller → ℝ) (hi lo : Seller) (n : ℕ) :
    compactSamplingComplementError (β hi) (β lo) (hβ0 hi) (hβ1 hi) (hβ0 lo) (hβ1 lo)
        n (g hi, g lo) =
      twoSampleFloorPkComplementErrorProb (binaryRatingModel β hβ0 hβ1) g hi lo n := by
  rfl

end

end GJ19OptimalBinaryRatingSystems

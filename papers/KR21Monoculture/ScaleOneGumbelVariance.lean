import KR21Monoculture.UnitVarianceGumbelSource
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The variance of the literal scale-one Gumbel innovation

The KR21 Section 3.1 source model fixes iid noise with unit variance.
`GumbelVarianceTransport` already derives the MGF of `-log T`, for
`T ~ Exp(1)`, as `Γ(1-t)` on `t < 1`, proves its open domain of finite
exponential moments, and reduces its variance to the second Gamma derivative.

Here Euler's reflection formula supplies the remaining analytic value.
Differentiating `Γ(1-t) Γ(1+t) sin(πt) = πt` three times at zero isolates
the second logarithmic derivative, without a trigamma or variance premise.
First and second moment integrability are stated separately. The final
source-model bridge uses the existing proved scale/location/ranking transport.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology

namespace KR21Monoculture

noncomputable section

/-- The literal exponential-law log innovation has finite second moment. -/
theorem scaleOneGumbelInnovation_memLp_two :
    MemLp scaleOneGumbelInnovation 2 (expMeasure 1) := by
  exact memLp_of_mem_interior_integrableExpSet
    scaleOneGumbelInnovation_zero_mem_interior_integrableExpSet (2 : NNReal)

/-- Its first moment exists independently of evaluating its variance. -/
theorem scaleOneGumbelInnovation_integrable :
    Integrable scaleOneGumbelInnovation (expMeasure 1) := by
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  exact scaleOneGumbelInnovation_memLp_two.integrable (by norm_num)

/-- The square is integrable, so the variance is an actual finite log moment. -/
theorem scaleOneGumbelInnovation_sq_integrable :
    Integrable (fun x => scaleOneGumbelInnovation x ^ 2) (expMeasure 1) := by
  exact scaleOneGumbelInnovation_memLp_two.integrable_sq

private lemma gamma_one_sub_analyticAt_zero :
    AnalyticAt ℝ (fun t : ℝ => Real.Gamma (1 - t)) 0 := by
  apply (analyticAt_mgf
    scaleOneGumbelInnovation_zero_mem_interior_integrableExpSet).congr
  filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
  exact scaleOneGumbelInnovation_mgf_eq_Gamma t ht

private lemma gamma_one_sub_first_derivative :
    iteratedDeriv 1 (fun t : ℝ => Real.Gamma (1 - t)) 0 =
      Real.eulerMascheroniConstant := by
  have hin : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).sub
      (hasDerivAt_id 0) using 1
    simp
  have hgamma : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant)
      (1 - (0 : ℝ)) := by simpa using Real.hasDerivAt_Gamma_one
  have h := hgamma.comp 0 hin
  simpa [iteratedDeriv_one, Function.comp_def] using h.deriv

private lemma gamma_reflection_sine_near_zero :
    (fun t : ℝ => Real.Gamma (1 - t) * Real.Gamma (1 - (-t)) *
      Real.sin (Real.pi * t)) =ᶠ[𝓝 0] fun t => Real.pi * t := by
  filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0),
    eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)] with t hlow hhigh
  by_cases ht : t = 0
  · simp [ht]
  have hs : Real.sin (Real.pi * t) ≠ 0 := by
    by_cases hpos : 0 < t
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos)
        (by nlinarith [Real.pi_pos])).ne'
    · have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ht
      have hp := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (neg_pos.mpr hneg))
        (by nlinarith [Real.pi_pos] : Real.pi * (-t) < Real.pi)
      simpa only [mul_neg, Real.sin_neg, neg_ne_zero] using hp.ne'
  calc
    Real.Gamma (1 - t) * Real.Gamma (1 - (-t)) * Real.sin (Real.pi * t) =
        (t * (Real.Gamma t * Real.Gamma (1 - t))) * Real.sin (Real.pi * t) := by
      rw [sub_neg_eq_add, add_comm 1 t, Real.Gamma_add_one ht]
      ring
    _ = Real.pi * t := by
      rw [Real.Gamma_mul_Gamma_one_sub]
      calc
        (t * (Real.pi / Real.sin (Real.pi * t))) * Real.sin (Real.pi * t) =
            t * ((Real.pi / Real.sin (Real.pi * t)) * Real.sin (Real.pi * t)) := by ring
        _ = Real.pi * t := by rw [div_mul_cancel₀ _ hs]; ring

/-- Euler reflection determines the second Gamma special value needed for the
literal log-exponential variance; no value of that variance is assumed. -/
theorem gamma_one_sub_second_derivative_at_zero :
    iteratedDeriv 2 (fun t : ℝ => Real.Gamma (1 - t)) 0 =
      Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  let f : ℝ → ℝ := fun t => Real.Gamma (1 - t)
  let g : ℝ → ℝ := fun t => f t * f (-t)
  let s : ℝ → ℝ := fun t => Real.sin (Real.pi * t)
  have hf : ContDiffAt ℝ 3 f 0 := gamma_one_sub_analyticAt_zero.contDiffAt
  have hfn : ContDiffAt ℝ 3 (fun t => f (-t)) 0 := by
    have hinner : ContDiffAt ℝ 3 (fun t : ℝ => -t) 0 := contDiffAt_id.neg
    have houter : ContDiffAt ℝ 3 f (-(0 : ℝ)) := by simpa using hf
    exact houter.comp (0 : ℝ) hinner
  have hg : ContDiffAt ℝ 3 g 0 := hf.mul hfn
  have hs : ContDiffAt ℝ 3 s 0 := by
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : iteratedDeriv 1 f 0 = Real.eulerMascheroniConstant :=
    gamma_one_sub_first_derivative
  have hg0 : g 0 = 1 := by simp [g, hf0]
  have hg2 : iteratedDeriv 2 g 0 =
      2 * iteratedDeriv 2 f 0 - 2 * Real.eulerMascheroniConstant ^ 2 := by
    rw [show g = (fun t => f t * f (-t)) from rfl]
    rw [iteratedDeriv_fun_mul (hf.of_le (by norm_num)) (hfn.of_le (by norm_num))]
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero,
      iteratedDeriv_comp_neg, hf0, hf1, smul_eq_mul]
    ring
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : iteratedDeriv 1 s 0 = Real.pi := by
    rw [show s = (fun t => Real.sin (Real.pi * t)) from rfl,
      congrFun (iteratedDeriv_comp_const_mul Real.contDiff_sin Real.pi) 0]
    norm_num [iteratedDeriv_one, Real.deriv_sin]
  have hs2 : iteratedDeriv 2 s 0 = 0 := by
    rw [show s = (fun t => Real.sin (Real.pi * t)) from rfl,
      congrFun (iteratedDeriv_comp_const_mul Real.contDiff_sin Real.pi) 0]
    norm_num [show 2 = 2 * 1 by rfl, Real.iteratedDeriv_even_sin]
  have hs3 : iteratedDeriv 3 s 0 = -Real.pi ^ 3 := by
    rw [show s = (fun t => Real.sin (Real.pi * t)) from rfl,
      congrFun (iteratedDeriv_comp_const_mul Real.contDiff_sin Real.pi) 0]
    norm_num [show 3 = 2 * 1 + 1 by rfl, Real.iteratedDeriv_odd_sin]
  have hzero : iteratedDeriv 3 (fun t => g t * s t) 0 = 0 := by
    have heq : (fun t => g t * s t) =ᶠ[𝓝 0] fun t => Real.pi * t :=
      gamma_reflection_sine_near_zero
    rw [heq.iteratedDeriv_eq 3]
    rw [iteratedDeriv_const_mul_field Real.pi (fun t : ℝ => t)]
    norm_num [iteratedDeriv_fun_id]
  rw [iteratedDeriv_fun_mul hg hs] at hzero
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, hs0, hs1, hs2,
    hs3, hg0, hg2] at hzero
  change iteratedDeriv 2 f 0 = _
  have hp := Real.pi_pos
  nlinarith

/-- The actual analytic identity `Var[-log T] = π²/6`, with `T ~ Exp(1)`. -/
theorem scaleOneGumbelInnovation_variance_eq_pi_sq_div_six :
    Var[scaleOneGumbelInnovation; expMeasure 1] = Real.pi ^ 2 / 6 := by
  rw [scaleOneGumbelInnovation_variance_eq_Gamma_secondDerivative,
    gamma_one_sub_second_derivative_at_zero]
  ring

/-- The scalar pushforward law has the same now-evaluated variance. -/
theorem scaleOneGumbelMeasure_variance_eq_pi_sq_div_six :
    Var[id; scaleOneGumbelMeasure] = Real.pi ^ 2 / 6 := by
  rw [scaleOneGumbelMeasure_variance_eq_innovationVariance,
    scaleOneGumbelInnovation_variance_eq_pi_sq_div_six]

/-- Unit variance of the source's actual common-location noise law, with no
analytic certificate premise. -/
theorem sourceUnitVarianceGumbelMeasure_variance_one (location : ℝ) :
    Var[id; sourceUnitVarianceGumbelMeasure location] = 1 := by
  exact sourceUnitVarianceGumbelMeasure_variance_eq_one location
    scaleOneGumbelMeasure_variance_eq_pi_sq_div_six

/-- The literal iid source RUM has unit-variance coordinates and the already
proved Plackett--Luce temperature, without a variance hypothesis. -/
theorem sourceUnitVarianceGumbelRUM_source_model_unconditional
    {n : ℕ} (location : ℝ) {theta : ℝ} (htheta : 0 < theta)
    (value : Candidate n → ℝ) :
    (∀ i : Candidate n,
      Var[(fun epsilon : Candidate n → ℝ => epsilon i);
        sourceUnitVarianceGumbelNoiseLaw (n := n) location] = 1) ∧
      sourceUnitVarianceGumbelRUMRankingPMF location theta value =
        plackettLuceRankingPMF (theta / unitVarianceGumbelScale) value := by
  exact sourceUnitVarianceGumbelRUM_source_model location htheta value
    scaleOneGumbelMeasure_variance_eq_pi_sq_div_six

end

end KR21Monoculture

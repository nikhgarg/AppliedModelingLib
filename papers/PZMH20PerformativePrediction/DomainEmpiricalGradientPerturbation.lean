import PZMH20PerformativePrediction.DomainRelativeRGD
import AppliedModelingLib.Foundations.Probability.EmpiricalMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Domain Empirical Gradient Perturbation -/

namespace PZMH20PerformativePrediction.DomainRelative

open AppliedModelingLib MeasureTheory
open scoped ENNReal

variable {Parameter Data : Type*}
variable [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
variable [CompleteSpace Parameter] {domain : Set Parameter}

/-- The finite gradient average at a feasible deployed parameter. -/
noncomputable def empiricalGradientOn (gradient : Data → domain → Parameter)
    {sampleCount : ℕ} (sample : Fin sampleCount → Data) (deployed : domain) : Parameter :=
  (sampleCount : ℝ)⁻¹ • ∑ index, gradient (sample index) deployed

/-- The realized-sample gradient step projected onto the feasible domain. -/
noncomputable def sampledUpdateOn (gradient : Data → domain → Parameter)
    (hnonempty : domain.Nonempty) (hclosed : IsClosed domain) (hconvex : Convex ℝ domain)
    (stepSize : ℝ) {sampleCount : ℕ} (sample : Fin sampleCount → Data)
    (deployed : domain) : domain :=
  ⟨hilbertProjection domain hnonempty hclosed hconvex
    ((deployed : Parameter) - stepSize • empiricalGradientOn gradient sample deployed),
    hilbertProjection_mem domain hnonempty hclosed hconvex _⟩

variable [MeasurableSpace Data] [MetricSpace Data] [OpensMeasurableSpace Data]
variable [SecondCountableTopology Data]

/-- A data-Lipschitz gradient is automatically integrable under every nonempty
finite empirical law. Only the population integral needs a moment hypothesis. -/
theorem integrable_empirical_gradientOn
    (gradient : Data → domain → Parameter) (smoothness : NNReal)
    {sampleCount : ℕ} (hcount : 0 < sampleCount) (sample : Fin sampleCount → Data)
    (deployed : domain)
    (hdata : ∀ first second,
      ‖gradient first deployed - gradient second deployed‖ ≤
        (smoothness : ℝ) * dist first second) :
    Integrable (fun datum => gradient datum deployed)
      (empiricalSampleProbabilityMeasureOfPos hcount sample : Measure Data) := by
  letI : Nonempty (Fin sampleCount) := Fin.pos_iff_nonempty.mp hcount
  have hLip : LipschitzWith smoothness (fun datum => gradient datum deployed) := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    simpa only [dist_eq_norm] using hdata first second
  change Integrable _ ((PMF.uniformOfFintype (Fin sampleCount)).map sample).toMeasure
  rw [← PMF.toMeasure_map sample (PMF.uniformOfFintype (Fin sampleCount))
    (measurable_of_finite sample)]
  exact (integrable_map_measure hLip.continuous.aestronglyMeasurable
    (measurable_of_finite sample).aemeasurable).mpr Integrable.of_finite

/-- The finite average agrees with the Bochner integral under the empirical law. -/
theorem empiricalGradientOn_eq_integral
    (gradient : Data → domain → Parameter) (smoothness : NNReal)
    {sampleCount : ℕ} (hcount : 0 < sampleCount) (sample : Fin sampleCount → Data)
    (deployed : domain)
    (hdata : ∀ first second,
      ‖gradient first deployed - gradient second deployed‖ ≤
        (smoothness : ℝ) * dist first second) :
    empiricalGradientOn gradient sample deployed =
      ∫ datum, gradient datum deployed
        ∂(empiricalSampleProbabilityMeasureOfPos hcount sample : Measure Data) := by
  letI : Nonempty (Fin sampleCount) := Fin.pos_iff_nonempty.mp hcount
  have hLip : LipschitzWith smoothness (fun datum => gradient datum deployed) := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    simpa only [dist_eq_norm] using hdata first second
  change _ = ∫ datum, gradient datum deployed
    ∂((PMF.uniformOfFintype (Fin sampleCount)).map sample).toMeasure
  rw [← PMF.toMeasure_map sample (PMF.uniformOfFintype (Fin sampleCount))
    (measurable_of_finite sample)]
  rw [integral_map (measurable_of_finite sample).aemeasurable
    hLip.continuous.aestronglyMeasurable, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [← Finset.smul_sum]
  rfl

/-- The empirical gradient perturbation depends only on data smoothness at the
actual deployed parameter. The zero-smoothness case is included. -/
theorem norm_empiricalGradientOn_sub_frozenGradient_le_of_wassersteinOne
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (smoothness : NNReal)
    {sampleCount : ℕ} (hcount : 0 < sampleCount) (sample : Fin sampleCount → Data)
    (deployed : domain)
    (hdata : ∀ first second,
      ‖gradient first deployed - gradient second deployed‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : Integrable (fun datum => gradient datum deployed)
      (model.dataLaw deployed : Measure Data))
    {wassersteinBudget : ℝ} (hbudget : 0 ≤ wassersteinBudget)
    (hWasserstein : ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed) ≤
        ENNReal.ofReal wassersteinBudget) :
    ‖empiricalGradientOn gradient sample deployed -
      frozenGradient model gradient deployed deployed‖ ≤
        (smoothness : ℝ) * wassersteinBudget := by
  rw [empiricalGradientOn_eq_integral gradient smoothness hcount sample deployed hdata,
    frozenGradient]
  by_cases hzero : smoothness = 0
  · let anchor : Data := sample ⟨0, hcount⟩
    have hconstant : (fun datum => gradient datum deployed) =
        (fun _ => gradient anchor deployed) := by
      funext datum
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have hbound := hdata datum anchor
      exact le_antisymm (by simpa only [hzero, NNReal.coe_zero, zero_mul] using hbound)
        (norm_nonneg _)
    rw [hconstant]
    simp [hzero]
  have hLip : LipschitzWith smoothness (fun datum => gradient datum deployed) := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    simpa only [dist_eq_norm] using hdata first second
  have htransport :=
    ProbabilityCoupling.ofReal_norm_integral_sub_le_lipschitz_wassersteinOne hLip hzero
      (integrable_empirical_gradientOn gradient smoothness hcount sample deployed hdata)
      hintegrable
  have hproduct : (smoothness : ℝ≥0∞) * ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed) ≤
      ENNReal.ofReal ((smoothness : ℝ) * wassersteinBudget) := by
    calc
      _ ≤ (smoothness : ℝ≥0∞) * ENNReal.ofReal wassersteinBudget :=
        mul_le_mul_right hWasserstein _
      _ = _ := by
        rw [ENNReal.ofReal_mul smoothness.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg smoothness.coe_nonneg hbudget)).mp (htransport.trans hproduct)

theorem dist_sampledUpdateOn_rgdUpdateOn_le_gradient_error
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter)
    (hnonempty : domain.Nonempty) (hclosed : IsClosed domain) (hconvex : Convex ℝ domain)
    (stepSize : ℝ) (hstepNonneg : 0 ≤ stepSize)
    {sampleCount : ℕ} (sample : Fin sampleCount → Data) (deployed : domain) :
    dist (sampledUpdateOn gradient hnonempty hclosed hconvex stepSize sample deployed)
      (rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize deployed) ≤
      stepSize * ‖empiricalGradientOn gradient sample deployed -
        frozenGradient model gradient deployed deployed‖ := by
  have hprojection := (hilbertProjection_lipschitzWith_one domain hnonempty hclosed hconvex).dist_le_mul
      ((deployed : Parameter) - stepSize • empiricalGradientOn gradient sample deployed)
      ((deployed : Parameter) - stepSize • frozenGradient model gradient deployed deployed)
  change dist (hilbertProjection domain hnonempty hclosed hconvex _) _ ≤ _
  calc
    _ ≤ dist ((deployed : Parameter) - stepSize • empiricalGradientOn gradient sample deployed)
        ((deployed : Parameter) - stepSize • frozenGradient model gradient deployed deployed) := by
      simpa only [NNReal.coe_one, one_mul] using hprojection
    _ = _ := by
      rw [dist_eq_norm,
        show ((deployed : Parameter) - stepSize • empiricalGradientOn gradient sample deployed) -
            ((deployed : Parameter) - stepSize • frozenGradient model gradient deployed deployed) =
          stepSize • (frozenGradient model gradient deployed deployed -
            empiricalGradientOn gradient sample deployed) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hstepNonneg, norm_sub_rev]

/-- On the feasible parameter set, a Wasserstein budget gives the empirical
projected-gradient error `η β budget`, with no off-domain gradient assumptions. -/
theorem dist_sampledUpdateOn_rgdUpdateOn_le_of_wassersteinOne
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter)
    (hnonempty : domain.Nonempty) (hclosed : IsClosed domain) (hconvex : Convex ℝ domain)
    (stepSize : ℝ) (hstepNonneg : 0 ≤ stepSize) (smoothness : NNReal)
    {sampleCount : ℕ} (hcount : 0 < sampleCount) (sample : Fin sampleCount → Data)
    (deployed : domain)
    (hdata : ∀ first second,
      ‖gradient first deployed - gradient second deployed‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : Integrable (fun datum => gradient datum deployed)
      (model.dataLaw deployed : Measure Data))
    {wassersteinBudget : ℝ} (hbudget : 0 ≤ wassersteinBudget)
    (hWasserstein : ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed) ≤
        ENNReal.ofReal wassersteinBudget) :
    dist (sampledUpdateOn gradient hnonempty hclosed hconvex stepSize sample deployed)
      (rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize deployed) ≤
      stepSize * (smoothness : ℝ) * wassersteinBudget := by
  exact (dist_sampledUpdateOn_rgdUpdateOn_le_gradient_error model gradient
    hnonempty hclosed hconvex stepSize hstepNonneg sample deployed).trans
      (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left
        (norm_empiricalGradientOn_sub_frozenGradient_le_of_wassersteinOne model gradient
          smoothness hcount sample deployed hdata hintegrable hbudget hWasserstein) hstepNonneg))

end PZMH20PerformativePrediction.DomainRelative

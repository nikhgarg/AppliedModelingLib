import PZMH20PerformativePrediction.DomainEmpiricalGradientPerturbation
import PZMH20PerformativePrediction.SourceDataSupportTransport

/-!
# Empirical gradient error with regularity only on the source data set

A finite empirical law is a finite sum of Dirac masses. Its gradient integral
and finite average therefore agree without any regularity at unused data
points. The common-support W₁ estimate then needs the data-coordinate part of
A1 only on the source set carrying the population and the actual observations.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportEmpiricalGradient

open AppliedModelingLib MeasureTheory DomainRelative SourceDataSupportTransport
open scoped ENNReal

variable {Data Parameter : Type*} [MeasurableSpace Data] [MeasurableSingletonClass Data]
variable [NormedAddCommGroup Parameter] [CompleteSpace Parameter]

section FiniteAtomic
variable [NormedSpace ℝ Parameter]

/-- The actual uniform-index empirical law is the indicated finite atomic law. -/
theorem empirical_measure_eq_sum_dirac
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data) :
    (empiricalSampleProbabilityMeasureOfPos hcount sample : Measure Data) =
      Measure.sum (fun index : Fin count =>
        (count : ℝ≥0∞)⁻¹ • Measure.dirac (sample index)) := by
  classical
  letI : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp hcount
  change ((PMF.uniformOfFintype (Fin count)).map sample).toMeasure = _
  ext S hS
  rw [PMF.toMeasure_map_apply sample (PMF.uniformOfFintype (Fin count)) S
    (measurable_of_finite sample) hS]
  rw [PMF.toMeasure_apply _ (hS.preimage (measurable_of_finite sample))]
  rw [Measure.sum_apply _ hS]
  apply tsum_congr
  intro index
  by_cases hi : sample index ∈ S <;>
    simp [Measure.smul_apply, Measure.dirac_apply, Set.indicator, hi,
      PMF.uniformOfFintype_apply]

omit [CompleteSpace Parameter] [NormedSpace ℝ Parameter] in
/-- Every finite empirical gradient is integrable, even if its ambient
extension is neither measurable nor Lipschitz. -/
theorem integrable_empirical (f : Data → Parameter)
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data) :
    Integrable f (empiricalSampleProbabilityMeasureOfPos hcount sample : Measure Data) := by
  rw [empirical_measure_eq_sum_dirac hcount sample]
  exact integrable_sum_dirac (by intro index; simp [Nat.ne_of_gt hcount]) Summable.of_finite

/-- The empirical integral is its actual finite average; no ambient
gradient measurability or smoothness is supplied. -/
theorem integral_empirical_eq_average (f : Data → Parameter)
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data) :
    (∫ datum, f datum ∂(empiricalSampleProbabilityMeasureOfPos hcount sample : Measure Data)) =
      (count : ℝ)⁻¹ • ∑ index, f (sample index) := by
  rw [empirical_measure_eq_sum_dirac hcount sample]
  rw [integral_sum_dirac_eq_tsum (by intro index; simp [Nat.ne_of_gt hcount]) Summable.of_finite,
    tsum_fintype]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact (Finset.smul_sum).symm

/-- A source set containing the observations carries the empirical law,
without requiring that the entire source set be measurable. -/
theorem ae_empirical_mem {S : Set Data}
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data)
    (hsample : ∀ index, sample index ∈ S) :
    ∀ᵐ datum ∂(empiricalSampleProbabilityMeasureOfPos hcount sample : Measure Data),
      datum ∈ S := by
  rw [empirical_measure_eq_sum_dirac hcount sample]
  apply Measure.ae_sum_iff.mpr
  intro index
  exact Measure.ae_smul_measure (by simpa using hsample index) _

end FiniteAtomic

variable [InnerProductSpace ℝ Parameter] {domain : Set Parameter}
variable [MetricSpace Data] [OpensMeasurableSpace Data] [SecondCountableTopology Data]

/-- The actual empirical gradient error uses smoothness only on a common
source data set. Zero smoothness is included. -/
theorem norm_empiricalGradientOn_sub_frozenGradient_le_on_set
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) {S : Set Data} (smoothness : NNReal)
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data)
    (deployed : domain)
    (hsample : ∀ index, sample index ∈ S)
    (hpopulation : ∀ᵐ datum ∂(model.dataLaw deployed : Measure Data), datum ∈ S)
    (hdata : ∀ first ∈ S, ∀ second ∈ S,
      ‖gradient first deployed - gradient second deployed‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : Integrable (fun datum => gradient datum deployed)
      (model.dataLaw deployed : Measure Data))
    {budget : ℝ} (hbudget : 0 ≤ budget)
    (hWasserstein : ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed) ≤
        ENNReal.ofReal budget) :
    ‖empiricalGradientOn gradient sample deployed - frozenGradient model gradient deployed deployed‖ ≤
      (smoothness : ℝ) * budget := by
  have hmean : empiricalGradientOn gradient sample deployed =
      ∫ datum, gradient datum deployed
        ∂(empiricalSampleProbabilityMeasureOfPos hcount sample : Measure Data) := by
    exact (integral_empirical_eq_average (fun datum => gradient datum deployed) hcount sample).symm
  rw [hmean, frozenGradient]
  have hempirical := ae_empirical_mem hcount sample hsample
  by_cases hzero : smoothness = 0
  · let anchor : Data := sample ⟨0, hcount⟩
    have hconstant : ∀ datum ∈ S, gradient datum deployed = gradient anchor deployed := by
      intro datum hdatum
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have hbound := hdata datum hdatum anchor (hsample ⟨0, hcount⟩)
      exact le_antisymm (by simpa only [hzero, NNReal.coe_zero, zero_mul] using hbound)
        (norm_nonneg _)
    have he : (fun datum => gradient datum deployed) =ᵐ[
        (empiricalSampleProbabilityMeasureOfPos hcount sample : Measure Data)]
        (fun _ => gradient anchor deployed) := hempirical.mono (fun _ hx => hconstant _ hx)
    have hp : (fun datum => gradient datum deployed) =ᵐ[
        (model.dataLaw deployed : Measure Data)] (fun _ => gradient anchor deployed) :=
      hpopulation.mono (fun _ hx => hconstant _ hx)
    rw [integral_congr_ae he, integral_congr_ae hp]
    simp [hzero]
  have hLip : LipschitzOnWith smoothness (fun datum => gradient datum deployed) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro first hfirst second hsecond
    simpa only [dist_eq_norm] using hdata first hfirst second hsecond
  have htransport := ofReal_norm_integral_sub_le_lipschitzOn_wassersteinOne hLip hzero
    hempirical hpopulation (integrable_empirical _ hcount sample) hintegrable
  have hproduct : (smoothness : ℝ≥0∞) * ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed) ≤
      ENNReal.ofReal ((smoothness : ℝ) * budget) := by
    calc
      _ ≤ (smoothness : ℝ≥0∞) * ENNReal.ofReal budget := mul_le_mul_right hWasserstein _
      _ = _ := by
        rw [ENNReal.ofReal_mul smoothness.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg smoothness.coe_nonneg hbudget)).mp (htransport.trans hproduct)

/-- Hilbert projection transfers the source-support gradient error to the
actual feasible sampled update. -/
theorem dist_sampledUpdateOn_rgdUpdateOn_le_on_set
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) {S : Set Data}
    (hnonempty : domain.Nonempty) (hclosed : IsClosed domain) (hconvex : Convex ℝ domain)
    (stepSize : ℝ) (hstep : 0 ≤ stepSize) (smoothness : NNReal)
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data) (deployed : domain)
    (hsample : ∀ index, sample index ∈ S)
    (hpopulation : ∀ᵐ datum ∂(model.dataLaw deployed : Measure Data), datum ∈ S)
    (hdata : ∀ first ∈ S, ∀ second ∈ S,
      ‖gradient first deployed - gradient second deployed‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : Integrable (fun datum => gradient datum deployed)
      (model.dataLaw deployed : Measure Data))
    {budget : ℝ} (hbudget : 0 ≤ budget)
    (hWasserstein : ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed) ≤
        ENNReal.ofReal budget) :
    dist (sampledUpdateOn gradient hnonempty hclosed hconvex stepSize sample deployed)
      (rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize deployed) ≤
      stepSize * (smoothness : ℝ) * budget := by
  exact (dist_sampledUpdateOn_rgdUpdateOn_le_gradient_error model gradient hnonempty hclosed
    hconvex stepSize hstep sample deployed).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (norm_empiricalGradientOn_sub_frozenGradient_le_on_set model gradient smoothness
          hcount sample deployed hsample hpopulation hdata hintegrable hbudget hWasserstein) hstep)

theorem norm_empiricalGradientOn_sub_frozenGradient_le_on_inducedDataSupport
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (smoothness : NNReal)
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data) (deployed : domain)
    (hsample : ∀ index, sample index ∈ inducedDataSupport model.dataLaw)
    (hdata : ∀ first ∈ inducedDataSupport model.dataLaw,
      ∀ second ∈ inducedDataSupport model.dataLaw,
      ‖gradient first deployed - gradient second deployed‖ ≤
        (smoothness : ℝ) * dist first second)
    (hintegrable : Integrable (fun datum => gradient datum deployed)
      (model.dataLaw deployed : Measure Data))
    {budget : ℝ} (hbudget : 0 ≤ budget)
    (hWasserstein : ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed) ≤
        ENNReal.ofReal budget) :
    ‖empiricalGradientOn gradient sample deployed - frozenGradient model gradient deployed deployed‖ ≤
      (smoothness : ℝ) * budget :=
  norm_empiricalGradientOn_sub_frozenGradient_le_on_set model gradient smoothness hcount sample
    deployed hsample (ae_mem_inducedDataSupport model.dataLaw deployed)
    hdata hintegrable hbudget hWasserstein

end PZMH20PerformativePrediction.SourceDataSupportEmpiricalGradient

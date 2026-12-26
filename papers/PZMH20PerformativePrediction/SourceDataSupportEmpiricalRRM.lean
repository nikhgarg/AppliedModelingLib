import PZMH20PerformativePrediction.SourceDataSupportMinimizers
import PZMH20PerformativePrediction.SourceDataSupportEmpiricalGradient

/-!
# Empirical retraining under assumptions on the source support

Finite observations in the population support union carry an integrable
empirical loss. Two quadratic minimizing-risk gaps are compared through the
current deployed law. The resulting one-step error bound needs neither a
population retraining optimizer nor an integrable population gradient.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportEmpiricalRRM

open AppliedModelingLib MeasureTheory SourceDataSupportTransport
open SourceDataSupportExpectedRisk SourceDataSupportRRM SourceDataSupportMinimizers
open SourceDataSupportEmpiricalGradient

variable {Parameter Data : Type*}
variable [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
variable [CompleteSpace Parameter] [MeasurableSpace Data] [MetricSpace Data]
variable [MeasurableSingletonClass Data]
variable [SecondCountableTopology Data] {domain : Set Parameter}

omit [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
  [CompleteSpace Parameter] [MetricSpace Data]
  [SecondCountableTopology Data] in
/-- The frozen risk under the actual empirical law is its finite loss average. -/
theorem source_empiricalRisk_eq_average
    (model : MeasurePerformativeModelOn Parameter Data domain)
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data) (parameter : domain) :
    frozenRisk model (empiricalSampleProbabilityMeasureOfPos hcount sample) parameter =
      (count : ℝ)⁻¹ * ∑ index, model.loss (sample index) parameter := by
  simpa only [frozenRisk,smul_eq_mul] using
    integral_empirical_eq_average (fun datum => model.loss datum parameter) hcount sample

/-- A finite empirical minimizer is close to the minimizer of a supported
population law, with the source β/γ Wasserstein coefficient. -/
theorem source_norm_empiricalMinimizer_sub_population_le
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    (smoothness : NNReal) {modulus : ℝ} (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hdata : ∀ left ∈ inducedDataSupport model.dataLaw,
      ∀ right ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient left parameter-gradient right parameter‖ ≤ (smoothness : ℝ)*dist left right)
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data)
    (hsample : ∀ index, sample index ∈ inducedDataSupport model.dataLaw)
    (deployed next populationNext : domain)
    (hempirical : ∀ candidate : domain,
      (count : ℝ)⁻¹ * ∑ index, model.loss (sample index) next ≤
        (count : ℝ)⁻¹ * ∑ index, model.loss (sample index) candidate)
    (hpopulation : ∀ candidate,
      model.decoupledPerformativeRisk deployed populationNext ≤
        model.decoupledPerformativeRisk deployed candidate)
    (hfinite : (ProbabilityCoupling.expectedDistanceCosts
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed)).Nonempty) :
    ‖(next : Parameter)-(populationNext : Parameter)‖ ≤ (smoothness : ℝ)/modulus*
      ProbabilityCoupling.wassersteinOneReal
        (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed) hfinite := by
  apply source_norm_minimizers_sub_le_wasserstein model gradient hconvex smoothness hmodulus
    hstrong hdata _ _ (ae_empirical_mem hcount sample hsample)
    (ae_mem_inducedDataSupport model.dataLaw deployed)
    (fun parameter => integrable_empirical (fun datum => model.loss datum parameter) hcount sample)
    (model.loss_integrable deployed) next populationNext ?_ hpopulation hfinite
  intro candidate
  simpa only [source_empiricalRisk_eq_average] using hempirical candidate

/-- One actual sampled minimization step contracts toward a stable parameter,
up to β/γ times the empirical Wasserstein error. No population optimizer or
gradient-integrability hypothesis is required. -/
theorem source_dist_empiricalMinimizer_stable_le
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    (smoothness : NNReal) {modulus sensitivity error : ℝ} (hmodulus : 0 < modulus)
    (herror : 0 ≤ error)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hdata : ∀ left ∈ inducedDataSupport model.dataLaw,
      ∀ right ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient left parameter-gradient right parameter‖ ≤ (smoothness : ℝ)*dist left right)
    (hsensitive : model.IsWassersteinSensitive sensitivity)
    {count : ℕ} (hcount : 0 < count) (sample : Fin count → Data)
    (hsample : ∀ index, sample index ∈ inducedDataSupport model.dataLaw)
    (deployed next stable : domain)
    (hempirical : ∀ candidate : domain,
      (count : ℝ)⁻¹ * ∑ index, model.loss (sample index) next ≤
        (count : ℝ)⁻¹ * ∑ index, model.loss (sample index) candidate)
    (hstable : ∀ candidate,
      model.decoupledPerformativeRisk stable stable ≤
        model.decoupledPerformativeRisk stable candidate)
    (hfinite : (ProbabilityCoupling.expectedDistanceCosts
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed)).Nonempty)
    (herrorBound : ProbabilityCoupling.wassersteinOneReal
      (empiricalSampleProbabilityMeasureOfPos hcount sample) (model.dataLaw deployed) hfinite ≤ error) :
    dist (next : Parameter) (stable : Parameter) ≤
      (sensitivity*(smoothness : ℝ)/modulus)*dist (deployed : Parameter) (stable : Parameter)+
        ((smoothness : ℝ)/modulus)*error := by
  classical
  let empirical := empiricalSampleProbabilityMeasureOfPos hcount sample
  have hi (parameter : domain) :
      Integrable (fun datum => model.loss datum parameter) (empirical : Measure Data) :=
    integrable_empirical _ hcount sample
  have heMin : IsMinOn (fun parameter => ∫ datum,
      (model.extend next).loss datum parameter ∂(empirical : Measure Data)) domain next := by
    intro candidate hcandidate
    have hm := hempirical ⟨candidate,hcandidate⟩
    rw [← source_empiricalRisk_eq_average model hcount sample next,
      ← source_empiricalRisk_eq_average model hcount sample ⟨candidate,hcandidate⟩] at hm
    simpa [frozenRisk,empirical,MeasurePerformativeModelOn.extend,next.property,hcandidate] using hm
  have hsMin : IsMinOn
      (measureDecoupledPerformativeRisk (model.extend stable) stable) domain stable := by
    intro candidate hcandidate
    change measureDecoupledPerformativeRisk (model.extend stable) stable stable ≤
      measureDecoupledPerformativeRisk (model.extend stable) stable candidate
    simpa only [model.decoupledPerformativeRisk_extend stable stable stable,
      model.decoupledPerformativeRisk_extend stable stable ⟨candidate,hcandidate⟩]
        using hstable ⟨candidate,hcandidate⟩
  have hleft := (source_frozenRisk_strongConvexOn model gradient hconvex hstrong empirical
    (ae_empirical_mem hcount sample hsample) hi next).quadratic_gap_le_of_isMinOn
      next.property stable.property heMin
  have hright := (source_risk_strongConvexOn model gradient hconvex hstrong stable).quadratic_gap_le_of_isMinOn
    stable.property next.property hsMin
  simp only [MeasurePerformativeModelOn.extend,next.property,stable.property,dif_pos] at hleft
  simp only [model.decoupledPerformativeRisk_extend] at hright
  rw [norm_sub_rev (stable : Parameter) (next : Parameter)] at hleft
  have heShift := source_abs_frozenRisk_increment_shift_le model gradient hconvex smoothness
    hstrong hdata empirical (model.dataLaw deployed) (ae_empirical_mem hcount sample hsample)
    (ae_mem_inducedDataSupport model.dataLaw deployed) hi (model.loss_integrable deployed)
    next stable hfinite
  rcases hsensitive deployed stable with ⟨hpopulationFinite,hpopulationBound⟩
  have hpShift := source_abs_risk_increment_shift_le model gradient hconvex smoothness
    hstrong hdata deployed stable next stable hpopulationFinite
  rw [norm_sub_rev (stable : Parameter) (next : Parameter)] at heShift hpShift
  have heUpper := (abs_le.mp heShift).2.trans
    (mul_le_mul_of_nonneg_left herrorBound (mul_nonneg smoothness.coe_nonneg (norm_nonneg _)))
  have hpUpper := (abs_le.mp hpShift).2.trans
    (mul_le_mul_of_nonneg_left hpopulationBound
      (mul_nonneg smoothness.coe_nonneg (norm_nonneg _)))
  simp only [dist_eq_norm] at hpUpper
  have hquad : modulus*‖(next : Parameter)-(stable : Parameter)‖^2 ≤
      ((smoothness : ℝ)*‖(next : Parameter)-(stable : Parameter)‖)*
        (error+sensitivity*‖(deployed : Parameter)-(stable : Parameter)‖) := by
    dsimp [frozenRisk] at heUpper
    dsimp [MeasurePerformativeModelOn.decoupledPerformativeRisk] at hpUpper hright
    linarith
  by_cases heq : ‖(next : Parameter)-(stable : Parameter)‖ = 0
  · simp only [dist_eq_norm,heq]
    have hw : 0 ≤ ProbabilityCoupling.wassersteinOneReal
        (model.dataLaw deployed) (model.dataLaw stable) hpopulationFinite := by
      apply le_csInf hpopulationFinite
      rintro cost ⟨coupling,_,rfl⟩
      exact integral_nonneg fun _ => dist_nonneg
    have hpNonneg := hw.trans hpopulationBound
    simp only [dist_eq_norm] at hpNonneg
    have hsum := add_nonneg herror hpNonneg
    have hnonneg := mul_nonneg (div_nonneg smoothness.coe_nonneg hmodulus.le) hsum
    calc
      0 ≤ (smoothness : ℝ)/modulus*
          (error+sensitivity*‖(deployed : Parameter)-(stable : Parameter)‖) := hnonneg
      _ = _ := by ring
  have hp : 0 < ‖(next : Parameter)-(stable : Parameter)‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm heq)
  have hc : modulus*‖(next : Parameter)-(stable : Parameter)‖ ≤
      (smoothness : ℝ)*(error+sensitivity*‖(deployed : Parameter)-(stable : Parameter)‖) := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hquad]
  rw [dist_eq_norm,dist_eq_norm]
  calc
    _ ≤ ((smoothness : ℝ)*(error+sensitivity*‖(deployed : Parameter)-(stable : Parameter)‖))/modulus :=
      (le_div_iff₀ hmodulus).mpr (by nlinarith only [hc])
    _ = _ := by ring

end PZMH20PerformativePrediction.SourceDataSupportEmpiricalRRM

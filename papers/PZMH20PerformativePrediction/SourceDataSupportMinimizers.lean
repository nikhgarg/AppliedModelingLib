import PZMH20PerformativePrediction.SourceDataSupportRRM

/-!
# Frozen minimizers under data laws carried by the source set

The empirical data law need not itself occur among the deployed population
laws. Strong convexity can nevertheless be integrated against it because its
observations belong to the same source set. Comparing two minimizing risks
then uses transport of loss increments, without integrating a gradient.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportMinimizers

open AppliedModelingLib MeasureTheory SourceDataSupportTransport
open SourceDataSupportExpectedRisk SourceDataSupportRRM

variable {Parameter Data : Type*}
variable [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
variable [CompleteSpace Parameter] [MeasurableSpace Data] [MetricSpace Data]
variable [SecondCountableTopology Data] {domain : Set Parameter}

/-- Expected loss on the original feasible parameter set under any data law. -/
noncomputable def frozenRisk
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (law : ProbabilityMeasure Data) (parameter : domain) : ℝ :=
  ∫ datum, model.loss datum parameter ∂(law : Measure Data)

omit [CompleteSpace Parameter] in
/-- Source A2 integrates against any probability law carried by the source
set. Only the losses must be integrable. -/
theorem source_frozenRisk_strongConvexOn
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    {modulus : ℝ} (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (law : ProbabilityMeasure Data)
    (hsupport : ∀ᵐ datum ∂(law : Measure Data), datum ∈ inducedDataSupport model.dataLaw)
    (hintegrable : ∀ parameter : domain,
      Integrable (fun datum => model.loss datum parameter) (law : Measure Data))
    (anchor : domain) :
    StrongConvexOn domain modulus
      (fun parameter => ∫ datum, (model.extend anchor).loss datum parameter
        ∂(law : Measure Data)) := by
  classical
  let M := model.extend anchor
  have hi (parameter : Parameter) :
      Integrable (fun datum => M.loss datum parameter) (law : Measure Data) := by
    by_cases hparameter : parameter ∈ domain
    · simpa [M,MeasurePerformativeModelOn.extend,hparameter] using
        hintegrable ⟨parameter,hparameter⟩
    · simp [M,MeasurePerformativeModelOn.extend,hparameter]
  refine ⟨hconvex, ?_⟩
  intro first hfirst second hsecond a b ha hb hab
  let curvature := a*b*(modulus/2*‖first-second‖^2)
  have hc : Integrable (fun _ : Data => curvature) (law : Measure Data) := integrable_const _
  have hr := ((hi first).const_mul a |>.add ((hi second).const_mul b)).sub hc
  have havg := integral_mono_ae (hi (a • first+b • second)) hr (by
    filter_upwards [hsupport] with datum hdatum
    simpa only [M,smul_eq_mul,curvature] using
      (source_loss_strongConvexOn model gradient hconvex hstrong anchor hdatum).2
        hfirst hsecond ha hb hab)
  change (∫ datum, M.loss datum (a • first+b • second) ∂(law : Measure Data)) ≤
    a*(∫ datum, M.loss datum first ∂(law : Measure Data))+
      b*(∫ datum, M.loss datum second ∂(law : Measure Data))-curvature
  calc
    _ ≤ ∫ datum, a*M.loss datum first+b*M.loss datum second-curvature
        ∂(law : Measure Data) := havg
    _ = _ := by
      have hsub : (∫ datum, a*M.loss datum first+b*M.loss datum second-curvature
          ∂(law : Measure Data)) =
          (∫ datum, a*M.loss datum first+b*M.loss datum second ∂(law : Measure Data))-
            ∫ _ : Data, curvature ∂(law : Measure Data) :=
        integral_sub ((hi first).const_mul a |>.add ((hi second).const_mul b)) hc
      have hadd : (∫ datum, a*M.loss datum first+b*M.loss datum second
          ∂(law : Measure Data)) =
          (∫ datum, a*M.loss datum first ∂(law : Measure Data))+
            (∫ datum, b*M.loss datum second ∂(law : Measure Data)) :=
        integral_add ((hi first).const_mul a) ((hi second).const_mul b)
      rw [hsub,hadd,integral_const_mul,integral_const_mul,integral_const]
      simp

omit [SecondCountableTopology Data] in
/-- Transport of a loss increment between arbitrary supported data laws. -/
theorem source_abs_frozenRisk_increment_shift_le
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    (smoothness : NNReal) {modulus : ℝ}
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hdata : ∀ left ∈ inducedDataSupport model.dataLaw,
      ∀ right ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient left parameter-gradient right parameter‖ ≤ (smoothness : ℝ)*dist left right)
    (firstLaw secondLaw : ProbabilityMeasure Data)
    (hfirstSupport : ∀ᵐ datum ∂(firstLaw : Measure Data),
      datum ∈ inducedDataSupport model.dataLaw)
    (hsecondSupport : ∀ᵐ datum ∂(secondLaw : Measure Data),
      datum ∈ inducedDataSupport model.dataLaw)
    (hfirstInt : ∀ parameter : domain,
      Integrable (fun datum => model.loss datum parameter) (firstLaw : Measure Data))
    (hsecondInt : ∀ parameter : domain,
      Integrable (fun datum => model.loss datum parameter) (secondLaw : Measure Data))
    (first second : domain)
    (hfinite : (ProbabilityCoupling.expectedDistanceCosts firstLaw secondLaw).Nonempty) :
    |(frozenRisk model firstLaw second-frozenRisk model firstLaw first)-
      (frozenRisk model secondLaw second-frozenRisk model secondLaw first)| ≤
      ((smoothness : ℝ)*‖(second : Parameter)-(first : Parameter)‖)*
        ProbabilityCoupling.wassersteinOneReal firstLaw secondLaw hfinite := by
  have h := norm_integral_sub_le_lipschitzOn_wassersteinOneReal
    (source_loss_increment_lipschitzOn model gradient hconvex smoothness hstrong hdata first second)
    hfirstSupport hsecondSupport
    ((hfirstInt second).sub (hfirstInt first))
    ((hsecondInt second).sub (hsecondInt first)) hfinite
  simpa only [frozenRisk,integral_sub (hfirstInt second) (hfirstInt first),
    integral_sub (hsecondInt second) (hsecondInt first),
    Real.norm_eq_abs,NNReal.coe_mul,coe_nnnorm] using h

/-- The constrained minimizers of two supported risks differ by at most
β/γ times their W₁ distance. The laws may be empirical. -/
theorem source_norm_minimizers_sub_le_wasserstein
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    (smoothness : NNReal) {modulus : ℝ} (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hdata : ∀ left ∈ inducedDataSupport model.dataLaw,
      ∀ right ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient left parameter-gradient right parameter‖ ≤ (smoothness : ℝ)*dist left right)
    (firstLaw secondLaw : ProbabilityMeasure Data)
    (hfirstSupport : ∀ᵐ datum ∂(firstLaw : Measure Data),
      datum ∈ inducedDataSupport model.dataLaw)
    (hsecondSupport : ∀ᵐ datum ∂(secondLaw : Measure Data),
      datum ∈ inducedDataSupport model.dataLaw)
    (hfirstInt : ∀ parameter : domain,
      Integrable (fun datum => model.loss datum parameter) (firstLaw : Measure Data))
    (hsecondInt : ∀ parameter : domain,
      Integrable (fun datum => model.loss datum parameter) (secondLaw : Measure Data))
    (first second : domain)
    (hminFirst : ∀ candidate, frozenRisk model firstLaw first ≤ frozenRisk model firstLaw candidate)
    (hminSecond : ∀ candidate, frozenRisk model secondLaw second ≤ frozenRisk model secondLaw candidate)
    (hfinite : (ProbabilityCoupling.expectedDistanceCosts firstLaw secondLaw).Nonempty) :
    ‖(first : Parameter)-(second : Parameter)‖ ≤ (smoothness : ℝ)/modulus*
      ProbabilityCoupling.wassersteinOneReal firstLaw secondLaw hfinite := by
  classical
  have hmin (law : ProbabilityMeasure Data) (center : domain)
      (hm : ∀ candidate, frozenRisk model law center ≤ frozenRisk model law candidate) :
      IsMinOn (fun parameter => ∫ datum, (model.extend first).loss datum parameter
        ∂(law : Measure Data)) domain center := by
    intro candidate hcandidate
    simpa [frozenRisk,MeasurePerformativeModelOn.extend,first.property,center.property,hcandidate]
      using hm ⟨candidate,hcandidate⟩
  have hleft := (source_frozenRisk_strongConvexOn model gradient hconvex hstrong firstLaw
    hfirstSupport hfirstInt first).quadratic_gap_le_of_isMinOn
      first.property second.property (hmin firstLaw first hminFirst)
  have hright := (source_frozenRisk_strongConvexOn model gradient hconvex hstrong secondLaw
    hsecondSupport hsecondInt first).quadratic_gap_le_of_isMinOn
      second.property first.property (hmin secondLaw second hminSecond)
  simp only [MeasurePerformativeModelOn.extend,first.property,second.property,dif_pos] at hleft hright
  have hshift := source_abs_frozenRisk_increment_shift_le model gradient hconvex smoothness
    hstrong hdata firstLaw secondLaw hfirstSupport hsecondSupport hfirstInt hsecondInt
    first second hfinite
  rw [norm_sub_rev (second : Parameter) (first : Parameter)] at hleft hshift
  have hquad : modulus*‖(first : Parameter)-(second : Parameter)‖^2 ≤
      ((smoothness : ℝ)*‖(first : Parameter)-(second : Parameter)‖)*
        ProbabilityCoupling.wassersteinOneReal firstLaw secondLaw hfinite := by
    have hu := (abs_le.mp hshift).2
    dsimp [frozenRisk] at hu
    linarith
  have hw : 0 ≤ ProbabilityCoupling.wassersteinOneReal firstLaw secondLaw hfinite := by
    apply le_csInf hfinite
    rintro cost ⟨coupling,_,rfl⟩
    exact integral_nonneg fun _ => dist_nonneg
  by_cases heq : ‖(first : Parameter)-(second : Parameter)‖ = 0
  · rw [heq]
    exact mul_nonneg (div_nonneg smoothness.coe_nonneg hmodulus.le) hw
  have hp : 0 < ‖(first : Parameter)-(second : Parameter)‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm heq)
  have hc : modulus*‖(first : Parameter)-(second : Parameter)‖ ≤
      (smoothness : ℝ)*ProbabilityCoupling.wassersteinOneReal firstLaw secondLaw hfinite := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hquad]
  calc
    _ ≤ ((smoothness : ℝ)*ProbabilityCoupling.wassersteinOneReal firstLaw secondLaw hfinite)/modulus :=
      (le_div_iff₀ hmodulus).mpr (by nlinarith only [hc])
    _ = _ := by ring

end PZMH20PerformativePrediction.SourceDataSupportMinimizers

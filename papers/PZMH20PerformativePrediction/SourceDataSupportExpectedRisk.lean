import PZMH20PerformativePrediction.DomainRelativeRGD
import PZMH20PerformativePrediction.SourceDataSupportTransport

/-!
# Expected risk from assumptions on the source data set

The data variable in A1/A2 ranges only over the union of the induced-law
supports. Each deployed law is carried by this set, so its quadratic loss
models and parameter-gradient bound can be integrated almost everywhere.
Neither measurability of that union nor regularity at unused data is needed.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportExpectedRisk

open AppliedModelingLib MeasureTheory DomainRelative SourceDataSupportTransport
open scoped InnerProductSpace

variable {Parameter Data : Type*}
variable [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
variable [CompleteSpace Parameter] [MeasurableSpace Data] [MetricSpace Data]
variable [SecondCountableTopology Data] {domain : Set Parameter}

/-- The actual feasible derivative and A2 lower model, only on the source data set. -/
def IsSourceGradientStronglyConvex
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (modulus : ℝ) : Prop := by
  classical
  exact
    (∀ datum ∈ inducedDataSupport model.dataLaw, ∀ center : domain,
      HasFDerivWithinAt
        (fun parameter => if hparameter : parameter ∈ domain then
          model.loss datum ⟨parameter,hparameter⟩ else 0)
        (innerSL ℝ (gradient datum center)) domain (center : Parameter)) ∧
    ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ center candidate : domain,
      model.loss datum center +
        ⟪gradient datum center,(candidate : Parameter)-(center : Parameter)⟫_ℝ +
        modulus/2*‖(candidate : Parameter)-(center : Parameter)‖^2 ≤ model.loss datum candidate

/-- The pointwise descent lemma is applied only at a supported datum. -/
theorem source_loss_upper_model
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    {smoothness modulus : ℝ}
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        smoothness*‖(first : Parameter)-(second : Parameter)‖)
    {datum : Data} (hdatum : datum ∈ inducedDataSupport model.dataLaw)
    (center candidate : domain) :
    model.loss datum candidate ≤ model.loss datum center +
      ⟪gradient datum center,(candidate : Parameter)-(center : Parameter)⟫_ℝ +
      smoothness/2*‖(candidate : Parameter)-(center : Parameter)‖^2 := by
  classical
  have hgrad : ∀ parameter ∈ domain,
      HasGradientWithinAt ((model.extend center).loss datum)
        (MeasurePerformativeModelOn.extendGradient gradient center datum parameter)
        domain parameter := by
    intro parameter hparameter
    simpa [HasGradientWithinAt,MeasurePerformativeModelOn.extend,
      MeasurePerformativeModelOn.extendGradient,hparameter] using
        hstrong.1 datum hdatum (⟨parameter,hparameter⟩ : domain)
  have hparameter' : ∀ first ∈ domain, ∀ second ∈ domain,
      ‖MeasurePerformativeModelOn.extendGradient gradient center datum first-
          MeasurePerformativeModelOn.extendGradient gradient center datum second‖ ≤
        smoothness*‖first-second‖ := by
    intro first hfirst second hsecond
    simpa [MeasurePerformativeModelOn.extendGradient,hfirst,hsecond] using
      hparameter datum hdatum (⟨first,hfirst⟩ : domain) (⟨second,hsecond⟩ : domain)
  have h := DomainGradient.smooth_upper_model_bound_within_on_convex
    ((model.extend center).loss datum)
    (MeasurePerformativeModelOn.extendGradient gradient center datum) smoothness
    domain hconvex hparameter' hgrad center candidate center.property candidate.property
  simpa [MeasurePerformativeModelOn.extend,MeasurePerformativeModelOn.extendGradient,
    center.property,candidate.property] using h

/-- Supported A2 averages to the frozen expected-risk lower model. -/
theorem source_frozen_risk_lower_model
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) {modulus : ℝ}
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (deployed center candidate : domain)
    (hintegrable : Integrable (fun datum => gradient datum center)
      (model.dataLaw deployed : Measure Data)) :
    model.decoupledPerformativeRisk deployed center +
      ⟪frozenGradient model gradient deployed center,
        (candidate : Parameter)-(center : Parameter)⟫_ℝ +
      modulus/2*‖(candidate : Parameter)-(center : Parameter)‖^2 ≤
      model.decoupledPerformativeRisk deployed candidate := by
  rw [MeasurePerformativeModelOn.decoupledPerformativeRisk,frozenGradient,
    ← integral_affine_gradient_model (model.dataLaw deployed) (fun datum => model.loss datum center)
      (fun datum => gradient datum center) (model.loss_integrable deployed center) hintegrable]
  apply integral_mono_ae
    (((model.loss_integrable deployed center).add (hintegrable.inner_const _)).add
      (integrable_const _)) (model.loss_integrable deployed candidate)
  filter_upwards [ae_mem_inducedDataSupport model.dataLaw deployed] with datum hdatum
  exact hstrong.2 datum hdatum center candidate

/-- Supported A1 and the feasible derivative average to the upper quadratic model. -/
theorem source_frozen_risk_upper_model
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    {smoothness modulus : ℝ}
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        smoothness*‖(first : Parameter)-(second : Parameter)‖)
    (deployed center candidate : domain)
    (hintegrable : Integrable (fun datum => gradient datum center)
      (model.dataLaw deployed : Measure Data)) :
    model.decoupledPerformativeRisk deployed candidate ≤
      model.decoupledPerformativeRisk deployed center +
        ⟪frozenGradient model gradient deployed center,
          (candidate : Parameter)-(center : Parameter)⟫_ℝ +
        smoothness/2*‖(candidate : Parameter)-(center : Parameter)‖^2 := by
  change (∫ datum, model.loss datum candidate ∂(model.dataLaw deployed : Measure Data)) ≤ _
  rw [MeasurePerformativeModelOn.decoupledPerformativeRisk,frozenGradient,
    ← integral_affine_gradient_model (model.dataLaw deployed) (fun datum => model.loss datum center)
      (fun datum => gradient datum center) (model.loss_integrable deployed center) hintegrable]
  apply integral_mono_ae (model.loss_integrable deployed candidate)
    (((model.loss_integrable deployed center).add (hintegrable.inner_const _)).add
      (integrable_const _))
  filter_upwards [ae_mem_inducedDataSupport model.dataLaw deployed] with datum hdatum
  exact source_loss_upper_model model gradient hconvex hstrong hparameter hdatum center candidate

/-- The expected parameter-gradient bound needs pointwise A1 only almost surely. -/
theorem source_frozen_gradient_parameter_lipschitz
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) {smoothness : ℝ}
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        smoothness*‖(first : Parameter)-(second : Parameter)‖)
    (deployed first second : domain)
    (hfirst : Integrable (fun datum => gradient datum first) (model.dataLaw deployed : Measure Data))
    (hsecond : Integrable (fun datum => gradient datum second) (model.dataLaw deployed : Measure Data)) :
    ‖frozenGradient model gradient deployed first-frozenGradient model gradient deployed second‖ ≤
      smoothness*‖(first : Parameter)-(second : Parameter)‖ := by
  unfold frozenGradient
  rw [← integral_sub hfirst hsecond]
  have hbound : ∀ᵐ datum ∂(model.dataLaw deployed : Measure Data),
      ‖gradient datum first-gradient datum second‖ ≤
        smoothness*‖(first : Parameter)-(second : Parameter)‖ := by
    filter_upwards [ae_mem_inducedDataSupport model.dataLaw deployed] with datum hdatum
    exact hparameter datum hdatum first second
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hbound

/-- The distribution shift uses G418's coupling estimate on the exact support union. -/
theorem source_frozen_gradient_law_lipschitz
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (smoothness : NNReal)
    (hdata : ∀ first ∈ inducedDataSupport model.dataLaw,
      ∀ second ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient first parameter-gradient second parameter‖ ≤ (smoothness : ℝ)*dist first second)
    {sensitivity : ℝ} (hsensitive : model.IsWassersteinSensitive sensitivity)
    (first second evaluated : domain)
    (hfirst : Integrable (fun datum => gradient datum evaluated) (model.dataLaw first : Measure Data))
    (hsecond : Integrable (fun datum => gradient datum evaluated) (model.dataLaw second : Measure Data)) :
    ‖frozenGradient model gradient first evaluated-frozenGradient model gradient second evaluated‖ ≤
      (smoothness : ℝ)*(sensitivity*dist (first : Parameter) (second : Parameter)) := by
  obtain ⟨hfinite,hW⟩ := hsensitive first second
  have hLip : LipschitzOnWith smoothness (fun datum => gradient datum evaluated)
      (inducedDataSupport model.dataLaw) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro left hleft right hright
    simpa only [dist_eq_norm] using hdata left hleft right hright evaluated
  exact (norm_integral_sub_le_of_lipschitzOn_inducedDataSupport model.dataLaw first second
    hLip hfirst hsecond hfinite).trans
      (mul_le_mul_of_nonneg_left hW smoothness.coe_nonneg)

/-- An auxiliary zero extension of frozen risk, read only within the domain. -/
noncomputable def frozenRiskExtension (model : MeasurePerformativeModelOn Parameter Data domain)
    (deployed : domain) (parameter : Parameter) : ℝ := by
  classical
  exact if hparameter : parameter ∈ domain then
    model.decoupledPerformativeRisk deployed ⟨parameter,hparameter⟩ else 0

/-- The derivative of expected risk follows from the integrated quadratic remainder. -/
theorem source_frozen_risk_hasFDerivWithinAt
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    {smoothness modulus : ℝ} (hsmoothness : 0 ≤ smoothness) (hmodulus : 0 ≤ modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        smoothness*‖(first : Parameter)-(second : Parameter)‖)
    (deployed center : domain)
    (hintegrable : Integrable (fun datum => gradient datum center)
      (model.dataLaw deployed : Measure Data)) :
    HasFDerivWithinAt (frozenRiskExtension model deployed)
      (innerSL ℝ (frozenGradient model gradient deployed center)) domain (center : Parameter) := by
  classical
  apply DomainGradient.hasFDerivWithinAt_of_nonneg_quadratic_remainder _ _ _ _ hsmoothness
  intro candidate hcandidate
  let candidateOn : domain := ⟨candidate,hcandidate⟩
  simp only [frozenRiskExtension, dif_pos center.property, dif_pos hcandidate]
  have hlower := source_frozen_risk_lower_model model gradient hstrong
    deployed center candidateOn hintegrable
  have hupper := source_frozen_risk_upper_model model gradient hconvex hstrong hparameter
    deployed center candidateOn hintegrable
  constructor
  · nlinarith [mul_nonneg hmodulus (sq_nonneg ‖(candidateOn : Parameter)-(center : Parameter)‖)]
  · linarith

/-- The constrained minimizer is equivalent to its feasible first-order inequalities. -/
theorem source_frozen_risk_minimizer_iff_first_order
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    {smoothness modulus : ℝ} (hsmoothness : 0 ≤ smoothness) (hmodulus : 0 ≤ modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        smoothness*‖(first : Parameter)-(second : Parameter)‖)
    (deployed minimizer : domain)
    (hintegrable : Integrable (fun datum => gradient datum minimizer)
      (model.dataLaw deployed : Measure Data)) :
    (∀ candidate, model.decoupledPerformativeRisk deployed minimizer ≤
      model.decoupledPerformativeRisk deployed candidate) ↔
    ∀ candidate : domain, 0 ≤ ⟪frozenGradient model gradient deployed minimizer,
      (candidate : Parameter)-(minimizer : Parameter)⟫_ℝ := by
  classical
  constructor
  · intro hmin candidate
    have hminOn : IsMinOn (frozenRiskExtension model deployed) domain (minimizer : Parameter) := by
      intro alternative halternative
      change frozenRiskExtension model deployed minimizer ≤
        frozenRiskExtension model deployed alternative
      simpa only [frozenRiskExtension,dif_pos minimizer.property,dif_pos halternative] using
        hmin ⟨alternative,halternative⟩
    have htangent : (candidate : Parameter)-(minimizer : Parameter) ∈
        posTangentConeAt domain (minimizer : Parameter) :=
      sub_mem_posTangentConeAt_of_segment_subset
        (hconvex.segment_subset minimizer.property candidate.property)
    exact hminOn.localize.hasFDerivWithinAt_nonneg
      (source_frozen_risk_hasFDerivWithinAt model gradient hconvex hsmoothness hmodulus
        hstrong hparameter deployed minimizer hintegrable) htangent
  · intro hfirst candidate
    have hlower := source_frozen_risk_lower_model model gradient hstrong
      deployed minimizer candidate hintegrable
    have hcurvature : 0 ≤ modulus/2*‖(candidate : Parameter)-(minimizer : Parameter)‖^2 :=
      mul_nonneg (div_nonneg hmodulus (by norm_num)) (sq_nonneg _)
    linarith [hfirst candidate]

end PZMH20PerformativePrediction.SourceDataSupportExpectedRisk

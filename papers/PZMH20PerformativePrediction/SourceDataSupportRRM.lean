import PZMH20PerformativePrediction.SourceDataSupportExpectedRisk
import PZMH20PerformativePrediction.DomainRelativeRRM

/-!
# Exact retraining on the source data support

Loss increments, rather than expected gradients, control the change of a
frozen risk under deployment. The gradient terms in the pointwise strong
convexity inequalities cancel before integration. Thus exact retraining
needs loss integrability but no gradient-integrability hypothesis. All data
regularity is confined to the union of the induced distributions' supports.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportRRM

open AppliedModelingLib MeasureTheory DomainRelative SourceDataSupportTransport
open SourceDataSupportExpectedRisk
open scoped InnerProductSpace

variable {Parameter Data : Type*}
variable [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
variable [CompleteSpace Parameter] [MeasurableSpace Data] [MetricSpace Data]
variable [SecondCountableTopology Data] {domain : Set Parameter}

private noncomputable def datumModel
    (model : MeasurePerformativeModelOn Parameter Data domain) (anchor : domain)
    (datum : Data) : MeasurePerformativeModel Parameter Unit where
  dataLaw := fun _ => diracProba ()
  loss := fun _ => (model.extend anchor).loss datum
  loss_integrable := fun _ _ => integrable_const _

omit [CompleteSpace Parameter] [SecondCountableTopology Data] in
/-- A2 at a supported datum gives strong convexity on the original feasible set. -/
theorem source_loss_strongConvexOn
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    {modulus : ℝ} (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (anchor : domain) {datum : Data} (hdatum : datum ∈ inducedDataSupport model.dataLaw) :
    StrongConvexOn domain modulus ((model.extend anchor).loss datum) := by
  classical
  apply strongConvexOn_measureLoss_of_pointwiseGradientStronglyConvexOn
    (datumModel model anchor datum)
    (fun _ => MeasurePerformativeModelOn.extendGradient gradient anchor datum)
    domain hconvex (datum := ())
  intro _ center hcenter candidate hcandidate
  simpa [datumModel,MeasurePerformativeModelOn.extend,
    MeasurePerformativeModelOn.extendGradient,hcenter,hcandidate] using
    hstrong.2 datum hdatum ⟨center,hcenter⟩ ⟨candidate,hcandidate⟩

omit [CompleteSpace Parameter] in
/-- The expected frozen risk is strongly convex using only loss integrability.
The carrying union need not be measurable. -/
theorem source_risk_strongConvexOn
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    {modulus : ℝ} (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (deployed : domain) :
    StrongConvexOn domain modulus
      (measureDecoupledPerformativeRisk (model.extend deployed) deployed) := by
  refine ⟨hconvex, ?_⟩
  intro first hfirst second hsecond a b ha hb hab
  let μ : Measure Data := model.dataLaw deployed
  let M := model.extend deployed
  let curvature := a*b*(modulus/2*‖first-second‖^2)
  have hμ : (M.dataLaw deployed : Measure Data) = μ := by
    simp [M,μ,MeasurePerformativeModelOn.extend,deployed.property]
  have hi := M.loss_integrable deployed first
  have hj := M.loss_integrable deployed second
  have hk := M.loss_integrable deployed (a • first+b • second)
  rw [hμ] at hi hj hk
  have hc : Integrable (fun _ : Data => curvature) μ := integrable_const _
  have hr : Integrable (fun datum => a*M.loss datum first+b*M.loss datum second-curvature) μ :=
    ((hi.const_mul a).add (hj.const_mul b)).sub hc
  have havg := integral_mono_ae hk hr (by
    filter_upwards [ae_mem_inducedDataSupport model.dataLaw deployed] with datum hdatum
    simpa only [M,smul_eq_mul,curvature] using
      (source_loss_strongConvexOn model gradient hconvex hstrong deployed hdatum).2
        hfirst hsecond ha hb hab)
  change (∫ datum, M.loss datum (a • first+b • second) ∂(M.dataLaw deployed : Measure Data)) ≤
    a*(∫ datum, M.loss datum first ∂(M.dataLaw deployed : Measure Data))+
      b*(∫ datum, M.loss datum second ∂(M.dataLaw deployed : Measure Data))-curvature
  rw [hμ]
  calc
    _ ≤ ∫ datum, a*M.loss datum first+b*M.loss datum second-curvature ∂μ := havg
    _ = _ := by
      have hsub : (∫ datum, a*M.loss datum first+b*M.loss datum second-curvature ∂μ) =
          (∫ datum, a*M.loss datum first+b*M.loss datum second ∂μ)-∫ _ : Data, curvature ∂μ :=
        integral_sub ((hi.const_mul a).add (hj.const_mul b)) hc
      have hadd : (∫ datum, a*M.loss datum first+b*M.loss datum second ∂μ) =
          (∫ datum, a*M.loss datum first ∂μ)+(∫ datum, b*M.loss datum second ∂μ) :=
        integral_add (hi.const_mul a) (hj.const_mul b)
      rw [hsub,hadd,integral_const_mul,integral_const_mul,integral_const]
      simp [μ]

omit [SecondCountableTopology Data] in
/-- The data-gradient bound controls differences of two losses only on Z. -/
theorem source_loss_increment_lipschitzOn
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    (smoothness : NNReal) {modulus : ℝ}
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hdata : ∀ left ∈ inducedDataSupport model.dataLaw,
      ∀ right ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient left parameter-gradient right parameter‖ ≤ (smoothness : ℝ)*dist left right)
    (first second : domain) :
    LipschitzOnWith (smoothness*‖(second : Parameter)-(first : Parameter)‖₊)
      (fun datum => model.loss datum second-model.loss datum first)
      (inducedDataSupport model.dataLaw) := by
  classical
  refine LipschitzOnWith.of_dist_le_mul fun left hleft right hright => ?_
  let M := model.extend first
  let g := MeasurePerformativeModelOn.extendGradient gradient first
  have hgrad (datum : Data) (hdatum : datum ∈ inducedDataSupport model.dataLaw)
      (parameter : Parameter) (hparameter : parameter ∈ domain) :
      HasGradientWithinAt (M.loss datum) (g datum parameter) domain parameter := by
    simpa [M,g,HasGradientWithinAt,MeasurePerformativeModelOn.extend,
      MeasurePerformativeModelOn.extendGradient,hparameter] using
      hstrong.1 datum hdatum (⟨parameter,hparameter⟩ : domain)
  have hderiv : ∀ parameter ∈ domain,
      HasFDerivWithinAt (fun theta => M.loss left theta-M.loss right theta)
        ((InnerProductSpace.toDual ℝ Parameter) (g left parameter-g right parameter))
        domain parameter := by
    intro parameter hparameter
    simpa only [map_sub] using
      (hgrad left hleft parameter hparameter).hasFDerivWithinAt.sub
        (hgrad right hright parameter hparameter).hasFDerivWithinAt
  have hbound : ∀ parameter ∈ domain,
      ‖(InnerProductSpace.toDual ℝ Parameter) (g left parameter-g right parameter)‖ ≤
        (smoothness : ℝ)*dist left right := by
    intro parameter hparameter
    rw [LinearIsometryEquiv.norm_map]
    simpa [g,MeasurePerformativeModelOn.extendGradient,hparameter] using
      hdata left hleft right hright ⟨parameter,hparameter⟩
  have hmean := hconvex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound first.property second.property
  rw [Real.norm_eq_abs] at hmean
  rw [Real.dist_eq]
  simpa only [M,MeasurePerformativeModelOn.extend,first.property,second.property,
    dif_pos,NNReal.coe_mul,coe_nnnorm,
    show model.loss left second-model.loss right second-
        (model.loss left first-model.loss right first) =
        (model.loss left second-model.loss left first)-
          (model.loss right second-model.loss right first) by ring,
    mul_right_comm] using hmean

/-- Transport of loss increments retains the actual deployed laws and needs
neither expected gradients nor off-support regularity. -/
theorem source_abs_risk_increment_shift_le
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    (smoothness : NNReal) {modulus : ℝ}
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hdata : ∀ left ∈ inducedDataSupport model.dataLaw,
      ∀ right ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient left parameter-gradient right parameter‖ ≤ (smoothness : ℝ)*dist left right)
    (deployedLeft deployedRight first second : domain)
    (hfinite : (ProbabilityCoupling.expectedDistanceCosts
      (model.dataLaw deployedLeft) (model.dataLaw deployedRight)).Nonempty) :
    |(model.decoupledPerformativeRisk deployedLeft second-
        model.decoupledPerformativeRisk deployedLeft first)-
      (model.decoupledPerformativeRisk deployedRight second-
        model.decoupledPerformativeRisk deployedRight first)| ≤
      ((smoothness : ℝ)*‖(second : Parameter)-(first : Parameter)‖)*
        ProbabilityCoupling.wassersteinOneReal
          (model.dataLaw deployedLeft) (model.dataLaw deployedRight) hfinite := by
  have h := norm_integral_sub_le_lipschitzOn_wassersteinOneReal
    (source_loss_increment_lipschitzOn model gradient hconvex smoothness hstrong hdata first second)
    (ae_mem_inducedDataSupport model.dataLaw deployedLeft)
    (ae_mem_inducedDataSupport model.dataLaw deployedRight)
    ((model.loss_integrable deployedLeft second).sub (model.loss_integrable deployedLeft first))
    ((model.loss_integrable deployedRight second).sub (model.loss_integrable deployedRight first))
    hfinite
  simpa only [MeasurePerformativeModelOn.decoupledPerformativeRisk,
    integral_sub (model.loss_integrable deployedLeft second) (model.loss_integrable deployedLeft first),
    integral_sub (model.loss_integrable deployedRight second) (model.loss_integrable deployedRight first),
    Real.norm_eq_abs,NNReal.coe_mul,coe_nnnorm] using h

theorem source_norm_rrm_sub_le
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    (smoothness : NNReal) {modulus sensitivity : ℝ} (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hdata : ∀ left ∈ inducedDataSupport model.dataLaw,
      ∀ right ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient left parameter-gradient right parameter‖ ≤ (smoothness : ℝ)*dist left right)
    (hsensitive : model.IsWassersteinSensitive sensitivity) (update : domain → domain)
    (hrrm : ∀ deployed candidate,
      model.decoupledPerformativeRisk deployed (update deployed) ≤
        model.decoupledPerformativeRisk deployed candidate)
    (first second : domain) :
    ‖(update first : Parameter)-(update second : Parameter)‖ ≤
      (sensitivity*(smoothness : ℝ)/modulus)*‖(first : Parameter)-(second : Parameter)‖ := by
  classical
  rcases hsensitive first second with ⟨hfinite,htransport⟩
  have hmin (deployed : domain) : IsMinOn
      (measureDecoupledPerformativeRisk (model.extend deployed) deployed)
      domain (update deployed) := by
    intro candidate hcandidate
    change measureDecoupledPerformativeRisk (model.extend deployed) deployed
      (update deployed) ≤ measureDecoupledPerformativeRisk (model.extend deployed) deployed candidate
    simpa only [model.decoupledPerformativeRisk_extend deployed deployed (update deployed),
      model.decoupledPerformativeRisk_extend deployed deployed ⟨candidate,hcandidate⟩] using
      hrrm deployed ⟨candidate,hcandidate⟩
  have hleft := (source_risk_strongConvexOn model gradient hconvex hstrong first).quadratic_gap_le_of_isMinOn
    (update first).property (update second).property (hmin first)
  have hright := (source_risk_strongConvexOn model gradient hconvex hstrong second).quadratic_gap_le_of_isMinOn
    (update second).property (update first).property (hmin second)
  simp only [model.decoupledPerformativeRisk_extend] at hleft hright
  have hshift := source_abs_risk_increment_shift_le model gradient hconvex smoothness
    hstrong hdata first second (update first) (update second) hfinite
  rw [norm_sub_rev (update second : Parameter) (update first : Parameter)] at hleft hshift
  have hquad : modulus*‖(update first : Parameter)-(update second : Parameter)‖^2 ≤
      ((smoothness : ℝ)*‖(update first : Parameter)-(update second : Parameter)‖)*
        ProbabilityCoupling.wassersteinOneReal (model.dataLaw first) (model.dataLaw second) hfinite := by
    have hu := (abs_le.mp hshift).2
    linarith
  by_cases heq : ‖(update first : Parameter)-(update second : Parameter)‖ = 0
  · rw [heq]
    have hw : 0 ≤ ProbabilityCoupling.wassersteinOneReal
        (model.dataLaw first) (model.dataLaw second) hfinite := by
      apply le_csInf hfinite
      rintro cost ⟨coupling,_,rfl⟩
      exact integral_nonneg fun _ => dist_nonneg
    have htransport_nonneg : 0 ≤ sensitivity*dist first second :=
      hw.trans htransport
    simp only [Subtype.dist_eq,dist_eq_norm] at htransport_nonneg
    calc
      0 ≤ ((smoothness : ℝ)*(sensitivity*‖(first : Parameter)-(second : Parameter)‖))/modulus :=
        div_nonneg (mul_nonneg (NNReal.coe_nonneg smoothness) htransport_nonneg) hmodulus.le
      _ = _ := by ring
  have hp : 0 < ‖(update first : Parameter)-(update second : Parameter)‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm heq)
  have hc : modulus*‖(update first : Parameter)-(update second : Parameter)‖ ≤
      (smoothness : ℝ)*ProbabilityCoupling.wassersteinOneReal
        (model.dataLaw first) (model.dataLaw second) hfinite := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hquad]
  have ht := mul_le_mul_of_nonneg_left htransport (NNReal.coe_nonneg smoothness)
  simp only [dist_eq_norm] at ht
  calc
    _ ≤ ((smoothness : ℝ)*(sensitivity*‖(first : Parameter)-(second : Parameter)‖))/modulus :=
      (le_div_iff₀ hmodulus).mpr (by nlinarith only [hc,ht])
    _ = _ := by ring

/-- Exact retraining fixes precisely the original performatively stable parameters. -/
theorem source_rrm_fixedPoint_iff_stable
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    {modulus : ℝ} (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (update : domain → domain)
    (hrrm : ∀ deployed candidate,
      model.decoupledPerformativeRisk deployed (update deployed) ≤
        model.decoupledPerformativeRisk deployed candidate)
    (parameter : domain) :
    update parameter = parameter ↔ model.IsPerformativelyStable parameter := by
  constructor
  · intro hfixed candidate
    simpa only [hfixed] using hrrm parameter candidate
  · intro hstable
    have hmin : IsMinOn
        (measureDecoupledPerformativeRisk (model.extend parameter) parameter)
        domain (update parameter) := by
      intro candidate hcandidate
      change measureDecoupledPerformativeRisk (model.extend parameter) parameter (update parameter) ≤
        measureDecoupledPerformativeRisk (model.extend parameter) parameter candidate
      simpa only [model.decoupledPerformativeRisk_extend parameter parameter (update parameter),
        model.decoupledPerformativeRisk_extend parameter parameter ⟨candidate,hcandidate⟩] using
        hrrm parameter ⟨candidate,hcandidate⟩
    have hstable' := model.isMeasurePerformativelyStableOn_extend parameter parameter hstable
    exact Subtype.ext
      (((source_risk_strongConvexOn model gradient hconvex hstrong parameter).strictConvexOn hmodulus).eq_of_isMinOn
        hmin hstable'.2 (update parameter).property parameter.property)

/-- Theorem 3.5 on its original data-support and feasible-parameter domains.
The stable point is unique and the actual RRM iteration has the geometric
and logarithmic entry bounds, without integrability of a gradient. -/
theorem source_rrm_converges
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hclosed : IsClosed domain)
    (hconvex : Convex ℝ domain) (smoothness : NNReal)
    {modulus sensitivity : ℝ} (hmodulus : 0 < modulus) (hsensitivity : 0 ≤ sensitivity)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hdata : ∀ left ∈ inducedDataSupport model.dataLaw,
      ∀ right ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient left parameter-gradient right parameter‖ ≤ (smoothness : ℝ)*dist left right)
    (hsensitive : model.IsWassersteinSensitive sensitivity) (update : domain → domain)
    (hrrm : ∀ deployed candidate,
      model.decoupledPerformativeRisk deployed (update deployed) ≤
        model.decoupledPerformativeRisk deployed candidate)
    (hfactor : sensitivity*(smoothness : ℝ)/modulus < 1) (initial : domain) :
    ∃ stable : domain, model.IsPerformativelyStable stable ∧
      (∀ other, model.IsPerformativelyStable other → other = stable) ∧
      Filter.Tendsto (fun iteration => update^[iteration] initial) Filter.atTop (nhds stable) ∧
      (∀ iteration, dist (update^[iteration] initial) stable ≤
        (sensitivity*(smoothness : ℝ)/modulus)^iteration*dist initial stable) ∧
      ∀ radius > 0, ∀ iteration : ℕ,
        Real.log (dist initial stable/radius)/(1-sensitivity*(smoothness : ℝ)/modulus) ≤
          (iteration : ℝ) → dist (update^[iteration] initial) stable ≤ radius := by
  let factor : NNReal := ⟨sensitivity*(smoothness : ℝ)/modulus,by positivity⟩
  have hcontract : ContractingWith factor update := by
    refine ⟨hfactor,LipschitzWith.of_dist_le_mul ?_⟩
    intro first second
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      source_norm_rrm_sub_le model gradient hconvex smoothness hmodulus hstrong hdata
        hsensitive update hrrm first second
  letI : IsClosed domain := hclosed
  letI : Nonempty domain := ⟨initial⟩
  let stable := hcontract.fixedPoint update
  have hfixed : Function.IsFixedPt update stable := hcontract.fixedPoint_isFixedPt
  have hrate (iteration : ℕ) : dist (update^[iteration] initial) stable ≤
      (sensitivity*(smoothness : ℝ)/modulus)^iteration*dist initial stable := by
    have h := (hcontract.toLipschitzWith.iterate iteration).dist_le_mul initial stable
    rw [(hfixed.iterate iteration).eq] at h
    simpa only [NNReal.coe_pow] using h
  refine ⟨stable,
    (source_rrm_fixedPoint_iff_stable model gradient hconvex hmodulus hstrong
      update hrrm stable).mp hfixed.eq,?_,hcontract.tendsto_iterate_fixedPoint initial,hrate,?_⟩
  · intro other hother
    exact hcontract.fixedPoint_unique'
      ((source_rrm_fixedPoint_iff_stable model gradient hconvex hmodulus hstrong
        update hrrm other).mpr hother) hfixed
  · intro radius hradius iteration hiteration
    exact (hrate iteration).trans (pow_mul_le_of_log_div_one_sub_le
      (by positivity) hfactor dist_nonneg hradius hiteration)

end PZMH20PerformativePrediction.SourceDataSupportRRM

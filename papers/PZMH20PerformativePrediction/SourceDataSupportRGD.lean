import PZMH20PerformativePrediction.SourceDataSupportExpectedRisk

/-!
# Population RGD under source-data assumptions

The fixed-law step is a deterministic projected-gradient step for the already
integrated expected risk. Its analytic properties have been derived from A1/A2
only on the source data set. The original deployed-law shift is controlled by
on-support Wasserstein transport. The update, stability notion, feasible set,
and induced distributions remain those of the original domain model.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportRGD

open AppliedModelingLib MeasureTheory Filter DomainRelative SourceDataSupportTransport
open SourceDataSupportExpectedRisk
open scoped InnerProductSpace

variable {Parameter Data : Type*}
variable [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
variable [CompleteSpace Parameter] [MeasurableSpace Data] [MetricSpace Data]
variable [SecondCountableTopology Data] {domain : Set Parameter}

/-- A frozen expected-risk function, represented as a deterministic loss.
No loss or gradient of the original model is extended to unused data. -/
private noncomputable def frozenRiskModel
    (model : MeasurePerformativeModelOn Parameter Data domain) (deployed : domain) :
    MeasurePerformativeModelOn Parameter Unit domain where
  dataLaw := fun _ => diracProba ()
  loss := fun _ evaluated => model.decoupledPerformativeRisk deployed evaluated
  loss_integrable := fun _ _ => integrable_const _

private theorem frozenRiskModel_strong
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    {smoothness modulus : ℝ} (hsmoothness : 0 ≤ smoothness) (hmodulus : 0 ≤ modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        smoothness*‖(first : Parameter)-(second : Parameter)‖)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure Data))
    (deployed : domain) :
    (frozenRiskModel model deployed).IsPointwiseGradientStronglyConvex
      (fun _ evaluated => frozenGradient model gradient deployed evaluated) modulus := by
  classical
  constructor
  · intro _ center
    simpa only [frozenRiskModel,frozenRiskExtension] using
      source_frozen_risk_hasFDerivWithinAt model gradient hconvex hsmoothness hmodulus
        hstrong hparameter deployed center (hintegrable deployed center)
  · intro _ center candidate
    exact source_frozen_risk_lower_model model gradient hstrong
      deployed center candidate (hintegrable deployed center)

/-- Actual projected fixed points are exactly the original model's stable parameters. -/
theorem source_rgd_fixedPoint_iff_stable
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hnonempty : domain.Nonempty)
    (hclosed : IsClosed domain) (hconvex : Convex ℝ domain)
    {smoothness modulus : ℝ} (hsmoothness : 0 ≤ smoothness) (hmodulus : 0 ≤ modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        smoothness*‖(first : Parameter)-(second : Parameter)‖)
    (stepSize : ℝ) (hstepSize : 0 < stepSize) (parameter : domain)
    (hintegrable : Integrable (fun datum => gradient datum parameter)
      (model.dataLaw parameter : Measure Data)) :
    rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize parameter = parameter ↔
      model.IsPerformativelyStable parameter := by
  have hproject := isVariationalEuclideanProjectionOn_hilbertProjection
    domain hnonempty hclosed hconvex
  have hfirstOrder := source_frozen_risk_minimizer_iff_first_order model gradient hconvex
    hsmoothness hmodulus hstrong hparameter parameter parameter hintegrable
  constructor
  · intro hfixed
    apply hfirstOrder.mpr
    intro candidate
    apply projectedGradient_fixedPoint_firstOrder domain _ hproject
      (frozenGradient model gradient parameter parameter) parameter stepSize hstepSize
      (candidate := candidate) (hcandidate := candidate.property)
    exact congrArg Subtype.val hfixed
  · intro hstable
    apply Subtype.ext
    apply projectedGradient_fixedPoint_of_firstOrder domain _ hproject
      (frozenGradient model gradient parameter parameter) parameter parameter.property
      stepSize hstepSize
    intro candidate hcandidate
    exact hfirstOrder.mp hstable ⟨candidate,hcandidate⟩

variable [FiniteDimensional ℝ Parameter]

/-- The literal original-model projected update contracts under on-support A1/A2. -/
theorem source_norm_projected_update_sub_le
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hclosed : IsClosed domain)
    (hconvex : Convex ℝ domain) (anchor : domain) {smoothness : NNReal}
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        (smoothness : ℝ)*‖(first : Parameter)-(second : Parameter)‖)
    (hdata : ∀ first ∈ inducedDataSupport model.dataLaw,
      ∀ second ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient first parameter-gradient second parameter‖ ≤ (smoothness : ℝ)*dist first second)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure Data))
    {sensitivity modulus : ℝ} (hsensitive : model.IsWassersteinSensitive sensitivity)
    (hmodulus : 0 < modulus) (hmodulus_le : modulus ≤ (smoothness : ℝ))
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (project : Parameter → Parameter) (hproject : IsVariationalEuclideanProjectionOn domain project)
    (hproject_nonexpansive : LipschitzWith 1 project)
    (stepSize : ℝ) (hstepSize : 0 ≤ stepSize)
    (hstepSize_le : stepSize ≤ 2/((smoothness : ℝ)+modulus))
    (first second : domain) :
    ‖project ((first : Parameter)-stepSize • frozenGradient model gradient first first)-
      project ((second : Parameter)-stepSize • frozenGradient model gradient second second)‖ ≤
      (1-stepSize*((smoothness : ℝ)*modulus/((smoothness : ℝ)+modulus)-
        (smoothness : ℝ)*sensitivity))*‖(first : Parameter)-(second : Parameter)‖ := by
  let M := frozenRiskModel model first
  let g : Unit → domain → Parameter := fun _ evaluated => frozenGradient model gradient first evaluated
  have hMstrong := frozenRiskModel_strong model gradient hconvex smoothness.coe_nonneg
    hmodulus.le hstrong hparameter hintegrable first
  have hMparameter : ∀ datum first second,
      ‖g datum first-g datum second‖ ≤
        (smoothness : ℝ)*‖(first : Parameter)-(second : Parameter)‖ := by
    intro _ left right
    exact source_frozen_gradient_parameter_lipschitz model gradient hparameter first left right
      (hintegrable first left) (hintegrable first right)
  have hMsensitive : M.IsWassersteinSensitive 0 := by
    intro _ _
    refine ⟨ProbabilityCoupling.expectedDistanceCosts_dirac_nonempty () (),?_⟩
    simpa only [M,frozenRiskModel,dist_self,zero_mul] using
      ProbabilityCoupling.wassersteinOneReal_dirac_le_dist () ()
        (ProbabilityCoupling.expectedDistanceCosts_dirac_nonempty () ())
  have hMdata : ∀ left right parameter, ‖g left parameter-g right parameter‖ ≤
      (smoothness : ℝ)*dist left right := by
    intro left right parameter
    rw [Subsingleton.elim left right]
    simp
  have hMint : ∀ deployed evaluated : domain,
      Integrable (fun datum => g datum evaluated) (M.dataLaw deployed : Measure Unit) := by
    intro _ _
    exact integrable_const _
  have hsame := DomainRelative.norm_projected_frozenGradient_update_sub_le
    M g hclosed hconvex anchor hMparameter hMdata hMint hMsensitive
    hmodulus hmodulus_le hMstrong project hproject hproject_nonexpansive
    stepSize hstepSize hstepSize_le first second
  have hsame' :
      ‖project ((first : Parameter)-stepSize • frozenGradient model gradient first first)-
        project ((second : Parameter)-stepSize • frozenGradient model gradient first second)‖ ≤
      (1-stepSize*((smoothness : ℝ)*modulus/((smoothness : ℝ)+modulus)))*
        ‖(first : Parameter)-(second : Parameter)‖ := by
    simpa [M,g,frozenRiskModel,frozenGradient] using hsame
  have hlaw := source_frozen_gradient_law_lipschitz model gradient smoothness hdata hsensitive
    first second second (hintegrable first second) (hintegrable second second)
  have hshift :
      ‖project ((second : Parameter)-stepSize • frozenGradient model gradient first second)-
        project ((second : Parameter)-stepSize • frozenGradient model gradient second second)‖ ≤
      stepSize*(smoothness : ℝ)*sensitivity*‖(first : Parameter)-(second : Parameter)‖ := by
    calc
      _ ≤ ‖((second : Parameter)-stepSize • frozenGradient model gradient first second)-
          ((second : Parameter)-stepSize • frozenGradient model gradient second second)‖ := by
        simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using hproject_nonexpansive.dist_le_mul
          ((second : Parameter)-stepSize • frozenGradient model gradient first second)
          ((second : Parameter)-stepSize • frozenGradient model gradient second second)
      _ = stepSize*‖frozenGradient model gradient first second-
          frozenGradient model gradient second second‖ := by
        rw [show ((second : Parameter)-stepSize • frozenGradient model gradient first second)-
            ((second : Parameter)-stepSize • frozenGradient model gradient second second) =
            stepSize • (frozenGradient model gradient second second-
              frozenGradient model gradient first second) by module,
          norm_smul,Real.norm_eq_abs,abs_of_nonneg hstepSize,norm_sub_rev]
      _ ≤ stepSize*((smoothness : ℝ)*(sensitivity*
          ‖(first : Parameter)-(second : Parameter)‖)) :=
        mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hlaw) hstepSize
      _ = _ := by ring
  have htriangle := dist_triangle
    (project ((first : Parameter)-stepSize • frozenGradient model gradient first first))
    (project ((second : Parameter)-stepSize • frozenGradient model gradient first second))
    (project ((second : Parameter)-stepSize • frozenGradient model gradient second second))
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at htriangle
  exact htriangle.trans ((add_le_add hsame' hshift).trans_eq (by ring))

/-- Source A1/A2 on a nontrivial feasible set imply the usual compatibility of constants. -/
private theorem source_modulus_le_smoothness
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    (anchor : domain) {smoothness : NNReal} {modulus : ℝ} (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        (smoothness : ℝ)*‖(first : Parameter)-(second : Parameter)‖)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure Data))
    (hnot : ¬ Subsingleton domain) : modulus ≤ (smoothness : ℝ) := by
  exact DomainRelative.modulus_le_smoothness_of_nontrivial_domain
    (frozenRiskModel model anchor) (fun _ evaluated => frozenGradient model gradient anchor evaluated)
    (fun _ first second => source_frozen_gradient_parameter_lipschitz model gradient hparameter
      anchor first second (hintegrable anchor first) (hintegrable anchor second))
    (frozenRiskModel_strong model gradient hconvex smoothness.coe_nonneg hmodulus.le
      hstrong hparameter hintegrable anchor) hnot

/-- Theorem 3.8. -/
theorem source_rgd_converges
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hnonempty : domain.Nonempty)
    (hclosed : IsClosed domain) (hconvex : Convex ℝ domain) {smoothness : NNReal}
    (hparameter : ∀ datum ∈ inducedDataSupport model.dataLaw, ∀ first second : domain,
      ‖gradient datum first-gradient datum second‖ ≤
        (smoothness : ℝ)*‖(first : Parameter)-(second : Parameter)‖)
    (hdata : ∀ first ∈ inducedDataSupport model.dataLaw,
      ∀ second ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient first parameter-gradient second parameter‖ ≤ (smoothness : ℝ)*dist first second)
    (hintegrable : ∀ deployed evaluated : domain,
      Integrable (fun datum => gradient datum evaluated) (model.dataLaw deployed : Measure Data))
    {sensitivity modulus : ℝ} (hsensitivity : 0 ≤ sensitivity)
    (hsensitive : model.IsWassersteinSensitive sensitivity) (hmodulus : 0 < modulus)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (stepSize : ℝ) (hstepSize : 0 < stepSize)
    (hstepSize_le : stepSize ≤ 2/(modulus+(smoothness : ℝ)))
    (hsensitivity_small : sensitivity < modulus/
      ((modulus+(smoothness : ℝ))*(1+(3/2)*stepSize*(smoothness : ℝ))))
    (initial : domain) :
    let factor := 1-stepSize*(modulus*(smoothness : ℝ)/(modulus+(smoothness : ℝ))-
      sensitivity*((3/2)*stepSize*(smoothness : ℝ)^2+(smoothness : ℝ)))
    (∀ first second,
      dist (rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize first)
        (rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize second) ≤
        factor*dist first second) ∧
    ∃ stable : domain, model.IsPerformativelyStable stable ∧
      (∀ other, model.IsPerformativelyStable other → other = stable) ∧
      Tendsto (fun n => (rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize)^[n] initial)
        atTop (nhds stable) ∧
      (∀ n, dist ((rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize)^[n] initial)
        stable ≤ factor^n*dist initial stable) ∧
      ∀ radius > 0, ∀ n : ℕ,
        Real.log (dist initial stable/radius)/(1-factor) ≤ (n : ℝ) →
        dist ((rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize)^[n] initial)
          stable ≤ radius := by
  classical
  by_cases hsubsingleton : Subsingleton domain
  · letI : Subsingleton domain := hsubsingleton
    exact rgd_converges_on_subsingleton model gradient hnonempty hclosed hconvex initial
  have hmodulus_le := source_modulus_le_smoothness model gradient hconvex initial
    hmodulus hstrong hparameter hintegrable hsubsingleton
  have hsmoothness : 0 < (smoothness : ℝ) := lt_of_lt_of_le hmodulus hmodulus_le
  have hfactor := DomainGradient.rgd_source_factor_bounds hsmoothness hmodulus hsensitivity
    hstepSize hstepSize_le hsensitivity_small
  let factor : NNReal := ⟨1-stepSize*(modulus*(smoothness : ℝ)/(modulus+(smoothness : ℝ))-
    sensitivity*((3/2)*stepSize*(smoothness : ℝ)^2+(smoothness : ℝ))),hfactor.1.1⟩
  have hcontract : ContractingWith factor
      (rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize) := by
    refine ⟨hfactor.1.2,LipschitzWith.of_dist_le_mul ?_⟩
    intro first second
    have hraw := source_norm_projected_update_sub_le model gradient hclosed hconvex initial
      hparameter hdata hintegrable hsensitive hmodulus hmodulus_le hstrong
      (hilbertProjection domain hnonempty hclosed hconvex)
      (isVariationalEuclideanProjectionOn_hilbertProjection domain hnonempty hclosed hconvex)
      (hilbertProjection_lipschitzWith_one domain hnonempty hclosed hconvex)
      stepSize hstepSize.le (by simpa only [add_comm] using hstepSize_le) first second
    have hbound := hraw.trans (mul_le_mul_of_nonneg_right hfactor.2
      (norm_nonneg ((first : Parameter)-(second : Parameter))))
    simpa only [Subtype.dist_eq,dist_eq_norm,rgdUpdateOn] using hbound
  refine ⟨fun first second => hcontract.toLipschitzWith.dist_le_mul first second,?_⟩
  let update := rgdUpdateOn model gradient hnonempty hclosed hconvex stepSize
  letI : IsClosed domain := hclosed
  letI : Nonempty domain := ⟨initial⟩
  let stable := hcontract.fixedPoint update
  have hfixed : Function.IsFixedPt update stable := hcontract.fixedPoint_isFixedPt
  have hstable : model.IsPerformativelyStable stable :=
    (source_rgd_fixedPoint_iff_stable model gradient hnonempty hclosed hconvex smoothness.coe_nonneg
      hmodulus.le hstrong hparameter stepSize hstepSize stable (hintegrable stable stable)).mp hfixed.eq
  have hunique : ∀ other, model.IsPerformativelyStable other → other = stable := by
    intro other hother
    exact hcontract.fixedPoint_unique' ((source_rgd_fixedPoint_iff_stable model gradient
      hnonempty hclosed hconvex smoothness.coe_nonneg hmodulus.le hstrong hparameter stepSize
      hstepSize other (hintegrable other other)).mpr hother) hfixed
  have hrate : ∀ n, dist (update^[n] initial) stable ≤ (factor : ℝ)^n*dist initial stable := by
    intro n
    have h := (hcontract.toLipschitzWith.iterate n).dist_le_mul initial stable
    rw [(hfixed.iterate n).eq] at h
    simpa only [NNReal.coe_pow] using h
  refine ⟨stable,hstable,hunique,hcontract.tendsto_iterate_fixedPoint initial,hrate,?_⟩
  intro radius hradius n hn
  exact (hrate n).trans (pow_mul_le_of_log_div_one_sub_le factor.coe_nonneg hcontract.1
    dist_nonneg hradius hn)

end PZMH20PerformativePrediction.SourceDataSupportRGD

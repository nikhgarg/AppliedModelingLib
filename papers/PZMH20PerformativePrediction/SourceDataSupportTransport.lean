import AppliedModelingLib.Foundations.Probability.MeasureTransport
import Mathlib.MeasureTheory.Measure.Support

/-!
# Transport estimates on the source data support

PMLR A1 quantifies over the union of the induced distributions' supports, not
over every point of the ambient Euclidean data space. A coupling puts both its
coordinates in a common almost-everywhere support set. The usual vector-valued
transport estimate therefore needs Lipschitz continuity only on that set.

The proof reuses the marginal-integral and finite-cost APIs in the local
`ProbabilityCoupling` module. It does not extend the gradient outside the source
data set, require that an arbitrary union of supports be measurable, or assume
an optimal coupling. Integrability and transport finiteness remain explicit.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportTransport

open AppliedModelingLib MeasureTheory
open scoped ENNReal Pointwise

variable {Data : Type*} [MeasurableSpace Data] [PseudoMetricSpace Data]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A coupling transports almost-everywhere membership from both marginals;
the carrying set itself need not be measurable. -/
theorem coupling_ae_mem_common_set
    {μ ν : ProbabilityMeasure Data} (π : ProbabilityCoupling μ ν) {S : Set Data}
    (hμS : ∀ᵐ x ∂(μ : Measure Data), x ∈ S)
    (hνS : ∀ᵐ x ∂(ν : Measure Data), x ∈ S) :
    ∀ᵐ pair ∂(π.joint : Measure (Data × Data)), pair.1 ∈ S ∧ pair.2 ∈ S := by
  have hmap_fst : Measure.map Prod.fst (π.joint : Measure (Data × Data)) =
      (μ : Measure Data) := congrArg ProbabilityMeasure.toMeasure π.map_fst
  have hmap_snd : Measure.map Prod.snd (π.joint : Measure (Data × Data)) =
      (ν : Measure Data) := congrArg ProbabilityMeasure.toMeasure π.map_snd
  have hfst : ∀ᵐ pair ∂(π.joint : Measure (Data × Data)), pair.1 ∈ S := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    simpa only [hmap_fst] using hμS
  have hsnd : ∀ᵐ pair ∂(π.joint : Measure (Data × Data)), pair.2 ∈ S := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    simpa only [hmap_snd] using hνS
  exact hfst.and hsnd

/-- The expected-distance bound uses smoothness only on a common carrying set. -/
theorem norm_integral_sub_le_lipschitzOn_expectedDist
    {μ ν : ProbabilityMeasure Data} (π : ProbabilityCoupling μ ν)
    {S : Set Data} {f : Data → V} {L : NNReal} (hL : LipschitzOnWith L f S)
    (hμS : ∀ᵐ x ∂(μ : Measure Data), x ∈ S)
    (hνS : ∀ᵐ x ∂(ν : Measure Data), x ∈ S)
    (hμ : Integrable f (μ : Measure Data)) (hν : Integrable f (ν : Measure Data))
    (hdist : Integrable (fun pair : Data × Data => dist pair.1 pair.2)
      (π.joint : Measure (Data × Data))) :
    ‖(∫ x, f x ∂(μ : Measure Data)) - ∫ x, f x ∂(ν : Measure Data)‖ ≤
      (L : ℝ) * ∫ pair, dist pair.1 pair.2 ∂(π.joint : Measure (Data × Data)) := by
  have hfst := π.integrable_fst hμ
  have hsnd := π.integrable_snd hν
  have hpointwise : ∀ᵐ pair ∂(π.joint : Measure (Data × Data)),
      ‖f pair.1 - f pair.2‖ ≤ (L : ℝ) * dist pair.1 pair.2 := by
    filter_upwards [coupling_ae_mem_common_set π hμS hνS] with pair hpair
    simpa only [dist_eq_norm] using hL.dist_le_mul pair.1 hpair.1 pair.2 hpair.2
  calc
    ‖(∫ x, f x ∂(μ : Measure Data)) - ∫ x, f x ∂(ν : Measure Data)‖ =
        ‖∫ pair, f pair.1 - f pair.2 ∂(π.joint : Measure (Data × Data))‖ := by
      rw [π.integral_fst hμ.aestronglyMeasurable,
        π.integral_snd hν.aestronglyMeasurable, integral_sub hfst hsnd]
    _ ≤ ∫ pair, ‖f pair.1 - f pair.2‖ ∂(π.joint : Measure (Data × Data)) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ pair, (L : ℝ) * dist pair.1 pair.2 ∂(π.joint : Measure (Data × Data)) :=
      integral_mono_ae (hfst.sub hsnd).norm (hdist.const_mul (L : ℝ)) hpointwise
    _ = _ := by rw [integral_const_mul]

section ExtendedReal
variable [OpensMeasurableSpace Data] [SecondCountableTopology Data]

/-- The extended-real W₁ bound retains only on-support Lipschitz continuity. -/
theorem ofReal_norm_integral_sub_le_lipschitzOn_wassersteinOne
    {μ ν : ProbabilityMeasure Data} {S : Set Data} {f : Data → V} {L : NNReal}
    (hL : LipschitzOnWith L f S) (hLpos : L ≠ 0)
    (hμS : ∀ᵐ x ∂(μ : Measure Data), x ∈ S)
    (hνS : ∀ᵐ x ∂(ν : Measure Data), x ∈ S)
    (hμ : Integrable f (μ : Measure Data)) (hν : Integrable f (ν : Measure Data)) :
    ENNReal.ofReal ‖(∫ x, f x ∂(μ : Measure Data)) - ∫ x, f x ∂(ν : Measure Data)‖ ≤
      (L : ℝ≥0∞) * ProbabilityCoupling.wassersteinOne μ ν := by
  letI : Nonempty (ProbabilityCoupling μ ν) := ⟨ProbabilityCoupling.independent μ ν⟩
  unfold ProbabilityCoupling.wassersteinOne ProbabilityCoupling.transportCost
  rw [sInf_range, ENNReal.mul_iInf (a := (L : ℝ≥0∞))
    (f := fun π : ProbabilityCoupling μ ν => π.cost (fun pair => edist pair.1 pair.2))
    (by simp)]
  refine le_iInf fun π => ?_
  by_cases htop : π.cost (fun pair : Data × Data => edist pair.1 pair.2) = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hLpos)]
    exact le_top
  have hdist := ProbabilityCoupling.integrable_dist_of_cost_ne_top π htop
  have hbound := norm_integral_sub_le_lipschitzOn_expectedDist π hL hμS hνS hμ hν hdist
  calc
    ENNReal.ofReal ‖(∫ x, f x ∂(μ : Measure Data)) - ∫ x, f x ∂(ν : Measure Data)‖ ≤
        ENNReal.ofReal ((L : ℝ) * ∫ pair, dist pair.1 pair.2
          ∂(π.joint : Measure (Data × Data))) := ENNReal.ofReal_le_ofReal hbound
    _ = _ := by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg L), ENNReal.ofReal_coe_nnreal]
      congr 1
      symm
      simpa only [ProbabilityCoupling.cost, edist_dist] using
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdist
          (Filter.Eventually.of_forall fun _ => dist_nonneg)).symm

end ExtendedReal

/-- The finite-real W₁ bound also admits zero smoothness. -/
theorem norm_integral_sub_le_lipschitzOn_wassersteinOneReal
    {μ ν : ProbabilityMeasure Data} {S : Set Data} {f : Data → V} {L : NNReal}
    (hL : LipschitzOnWith L f S)
    (hμS : ∀ᵐ x ∂(μ : Measure Data), x ∈ S)
    (hνS : ∀ᵐ x ∂(ν : Measure Data), x ∈ S)
    (hμ : Integrable f (μ : Measure Data)) (hν : Integrable f (ν : Measure Data))
    (hfinite : (ProbabilityCoupling.expectedDistanceCosts μ ν).Nonempty) :
    ‖(∫ x, f x ∂(μ : Measure Data)) - ∫ x, f x ∂(ν : Measure Data)‖ ≤
      (L : ℝ) * ProbabilityCoupling.wassersteinOneReal μ ν hfinite := by
  have hscaled : ((L : ℝ) • ProbabilityCoupling.expectedDistanceCosts μ ν).Nonempty := by
    rcases hfinite with ⟨cost, hcost⟩
    exact ⟨(L : ℝ) • cost, Set.smul_mem_smul_set hcost⟩
  change _ ≤ (L : ℝ) • sInf (ProbabilityCoupling.expectedDistanceCosts μ ν)
  rw [← Real.sInf_smul_of_nonneg (NNReal.coe_nonneg L)
    (ProbabilityCoupling.expectedDistanceCosts μ ν)]
  refine le_csInf hscaled ?_
  intro value hvalue
  rcases hvalue with ⟨cost, hcost, rfl⟩
  rcases hcost with ⟨π, hdist, hcost_eq⟩
  change ‖(∫ x, f x ∂(μ : Measure Data)) - ∫ x, f x ∂(ν : Measure Data)‖ ≤
    (L : ℝ) * cost
  rw [hcost_eq]
  exact norm_integral_sub_le_lipschitzOn_expectedDist π hL hμS hνS hμ hν hdist

def inducedDataSupport {Index : Type*} (laws : Index → ProbabilityMeasure Data) : Set Data :=
  ⋃ index, (laws index : Measure Data).support

/-- Every induced law is carried by the source data domain, regardless of
whether the full indexed union is itself measurable. -/
theorem ae_mem_inducedDataSupport {Index : Type*}
    [SecondCountableTopology Data]
    (laws : Index → ProbabilityMeasure Data) (index : Index) :
    ∀ᵐ datum ∂(laws index : Measure Data), datum ∈ inducedDataSupport laws := by
  filter_upwards [(laws index : Measure Data).support_mem_ae] with datum hdatum
  exact Set.mem_iUnion.mpr ⟨index, hdatum⟩

/-- Applying the finite-real estimate to the exact source support union adds
no regularity assumption at unused data points. -/
theorem norm_integral_sub_le_of_lipschitzOn_inducedDataSupport
    [SecondCountableTopology Data]
    {Index : Type*} (laws : Index → ProbabilityMeasure Data) (first second : Index)
    {f : Data → V} {L : NNReal} (hL : LipschitzOnWith L f (inducedDataSupport laws))
    (hfirst : Integrable f (laws first : Measure Data))
    (hsecond : Integrable f (laws second : Measure Data))
    (hfinite : (ProbabilityCoupling.expectedDistanceCosts (laws first) (laws second)).Nonempty) :
    ‖(∫ x, f x ∂(laws first : Measure Data)) - ∫ x, f x ∂(laws second : Measure Data)‖ ≤
      (L : ℝ) * ProbabilityCoupling.wassersteinOneReal (laws first) (laws second) hfinite :=
  norm_integral_sub_le_lipschitzOn_wassersteinOneReal hL
    (ae_mem_inducedDataSupport laws first) (ae_mem_inducedDataSupport laws second)
    hfirst hsecond hfinite

end PZMH20PerformativePrediction.SourceDataSupportTransport

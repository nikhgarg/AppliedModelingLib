import DSWG24DiscretizationBias.SourceWeightedOptimizerCharacterization

/-!
# Finite-label marginals of a joint law

Theorem 2(i) starts with a joint law of features and labels. The measurable
optimizer uses the marginal law of features and the conditional probabilities
of each label. This file extracts a measure on the feature space for each
label from the joint law. `SupplementaryResults` imports the construction
alongside the optimizer results.
-/

namespace DSWG24DiscretizationBias.FiniteLabelSourceLawBridge

open MeasureTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {K : ℕ}

/-- The feature marginal of an arbitrary finite-label joint source law. -/
noncomputable def featureMarginal (F : Measure (X × Fin K)) : Measure X :=
  F.fst

/-- The feature marginal restricted to one true-label coordinate. -/
noncomputable def labelMarginal (F : Measure (X × Fin K)) (y : Fin K) : Measure X :=
  (F.restrict (Set.univ ×ˢ ({y} : Set (Fin K)))).fst

/-- Each label-coordinate marginal is dominated by the feature marginal.
This is the first Radon--Nikodym prerequisite for representing a source law by
measurable conditional label probabilities. -/
theorem labelMarginal_le_featureMarginal (F : Measure (X × Fin K)) (y : Fin K) :
    labelMarginal F y ≤ featureMarginal F := by
  exact Measure.fst_mono Measure.restrict_le_self

/-- The Radon--Nikodym candidate for the conditional probability of label `y`.
Normalization across labels and the null-set PMF repair remain separate steps. -/
noncomputable def labelDensity (F : Measure (X × Fin K)) (y : Fin K) : X → ENNReal :=
  (labelMarginal F y).rnDeriv (featureMarginal F)

/-- Coordinate conditional-density candidates are measurable. -/
theorem measurable_labelDensity (F : Measure (X × Fin K)) (y : Fin K) :
    Measurable (labelDensity F y) :=
  Measure.measurable_rnDeriv _ _

/-- Under a finite source law, every coordinate density is at most one almost
everywhere under the feature marginal. -/
theorem labelDensity_le_one_ae (F : Measure (X × Fin K)) [IsFiniteMeasure F]
    (y : Fin K) : labelDensity F y ≤ᵐ[featureMarginal F] 1 := by
  letI : IsFiniteMeasure (featureMarginal F) := by
    change IsFiniteMeasure (Measure.map Prod.fst F)
    exact Measure.isFiniteMeasure_map F Prod.fst
  exact Measure.rnDeriv_le_one_of_le (labelMarginal_le_featureMarginal F y)

/-- The finite family of label-coordinate marginals exhausts the feature
marginal. This is the measure-level normalization prerequisite for showing the
coordinate RN densities sum to one almost everywhere. -/
theorem sum_labelMarginal_eq_featureMarginal (F : Measure (X × Fin K)) :
    ∑ y, labelMarginal F y = featureMarginal F := by
  let slices : Fin K → Set (X × Fin K) := fun y => Set.univ ×ˢ ({y} : Set (Fin K))
  have hdisjoint : Pairwise (fun y z => Disjoint (slices y) (slices z)) := by
    intro y z hyz
    refine Set.disjoint_left.2 fun p hp hq => ?_
    exact hyz ((Set.mem_singleton_iff.mp hp.2).symm.trans (Set.mem_singleton_iff.mp hq.2))
  have hmeasurable : ∀ y, MeasurableSet (slices y) := fun y =>
    MeasurableSet.univ.prod (MeasurableSet.singleton y)
  have hcover : (⋃ y, slices y) = Set.univ := by
    ext p
    simp [slices]
  change (∑ y, (F.restrict (slices y)).fst) = F.fst
  rw [← Measure.sum_fintype, ← Measure.fst_sum, ← Measure.restrict_iUnion hdisjoint hmeasurable]
  simp [hcover]

/-- The finite coordinate RN densities normalize to one almost everywhere.
The exceptional null set still has to be repaired before they define a PMF at
every feature value. -/
theorem sum_labelDensity_eq_one_ae (F : Measure (X × Fin K)) [IsFiniteMeasure F] :
    (∑ y, labelDensity F y) =ᵐ[featureMarginal F] 1 := by
  letI : IsFiniteMeasure (featureMarginal F) := by
    change IsFiniteMeasure (Measure.map Prod.fst F)
    exact Measure.isFiniteMeasure_map F Prod.fst
  letI (y : Fin K) : IsFiniteMeasure (labelMarginal F y) :=
    isFiniteMeasure_of_le (featureMarginal F) (labelMarginal_le_featureMarginal F y)
  have hwith : (featureMarginal F).withDensity (∑ y, labelDensity F y) =
      ∑ y, labelMarginal F y := by
    calc
      (featureMarginal F).withDensity (∑ y, labelDensity F y) =
          (featureMarginal F).withDensity (∑' y, labelDensity F y) := by
        rw [tsum_fintype]
      _ = Measure.sum (fun y => (featureMarginal F).withDensity (labelDensity F y)) :=
        withDensity_tsum (fun y => measurable_labelDensity F y)
      _ = ∑ y, (featureMarginal F).withDensity (labelDensity F y) :=
        Measure.sum_fintype _
      _ = ∑ y, labelMarginal F y := by
        apply Finset.sum_congr rfl
        intro y _
        exact Measure.withDensity_rnDeriv_eq _ _
          (labelMarginal_le_featureMarginal F y).absolutelyContinuous
  have hsumfun : (fun x => ∑ y, labelDensity F y x) = ∑ y, labelDensity F y := by
    ext x
    simp only [Finset.sum_apply]
  have hnorm : (fun x => ∑ y, labelDensity F y x) =ᵐ[featureMarginal F] fun _ => 1 := by
    apply (withDensity_eq_iff_of_sigmaFinite (μ := featureMarginal F)
      (Finset.measurable_sum Finset.univ fun y _ => measurable_labelDensity F y).aemeasurable
      measurable_const.aemeasurable).mp
    calc
      (featureMarginal F).withDensity (fun x => ∑ y, labelDensity F y x) =
          (featureMarginal F).withDensity (∑ y, labelDensity F y) := by rw [hsumfun]
      _ = ∑ y, labelMarginal F y := hwith
      _ = featureMarginal F := sum_labelMarginal_eq_featureMarginal F
      _ = (featureMarginal F).withDensity 1 := by simp
  filter_upwards [hnorm] with x hx
  simpa only [Finset.sum_apply] using hx

/-- An everywhere-defined finite-label conditional PMF. On the full-measure
normalization set it uses the coordinate RN densities; elsewhere it uses a
fixed point mass. The source's `K ≥ 2` condition supplies `NeZero K`. -/
noncomputable def repairedLabelPMF (F : Measure (X × Fin K)) [IsFiniteMeasure F] [NeZero K]
    (x : X) : PMF (Fin K) :=
  if h : ∑ y, labelDensity F y x = 1 then
    PMF.ofFintype (fun y => labelDensity F y x) h
  else
    PMF.pure ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩

/-- The repaired PMF agrees with every RN-density coordinate almost everywhere
under the feature marginal. -/
theorem repairedLabelPMF_ae_eq_labelDensity (F : Measure (X × Fin K))
    [IsFiniteMeasure F] [NeZero K] (y : Fin K) :
    (fun x => repairedLabelPMF F x y) =ᵐ[featureMarginal F] fun x => labelDensity F y x := by
  filter_upwards [sum_labelDensity_eq_one_ae F] with x hx
  have hsum : ∑ z, labelDensity F z x = 1 := by
    simpa only [Finset.sum_apply, Pi.one_apply] using hx
  simp [repairedLabelPMF, hsum]

/-- Every repaired PMF coordinate is measurable. -/
theorem measurable_repairedLabelPMF (F : Measure (X × Fin K)) [IsFiniteMeasure F] [NeZero K]
    (y : Fin K) : Measurable (fun x => repairedLabelPMF F x y) := by
  classical
  let good : Set X := {x | ∑ z, labelDensity F z x = 1}
  let fallback : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  have hgood : MeasurableSet good := by
    change MeasurableSet ((fun x => ∑ z, labelDensity F z x) ⁻¹' {1})
    exact (Finset.measurable_sum Finset.univ fun z _ => measurable_labelDensity F z)
      (measurableSet_singleton _)
  have hrewrite : (fun x => repairedLabelPMF F x y) =
      fun x => if x ∈ good then labelDensity F y x else PMF.pure fallback y := by
    funext x
    by_cases hx : x ∈ good
    · have hsum : ∑ z, labelDensity F z x = 1 := by simpa [good] using hx
      rw [if_pos hx]
      simp [repairedLabelPMF, hsum]
    · have hsum : ¬ ∑ z, labelDensity F z x = 1 := by simpa [good] using hx
      rw [if_neg hx]
      simp [repairedLabelPMF, fallback, hsum]
  rw [hrewrite]
  exact Measurable.ite hgood (measurable_labelDensity F y) measurable_const

/-- Each original label-coordinate marginal is the feature marginal with the
corresponding repaired PMF coordinate as density. This is the coordinatewise
law identity needed before reconstructing the full joint law. -/
theorem labelMarginal_eq_withDensity_repaired (F : Measure (X × Fin K))
    [IsFiniteMeasure F] [NeZero K] (y : Fin K) :
    labelMarginal F y = (featureMarginal F).withDensity (fun x => repairedLabelPMF F x y) := by
  letI : IsFiniteMeasure (featureMarginal F) := by
    change IsFiniteMeasure (Measure.map Prod.fst F)
    exact Measure.isFiniteMeasure_map F Prod.fst
  letI (z : Fin K) : IsFiniteMeasure (labelMarginal F z) :=
    isFiniteMeasure_of_le (featureMarginal F) (labelMarginal_le_featureMarginal F z)
  calc
    labelMarginal F y = (featureMarginal F).withDensity (labelDensity F y) :=
      (Measure.withDensity_rnDeriv_eq _ _
        (labelMarginal_le_featureMarginal F y).absolutelyContinuous).symm
    _ = (featureMarginal F).withDensity (fun x => repairedLabelPMF F x y) :=
      withDensity_congr_ae (repairedLabelPMF_ae_eq_labelDensity F y).symm

/-- A coordinate marginal evaluates a measurable feature event as the original
joint law of that event together with the corresponding singleton label. -/
theorem labelMarginal_apply (F : Measure (X × Fin K)) (y : Fin K)
    (event : Set X) (hevent : MeasurableSet event) :
    labelMarginal F y event = F (event ×ˢ ({y} : Set (Fin K))) := by
  rw [labelMarginal, Measure.fst_apply hevent,
    Measure.restrict_apply (measurable_fst hevent)]
  rw [show Prod.fst ⁻¹' event ∩ (Set.univ ×ˢ ({y} : Set (Fin K))) =
      event ×ˢ ({y} : Set (Fin K)) by
    ext pair
    simp]

/-- The repaired finite-PMF kernel agrees with the original source law on every
measurable feature event crossed with one label singleton. -/
theorem repaired_compProd_apply_rectangle (F : Measure (X × Fin K))
    [IsFiniteMeasure F] [NeZero K] (event : Set X) (hevent : MeasurableSet event)
    (y : Fin K) :
    ((featureMarginal F) ⊗ₘ sourceGeneralBayesKernel (repairedLabelPMF F)
      (measurable_repairedLabelPMF F)) (event ×ˢ ({y} : Set (Fin K))) =
      labelMarginal F y event := by
  letI : IsFiniteMeasure (featureMarginal F) := by
    change IsFiniteMeasure (Measure.map Prod.fst F)
    exact Measure.isFiniteMeasure_map F Prod.fst
  rw [Measure.compProd_apply_prod hevent (measurableSet_singleton y)]
  change (∫⁻ x in event, (repairedLabelPMF F x).toMeasure {y} ∂featureMarginal F) = _
  calc
    (∫⁻ x in event, (repairedLabelPMF F x).toMeasure {y} ∂featureMarginal F) =
        ∫⁻ x in event, repairedLabelPMF F x y ∂featureMarginal F := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        PMF.toMeasure_apply_singleton (repairedLabelPMF F x) y (measurableSet_singleton y)
    _ = (featureMarginal F).withDensity (fun x => repairedLabelPMF F x y) event :=
      (withDensity_apply _ hevent).symm
    _ = labelMarginal F y event := congrArg (fun m : Measure X => m event)
      (labelMarginal_eq_withDensity_repaired F y).symm

/-- The original source law and repaired-PMF product law agree on every
measurable feature--singleton-label rectangle. Reassembly from these rectangles
to arbitrary joint measurable events remains a separate finite-slice step. -/
theorem sourceLaw_eq_repaired_on_rectangles (F : Measure (X × Fin K))
    [IsFiniteMeasure F] [NeZero K] (event : Set X) (hevent : MeasurableSet event)
    (y : Fin K) :
    F (event ×ˢ ({y} : Set (Fin K))) =
      ((featureMarginal F) ⊗ₘ sourceGeneralBayesKernel (repairedLabelPMF F)
        (measurable_repairedLabelPMF F)) (event ×ˢ ({y} : Set (Fin K))) := by
  calc
    F (event ×ˢ ({y} : Set (Fin K))) = labelMarginal F y event :=
      (labelMarginal_apply F y event hevent).symm
    _ = ((featureMarginal F) ⊗ₘ sourceGeneralBayesKernel (repairedLabelPMF F)
      (measurable_repairedLabelPMF F)) (event ×ˢ ({y} : Set (Fin K))) :=
      (repaired_compProd_apply_rectangle F event hevent y).symm

/-- Finite-label reassembly of the rectangle law identities. An arbitrary
measurable joint event is the disjoint union of its finitely many label slices,
so the original source law equals the repaired-PMF product law. -/
theorem sourceLaw_eq_repaired_compProd (F : Measure (X × Fin K))
    [IsFiniteMeasure F] [NeZero K] :
    F = (featureMarginal F) ⊗ₘ sourceGeneralBayesKernel (repairedLabelPMF F)
      (measurable_repairedLabelPMF F) := by
  ext s hs
  let slices : Fin K → Set (X × Fin K) := fun y =>
    ({x : X | (x, y) ∈ s} : Set X) ×ˢ ({y} : Set (Fin K))
  have hdisjoint : Pairwise (fun y z => Disjoint (slices y) (slices z)) := by
    intro y z hyz
    refine Set.disjoint_left.2 fun p hp hq => ?_
    exact hyz ((Set.mem_singleton_iff.mp hp.2).symm.trans (Set.mem_singleton_iff.mp hq.2))
  have hfiber : ∀ y : Fin K, MeasurableSet ({x : X | (x, y) ∈ s} : Set X) := fun y =>
    (measurable_id.prodMk measurable_const) hs
  have hmeasurable : ∀ y, MeasurableSet (slices y) := fun y =>
    (hfiber y).prod (measurableSet_singleton y)
  have hcover : (⋃ y, slices y) = s := by
    ext p
    constructor
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨y, hy⟩
      change (p.1, y) ∈ s ∧ p.2 = y at hy
      have hp_eq : p = (p.1, y) := by
        apply Prod.ext
        · rfl
        · exact hy.2
      rw [hp_eq]
      exact hy.1
    · intro hp
      refine Set.mem_iUnion.mpr ⟨p.2, ?_⟩
      change (p.1, p.2) ∈ s ∧ p.2 = p.2
      exact ⟨hp, rfl⟩
  calc
    F s = F (⋃ y, slices y) := by rw [hcover]
    _ = ∑' y, F (slices y) := measure_iUnion hdisjoint hmeasurable
    _ = ∑' y, ((featureMarginal F) ⊗ₘ sourceGeneralBayesKernel (repairedLabelPMF F)
      (measurable_repairedLabelPMF F)) (slices y) := by
      apply tsum_congr
      intro y
      simpa [slices] using sourceLaw_eq_repaired_on_rectangles F
        ({x : X | (x, y) ∈ s} : Set X) (hfiber y) y
    _ = ((featureMarginal F) ⊗ₘ sourceGeneralBayesKernel (repairedLabelPMF F)
      (measurable_repairedLabelPMF F)) (⋃ y, slices y) :=
      (measure_iUnion hdisjoint hmeasurable).symm
    _ = ((featureMarginal F) ⊗ₘ sourceGeneralBayesKernel (repairedLabelPMF F)
      (measurable_repairedLabelPMF F)) s := by rw [hcover]

/-- IID draws from the original source law, split into feature and label
datasets, have the same law as IID feature draws followed by the reconstructed
conditional PMF labels. This remains a law representation, not an equality to
an independently supplied source classifier. -/
theorem sourceIidLaw_eq_repaired_bayes_dataset_law (F : Measure (X × Fin K))
    [IsProbabilityMeasure F] [NeZero K] :
    (sourceIidJointLaw F N).map sourceGeneralDatasetSplit =
      sourceGeneralBayesDatasetLaw (N := N) (featureMarginal F) (repairedLabelPMF F)
        (measurable_repairedLabelPMF F) := by
  letI : IsProbabilityMeasure (featureMarginal F) := by
    change IsProbabilityMeasure (Measure.map Prod.fst F)
    exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  calc
    (sourceIidJointLaw F N).map sourceGeneralDatasetSplit =
        (sourceIidJointLaw ((featureMarginal F) ⊗ₘ
          sourceGeneralBayesKernel (repairedLabelPMF F) (measurable_repairedLabelPMF F)) N).map
          sourceGeneralDatasetSplit :=
      congrArg (fun μ : Measure (X × Fin K) =>
        (sourceIidJointLaw μ N).map sourceGeneralDatasetSplit)
        (sourceLaw_eq_repaired_compProd F)
    _ = sourceGeneralBayesDatasetLaw (N := N) (featureMarginal F) (repairedLabelPMF F)
        (measurable_repairedLabelPMF F) :=
      source_general_iid_bayes_split (N := N) (featureMarginal F)
        (repairedLabelPMF F) (measurable_repairedLabelPMF F)

/-- The reconstructed PMF satisfies the one-feature Bayes indicator identity
for every measurable decision map. It is a law-level building block for the
source proof's conditional-expectation step, but does not identify a separately
supplied source classifier with this measurable version. -/
theorem repairedLabelPMF_bayes_indicator (F : Measure (X × Fin K))
    [IsFiniteMeasure F] [NeZero K] (choose : X → Fin K) (hchoose : Measurable choose) :
    F {xy : X × Fin K | choose xy.1 = xy.2} =
      ∫⁻ x, repairedLabelPMF F x (choose x) ∂featureMarginal F := by
  letI : IsFiniteMeasure (featureMarginal F) := by
    change IsFiniteMeasure (Measure.map Prod.fst F)
    exact Measure.isFiniteMeasure_map F Prod.fst
  have hevent : MeasurableSet {xy : X × Fin K | choose xy.1 = xy.2} :=
    measurableSet_eq_fun (hchoose.comp measurable_fst) measurable_snd
  calc
    F {xy : X × Fin K | choose xy.1 = xy.2} =
        ((featureMarginal F) ⊗ₘ sourceGeneralBayesKernel (repairedLabelPMF F)
          (measurable_repairedLabelPMF F)) {xy : X × Fin K | choose xy.1 = xy.2} :=
      congrArg (fun μ : Measure (X × Fin K) =>
        μ {xy : X × Fin K | choose xy.1 = xy.2})
        (sourceLaw_eq_repaired_compProd F)
    _ = ∫⁻ x, (repairedLabelPMF F x).toMeasure {y | choose x = y}
        ∂featureMarginal F := by
      rw [Measure.compProd_apply hevent]
      change (∫⁻ x, (repairedLabelPMF F x).toMeasure
        (Prod.mk x ⁻¹' {xy : X × Fin K | choose xy.1 = xy.2}) ∂featureMarginal F) = _
      apply lintegral_congr
      intro x
      congr 1
    _ = ∫⁻ x, repairedLabelPMF F x (choose x) ∂featureMarginal F := by
      apply lintegral_congr
      intro x
      rw [show {y | choose x = y} = ({choose x} : Set (Fin K)) by
        ext y
        simp,
        PMF.toMeasure_apply_singleton (repairedLabelPMF F x) (choose x)
          (measurableSet_singleton (choose x))]

/-- A probability source law has a probability feature marginal. -/
theorem featureMarginal_isProbabilityMeasure (F : Measure (X × Fin K))
    [IsProbabilityMeasure F] : IsProbabilityMeasure (featureMarginal F) := by
  change IsProbabilityMeasure (Measure.map Prod.fst F)
  exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

/-- Arbitrary finite-label probability laws can feed the measured optimizer
candidate through their reconstructed conditional PMF. This packages the
completed joint-law representation with the existing optimizer conclusion; it
does not identify an externally supplied source classifier `q` with this
measurable version or discharge the source reference/policy regularity. -/
theorem finiteSourceLaw_theorem2i_candidate (F : Measure (X × Fin K))
    [IsProbabilityMeasure F] [NeZero K]
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hprefSimplex : ∀ sample, (∀ y, 0 ≤ pref sample y) ∧ (∑ y, pref sample y) = 1)
    (hN : 0 < N) (γ : ℝ) :
    ∃ joint : SourceWeightedOptimizerCharacterization.Input N K →
        PMF (SourcePolicyAdmissibility.Decision N K),
      F = ((featureMarginal F) ⊗ₘ sourceGeneralBayesKernel (repairedLabelPMF F)
        (measurable_repairedLabelPMF F)) ∧
      (∀ a, Measurable (fun u => joint u a)) ∧
      ∀ other : SourceWeightedOptimizerCharacterization.Input N K →
          PMF (SourcePolicyAdmissibility.Decision N K),
        (∀ a, Measurable (fun u => other u a)) →
          Pareto.weightedObjective γ
              (SourceJointPolicyObjectives.trueAccuracy (featureMarginal F) (repairedLabelPMF F))
              (SourceJointPolicyObjectives.fidelity (featureMarginal F) pref)
              (SourceJointPolicyObjectives.evaluatePolicy (repairedLabelPMF F) pref other) ≤
            Pareto.weightedObjective γ
              (SourceJointPolicyObjectives.trueAccuracy (featureMarginal F) (repairedLabelPMF F))
              (SourceJointPolicyObjectives.fidelity (featureMarginal F) pref)
              (SourceJointPolicyObjectives.evaluatePolicy (repairedLabelPMF F) pref joint) := by
  letI : IsProbabilityMeasure (featureMarginal F) := featureMarginal_isProbabilityMeasure F
  rcases DSWG24DiscretizationBias.SourceWeightedOptimizerCharacterization.source_theorem2i_joint_rule_exists
    (featureMarginal F) (repairedLabelPMF F) (fun y => measurable_repairedLabelPMF F y)
    pref hpref hprefSimplex hN γ with ⟨joint, hjoint, hmax⟩
  exact ⟨joint, sourceLaw_eq_repaired_compProd F, hjoint, hmax⟩

end DSWG24DiscretizationBias.FiniteLabelSourceLawBridge

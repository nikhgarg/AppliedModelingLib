import GJ19OptimalBinaryRatingSystems.AppendixB

open scoped BigOperators

namespace GJ19OptimalBinaryRatingSystems

noncomputable section

open MeasureTheory

/-- A finite interval partition of `[0,1]`, with no constraint on unused cutpoints. -/
def finiteIntervalPartitionFeasible (M : ℕ) (s : ℕ → ℝ) : Prop :=
  s 0 = 0 ∧ s M = 1 ∧ ∀ i : Fin M, 0 ≤ s (i.val + 1) - s i.val

/-- The Kendall objective depends only on the finite partition cutpoints. -/
theorem kendallOrderedPairIntervalObjective_congr_finite
    {M : ℕ} {s t : ℕ → ℝ}
    (hst : ∀ k : ℕ, k ≤ M → s k = t k) :
    kendallConstantWeightOrderedPairIntervalObjective M s =
      kendallConstantWeightOrderedPairIntervalObjective M t := by
  unfold kendallConstantWeightOrderedPairIntervalObjective
  refine Finset.sum_congr rfl ?_
  intro i _hi
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [hst i.val (by omega), hst (i.val + 1) (by omega),
    hst j.val (by omega), hst (j.val + 1) (by omega)]

/-- The Spearman objective depends only on the finite partition cutpoints. -/
theorem spearmanOrderedPairIntervalObjective_congr_finite
    {M : ℕ} {s t : ℕ → ℝ}
    (hst : ∀ k : ℕ, k ≤ M → s k = t k) :
    spearmanLinearWeightOrderedPairIntervalObjective M s =
      spearmanLinearWeightOrderedPairIntervalObjective M t := by
  unfold spearmanLinearWeightOrderedPairIntervalObjective
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hiM := Finset.mem_range.mp hi
  have hjM := Finset.mem_range.mp hj
  rw [hst i (by omega), hst (i + 1) (by omega),
    hst j (by omega), hst (j + 1) (by omega)]

/-- Holding the last cutpoint fixed extends a finite interval partition monotonically. -/
theorem monotone_clampedCutpoints_of_finiteIntervalPartitionFeasible
    {M : ℕ} {s : ℕ → ℝ} (hs : finiteIntervalPartitionFeasible M s) :
    Monotone (fun k : ℕ => s (min k M)) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k < M
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    exact sub_nonneg.mp (hs.2.2 ⟨k, hk⟩)
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- The equispaced cutpoints form a finite interval partition. -/
theorem finiteIntervalPartitionFeasible_equispaced
    {M : ℕ} (hM : 0 < M) :
    finiteIntervalPartitionFeasible M (equispacedIntervalCutpoint M) := by
  refine ⟨equispacedIntervalCutpoint_zero M,
    equispacedIntervalCutpoint_self hM, ?_⟩
  intro i
  rw [equispacedIntervalCutpoint_gap hM i]
  positivity

/-- Agreement with equispaced cutpoints on the finite range gives a feasible partition. -/
theorem finiteIntervalPartitionFeasible_of_equispaced_eq
    {M : ℕ} (hM : 0 < M) (s : ℕ → ℝ)
    (hs : ∀ k : ℕ, k ≤ M → s k = equispacedIntervalCutpoint M k) :
    finiteIntervalPartitionFeasible M s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hs 0 (by omega)]
    exact equispacedIntervalCutpoint_zero M
  · rw [hs M le_rfl]
    exact equispacedIntervalCutpoint_self hM
  · intro i
    rw [hs (i.val + 1) (by omega), hs i.val (by omega),
      equispacedIntervalCutpoint_gap hM i]
    positivity

/-- Lemma C.11: equispaced cutpoints attain the largest finite-partition Kendall objective. -/
theorem lemmaC11_finite_partition_equispaced_isMaximizerOn
    {M : ℕ} (hM : 0 < M) :
    AppliedModelingLib.Optimization.IsMaximizerOn
      (finiteIntervalPartitionFeasible M)
      (kendallConstantWeightOrderedPairIntervalObjective M)
      (equispacedIntervalCutpoint M) := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine ⟨finiteIntervalPartitionFeasible_equispaced hM, ?_⟩
  intro s hs
  exact
    (lemmaC11_kendall_constant_weight_ordered_pair_interval_objective_equispaced_isMaximizerOn
      hM).2 s ⟨hs.1, hs.2.1⟩

/-- Lemma C.12: equispaced cutpoints attain the largest finite-partition Spearman objective. -/
theorem lemmaC12_finite_partition_equispaced_isMaximizerOn
    {M : ℕ} (hM : 0 < M) :
    AppliedModelingLib.Optimization.IsMaximizerOn
      (finiteIntervalPartitionFeasible M)
      (spearmanLinearWeightOrderedPairIntervalObjective M)
      (equispacedIntervalCutpoint M) := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine ⟨finiteIntervalPartitionFeasible_equispaced hM, ?_⟩
  intro s hs
  let t : ℕ → ℝ := fun k => s (min k M)
  have hst : ∀ k : ℕ, k ≤ M → s k = t k := by
    intro k hk
    simp only [t, Nat.min_eq_left hk]
  have ht : monotoneIntervalCutpointsEndpointFeasible M t := by
    refine ⟨monotone_clampedCutpoints_of_finiteIntervalPartitionFeasible hs, ?_, ?_⟩
    · simpa only [t, Nat.zero_min] using hs.1
    · simpa only [t, Nat.min_self] using hs.2.1
  rw [spearmanOrderedPairIntervalObjective_congr_finite hst]
  exact
    (lemmaC12_spearman_linear_weight_ordered_pair_interval_objective_equispaced_isMaximizerOn
      hM).2 t ht

/-- Lemma C.11 equality case: a finite-partition Kendall maximizer has exactly the equispaced cutpoints. -/
theorem lemmaC11_finite_partition_isMaximizerOn_iff_equispaced
    {M : ℕ} (hM : 0 < M) (s : ℕ → ℝ) :
    AppliedModelingLib.Optimization.IsMaximizerOn
        (finiteIntervalPartitionFeasible M)
        (kendallConstantWeightOrderedPairIntervalObjective M) s ↔
      ∀ k : ℕ, k ≤ M → s k = equispacedIntervalCutpoint M k := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hequi := lemmaC11_finite_partition_equispaced_isMaximizerOn hM
  constructor
  · intro hs
    have heq :
        kendallConstantWeightOrderedPairIntervalObjective M s =
          kendallConstantWeightOrderedPairIntervalObjective M
            (equispacedIntervalCutpoint M) :=
      le_antisymm (hequi.2 s hs.1) (hs.2 _ hequi.1)
    have hgap :=
      lemmaC11_kendall_constant_weight_ordered_pair_interval_objective_eq_equispaced_uniform_gap
        hM s hs.1.1 hs.1.2.1 heq
    exact intervalCutpoints_eq_equispacedIntervalCutpoint_of_uniform_gap
      s hs.1.1 hgap
  · intro hs
    refine ⟨finiteIntervalPartitionFeasible_of_equispaced_eq hM s hs, ?_⟩
    intro t ht
    rw [kendallOrderedPairIntervalObjective_congr_finite hs]
    exact hequi.2 t ht

/-- Lemma C.12 equality case: a finite-partition Spearman maximizer has exactly the equispaced cutpoints. -/
theorem lemmaC12_finite_partition_isMaximizerOn_iff_equispaced
    {M : ℕ} (hM : 0 < M) (s : ℕ → ℝ) :
    AppliedModelingLib.Optimization.IsMaximizerOn
        (finiteIntervalPartitionFeasible M)
        (spearmanLinearWeightOrderedPairIntervalObjective M) s ↔
      ∀ k : ℕ, k ≤ M → s k = equispacedIntervalCutpoint M k := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hequi := lemmaC12_finite_partition_equispaced_isMaximizerOn hM
  constructor
  · intro hs
    let t : ℕ → ℝ := fun k => s (min k M)
    have hst : ∀ k : ℕ, k ≤ M → s k = t k := by
      intro k hk
      simp only [t, Nat.min_eq_left hk]
    have ht : monotoneIntervalCutpointsEndpointFeasible M t := by
      refine ⟨monotone_clampedCutpoints_of_finiteIntervalPartitionFeasible hs.1, ?_, ?_⟩
      · simpa only [t, Nat.zero_min] using hs.1.1
      · simpa only [t, Nat.min_self] using hs.1.2.1
    have heq :
        spearmanLinearWeightOrderedPairIntervalObjective M t =
          spearmanLinearWeightOrderedPairIntervalObjective M
            (equispacedIntervalCutpoint M) := by
      rw [← spearmanOrderedPairIntervalObjective_congr_finite hst]
      exact le_antisymm (hequi.2 s hs.1) (hs.2 _ hequi.1)
    have hgap :=
      lemmaC12_spearman_linear_weight_ordered_pair_interval_objective_eq_equispaced_uniform_gap
        hM t ht.1 ht.2.1 ht.2.2 heq
    have ht_equi := intervalCutpoints_eq_equispacedIntervalCutpoint_of_uniform_gap
      t ht.2.1 hgap
    intro k hk
    exact (hst k hk).trans (ht_equi k hk)
  · intro hs
    refine ⟨finiteIntervalPartitionFeasible_of_equispaced_eq hM s hs, ?_⟩
    intro t ht
    rw [spearmanOrderedPairIntervalObjective_congr_finite hs]
    exact hequi.2 t ht

/-- Equation (27), as a sum of constant-weight Lebesgue integrals over ordered cells. -/
def kendallCellIntegralObjective (M : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin M,
    if i < j then
      ∫ _q : ℝ × ℝ in Set.Ico (s i.val) (s (i.val + 1)) ×ˢ
          Set.Ico (s j.val) (s (j.val + 1)),
        (1 : ℝ) ∂(volume.prod volume)
    else 0

/-- Equation (28), as a sum of linear-distance Lebesgue integrals over ordered cells. -/
def spearmanCellIntegralObjective (M : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
    if i < j then
      ∫ q : ℝ × ℝ in Set.Ico (s i) (s (i + 1)) ×ˢ
          Set.Ico (s j) (s (j + 1)),
        (q.2 - q.1) ∂(volume.prod volume)
    else 0

/-- Changing which endpoints belong to a rectangle does not change its Lebesgue integral. -/
theorem rectangleIntegral_Ico_eq_Ioc
    (weight : ℝ × ℝ → ℝ) (a b c d : ℝ) :
    (∫ q in Set.Ico a b ×ˢ Set.Ico c d, weight q ∂(volume.prod volume)) =
      ∫ q in Set.Ioc a b ×ˢ Set.Ioc c d, weight q ∂(volume.prod volume) := by
  exact setIntegral_congr_set
    (Measure.set_prod_ae_eq (Ico_ae_eq_Ioc (μ := volume))
      (Ico_ae_eq_Ioc (μ := volume)))

/-- Constant weight integrates to the rectangle area. -/
theorem constantWeight_rectangleIntegral_eq_area_of_le
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ _q : ℝ × ℝ in Set.Ico a b ×ˢ Set.Ico c d,
        (1 : ℝ) ∂(volume.prod volume)) =
      (b - a) * (d - c) := by
  rw [rectangleIntegral_Ico_eq_Ioc]
  have hprod :
      (∫ _q : ℝ × ℝ in Set.Ioc a b ×ˢ Set.Ioc c d,
          (1 : ℝ) ∂(volume.prod volume)) =
        (∫ _x : ℝ in Set.Ioc a b, (1 : ℝ) ∂volume) *
          ∫ _y : ℝ in Set.Ioc c d, (1 : ℝ) ∂volume := by
    simpa only [one_mul] using
      (setIntegral_prod_mul (μ := volume) (ν := volume)
        (f := fun _x : ℝ => (1 : ℝ)) (g := fun _y : ℝ => (1 : ℝ))
        (Set.Ioc a b) (Set.Ioc c d))
  rw [hprod]
  simp [Real.volume_real_Ioc_of_le hab, Real.volume_real_Ioc_of_le hcd]

/-- Equation (27)'s cell integrals are exactly the finite Kendall objective. -/
theorem kendallCellIntegralObjective_eq_orderedPair_of_feasible
    {M : ℕ} {s : ℕ → ℝ} (hs : finiteIntervalPartitionFeasible M s) :
    kendallCellIntegralObjective M s =
      kendallConstantWeightOrderedPairIntervalObjective M s := by
  unfold kendallCellIntegralObjective kendallConstantWeightOrderedPairIntervalObjective
  refine Finset.sum_congr rfl ?_
  intro i _hi
  refine Finset.sum_congr rfl ?_
  intro j _hj
  by_cases hij : i < j
  · simp only [hij, if_true]
    exact constantWeight_rectangleIntegral_eq_area_of_le
      (sub_nonneg.mp (hs.2.2 i)) (sub_nonneg.mp (hs.2.2 j))
  · simp only [hij, if_false]

/-- Equation (28)'s cell integrals are exactly the finite Spearman objective. -/
theorem spearmanCellIntegralObjective_eq_orderedPair_of_feasible
    {M : ℕ} {s : ℕ → ℝ} (hs : finiteIntervalPartitionFeasible M s) :
    spearmanCellIntegralObjective M s =
      spearmanLinearWeightOrderedPairIntervalObjective M s := by
  unfold spearmanCellIntegralObjective spearmanLinearWeightOrderedPairIntervalObjective
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  by_cases hij : i < j
  · simp only [hij, if_true]
    rw [rectangleIntegral_Ico_eq_Ioc]
    have hlow := sub_nonneg.mp (hs.2.2 ⟨i, Finset.mem_range.mp hi⟩)
    have hhigh := sub_nonneg.mp (hs.2.2 ⟨j, Finset.mem_range.mp hj⟩)
    simpa only [add_comm] using
      spearmanLinearWeight_rectangleIntegral_eq_midpoint_area_of_le hlow hhigh
  · simp only [hij, if_false]

/-- Lemma C.11: the maximizers of the source cell-integral objective are the equispaced partitions. -/
theorem lemmaC11_cell_integral_isMaximizerOn_iff_equispaced
    {M : ℕ} (hM : 0 < M) (s : ℕ → ℝ) :
    AppliedModelingLib.Optimization.IsMaximizerOn
        (finiteIntervalPartitionFeasible M) (kendallCellIntegralObjective M) s ↔
      ∀ k : ℕ, k ≤ M → s k = equispacedIntervalCutpoint M k := by
  rw [← lemmaC11_finite_partition_isMaximizerOn_iff_equispaced hM s]
  constructor
  · intro hs
    refine ⟨hs.1, ?_⟩
    intro t ht
    rw [← kendallCellIntegralObjective_eq_orderedPair_of_feasible ht,
      ← kendallCellIntegralObjective_eq_orderedPair_of_feasible hs.1]
    exact hs.2 t ht
  · intro hs
    refine ⟨hs.1, ?_⟩
    intro t ht
    rw [kendallCellIntegralObjective_eq_orderedPair_of_feasible ht,
      kendallCellIntegralObjective_eq_orderedPair_of_feasible hs.1]
    exact hs.2 t ht

/-- Lemma C.12: the maximizers of the source cell-integral objective are the equispaced partitions. -/
theorem lemmaC12_cell_integral_isMaximizerOn_iff_equispaced
    {M : ℕ} (hM : 0 < M) (s : ℕ → ℝ) :
    AppliedModelingLib.Optimization.IsMaximizerOn
        (finiteIntervalPartitionFeasible M) (spearmanCellIntegralObjective M) s ↔
      ∀ k : ℕ, k ≤ M → s k = equispacedIntervalCutpoint M k := by
  rw [← lemmaC12_finite_partition_isMaximizerOn_iff_equispaced hM s]
  constructor
  · intro hs
    refine ⟨hs.1, ?_⟩
    intro t ht
    rw [← spearmanCellIntegralObjective_eq_orderedPair_of_feasible ht,
      ← spearmanCellIntegralObjective_eq_orderedPair_of_feasible hs.1]
    exact hs.2 t ht
  · intro hs
    refine ⟨hs.1, ?_⟩
    intro t ht
    rw [spearmanCellIntegralObjective_eq_orderedPair_of_feasible ht,
      spearmanCellIntegralObjective_eq_orderedPair_of_feasible hs.1]
    exact hs.2 t ht

end

end GJ19OptimalBinaryRatingSystems

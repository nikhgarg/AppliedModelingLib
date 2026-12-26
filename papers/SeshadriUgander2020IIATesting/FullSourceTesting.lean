import SeshadriUgander2020IIATesting.Testing
import SeshadriUgander2020IIATesting.AppendixProjection

/-! # Full Source Testing -/

namespace SeshadriUgander2020IIATesting

open scoped BigOperators

namespace ChoiceSystem

variable {F : ChoiceFrame}

/-- Every observed set has positive sampling mass under the uniform system. -/
theorem uniform_positiveSetMass (F : ChoiceFrame) : (uniform F).PositiveSetMass := by
  intro C
  rw [uniform_setMass]
  apply div_pos
  · exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) (F.card_two_le C)
  · exact_mod_cast F.incidenceCount_pos

/-- Balanced perturbations preserve positive set masses, including `ε = 1`
where some individual incidence masses may vanish. -/
theorem perturb_positiveSetMass (b : BalancedSign F) (ε : ℝ)
    (hε_nonneg : 0 ≤ ε) (hε_le_one : ε ≤ 1) :
    (perturb b ε hε_nonneg hε_le_one).PositiveSetMass := by
  intro C
  rw [perturb_setMass]
  exact uniform_positiveSetMass F C

end ChoiceSystem

namespace FullSourceTesting

open ChoiceSystem

variable {F : ChoiceFrame}

/-- The modeled positive-score IIA null, with positive sampling of every set. -/
noncomputable def NullClass (F : ChoiceFrame) : Set (ChoiceSystem F) :=
  {p | p.IIAInterior}

/-- The modeled alternative, separated from the positive-score null. -/
noncomputable def AlternativeClass (F : ChoiceFrame) (δ : ℝ) : Set (ChoiceSystem F) :=
  {q | q.PositiveSetMass ∧ ∀ p ∈ NullClass F, δ ≤ totalVariation q p}

/-- Equal-prior error for the actual `N`-observation product experiment. -/
noncomputable def binaryRisk (N : ℕ) (p q : ChoiceSystem F)
    (φ : FiniteDistribution.Test (Fin N → F.Observation)) : ℝ :=
  FiniteDistribution.binaryError
    (FiniteDistribution.product (asFiniteDistribution p) N)
    (FiniteDistribution.product (asFiniteDistribution q) N) φ

/-- Every test has an admissible null/alternative pair whose error is large. -/
noncomputable def LowerBound (N : ℕ) (δ lower : ℝ) : Prop :=
  ∀ φ : FiniteDistribution.Test (Fin N → F.Observation),
    ∃ p ∈ NullClass F, ∃ q ∈ AlternativeClass F δ, lower ≤ binaryRisk N p q φ

/-- Uniform quarter accuracy over both modeled classes. -/
noncomputable def HasQuarterAccurateTest (N : ℕ) (δ : ℝ) : Prop :=
  ∃ φ : FiniteDistribution.Test (Fin N → F.Observation),
    ∀ p ∈ NullClass F, ∀ q ∈ AlternativeClass F δ, binaryRisk N p q φ ≤ 1 / 4

/-- The uniform system is an admissible member of the modeled null. -/
theorem uniform_mem_nullClass (F : ChoiceFrame) : uniform F ∈ NullClass F :=
  ⟨uniform_satisfiesIIA F, uniform_positiveSetMass F⟩

/-- Separation from all represented IIA systems implies separation from the
source null, without dropping admissibility of the alternative. -/
theorem mem_alternativeClass_of_separated {q : ChoiceSystem F} {δ : ℝ}
    (hpositive : q.PositiveSetMass) (hseparated : SeparatedFromIIA q δ) :
    q ∈ AlternativeClass F δ := by
  refine ⟨hpositive, ?_⟩
  intro p hp
  exact hseparated p hp.1

namespace CycleDecomposition

variable (D : ChoiceSystem.CycleDecomposition F)

/-- The cycle-orientation family stays in the source model, with the exact
separation radius obtained from the alternating incidence traversal. -/
theorem oriented_mem_alternativeClass (W : D.AlternatingCycleWitness)
    (a : D.Cycle → Bool) (ε : ℝ) (hε_nonneg : 0 ≤ ε) (hε_le_one : ε ≤ 1) :
    perturb (D.orientedSign a) ε hε_nonneg hε_le_one ∈
      AlternativeClass F
        (ε * (Fintype.card D.Cycle : ℝ) / (2 * (F.incidenceCount : ℝ))) := by
  apply mem_alternativeClass_of_separated
  · exact perturb_positiveSetMass _ _ _ _
  · exact ChoiceSystem.CycleDecomposition.AlternatingCycleWitness.orientedSign_separatedFromIIA
      (D := D) W a ε hε_nonneg hε_le_one

/-- For every test, finite-mixture averaging selects an admissible component;
the separated alternative class need not contain the mixture itself. -/
theorem lowerBound_oriented_cycles (W : D.AlternatingCycleWitness)
    (ε : ℝ) (hε_nonneg : 0 ≤ ε) (hε_le_one : ε ≤ 1) (N : ℕ) :
    LowerBound (F := F) N
      (ε * (Fintype.card D.Cycle : ℝ) / (2 * (F.incidenceCount : ℝ)))
      (1 / 2 - (1 / 4 : ℝ) *
        Real.sqrt (Real.exp (((N : ℝ) ^ 2 * ε ^ 4 /
          (2 * (F.incidenceCount : ℝ))) *
          CycleMixture.cycleDispersion F.incidenceCount D.length) - 1)) := by
  intro φ
  have hmixture := D.binaryError_lower_oriented_cycles ε hε_nonneg hε_le_one N
    (fun sample => !φ sample)
  obtain ⟨a, _ha, herror⟩ :=
    FiniteDistribution.exists_component_standardError_ge_mixture
      (B := (Finset.univ : Finset (D.Cycle → Bool))) Finset.univ_nonempty
      (q := fun a => FiniteDistribution.product
        (asFiniteDistribution (perturb (D.orientedSign a) ε hε_nonneg hε_le_one)) N)
      (p := FiniteDistribution.product (asFiniteDistribution (uniform F)) N)
      φ _ (by simpa only [FiniteDistribution.mixtureOfProducts] using hmixture)
  exact ⟨uniform F, uniform_mem_nullClass F,
    perturb (D.orientedSign a) ε hε_nonneg hε_le_one,
    oriented_mem_alternativeClass D W a ε hε_nonneg hε_le_one, herror⟩

theorem theorem1_fullSource_lowerBound (W : D.AlternatingCycleWitness)
    (δ : ℝ) (hδ_nonneg : 0 ≤ δ)
    (hconstruction : 2 * D.cycleMean * δ ≤ 1) (N : ℕ) :
    LowerBound (F := F) N δ
      (1 / 2 - (1 / 4 : ℝ) * Real.sqrt (Real.exp
        ((8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
            F.incidenceCount D.length * (N : ℝ) ^ 2 * δ ^ 4) /
          (F.incidenceCount : ℝ)) - 1)) := by
  let ε : ℝ := 2 * D.cycleMean * δ
  have hε_nonneg : 0 ≤ ε := by
    dsimp [ε]
    exact mul_nonneg (mul_nonneg (by norm_num) D.cycleMean_pos.le) hδ_nonneg
  have hε_le_one : ε ≤ 1 := hconstruction
  have hbase := lowerBound_oriented_cycles D W ε hε_nonneg hε_le_one N
  have hd : (F.incidenceCount : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt F.incidenceCount_pos
  have hc : (Fintype.card D.Cycle : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt D.cycle_card_pos
  have hradius : ε * (Fintype.card D.Cycle : ℝ) /
      (2 * (F.incidenceCount : ℝ)) = δ := by
    dsimp [ε]
    unfold ChoiceSystem.CycleDecomposition.cycleMean
    field_simp [hd, hc]
  have hexponent := D.source_exponent_after_epsilon_substitution D.cycleMean δ N
  change ((N : ℝ) ^ 2 * ε ^ 4 / (2 * (F.incidenceCount : ℝ))) *
      CycleMixture.cycleDispersion F.incidenceCount D.length = _ at hexponent
  rw [hradius, hexponent] at hbase
  exact hbase

/-- Under the small-exponent condition, every test fails the quarter-error
threshold at some admissible pair from the modeled classes. -/
theorem theorem1_fullSource_quarterObstruction (W : D.AlternatingCycleWitness)
    (δ : ℝ) (hδ_nonneg : 0 ≤ δ)
    (hconstruction : 2 * D.cycleMean * δ ≤ 1) (N : ℕ)
    (hexponent : (8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
      F.incidenceCount D.length * (N : ℝ) ^ 2 * δ ^ 4) /
        (F.incidenceCount : ℝ) < Real.log 2) :
    ∀ φ : FiniteDistribution.Test (Fin N → F.Observation),
      ∃ p ∈ NullClass F, ∃ q ∈ AlternativeClass F δ,
        (1 / 4 : ℝ) < binaryRisk N p q φ := by
  intro φ
  obtain ⟨p, hp, q, hq, hrisk⟩ :=
    theorem1_fullSource_lowerBound D W δ hδ_nonneg hconstruction N φ
  exact ⟨p, hp, q, hq,
    (ChoiceSystem.quarter_lt_riskLower_of_exponent_lt_log_two hexponent).trans_le hrisk⟩

/-- A test uniformly quarter-accurate over the source classes forces the
Theorem-1 exponent to be at least `log 2`. -/
theorem theorem1_fullSource_log_two_le_exponent (W : D.AlternatingCycleWitness)
    (δ : ℝ) (hδ_nonneg : 0 ≤ δ)
    (hconstruction : 2 * D.cycleMean * δ ≤ 1) (N : ℕ)
    (haccurate : HasQuarterAccurateTest (F := F) N δ) :
    Real.log 2 ≤ (8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
      F.incidenceCount D.length * (N : ℝ) ^ 2 * δ ^ 4) / (F.incidenceCount : ℝ) := by
  by_contra hnot
  obtain ⟨φ, hφ⟩ := haccurate
  obtain ⟨p, hp, q, hq, herr⟩ := theorem1_fullSource_quarterObstruction D W δ
    hδ_nonneg hconstruction N (lt_of_not_ge hnot) φ
  linarith [hφ p hp q hq]

private theorem cycleDispersion_pos :
    0 < CycleMixture.cycleDispersion F.incidenceCount D.length := by
  unfold CycleMixture.cycleDispersion
  refine mul_pos (one_div_pos.mpr (by exact_mod_cast F.incidenceCount_pos)) ?_
  refine Finset.sum_pos' (fun i _ => sq_nonneg _) ?_
  obtain ⟨i⟩ := D.cycle_nonempty
  exact ⟨i, Finset.mem_univ _, sq_pos_of_pos (by exact_mod_cast D.length_pos i)⟩

/-- Explicit sample-size lower bound for quarter accuracy over the full
source classes. -/
theorem theorem1_fullSource_sampleLowerBound (W : D.AlternatingCycleWitness)
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hconstruction : 2 * D.cycleMean * δ ≤ 1) (N : ℕ)
    (haccurate : HasQuarterAccurateTest (F := F) N δ) :
    Real.sqrt (((F.incidenceCount : ℝ) * Real.log 2) /
      (8 * D.cycleMean ^ 4 *
        CycleMixture.cycleDispersion F.incidenceCount D.length * δ ^ 4)) ≤ (N : ℝ) := by
  have hbase := theorem1_fullSource_log_two_le_exponent D W δ hδ_pos.le
    hconstruction N haccurate
  have hdpos : 0 < (F.incidenceCount : ℝ) := by exact_mod_cast F.incidenceCount_pos
  have hdenpos : 0 < 8 * D.cycleMean ^ 4 *
      CycleMixture.cycleDispersion F.incidenceCount D.length * δ ^ 4 := by
    exact mul_pos
      (mul_pos (mul_pos (by norm_num) (pow_pos D.cycleMean_pos 4))
        (cycleDispersion_pos D)) (pow_pos hδ_pos 4)
  have hsquared : ((F.incidenceCount : ℝ) * Real.log 2) /
      (8 * D.cycleMean ^ 4 *
        CycleMixture.cycleDispersion F.incidenceCount D.length * δ ^ 4) ≤ (N : ℝ) ^ 2 := by
    rw [div_le_iff₀ hdenpos]
    have hmult := (le_div_iff₀ hdpos).mp hbase
    calc
      (F.incidenceCount : ℝ) * Real.log 2 = Real.log 2 * (F.incidenceCount : ℝ) := by ring
      _ ≤ 8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
          F.incidenceCount D.length * (N : ℝ) ^ 2 * δ ^ 4 := hmult
      _ = (N : ℝ) ^ 2 * (8 * D.cycleMean ^ 4 *
          CycleMixture.cycleDispersion F.incidenceCount D.length * δ ^ 4) := by ring
  calc
    Real.sqrt (((F.incidenceCount : ℝ) * Real.log 2) /
        (8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
          F.incidenceCount D.length * δ ^ 4)) ≤ Real.sqrt ((N : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt hsquared
    _ = (N : ℝ) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]; positivity

/-- Explicit separation-radius lower bound for quarter accuracy over the
modeled classes. Nested square roots denote the nonnegative fourth root. -/
theorem theorem1_fullSource_radiusLowerBound (W : D.AlternatingCycleWitness)
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hconstruction : 2 * D.cycleMean * δ ≤ 1) (N : ℕ) (hN_pos : 0 < N)
    (haccurate : HasQuarterAccurateTest (F := F) N δ) :
    Real.sqrt (Real.sqrt (((F.incidenceCount : ℝ) * Real.log 2) /
      (8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
        F.incidenceCount D.length * (N : ℝ) ^ 2))) ≤ δ := by
  have hbase := theorem1_fullSource_log_two_le_exponent D W δ hδ_pos.le
    hconstruction N haccurate
  have hdpos : 0 < (F.incidenceCount : ℝ) := by exact_mod_cast F.incidenceCount_pos
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN_pos
  have hdenpos : 0 < 8 * D.cycleMean ^ 4 *
      CycleMixture.cycleDispersion F.incidenceCount D.length * (N : ℝ) ^ 2 := by
    exact mul_pos
      (mul_pos (mul_pos (by norm_num) (pow_pos D.cycleMean_pos 4))
        (cycleDispersion_pos D)) (pow_pos hNreal 2)
  have hfourth : ((F.incidenceCount : ℝ) * Real.log 2) /
      (8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
        F.incidenceCount D.length * (N : ℝ) ^ 2) ≤ δ ^ 4 := by
    rw [div_le_iff₀ hdenpos]
    have hmult := (le_div_iff₀ hdpos).mp hbase
    calc
      (F.incidenceCount : ℝ) * Real.log 2 = Real.log 2 * (F.incidenceCount : ℝ) := by ring
      _ ≤ 8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
          F.incidenceCount D.length * (N : ℝ) ^ 2 * δ ^ 4 := hmult
      _ = δ ^ 4 * (8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
          F.incidenceCount D.length * (N : ℝ) ^ 2) := by ring
  calc
    Real.sqrt (Real.sqrt (((F.incidenceCount : ℝ) * Real.log 2) /
        (8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
          F.incidenceCount D.length * (N : ℝ) ^ 2))) ≤
        Real.sqrt (Real.sqrt (δ ^ 4)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hfourth)
    _ = δ := by
      rw [show δ ^ 4 = (δ ^ 2) ^ 2 by ring, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (sq_nonneg δ), Real.sqrt_sq_eq_abs, abs_of_nonneg hδ_pos.le]

end CycleDecomposition

/-- The attainable errors of a fixed test on all admissible source pairs. -/
noncomputable def errorSet (N : ℕ) (δ : ℝ)
    (φ : FiniteDistribution.Test (Fin N → F.Observation)) : Set ℝ :=
  {r | ∃ p ∈ NullClass F, ∃ q ∈ AlternativeClass F δ, r = binaryRisk N p q φ}

/-- Worst-case equal-prior error over the source model classes. -/
noncomputable def worstCaseRisk (N : ℕ) (δ : ℝ)
    (φ : FiniteDistribution.Test (Fin N → F.Observation)) : ℝ :=
  sSup (errorSet N δ φ)

/-- The real infimum of source-class worst-case risks over all finite tests. -/
noncomputable def minimaxRisk (F : ChoiceFrame) (N : ℕ) (δ : ℝ) : ℝ :=
  sInf (Set.range (worstCaseRisk (F := F) N δ))

private theorem binaryError_nonneg {α : Type} [Fintype α] [DecidableEq α]
    (p q : FiniteDistribution α) (φ : FiniteDistribution.Test α) :
    0 ≤ FiniteDistribution.binaryError p q φ := by
  unfold FiniteDistribution.binaryError
  apply add_nonneg
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => p.nonneg x))
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => q.nonneg x))

private theorem binaryError_le_one {α : Type} [Fintype α] [DecidableEq α]
    (p q : FiniteDistribution α) (φ : FiniteDistribution.Test α) :
    FiniteDistribution.binaryError p q φ ≤ 1 := by
  have subset_sum (r : FiniteDistribution α) (A : Finset α) :
      ∑ x ∈ A, r.mass x ≤ 1 := by
    calc
      ∑ x ∈ A, r.mass x ≤ ∑ x : α, r.mass x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun x _ _ => r.nonneg x)
      _ = 1 := r.sum_one
  unfold FiniteDistribution.binaryError
  linarith [subset_sum p (FiniteDistribution.rejectionSet φ),
    subset_sum q (FiniteDistribution.rejectionSet φ)ᶜ]

/-- The error supremum is finite, independently of nonemptiness of the
separated alternative. -/
theorem errorSet_bddAbove (N : ℕ) (δ : ℝ)
    (φ : FiniteDistribution.Test (Fin N → F.Observation)) :
    BddAbove (errorSet N δ φ) := by
  refine ⟨1, ?_⟩
  rintro r ⟨p, _hp, q, _hq, rfl⟩
  exact binaryError_le_one _ _ _

/-- A source-admissible pair makes every finite test's error set nonempty. -/
theorem errorSet_nonempty {δ : ℝ} (hclass : (AlternativeClass F δ).Nonempty)
    (N : ℕ) (φ : FiniteDistribution.Test (Fin N → F.Observation)) :
    (errorSet N δ φ).Nonempty := by
  obtain ⟨q, hq⟩ := hclass
  exact ⟨binaryRisk N (uniform F) q φ,
    uniform F, uniform_mem_nullClass F, q, hq, rfl⟩

/-- Nonempty source classes give genuine bounded real worst-case risks. -/
theorem worstCaseRisk_mem_unitInterval {δ : ℝ}
    (hclass : (AlternativeClass F δ).Nonempty) (N : ℕ)
    (φ : FiniteDistribution.Test (Fin N → F.Observation)) :
    0 ≤ worstCaseRisk N δ φ ∧ worstCaseRisk N δ φ ≤ 1 := by
  constructor
  · obtain ⟨r, hr⟩ := errorSet_nonempty hclass N φ
    have hnonneg : 0 ≤ r := by
      obtain ⟨p, _hp, q, _hq, rfl⟩ := hr
      exact binaryError_nonneg _ _ _
    exact hnonneg.trans (le_csSup (errorSet_bddAbove N δ φ) hr)
  · apply csSup_le (errorSet_nonempty hclass N φ)
    rintro r ⟨p, _hp, q, _hq, rfl⟩
    exact binaryError_le_one _ _ _

/-- The outer infimum also ranges over a nonempty bounded set of real risks. -/
theorem worstCaseRisk_range_nonempty_bddBelow {δ : ℝ}
    (hclass : (AlternativeClass F δ).Nonempty) (N : ℕ) :
    (Set.range (worstCaseRisk (F := F) N δ)).Nonempty ∧
      BddBelow (Set.range (worstCaseRisk (F := F) N δ)) := by
  constructor
  · exact ⟨worstCaseRisk N δ (fun _ => false), fun _ => false, rfl⟩
  · refine ⟨0, ?_⟩
    rintro r ⟨φ, rfl⟩
    exact (worstCaseRisk_mem_unitInterval hclass N φ).1

/-- An operational source-class bound implies the actual infimum/supremum
minimax bound; the upper boundedness of every inner risk set is proved. -/
theorem minimaxRisk_lower_of_lowerBound {N : ℕ} {δ lower : ℝ}
    (hlower : LowerBound (F := F) N δ lower) : lower ≤ minimaxRisk F N δ := by
  apply le_csInf
  · exact ⟨worstCaseRisk N δ (fun _ => false), fun _ => false, rfl⟩
  · rintro r ⟨φ, rfl⟩
    obtain ⟨p, hp, q, hq, herr⟩ := hlower φ
    exact herr.trans (le_csSup (errorSet_bddAbove N δ φ) ⟨p, hp, q, hq, rfl⟩)

namespace CycleDecomposition

variable (D : ChoiceSystem.CycleDecomposition F)

/-- The displayed perturbation construction supplies a nonempty modeled
alternative class, even at its endpoint `2 μ δ = 1`. -/
theorem alternativeClass_nonempty (W : D.AlternatingCycleWitness)
    (δ : ℝ) (hδ_nonneg : 0 ≤ δ) (hconstruction : 2 * D.cycleMean * δ ≤ 1) :
    (AlternativeClass F δ).Nonempty := by
  obtain ⟨_p, _hp, q, hq, _herr⟩ :=
    theorem1_fullSource_lowerBound D W δ hδ_nonneg hconstruction 0 (fun _ => false)
  exact ⟨q, hq⟩

/-- Theorem-1's real minimax expression on the displayed construction's
support range, for every natural sample count and the modeled classes. -/
theorem theorem1_fullSource_minimax (W : D.AlternatingCycleWitness)
    (δ : ℝ) (hδ_nonneg : 0 ≤ δ) (hconstruction : 2 * D.cycleMean * δ ≤ 1) (N : ℕ) :
    1 / 2 - (1 / 4 : ℝ) * Real.sqrt (Real.exp
      ((8 * D.cycleMean ^ 4 * CycleMixture.cycleDispersion
          F.incidenceCount D.length * (N : ℝ) ^ 2 * δ ^ 4) /
        (F.incidenceCount : ℝ)) - 1) ≤ minimaxRisk F N δ := by
  exact minimaxRisk_lower_of_lowerBound
    (theorem1_fullSource_lowerBound D W δ hδ_nonneg hconstruction N)

end CycleDecomposition

end FullSourceTesting

end SeshadriUgander2020IIATesting

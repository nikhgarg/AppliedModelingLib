import SeshadriUgander2020IIATesting.SourceClassBoundaryBridge
import SeshadriUgander2020IIATesting.AppendixCycleBounds
import SeshadriUgander2020IIATesting.AppendixCycleStatistics
import SeshadriUgander2020IIATesting.CyclePackingDecomposition

/-!
# The simple-cycle bound in Lemma 2

For a source decomposition into simple incidence cycles, every cycle alternates
between item and set vertices and visits each item at most once. Its length is
therefore at most twice the number of items.
-/

namespace SeshadriUgander2020IIATesting

open scoped BigOperators

namespace ChoiceSystem.CycleDecomposition

variable {F : ChoiceFrame} (D : ChoiceSystem.CycleDecomposition F)

/-- Each recorded cycle length is realized by a simple cycle in the source
comparison-incidence graph. -/
def HasSourceSimpleCycleLengths : Prop :=
  ∀ i : D.Cycle, ∃ v : Sum F.Item F.SetId,
    ∃ c : F.incidenceGraph.Walk v v, c.IsCycle ∧ c.length = D.length i

/-- The mean length of source-simple cycles is at most twice the item count. -/
theorem cycleMean_le_two_mul_itemCard_of_sourceSimple
    (hsimple : D.HasSourceSimpleCycleLengths) :
    D.cycleMean ≤ 2 * (Fintype.card F.Item : ℝ) := by
  have hlength : ∀ i : D.Cycle, D.length i ≤ 2 * Fintype.card F.Item := by
    intro i
    obtain ⟨v, c, hc, hlen⟩ := hsimple i
    rw [← hlen]
    exact F.incidence_simpleCycle_length_le_two_mul_itemCard hc
  have hmean := D.cycleMean_le_of_forall_length_le (2 * Fintype.card F.Item) hlength
  exact_mod_cast hmean

/-- The source's `4nδ` threshold implies the cycle-specific separation
threshold for each source-simple decomposition. -/
theorem two_cycleMean_mul_le_of_four_itemCard_mul
    (hsimple : D.HasSourceSimpleCycleLengths) {ε δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hfour : 4 * (Fintype.card F.Item : ℝ) * δ ≤ ε) :
    2 * D.cycleMean * δ ≤ ε := by
  have hmean := D.cycleMean_le_two_mul_itemCard_of_sourceSimple hsimple
  nlinarith

/-- Lemma 2's testing reduction under the source-simple `4nδ` threshold. -/
theorem lemma2_four_n_testing_reduction_of_sourceSimple
    (W : D.AlternatingCycleWitness) (hsimple : D.HasSourceSimpleCycleLengths)
    (ε δ : ℝ) (hε_nonneg : 0 ≤ ε) (hε_le_one : ε ≤ 1)
    (hδ_nonneg : 0 ≤ δ)
    (hfour : 4 * (Fintype.card F.Item : ℝ) * δ ≤ ε) (N : ℕ) :
    ChoiceSystem.uniform F ∈ FullSourceTesting.NullClass F ∧
      (∀ a : D.Cycle → Bool,
        ChoiceSystem.perturb (D.orientedSign a) ε hε_nonneg hε_le_one ∈
          FullSourceTesting.AlternativeClass F δ) ∧
      ∀ φ : FiniteDistribution.Test (Fin N → F.Observation),
        ∃ q ∈ FullSourceTesting.AlternativeClass F δ,
          FiniteDistribution.binaryError
            (FiniteDistribution.product
              (ChoiceSystem.asFiniteDistribution (ChoiceSystem.uniform F)) N)
            (FiniteDistribution.mixtureOfProducts
              (Finset.univ : Finset (D.Cycle → Bool)) Finset.univ_nonempty
              (fun a => ChoiceSystem.asFiniteDistribution
                (ChoiceSystem.perturb (D.orientedSign a) ε
                  hε_nonneg hε_le_one)) N) φ ≤
            FullSourceTesting.binaryRisk N (ChoiceSystem.uniform F) q φ := by
  exact SourceClassBoundaryBridge.lemma2_fullSource_testing_reduction
    D W ε δ hε_nonneg hε_le_one hδ_nonneg
    (D.two_cycleMean_mul_le_of_four_itemCard_mul hsimple hδ_nonneg hfour) N

end ChoiceSystem.CycleDecomposition

namespace ChoiceFrame

open AppliedModelingLib.Foundations.Graph

variable (F : ChoiceFrame)

/-- The decomposition induced by any complete simple-cycle packing satisfies
the source-simple length condition, independently of its packing length cap. -/
theorem completePacking_hasSourceSimpleCycleLengths
    {maxLength : ℕ} (P : PartialSimpleCyclePacking F.incidenceGraph maxLength)
    (hcomplete : P.IsComplete) :
    (F.cycleDecompositionOfCompletePacking P hcomplete).HasSourceSimpleCycleLengths := by
  intro i
  refine ⟨(P.walk i).1, (P.walk i).2, P.isCycle i, ?_⟩
  exact (F.cycleDecompositionOfCompletePacking_length P hcomplete i).symm

end ChoiceFrame
end SeshadriUgander2020IIATesting

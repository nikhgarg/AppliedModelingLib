import DSWG24DiscretizationBias.SourceJointPolicyObjectives

/-!
# A proposed disjunctive necessity for weighted maximization

An independent posterior-input row rule that disagrees with the Bayes rule
with positive probability is strictly dominated at every accuracy weight
below one. Therefore weighted maximality over the source-permitted joint
policies implies either accuracy weight one or zero disagreement. The two
alternatives are disjunctive; this theorem asserts no converse.
-/

namespace DSWG24DiscretizationBias.SourceWeightedNecessityRepair

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal
open SourcePolicyAdmissibility SourceJointPolicyObjectives

variable {X : Type*} [MeasurableSpace X] {N K : ℕ} [NeZero K]

/-- Positive disagreement gives strict weighted dominance by an actual
measurable posterior/reference-input joint policy whenever the fidelity
weight is positive. Both objectives use the original source data law. -/
theorem source_admissible_strict_weighted_dominance
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax (fun y => (κ x y).toReal) (argmaxRule x))
    (hdisagree : 0 < augmentedLaw μ κ hκ row hrow {z | z.2 ≠ argmaxRule z.1})
    (aggregateArgmax : (Fin N → X) → Fin K)
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq (fun sample i y => (κ (sample i) y).toReal)
      aggregateArgmax pref) (hN : 0 < N)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγlt : γ < 1) :
    ∃ joint : ((Fin N → Posterior K) × (Fin K → ℝ)) → PMF (Decision N K),
      (∀ a, Measurable (fun u => joint u a)) ∧
      Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (independentPolicy (N := N) κ row) <
        Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (evaluatePolicy κ pref joint) := by
  obtain ⟨joint, hjoint, hacc, hfid⟩ := source_admissible_joint_dominance
    μ κ hκ row hrow argmaxRule hargmax hdisagree aggregateArgmax pref hpref hPNq hN
  exact ⟨joint, hjoint,
    Pareto.weightedObjective_lt_of_weakAccuracy_strictFidelity _ _ hγ0 hγlt hacc hfid⟩

/-- A proposed necessary condition for an independent rule to maximize the
actual source weighted objective over all permitted measurable joint policies:
the accuracy weight is one, or the rule agrees with the Bayes rule almost
surely under its actual feature/row-decision law. No sufficiency is asserted. -/
theorem weighted_maximal_necessity
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : X → PMF (Fin K)) (hκ : ∀ y, Measurable (fun x => κ x y))
    (row : Posterior K → PMF (Fin K))
    (hrow : ∀ y, Measurable (fun q => row q y))
    (argmaxRule : X → Fin K)
    (hargmax : ∀ x, ProofBridge.isFirstArgmax (fun y => (κ x y).toReal) (argmaxRule x))
    (aggregateArgmax : (Fin N → X) → Fin K)
    (pref : (Fin N → X) → Fin K → ℝ)
    (hpref : ∀ y, Measurable (fun sample => pref sample y))
    (hPNq : ProofBridge.sourcePNq (fun sample i y => (κ (sample i) y).toReal)
      aggregateArgmax pref) (hN : 0 < N)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hmax : ∀ joint : ((Fin N → Posterior K) × (Fin K → ℝ)) → PMF (Decision N K),
      (∀ a, Measurable (fun u => joint u a)) →
      Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (evaluatePolicy κ pref joint) ≤
        Pareto.weightedObjective γ (trueAccuracy μ κ) (fidelity μ pref)
          (independentPolicy (N := N) κ row)) :
    γ = 1 ∨ augmentedLaw μ κ hκ row hrow {z | z.2 ≠ argmaxRule z.1} = 0 := by
  by_cases hγeq : γ = 1
  · exact Or.inl hγeq
  right
  by_contra hne
  have hpos : 0 < augmentedLaw μ κ hκ row hrow {z | z.2 ≠ argmaxRule z.1} :=
    bot_lt_iff_ne_bot.mpr hne
  have hγlt : γ < 1 := lt_of_le_of_ne hγ1 hγeq
  obtain ⟨joint, hjoint, hstrict⟩ := source_admissible_strict_weighted_dominance
    μ κ hκ row hrow argmaxRule hargmax hpos aggregateArgmax pref hpref hPNq hN γ hγ0 hγlt
  exact (not_lt_of_ge (hmax joint hjoint)) hstrict

end DSWG24DiscretizationBias.SourceWeightedNecessityRepair

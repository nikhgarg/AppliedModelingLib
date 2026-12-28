import JGS23SupplySideRecommenderSystems.ProofInterface

namespace JGS23SupplySideRecommenderSystems

open MeasureTheory

/-- The exponent-one equilibrium law has exactly one nonzero support genre. -/
theorem betaOne_nash_ray_has_singleton_nonzeroSupportGenres
    {D N P : ℕ} [Nonempty (Fin N)] [Nonempty (Fin P)] [Nontrivial (Fin P)]
    {users : Fin N → Content D} (ν : SourceNorm D)
    (husers : ∀ i : Fin N, NonnegativeContent (users i))
    (husers_nonzero : ∀ i : Fin N, NonzeroContent (users i))
    (hcompact : SourceNormCompactSublevels ν)
    (hconvex : SourceNormConvexSublevels ν) :
    ∃ p : Content D, NonnegativeContent p ∧ ν.norm p ≤ 1 ∧
      (∀ i : Fin N, 0 < paper_inferred_user_value (users i) p) ∧
      symmetricMixedNashModelSpec (P := P) users (normPowerCostSpec ν 1)
        (singleGenreContentLaw N P 1 (SourceNorm.normalizedContent ν p)) ∧
      SourceNonzeroSupportGenres ν
        (singleGenreContentLaw N P 1 (SourceNorm.normalizedContent ν p)) =
        ({SourceNorm.normalizedContent ν p} : Set (Content D)) ∧
      (1 : WithTop ℝ) ≤ betaStarDefinitionSpec users ν := by
  obtain ⟨p, hp_nonnegative, hp_ball, hp_score, hp_nash, hstar⟩ :=
    corollaryBetaOne (P := P) ν husers husers_nonzero hcompact hconvex
  have hp_nonzero : NonzeroContent p := nonzeroContent_of_positive_score hp_score
  refine ⟨p, hp_nonnegative, hp_ball, hp_score, hp_nash, ?_, hstar⟩
  exact singleGenreContentLaw_nonzeroSupportGenres_eq_singleton ν (by norm_num)
    (SourceNorm.norm_normalizedContent_eq_one ν hp_nonzero)

end JGS23SupplySideRecommenderSystems

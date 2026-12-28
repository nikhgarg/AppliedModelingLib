import JGS23SupplySideRecommenderSystems.MainTheorems

/-!
# Proposition utility counterexample

The literal arbitrary-norm source statement is kept separate from the main
theorem collection so that it can be imported with its paper-facing repair.
-/

namespace JGS23SupplySideRecommenderSystems

open MeasureTheory

/--
The archival arbitrary-norm version of Proposition `utility` is false.  Take
one user `(1,2)`, two producers, `ℓ₁` cost, and exponent one.  The normalized
unit-ball quantity in the printed condition is at most `2/3`, hence is below
`1 = N ^ (-P / β)`, while the checked homogeneous-population equilibrium has
one nonzero genre and zero expected profit.  The Euclidean boundary in the
repaired proposition is therefore substantive, not merely an omitted proof
regularity condition.
-/
theorem sourceSymmetricMixedNash_exists_zeroProfit_of_utilityCondition_l1 :
    ∃ μ : MixedContentStrategy 2,
      SourceSymmetricMixedNash (P := 2) (fun _ : Fin 1 => content2 1 2)
          (normRpowCost (SourceNorm.lp 2 (q := 1) (by norm_num)) 1) μ ∧
      (∀ p : Content 2, NonnegativeContent p →
        (SourceNorm.lp 2 (q := 1) (by norm_num)).norm p ≤ 1 →
        score (SourceNorm.normalizedContent
          (SourceNorm.lp 2 (q := 1) (by norm_num)) (content2 1 2)) p ≤ 2 / 3) ∧
      SourceUnitDirectionQUpperBound
          (fun _ : Fin 1 => SourceNorm.normalizedContent
            (SourceNorm.lp 2 (q := 1) (by norm_num)) (content2 1 2))
          (SourceNorm.lp 2 (q := 1) (by norm_num)) (2 / 3) ∧
      (2 / 3 : ℝ) < (1 / (1 : ℝ)) ^ ((2 : ℝ) / 1) ∧
      ∀ j : Fin 2,
        (∫ q, SourceMixedPurePayoff
          (ExpectedUsersWonAgainstSymmetricMixed (fun _ : Fin 1 => content2 1 2) j)
          (normRpowCost (SourceNorm.lp 2 (q := 1) (by norm_num)) 1) q μ ∂μ) = 0 := by
  let ν : SourceNorm 2 := SourceNorm.lp 2 (q := 1) (by norm_num)
  obtain ⟨μ, genre, hnash, hgenres, hgenre_score, _⟩ :=
    sourceSymmetricMixedNash_exists_singleton_nonzeroSupportGenre_not_mem_userSpan_l1
  have husers : ∀ i : Fin 1, NonnegativeContent (content2 1 2) := by
    intro i d
    fin_cases d <;> norm_num [content2]
  have husers_nonzero : ∀ i : Fin 1, NonzeroContent (content2 1 2) := by
    intro i
    exact ⟨0, by norm_num [content2]⟩
  have hnormalized : SourceNorm.normalizedContent ν (content2 1 2) =
      content2 (1 / 3) (2 / 3) := by
    ext d
    fin_cases d <;>
      norm_num [ν, SourceNorm.normalizedContent, scaleContent, SourceNorm.lp,
        AppliedModelingLib.FiniteDimensionalNorms.lp_one,
        AppliedModelingLib.FiniteDimensionalNorms.l1, content2]
  have hQupper : SourceUnitDirectionQUpperBound
      (fun _ : Fin 1 => SourceNorm.normalizedContent ν (content2 1 2)) ν (2 / 3) := by
    intro p hp
    refine ⟨0, ?_⟩
    have hnorm : |p 0| + |p 1| = 1 := by
      simpa [ν, SourceNorm.lp, AppliedModelingLib.FiniteDimensionalNorms.lp_one,
        AppliedModelingLib.FiniteDimensionalNorms.l1] using hp
    rw [hnormalized]
    change score (content2 (1 / 3) (2 / 3)) p ≤ 2 / 3
    norm_num [score, content2, Fin.sum_univ_two]
    nlinarith [le_abs_self (p 0), le_abs_self (p 1),
      abs_nonneg (p 0), abs_nonneg (p 1)]
  have hball_upper : ∀ p : Content 2, NonnegativeContent p → ν.norm p ≤ 1 →
      score (SourceNorm.normalizedContent ν (content2 1 2)) p ≤ 2 / 3 := by
    intro p hp_nonnegative hp_norm
    have hsum : p 0 + p 1 ≤ 1 := by
      simpa [ν, SourceNorm.lp, AppliedModelingLib.FiniteDimensionalNorms.lp_one,
        AppliedModelingLib.FiniteDimensionalNorms.l1, abs_of_nonneg (hp_nonnegative 0),
        abs_of_nonneg (hp_nonnegative 1)] using hp_norm
    rw [hnormalized]
    norm_num [score, content2, Fin.sum_univ_two]
    nlinarith [hp_nonnegative 0, hp_nonnegative 1]
  have hperturb : SourceNormPerturbationContinuous ν := by
    simpa [ν] using
      (SourceNorm.lp_perturbationContinuous (D := 2) (q := 1) (by norm_num))
  have hcontinuous : Continuous ν.norm := by
    simpa [ν] using (SourceNorm.lp_continuous (D := 2) (q := 1) (by norm_num))
  have hcompact : SourceNormCompactSublevels ν := by
    simpa [ν] using
      (SourceNorm.lp_compactSublevels (D := 2) (q := 1) (by norm_num))
  have hcost_cont : PerturbationCostContinuous (normRpowCost ν 1) :=
    perturbationCostContinuous_normRpowCost ν (by norm_num) hperturb
  have hno_atoms : MeasureTheory.NoAtoms μ := by
    exact noAtoms_of_sourceSymmetricMixedNash (i0 := 0) hnash hcost_cont husers
      (husers_nonzero 0)
  refine ⟨μ, hnash, ?_, ?_, by norm_num, ?_⟩
  · simpa [ν] using hball_upper
  · simpa [ν] using hQupper
  · intro _
    exact integral_sourceMixedPurePayoff_eq_zero_of_singleton_nonzeroSupportGenres
      hnash hno_atoms hgenres.le
      (fun i => by fin_cases i; exact hgenre_score)
      hcontinuous.measurable husers (by norm_num) hcompact hcontinuous

end JGS23SupplySideRecommenderSystems

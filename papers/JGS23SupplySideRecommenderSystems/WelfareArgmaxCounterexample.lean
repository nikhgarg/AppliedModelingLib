import JGS23SupplySideRecommenderSystems.MainTheorems

/-!+# A singleton genre need not equal the whole welfare argmax

With two identical users (1,1), the source L1 norm and exponent one, every
nonnegative unit content point has score one for both users. Both coordinate
directions maximize welfare. The ray law of just one of those directions is
an actual symmetric Nash equilibrium with exactly one nonzero support genre.
Thus the valid maximizer-membership conclusion does not imply the printed
equality with the entire content argmax. All welfare scores here are positive.
-/

namespace JGS23SupplySideRecommenderSystems

/-- The source's full content argmax for the concrete two-identical-user L1 case. -/
def sourceL1IdenticalUserWelfareMaximizers : Set (Content 2) :=
  {p : Content 2 | NonnegativeContent p ∧
    (SourceNorm.lp 2 (q := 1) (by norm_num)).norm p = 1 ∧
    ∀ q : Content 2, NonnegativeContent q →
      (SourceNorm.lp 2 (q := 1) (by norm_num)).norm q = 1 →
      (∑ _i : Fin 2, Real.log (score (content2 1 1) q)) ≤
        (∑ _i : Fin 2, Real.log (score (content2 1 1) p))}

/-- An allowed two-user L1 source equilibrium whose genre omits another welfare maximizer. -/
theorem source_l1_singleGenre_not_whole_nashLogArgmax :
    ∃ (μ : MixedContentStrategy 2) (genre : Content 2),
      SourceSymmetricMixedNash (P := 2) (fun _ : Fin 2 => content2 1 1)
        (normRpowCost (SourceNorm.lp 2 (q := 1) (by norm_num)) 1) μ ∧
      SourceNonzeroSupportGenres (SourceNorm.lp 2 (q := 1) (by norm_num)) μ =
        ({genre} : Set (Content 2)) ∧
      genre ∈ sourceL1IdenticalUserWelfareMaximizers ∧
      content2 0 1 ∈ sourceL1IdenticalUserWelfareMaximizers ∧
      genre ≠ content2 0 1 ∧
      SourceNonzeroSupportGenres (SourceNorm.lp 2 (q := 1) (by norm_num)) μ ≠
        sourceL1IdenticalUserWelfareMaximizers := by
  let ν : SourceNorm 2 := SourceNorm.lp 2 (q := 1) (by norm_num)
  let genre : Content 2 := content2 1 0
  let alternative : Content 2 := content2 0 1
  let μ : MixedContentStrategy 2 := singleGenreContentLaw 2 2 1 genre
  have hgenre_nonnegative : NonnegativeContent genre := by
    intro d
    fin_cases d <;> norm_num [genre, content2]
  have hgenre_norm : ν.norm genre = 1 := by
    simp [ν, genre, SourceNorm.lp, AppliedModelingLib.FiniteDimensionalNorms.lp_one,
      AppliedModelingLib.FiniteDimensionalNorms.l1, content2]
  have huser_nonnegative : NonnegativeContent (content2 1 1) := by
    intro d
    fin_cases d <;> norm_num [content2]
  have hunit_score : ∀ p : Content 2, NonnegativeContent p → ν.norm p = 1 →
      score (content2 1 1) p = 1 := by
    intro p hp hpnorm
    have hsum : p 0 + p 1 = 1 := by
      simpa [ν, SourceNorm.lp, AppliedModelingLib.FiniteDimensionalNorms.lp_one,
        AppliedModelingLib.FiniteDimensionalNorms.l1, abs_of_nonneg (hp 0),
        abs_of_nonneg (hp 1)] using hpnorm
    simpa [score, content2, Fin.sum_univ_two] using hsum
  have hgenre_score : score (content2 1 1) genre = 1 :=
    hunit_score genre hgenre_nonnegative hgenre_norm
  have hnash : SourceSymmetricMixedNash (P := 2) (fun _ : Fin 2 => content2 1 1)
      (normRpowCost ν 1) μ := by
    exact onePopulationSingleGenreContentLaw_is_sourceSymmetricMixedNash
      ν (by norm_num) huser_nonnegative hgenre_nonnegative hgenre_norm
      (by rw [hgenre_score]; norm_num)
      (fun p hp hpnorm => (hunit_score p hp hpnorm).trans hgenre_score.symm |>.le)
  have hgenres : SourceNonzeroSupportGenres ν μ = ({genre} : Set (Content 2)) :=
    singleGenreContentLaw_nonzeroSupportGenres_eq_singleton ν (by norm_num) hgenre_norm
  have halt_nonnegative : NonnegativeContent alternative := by
    intro d
    fin_cases d <;> norm_num [alternative, content2]
  have halt_norm : ν.norm alternative = 1 := by
    simp [ν, alternative, SourceNorm.lp, AppliedModelingLib.FiniteDimensionalNorms.lp_one,
      AppliedModelingLib.FiniteDimensionalNorms.l1, content2]
  have hmax : ∀ p : Content 2, NonnegativeContent p → ν.norm p = 1 →
      p ∈ sourceL1IdenticalUserWelfareMaximizers := by
    intro p hp hpnorm
    refine ⟨hp, hpnorm, ?_⟩
    intro q hq hqnorm
    rw [hunit_score q hq hqnorm, hunit_score p hp hpnorm]
  have hgenre_ne : genre ≠ alternative := by
    intro heq
    have hcoordinate := congrFun heq 0
    norm_num [alternative, genre, content2] at hcoordinate
  refine ⟨μ, genre, hnash, hgenres, hmax genre hgenre_nonnegative hgenre_norm,
    hmax alternative halt_nonnegative halt_norm, hgenre_ne, ?_⟩
  intro heq
  have halt_mem : alternative ∈ SourceNonzeroSupportGenres ν μ := by
    rw [heq]
    exact hmax alternative halt_nonnegative halt_norm
  rw [hgenres, Set.mem_singleton_iff] at halt_mem
  have hcoordinate := congrFun halt_mem 0
  norm_num [alternative, genre, content2] at hcoordinate

end JGS23SupplySideRecommenderSystems

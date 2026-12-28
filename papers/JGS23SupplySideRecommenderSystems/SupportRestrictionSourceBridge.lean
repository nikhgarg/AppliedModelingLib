import JGS23SupplySideRecommenderSystems.SupplementalResults

namespace JGS23SupplySideRecommenderSystems
open MeasureTheory

/-- Equal-population payoff scaling transfers the support restriction to the source market. -/
theorem equalPopulation_noL2SupportBall_of_normalizedScore_lt_one
    {K P : ℕ} [Nonempty (Fin P)] {β ε : ℝ}
    {u v p0 : Content 2} {μ : Measure (Content 2)} [IsProbabilityMeasure μ]
    (hK : 0 < K) (hP : 1 < P)
    (hu : NonnegativeContent u) (hv : NonnegativeContent v)
    (hu_nonzero : NonzeroContent u) (hv_nonzero : NonzeroContent v)
    (hε : 0 < ε)
    (hball : ∀ p : Content 2,
      (p 0 - p0 0) ^ 2 + (p 1 - p0 1) ^ 2 < ε ^ 2 → p ∈ μ.support)
    (hratio : score u v /
      (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
       AppliedModelingLib.FiniteDimensionalNorms.l2 v) < 1)
    (hβ : 0 < β)
    (hnondegenerate : β ≠ 2 ∨
      Real.arccos (score u v /
        (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
         AppliedModelingLib.FiniteDimensionalNorms.l2 v)) ≠ Real.pi / 2)
    (hnash : SourceSymmetricMixedNash (P := P)
      (twoPopulationUsers K (fun i : Fin 2 => if i = 0 then u else v))
      (normRpowCost (SourceNorm.l2 2) β) μ)
    (hscore_ac : ∀ i : Fin 2,
      Measure.map (fun q : Content 2 => score (if i = 0 then u else v) q) μ ≪ volume) :
    False := by
  let r := score u v /
      (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
       AppliedModelingLib.FiniteDimensionalNorms.l2 v)
  have hr : 0 ≤ r := div_nonneg (score_nonneg_of_nonnegative hu hv)
    (mul_nonneg ((SourceNorm.l2 2).nonneg u) ((SourceNorm.l2 2).nonneg v))
  have hθpos : 0 < Real.arccos r := Real.arccos_pos.mpr hratio
  have hθle : Real.arccos r ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr
  have hsin : 0 < Real.sin (Real.arccos r) :=
    Real.sin_pos_of_pos_of_lt_pi hθpos (lt_of_le_of_lt hθle (by linarith [Real.pi_pos]))
  have hangle : r = Real.cos (Real.arccos r) :=
    (Real.cos_arccos (by linarith) hratio.le).symm
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hnash_two := (sourceSymmetricMixedNash_twoPopulationUsers_iff
    (P := P) (fun i : Fin 2 => if i = 0 then u else v) hK).mp hnash
  apply Supplement.propositionSupportRestriction (P := P) (α := (K : ℝ)⁻¹)
    (θ := Real.arccos r) hP ?_ hu_nonzero hv_nonzero hε hball hangle
    (inv_pos.mpr hKreal) hβ hsin (Real.arccos_nonneg r) hθle hnondegenerate ?_ hscore_ac
  · intro i
    fin_cases i
    · simpa using hu
    · simpa using hv
  · simpa [normPowerCostSpec] using hnash_two



/-- Two independent nonzero user vectors have normalized score strictly below one. -/
theorem normalizedScore_lt_one_of_independent_users
    {u v : Content 2}
    (hlin : LinearIndependent ℝ (fun i : Fin 2 => if i = 0 then u else v)) :
    score u v /
      (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
       AppliedModelingLib.FiniteDimensionalNorms.l2 v) < 1 := by
  have hu_nonzero : NonzeroContent u := by
    by_contra h
    apply hlin.ne_zero 0
    simpa using content_eq_zero_of_not_nonzeroContent h
  have hv_nonzero : NonzeroContent v := by
    by_contra h
    apply hlin.ne_zero 1
    simpa using content_eq_zero_of_not_nonzeroContent h
  have hu_norm : 0 < AppliedModelingLib.FiniteDimensionalNorms.l2 u :=
    (SourceNorm.l2 2).pos_of_nonzero hu_nonzero
  have hv_norm : 0 < AppliedModelingLib.FiniteDimensionalNorms.l2 v :=
    (SourceNorm.l2 2).pos_of_nonzero hv_nonzero
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro heq
    have hdep := (linearIndependent_fin2.mp hlin).2
    simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, if_true] at hdep
    rcases hv_nonzero with ⟨i, hi⟩
    fin_cases i
    · change v 0 ≠ 0 at hi
      apply hdep (u 0 / v 0)
      funext j
      fin_cases j
      · change (u 0 / v 0) * v 0 = u 0
        field_simp [hi]
      · change (u 0 / v 0) * v 1 = u 1
        field_simp [hi]
        nlinarith
    · change v 1 ≠ 0 at hi
      apply hdep (u 1 / v 1)
      funext j
      fin_cases j
      · change (u 1 / v 1) * v 0 = u 0
        field_simp [hi]
        nlinarith
      · change (u 1 / v 1) * v 1 = u 1
        field_simp [hi]
  have hgram :
      (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
       AppliedModelingLib.FiniteDimensionalNorms.l2 v) ^ 2 - score u v ^ 2 =
        (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    rw [mul_pow, ← score_self_eq_l2_sq, ← score_self_eq_l2_sq]
    simp only [score, Fin.sum_univ_two]
    ring
  have hlt : score u v < AppliedModelingLib.FiniteDimensionalNorms.l2 u *
      AppliedModelingLib.FiniteDimensionalNorms.l2 v := by
    have hdetpos : 0 < (u 0 * v 1 - u 1 * v 0) ^ 2 := sq_pos_of_ne_zero hdet
    have hprod := mul_pos hu_norm hv_norm
    nlinarith
  exact (div_lt_one (mul_pos hu_norm hv_norm)).2 hlt



/-- The paper's equal-population support restriction holds for independent users. -/
theorem equalPopulation_independentUsers_noL2SupportBall
    {K P : ℕ} [Nonempty (Fin P)] {β ε : ℝ}
    {u v p0 : Content 2} {μ : Measure (Content 2)} [IsProbabilityMeasure μ]
    (hK : 0 < K) (hP : 1 < P)
    (hu : NonnegativeContent u) (hv : NonnegativeContent v)
    (hlin : LinearIndependent ℝ (fun i : Fin 2 => if i = 0 then u else v))
    (hε : 0 < ε)
    (hball : ∀ p : Content 2,
      (p 0 - p0 0) ^ 2 + (p 1 - p0 1) ^ 2 < ε ^ 2 → p ∈ μ.support)
    (hβ : 1 ≤ β)
    (hnondegenerate : β ≠ 2 ∨
      Real.arccos (score u v /
        (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
         AppliedModelingLib.FiniteDimensionalNorms.l2 v)) ≠ Real.pi / 2)
    (hnash : SourceSymmetricMixedNash (P := P)
      (twoPopulationUsers K (fun i : Fin 2 => if i = 0 then u else v))
      (normRpowCost (SourceNorm.l2 2) β) μ)
    (hscore_ac : ∀ i : Fin 2,
      Measure.map (fun q : Content 2 => score (if i = 0 then u else v) q) μ ≪ volume) :
    False := by
  have hu_nonzero : NonzeroContent u := by
    by_contra h
    apply hlin.ne_zero 0
    simpa using content_eq_zero_of_not_nonzeroContent h
  have hv_nonzero : NonzeroContent v := by
    by_contra h
    apply hlin.ne_zero 1
    simpa using content_eq_zero_of_not_nonzeroContent h
  exact equalPopulation_noL2SupportBall_of_normalizedScore_lt_one
    (P := P) (K := K) hK hP hu hv hu_nonzero hv_nonzero hε hball
    (normalizedScore_lt_one_of_independent_users hlin) (by linarith)
    hnondegenerate hnash hscore_ac

end JGS23SupplySideRecommenderSystems

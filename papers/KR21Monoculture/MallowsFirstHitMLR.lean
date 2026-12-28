import KR21Monoculture.Sequential

/-!
# Inversion coefficients of Mallows first-hit fibers

The first-hit weight is a finite power sum with parameter-independent
coefficients counting rankings in each Kendall layer. Its two-parameter
determinant is an ordered sum of coefficient minors and power-kernel minors.

The identities in this module do not assert that the first-hit coefficient
minors are nonnegative for arbitrary remaining sets.
-/

open scoped BigOperators
open AppliedModelingLib

namespace KR21Monoculture

/-- The number of rankings of a given inversion energy whose first remaining
candidate is `c`. -/
noncomputable def firstHitInversionCount (n : ℕ)
    (remaining : Finset (Candidate n)) (c : Candidate n)
    (r : Candidate (kendallTauLayerIndexBound n)) : ℕ :=
  ((reflKendallTauLayer n r).filter
    (fun π => c = bestInSet π remaining)).card

theorem firstHitInversionCount_cast_eq_layerPayoffSum (n : ℕ)
    (remaining : Finset (Candidate n)) (c : Candidate n)
    (r : Candidate (kendallTauLayerIndexBound n)) :
    (firstHitInversionCount n remaining c r : ℝ) =
      reflKendallTauLayerPayoffSum n
        (fun π => if c = bestInSet π remaining then (1 : ℝ) else 0) r := by
  classical
  simp [firstHitInversionCount, reflKendallTauLayerPayoffSum,
    Finset.sum_filter]

/-- The inversion coefficients are independent of the Mallows parameter. -/
theorem reflMallowsBestInSetWeight_eq_inversionCount_sum (n : ℕ) (q : ℝ)
    (remaining : Finset (Candidate n)) (c : Candidate n) :
    reflMallowsBestInSetWeight n q remaining c =
      ∑ r : Candidate (kendallTauLayerIndexBound n),
        (firstHitInversionCount n remaining c r : ℝ) * q ^ (r : ℕ) := by
  classical
  unfold reflMallowsBestInSetWeight
  rw [reflMallowsPayoffSum_eq_kendallLayerSum]
  apply Finset.sum_congr rfl
  intro r _
  rw [firstHitInversionCount_cast_eq_layerPayoffSum]
  ring

/-- A finite power-sum determinant decomposes into ordered coefficient minors.
No sign condition on the coefficients is needed for this identity. -/
theorem candidatePowerSum_cross_eq_coefficient_minors
    (m : ℕ) (x y : ℝ) (A B : Candidate m → ℝ) :
    (∑ u : Candidate m, A u * x ^ (u : ℕ)) *
        (∑ v : Candidate m, B v * y ^ (v : ℕ)) -
      (∑ u : Candidate m, B u * x ^ (u : ℕ)) *
        (∑ v : Candidate m, A v * y ^ (v : ℕ)) =
      ∑ u : Candidate m, ∑ v : Candidate m,
        if u < v then
          (A u * B v - A v * B u) *
            (x ^ (u : ℕ) * y ^ (v : ℕ) -
              x ^ (v : ℕ) * y ^ (u : ℕ))
        else 0 := by
  classical
  let t : Candidate m → Candidate m → ℝ := fun u v =>
    (A u * x ^ (u : ℕ)) * (B v * y ^ (v : ℕ)) -
      (B u * x ^ (u : ℕ)) * (A v * y ^ (v : ℕ))
  have hdouble :
      (∑ u : Candidate m, A u * x ^ (u : ℕ)) *
          (∑ v : Candidate m, B v * y ^ (v : ℕ)) -
        (∑ u : Candidate m, B u * x ^ (u : ℕ)) *
          (∑ v : Candidate m, A v * y ^ (v : ℕ)) =
        ∑ u : Candidate m, ∑ v : Candidate m, t u v := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_sub_distrib]
  rw [hdouble, MallowsSpec.pair_sum_eq_ordered_swap_sum
    (Equiv.refl (Candidate m)) t (by intro u; simp [t]; ring)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : u < v
  · have hrank :
        rankOf (Equiv.refl (Candidate m)) u <
          rankOf (Equiv.refl (Candidate m)) v := by
      simpa [rankOf] using huv
    simp [hrank, huv, t]
    ring
  · have hrank :
        ¬ rankOf (Equiv.refl (Candidate m)) u <
          rankOf (Equiv.refl (Candidate m)) v := by
      simpa [rankOf] using huv
    simp [hrank, huv]

/-- Strict total positivity of the power kernel transfers nonnegative
coefficient minors, with one positive minor, to a positive determinant. -/
theorem candidatePowerSum_cross_pos_of_coefficient_minors
    (m : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (A B : Candidate m → ℝ)
    (hminor : ∀ u v : Candidate m, u < v → 0 ≤ A u * B v - A v * B u)
    (hstrict : ∃ u v : Candidate m, u < v ∧ 0 < A u * B v - A v * B u) :
    0 <
      (∑ u : Candidate m, A u * x ^ (u : ℕ)) *
          (∑ v : Candidate m, B v * y ^ (v : ℕ)) -
        (∑ u : Candidate m, B u * x ^ (u : ℕ)) *
          (∑ v : Candidate m, A v * y ^ (v : ℕ)) := by
  classical
  rw [candidatePowerSum_cross_eq_coefficient_minors]
  have hterm : ∀ u v : Candidate m,
      0 ≤ if u < v then
        (A u * B v - A v * B u) *
          (x ^ (u : ℕ) * y ^ (v : ℕ) -
            x ^ (v : ℕ) * y ^ (u : ℕ)) else 0 := by
    intro u v
    by_cases huv : u < v
    · rw [if_pos huv]
      apply mul_nonneg (hminor u v huv)
      apply le_of_lt
      apply sub_pos.mpr
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        rankPower_mul_lt_mul_rankPower hx hxy huv
    · simp [huv]
  apply Finset.sum_pos'
  · intro u _
    exact Finset.sum_nonneg (fun v _ => hterm u v)
  · obtain ⟨u, v, huv, hpositive⟩ := hstrict
    refine ⟨u, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos'
    · intro w _
      exact hterm u w
    · refine ⟨v, Finset.mem_univ _, ?_⟩
      rw [if_pos huv]
      apply mul_pos hpositive
      apply sub_pos.mpr
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        rankPower_mul_lt_mul_rankPower hx hxy huv

/-- Exact coefficient-minor expansion of the arbitrary finite-set first-hit
determinant. The formula includes all Kendall layers and all cross-layer terms. -/
theorem reflMallowsBestInSetWeight_cross_eq_inversionCount_minors
    (n : ℕ) (x y : ℝ) (remaining : Finset (Candidate n))
    (c d : Candidate n) :
    reflMallowsBestInSetWeight n x remaining c *
        reflMallowsBestInSetWeight n y remaining d -
      reflMallowsBestInSetWeight n x remaining d *
        reflMallowsBestInSetWeight n y remaining c =
      ∑ u : Candidate (kendallTauLayerIndexBound n),
        ∑ v : Candidate (kendallTauLayerIndexBound n),
          if u < v then
            ((firstHitInversionCount n remaining c u : ℝ) *
                (firstHitInversionCount n remaining d v : ℝ) -
              (firstHitInversionCount n remaining c v : ℝ) *
                (firstHitInversionCount n remaining d u : ℝ)) *
              (x ^ (u : ℕ) * y ^ (v : ℕ) -
                x ^ (v : ℕ) * y ^ (u : ℕ))
          else 0 := by
  simp_rw [reflMallowsBestInSetWeight_eq_inversionCount_sum]
  exact candidatePowerSum_cross_eq_coefficient_minors
    (kendallTauLayerIndexBound n) x y
    (fun u => (firstHitInversionCount n remaining c u : ℝ))
    (fun u => (firstHitInversionCount n remaining d u : ℝ))

end KR21Monoculture

#print axioms KR21Monoculture.reflMallowsBestInSetWeight_cross_eq_inversionCount_minors
#print axioms KR21Monoculture.candidatePowerSum_cross_pos_of_coefficient_minors

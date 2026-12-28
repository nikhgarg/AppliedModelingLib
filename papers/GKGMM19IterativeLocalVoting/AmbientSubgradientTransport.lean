import GKGMM19IterativeLocalVoting.Assumptions
import AppliedModelingLib.Foundations.Optimization.ExpectedSubgradient

open MeasureTheory
open AppliedModelingLib
open AppliedModelingLib.Optimization
namespace GKGMM19IterativeLocalVoting

/-- Finite differences in a neighborhood with finite expected costs dominate
any measurable ambient selected subgradient coordinate. -/
theorem ambient_subgradient_coordinate_integrable_of_finite_neighborhood
    {Theta Coord : Type*} [MeasurableSpace Theta] [Fintype Coord]
    (mu : Measure Theta) (cost : Theta → (Coord → ℝ) → ℝ)
    (x : Coord → ℝ) (gradient : Theta → Coord → ℝ)
    (hmeasurable : ∀ i, AEStronglyMeasurable (fun theta => gradient theta i) mu)
    (hneighborhood : ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ y : Coord → ℝ,
      dist y x < epsilon → Integrable (fun theta => cost theta y) mu)
    (hsubgradient : ∀ theta, FiniteSubgradientAt (cost theta) x (gradient theta)) :
    ∀ i, Integrable (fun theta => gradient theta i) mu := by
  classical
  rcases hneighborhood with ⟨epsilon, hepsilon, hlocal⟩
  let h : ℝ := epsilon / 2
  have hh : 0 < h := half_pos hepsilon
  have hlt : h < epsilon := by dsimp [h]; linarith
  have hcostx := hlocal x (by simpa using hepsilon)
  intro i
  let plus : Coord → ℝ := x + Pi.single i h
  let minus : Coord → ℝ := x - Pi.single i h
  have hplusdist : dist plus x = h := by
    simp [plus, dist_eq_norm, Pi.norm_single, Real.norm_eq_abs, abs_of_pos hh]
  have hminusdist : dist minus x = h := by
    simp [minus, dist_eq_norm, sub_eq_add_neg, Pi.norm_single,
      Real.norm_eq_abs, abs_of_pos hh]
  have hcostplus := hlocal plus (hplusdist ▸ hlt)
  have hcostminus := hlocal minus (hminusdist ▸ hlt)
  have hlower : (fun theta => (cost theta x - cost theta minus) / h) ≤ᵐ[mu]
      (fun theta => gradient theta i) := by
    filter_upwards [] with theta
    have hs := hsubgradient theta minus
    have hlin : FiniteDimensionalNorms.coordinateLinearFunctional (gradient theta)
        (fun j => minus j - x j) = -(gradient theta i * h) := by
      simp [coordinateLinearFunctional_apply, minus,
        Pi.single_apply, mul_neg]
    rw [hlin] at hs
    apply (div_le_iff₀ hh).mpr
    linarith
  have hupper : (fun theta => gradient theta i) ≤ᵐ[mu]
      (fun theta => (cost theta plus - cost theta x) / h) := by
    filter_upwards [] with theta
    have hs := hsubgradient theta plus
    have hlin : FiniteDimensionalNorms.coordinateLinearFunctional (gradient theta)
        (fun j => plus j - x j) = gradient theta i * h := by
      simp [coordinateLinearFunctional_apply, plus,
        Pi.single_apply]
    rw [hlin] at hs
    apply (le_div_iff₀ hh).mpr
    linarith
  exact integrable_of_le_of_le (hmeasurable i) hlower hupper
    ((hcostx.sub hcostminus).div_const h) ((hcostplus.sub hcostx).div_const h)

/-- Integrating ambient sample supports gives the expected support inequality
at every comparison point with a finite defined expectation. -/
theorem expected_ambient_subgradient_on_finite_domain
    {Theta Coord : Type*} [MeasurableSpace Theta] [Fintype Coord]
    (mu : Measure Theta) (cost : Theta → (Coord → ℝ) → ℝ)
    (x : Coord → ℝ) (gradient : Theta → Coord → ℝ)
    (hcostx : Integrable (fun theta => cost theta x) mu)
    (hgradient : ∀ i, Integrable (fun theta => gradient theta i) mu)
    (hsubgradient : ∀ theta, FiniteSubgradientAt (cost theta) x (gradient theta)) :
    FiniteSubgradientWithinAt (fun y => ∫ theta, cost theta y ∂mu)
      {y | Integrable (fun theta => cost theta y) mu} x
      (fun i => ∫ theta, gradient theta i ∂mu) := by
  intro y hy
  have hlin : FiniteDimensionalNorms.coordinateLinearFunctional
      (fun i => ∫ theta, gradient theta i ∂mu) (fun i => y i - x i) =
      ∫ theta, FiniteDimensionalNorms.coordinateLinearFunctional
        (gradient theta) (fun i => y i - x i) ∂mu := by
    simp only [coordinateLinearFunctional_apply]
    rw [integral_finset_sum]
    · exact Finset.sum_congr rfl fun i _ => (integral_mul_const _ _).symm
    · exact fun i _ => (hgradient i).mul_const _
  have hint : Integrable (fun theta => cost theta x +
      FiniteDimensionalNorms.coordinateLinearFunctional
        (gradient theta) (fun i => y i - x i)) mu := by
    refine hcostx.add ?_
    simp only [coordinateLinearFunctional_apply]
    exact integrable_finset_sum _ fun i _ => (hgradient i).mul_const _
  have hmono := integral_mono_ae hint hy
    (Filter.Eventually.of_forall (fun theta => hsubgradient theta y))
  calc
    (∫ theta, cost theta x ∂mu) +
        FiniteDimensionalNorms.coordinateLinearFunctional
          (fun i => ∫ theta, gradient theta i ∂mu) (fun i => y i - x i) =
        ∫ theta, (cost theta x + FiniteDimensionalNorms.coordinateLinearFunctional
          (gradient theta) (fun i => y i - x i)) ∂mu := by
      rw [hlin, ← integral_add hcostx]
      simp only [coordinateLinearFunctional_apply]
      exact integrable_finset_sum _ fun i _ => (hgradient i).mul_const _
    _ ≤ ∫ theta, cost theta y ∂mu := hmono

end GKGMM19IterativeLocalVoting

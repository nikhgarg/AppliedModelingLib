import JGS23SupplySideRecommenderSystems.SupplementalResults
import JGS23SupplySideRecommenderSystems.GeneralInfiniteGenreBridge

/-!
# The two-genre construction in the finite-genre model

At half weights the product of CDF powers equals the specialized square-root
objective. The source acute-angle construction then supplies every condition
of the corrected finite-genre equilibrium definition, including positive
user--genre scores and support-wise global best responses.
-/

open scoped BigOperators
open MeasureTheory
namespace JGS23SupplySideRecommenderSystems

/-- Half genre weights give exactly the two-genre square-root objective. -/
theorem finiteGenre_half_weight_objective_eq
    {D : ℕ} {F : ℝ → ℝ} (hF : ∀ q, 0 ≤ F q)
    (β : ℝ) (u v d1 d2 p : Content D) :
    infiniteGenreContentObjectiveSpec ![u, v]
        (normPowerCostSpec (SourceNorm.l2 D) β) ![d1, d2]
        (fun _ => F) (fun _ => 1 / 2) p =
      correctedInfiniteTwoGenreGeneralContentObjective F β u v d1 d2 p := by
  have half_product (x y : ℝ) :
      (F x) ^ (1 / 2 : ℝ) * (F y) ^ (1 / 2 : ℝ) = Real.sqrt (F x * F y) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (hF x) (hF y)]
  simp only [infiniteGenreContentObjectiveSpec, Fin.sum_univ_two, Fin.prod_univ_two]
  change
    (F (score u p / score u d1)) ^ (1 / 2 : ℝ) *
        (F (score u p / score u d2)) ^ (1 / 2 : ℝ) +
      (F (score v p / score v d1)) ^ (1 / 2 : ℝ) *
        (F (score v p / score v d2)) ^ (1 / 2 : ℝ) - _ = _
  rw [half_product, half_product]
  rfl

/-- A two-genre equilibrium with genuine CDFs and positive scores satisfies
the finite-genre definition, with its own conditional law in both genres. -/
theorem finiteGenre_definition_of_twoGenre_equilibrium
    {D : ℕ} {F : ℝ → ℝ} {β : ℝ} {u v : Content D}
    (equilibrium : CorrectedInfiniteTwoGenreGeneralContentEquilibrium F β u v)
    (hF : ∀ q, 0 ≤ F q)
    (hscore : ∀ i g : Fin 2,
      0 < score (![u, v] i) (![equilibrium.firstGenre, equilibrium.secondGenre] g)) :
    Supplement.infiniteGenreDefinitionSpec ![u, v]
      (normPowerCostSpec (SourceNorm.l2 D) β)
      ![equilibrium.firstGenre, equilibrium.secondGenre]
      (fun _ => equilibrium.conditionalQuality) (fun _ => F) (fun _ => 1 / 2) := by
  have hobjective :
      infiniteGenreContentObjectiveSpec ![u, v]
          (normPowerCostSpec (SourceNorm.l2 D) β)
          ![equilibrium.firstGenre, equilibrium.secondGenre]
          (fun _ => F) (fun _ => 1 / 2) =
        correctedInfiniteTwoGenreGeneralContentObjective F β u v
          equilibrium.firstGenre equilibrium.secondGenre := by
    funext p
    exact finiteGenre_half_weight_objective_eq hF β u v _ _ p
  refine ⟨?_, ?_, ?_, ?_, hscore, ?_⟩
  · intro g
    fin_cases g
    · exact ⟨equilibrium.firstGenre_nonnegative, equilibrium.firstGenre_l2_norm⟩
    · exact ⟨equilibrium.secondGenre_nonnegative, equilibrium.secondGenre_l2_norm⟩
  · intro g
    exact ⟨equilibrium.conditionalQuality_probability, equilibrium.conditionalQuality_cdf,
      hF, equilibrium.conditionalQuality_support_nonnegative⟩
  · intro g
    norm_num
  · norm_num [Fin.sum_univ_two]
  · rw [hobjective]
    intro g r hr
    fin_cases g
    · exact equilibrium.first_support_maximizes hr
    · exact equilibrium.second_support_maximizes hr

/-- The actual strictly acute source construction satisfies the corrected
finite-genre definition. Probability laws, half weights, positive score
denominators and every conditional-support best response are derived. -/
theorem source_infiniteTwoGenre_satisfies_definition
    {D : ℕ} {β θ : ℝ} {u v : Content D}
    (hu_nonnegative : NonnegativeContent u) (hv_nonnegative : NonnegativeContent v)
    (hu_nonzero : NonzeroContent u) (hv_nonzero : NonzeroContent v)
    (hangle : score u v /
      (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
        AppliedModelingLib.FiniteDimensionalNorms.l2 v) = Real.cos θ)
    (hθpos : 0 < θ) (hθacute : θ < Real.pi / 2)
    (hphase : twoUserPhaseThreshold θ < β) :
    ∃ a C1 C2 : ℝ,
      ∃ equilibrium : CorrectedInfiniteTwoGenreGeneralContentEquilibrium
        (infiniteGenreCandidateCdf a C1 C2 β) β u v,
      0 < a ∧ 0 < C2 ∧ C2 < 1 ∧ C1 = a ^ β ∧ C1 = 1 + C2 ^ β ∧
      equilibrium.firstGenre ≠ equilibrium.secondGenre ∧
      Supplement.infiniteGenreDefinitionSpec ![u, v]
        (normPowerCostSpec (SourceNorm.l2 D) β)
        ![equilibrium.firstGenre, equilibrium.secondGenre]
        (fun _ => equilibrium.conditionalQuality)
        (fun _ => infiniteGenreCandidateCdf a C1 C2 β) (fun _ => 1 / 2) := by
  obtain ⟨a, C1, C2, A, B, φ, equilibrium, hdistinct, h11, h12, h21, h22,
    hφ, _hmax, ha, hC2pos, hC2lt, hC1, hbalance, hA, hB, _hratio⟩ :=
    source_infiniteTwoGenre_equilibrium_for_raw_users
      hu_nonnegative hv_nonnegative hu_nonzero hv_nonzero hangle hθpos hθacute hphase
  have hApos : 0 < A := by
    rw [hA]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, hθacute]⟩
  have hBpos : 0 < B := by
    rw [hB]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ.2, hθpos, Real.pi_pos], by linarith [hφ.1, hθacute]⟩
  have hu_norm : 0 < AppliedModelingLib.FiniteDimensionalNorms.l2 u :=
    AppliedModelingLib.FiniteDimensionalNorms.normL2_pos_of_exists_ne_zero hu_nonzero
  have hv_norm : 0 < AppliedModelingLib.FiniteDimensionalNorms.l2 v :=
    AppliedModelingLib.FiniteDimensionalNorms.normL2_pos_of_exists_ne_zero hv_nonzero
  have raw_score {w : Content D}
      (hw : 0 < AppliedModelingLib.FiniteDimensionalNorms.l2 w) (d : Content D) :
      score w d = AppliedModelingLib.FiniteDimensionalNorms.l2 w *
        score (twoUserNormalizedContent w) d := by
    calc
      score w d = score
          (scaleContent (AppliedModelingLib.FiniteDimensionalNorms.l2 w)
            (twoUserNormalizedContent w)) d := by
        rw [scale_l2_twoUserNormalizedContent hw]
      _ = _ := score_scaleUser _ _ _
  have hu1 : 0 < score u equilibrium.firstGenre := by
    rw [raw_score hu_norm, h11]
    exact mul_pos hu_norm hApos
  have hu2 : 0 < score u equilibrium.secondGenre := by
    rw [raw_score hu_norm, h12]
    exact mul_pos hu_norm hBpos
  have hv1 : 0 < score v equilibrium.firstGenre := by
    rw [raw_score hv_norm, h21]
    exact mul_pos hv_norm hBpos
  have hv2 : 0 < score v equilibrium.secondGenre := by
    rw [raw_score hv_norm, h22]
    exact mul_pos hv_norm hApos
  have hscore : ∀ i g : Fin 2,
      0 < score (![u, v] i) (![equilibrium.firstGenre, equilibrium.secondGenre] g) := by
    intro i g
    fin_cases i <;> fin_cases g
    · exact hu1
    · exact hu2
    · exact hv1
    · exact hv2
  have hC1nonneg : 0 ≤ C1 := by
    rw [hC1]
    exact Real.rpow_nonneg ha.le β
  exact ⟨a, C1, C2, equilibrium, ha, hC2pos, hC2lt, hC1, hbalance, hdistinct,
    finiteGenre_definition_of_twoGenre_equilibrium equilibrium
      (fun _ => infiniteGenreCandidateCdf_nonneg hC1nonneg hC2pos.le) hscore⟩

end JGS23SupplySideRecommenderSystems

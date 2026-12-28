import JGS23SupplySideRecommenderSystems.MainTheorems

/-!+# Distinct genres for the general-user infinite-producer construction

The analytic geometric-shell construction and ambient-deviation bound are
already proved. The source endpoint below retains the actual general-content
equilibrium, identifies its genre scores with the angular construction, and
proves the two genres are distinct. Raw user normalization happens inside the
proof and preserves the constructed genre directions and law.
-/

namespace JGS23SupplySideRecommenderSystems

/-- The repaired high-phase construction with explicit, distinct general-content genre witnesses. -/
theorem source_infiniteTwoGenre_equilibrium_for_unit_users
    {D : ℕ} {β θ : ℝ} {u v : Content D}
    (hu_nonnegative : NonnegativeContent u) (hv_nonnegative : NonnegativeContent v)
    (hu : score u u = 1) (hv : score v v = 1)
    (huv : score u v = Real.cos θ)
    (hθpos : 0 < θ) (hθacute : θ < Real.pi / 2)
    (hphase : twoUserPhaseThreshold θ < β) :
    ∃ a C1 C2 A B φ : ℝ,
      ∃ equilibrium : CorrectedInfiniteTwoGenreGeneralContentEquilibrium
        (infiniteGenreCandidateCdf a C1 C2 β) β u v,
      equilibrium.firstGenre ≠ equilibrium.secondGenre ∧
      score u equilibrium.firstGenre = A ∧ score u equilibrium.secondGenre = B ∧
      score v equilibrium.firstGenre = B ∧ score v equilibrium.secondGenre = A ∧
      φ ∈ Set.Icc 0 (θ / 2) ∧
      IsMaxOn (twoUserCosPowerSum β θ) (Set.Icc 0 (θ / 2)) φ ∧
      0 < a ∧ 0 < C2 ∧ C2 < 1 ∧
      C1 = a ^ β ∧ C1 = 1 + C2 ^ β ∧
      A = Real.cos φ ∧ B = Real.cos (θ - φ) ∧ C2 = B / A := by
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθpos (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθacute⟩
  have hden : 0 < 1 - Real.cos θ := by
    have htrig : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
      rw [Real.sin_sq_eq_half_sub]
      have hdouble : 2 * (θ / 2) = θ := by ring
      rw [hdouble]
      ring
    rw [htrig]
    have hhalf : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    positivity
  have hβtwo : 2 < β := twoUser_two_lt_beta_of_phaseThreshold_lt_beta hden hcos hphase
  have hβpos : 0 < β := by linarith
  have hβone : 1 ≤ β := by linarith
  obtain ⟨a, C1, C2, A, B, φ, _, _, _, _, hφ, hmax, ha, hC2pos, hC2lt,
    hC1, hbalance, hA, hB, hratio⟩ :=
    exists_correctedInfiniteTwoGenreContentEquilibrium_of_phaseThreshold_lt hθpos hθacute hphase
  have hApos : 0 < A := by
    rw [hA]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, hθacute]⟩
  have hBpos : 0 < B := by
    rw [hB]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ.2, hθpos, Real.pi_pos], by linarith [hφ.1, hθacute]⟩
  have hφfull : φ ∈ Set.Icc 0 θ := ⟨hφ.1, by linarith [hφ.2, hθpos]⟩
  have hother : θ - φ ∈ Set.Icc 0 θ := by
    constructor <;> linarith [hφ.1, hφ.2, hθpos]
  obtain ⟨d1, hd1, hd1norm, hu1, hv1⟩ :=
    exists_twoUser_nonnegative_unit_content_of_angle_mem_Icc
      hu_nonnegative hv_nonnegative hu hv huv hθpos hθacute.le hφfull
  obtain ⟨d2, hd2, hd2norm, hu2, hv2⟩ :=
    exists_twoUser_nonnegative_unit_content_of_angle_mem_Icc
      hu_nonnegative hv_nonnegative hu hv huv hθpos hθacute.le hother
  have h11 : score u d1 = A := hu1.trans hA.symm
  have h12 : score u d2 = B := hu2.trans hB.symm
  have h21 : score v d1 = B := hv1.trans hB.symm
  have h22 : score v d2 = A := by
    have hangle : θ - (θ - φ) = φ := by ring
    rw [hangle] at hv2
    exact hv2.trans hA.symm
  have hAB : A ≠ B := by
    intro heq
    have hC2one : C2 = 1 := by
      rw [hratio, ← heq, div_self hApos.ne']
    rw [hC2one] at hC2lt
    exact (lt_irrefl 1) hC2lt
  have hdistinct : d1 ≠ d2 := by
    intro heq
    apply hAB
    exact h11.symm.trans ((congrArg (score u) heq).trans h12)
  let scoreEquilibrium :=
    infiniteGenreCandidate_correctedInfiniteTwoGenreScoreEquilibrium_of_leftHalf_angle_max
      ha hC2pos hC2lt hβpos hC1 hbalance hApos hBpos
      hratio hsin hθpos hθacute.le hβone hA hB hmax
  let equilibrium := correctedInfiniteTwoGenreGeneralContentEquilibrium_of_scoreEquilibrium_of_genres
    scoreEquilibrium hu_nonnegative hv_nonnegative hu hv huv hβpos.le hsin
    hd1 hd2 hd1norm hd2norm h11 h12 h21 h22 hA hB
  exact ⟨a, C1, C2, A, B, φ, equilibrium, hdistinct, h11, h12, h21, h22,
    hφ, hmax, ha, hC2pos, hC2lt, hC1, hbalance, hA, hB, hratio⟩

/--
The general source construction for raw nonnegative nonzero user vectors,
including two distinct genre directions and their normalized-user scores.
-/
theorem source_infiniteTwoGenre_equilibrium_for_raw_users
    {D : ℕ} {β θ : ℝ} {u v : Content D}
    (hu_nonnegative : NonnegativeContent u) (hv_nonnegative : NonnegativeContent v)
    (hu_nonzero : NonzeroContent u) (hv_nonzero : NonzeroContent v)
    (hangle : score u v /
      (AppliedModelingLib.FiniteDimensionalNorms.l2 u *
        AppliedModelingLib.FiniteDimensionalNorms.l2 v) = Real.cos θ)
    (hθpos : 0 < θ) (hθacute : θ < Real.pi / 2)
    (hphase : twoUserPhaseThreshold θ < β) :
    ∃ a C1 C2 A B φ : ℝ,
      ∃ equilibrium : CorrectedInfiniteTwoGenreGeneralContentEquilibrium
        (infiniteGenreCandidateCdf a C1 C2 β) β u v,
      equilibrium.firstGenre ≠ equilibrium.secondGenre ∧
      score (twoUserNormalizedContent u) equilibrium.firstGenre = A ∧
      score (twoUserNormalizedContent u) equilibrium.secondGenre = B ∧
      score (twoUserNormalizedContent v) equilibrium.firstGenre = B ∧
      score (twoUserNormalizedContent v) equilibrium.secondGenre = A ∧
      φ ∈ Set.Icc 0 (θ / 2) ∧
      IsMaxOn (twoUserCosPowerSum β θ) (Set.Icc 0 (θ / 2)) φ ∧
      0 < a ∧ 0 < C2 ∧ C2 < 1 ∧
      C1 = a ^ β ∧ C1 = 1 + C2 ^ β ∧
      A = Real.cos φ ∧ B = Real.cos (θ - φ) ∧ C2 = B / A := by
  have hu_norm : 0 < AppliedModelingLib.FiniteDimensionalNorms.l2 u :=
    AppliedModelingLib.FiniteDimensionalNorms.normL2_pos_of_exists_ne_zero hu_nonzero
  have hv_norm : 0 < AppliedModelingLib.FiniteDimensionalNorms.l2 v :=
    AppliedModelingLib.FiniteDimensionalNorms.normL2_pos_of_exists_ne_zero hv_nonzero
  obtain ⟨a, C1, C2, A, B, φ, equilibrium, hdistinct, h11, h12, h21, h22,
    hφ, hmax, ha, hC2pos, hC2lt, hC1, hbalance, hA, hB, hratio⟩ :=
    source_infiniteTwoGenre_equilibrium_for_unit_users
      (twoUserNormalizedContent_nonnegative hu_nonnegative)
      (twoUserNormalizedContent_nonnegative hv_nonnegative)
      (score_twoUserNormalizedContent_self hu_norm)
      (score_twoUserNormalizedContent_self hv_norm)
      (score_twoUserNormalizedContent_pair_eq_cos hu_norm hv_norm hangle)
      hθpos hθacute hphase
  let scaled := correctedInfiniteTwoGenreGeneralContentEquilibrium_scale_users
    equilibrium hu_norm.ne' hv_norm.ne'
  have hu_scale := scale_l2_twoUserNormalizedContent hu_norm
  have hv_scale := scale_l2_twoUserNormalizedContent hv_norm
  have hrename : ∀ {u0 v0 u1 v1 : Content D}
      (original : CorrectedInfiniteTwoGenreGeneralContentEquilibrium
        (infiniteGenreCandidateCdf a C1 C2 β) β u0 v0),
      u0 = u1 → v0 = v1 →
      ∃ renamed : CorrectedInfiniteTwoGenreGeneralContentEquilibrium
        (infiniteGenreCandidateCdf a C1 C2 β) β u1 v1,
        renamed.firstGenre = original.firstGenre ∧
          renamed.secondGenre = original.secondGenre := by
    rintro u0 v0 u1 v1 original rfl rfl
    exact ⟨original, rfl, rfl⟩
  obtain ⟨renamed, hfirst, hsecond⟩ := hrename scaled hu_scale hv_scale
  have hfirst_eq : renamed.firstGenre = equilibrium.firstGenre := hfirst
  have hsecond_eq : renamed.secondGenre = equilibrium.secondGenre := hsecond
  refine ⟨a, C1, C2, A, B, φ, renamed, ?_, ?_, ?_, ?_, ?_,
    hφ, hmax, ha, hC2pos, hC2lt, hC1, hbalance, hA, hB, hratio⟩
  · simpa only [hfirst_eq, hsecond_eq] using hdistinct
  · simpa only [hfirst_eq] using h11
  · simpa only [hsecond_eq] using h12
  · simpa only [hfirst_eq] using h21
  · simpa only [hsecond_eq] using h22

end JGS23SupplySideRecommenderSystems

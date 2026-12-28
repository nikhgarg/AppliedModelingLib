import PG24NoisyMatchingMarkets.Theorem1LiteralDenseSourceRoute
import PG24NoisyMatchingMarkets.Theorem1LiteralUniformSourceConclusion

/-! Fixed Hölder witnesses in the dense and uniform source bounds. -/

section

open Filter Topology MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v w

/-- The literal dense branch has the source's exact `C^(-K)` rate, uniformly
over all canonical dense windows.  The four displayed constants correspond to
the sparse capacity, union/deviation, Holder window, and high-side clearing
terms in the printed Case-1 proof. -/
theorem theorem1_literal_selected_dense_branch_eventually_le_source_rate_of_fixed_holder
    {Admissible : ℕ → Type w}
    {StudentType : (C : ℕ) → Admissible C → Type u}
    [∀ (C : ℕ) (a : Admissible C), MeasurableSpace (StudentType C a)]
    {Cutoff : (C : ℕ) → Admissible C → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    {maxVariance : ℕ → ℝ} {alpha beta vS totalSupply : ℝ}
    (inst : ∀ (C : ℕ) (a : Admissible C),
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentType C a) (Cutoff C a))
    (holderConstant gamma : ℝ)
    (hbeta : betaMaxConcentratingVariance maxVariance beta)
    (hvariance : source_assumption_iid_beta_max_variance_bound
      noiseLaw maxVariance)
    (halpha_nonneg : 0 ≤ alpha)
    (hgamma : 0 < gamma)
    (hholder_nonneg : 0 ≤ holderConstant)
    (hholder : ∀ (x delta : ℝ), 0 < delta →
      eta.real (Set.Ioo x (x + delta)) ≤
        holderConstant * Real.rpow delta gamma)
    (htail_normalization : eta.real (Set.Ioi vS) = totalSupply) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C, ∀ start : ℕ,
        start + theorem3DenseWindowCount C
            (theorem1TailPhi2 beta gamma) ≤
          theorem3DenseGapBlockCount C
              (theorem1TailPhi2 beta gamma)
              (theorem1TailPhi3 beta gamma) *
            theorem3DenseWindowCount C
              (theorem1TailPhi2 beta gamma) →
        theorem1TailDenseRankWindow
            (theorem3RankedCutoffNat C (inst C a).selectedCutoffVector) start
            (theorem3DenseWindowCount C
              (theorem1TailPhi2 beta gamma))
            (theorem1DenseDeviationRadius C beta gamma) →
        eventMass
          ((inst C a).studentLaw.prod
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)))
          (fun outcome : StudentType C a × (Fin (C + 1) → ℝ) =>
            (inst C a).value outcome.1 ∈ Set.Iic vS ∧
              chosenInActive
                ((inst C a).literal.demand.demandAt
                  (inst C a).literal.selectedCutoff)
                (Finset.univ : Finset (Fin (C + 1))) outcome) ≤
          A * Real.rpow (C : ℝ) (-(theorem1TailK beta gamma)) := by
  rcases theorem1_dense_group_error_envelope_eventually_le_source_rate_of_beta
      noiseLaw hbeta hgamma hvariance with ⟨groupA, hgroupA_nonneg, hgroup_rate⟩
  rcases theorem1_dense_holder_envelope_eventually_le_source_rate
      hbeta.1 hgamma hholder_nonneg with ⟨holderA, hholderA_nonneg, hholder_rate⟩
  have htotalSupply_nonneg : 0 ≤ totalSupply := by
    rw [← htail_normalization]
    exact measureReal_nonneg
  let rate : ℕ → ℝ := fun C =>
    Real.rpow (C : ℝ) (-(theorem1TailK beta gamma))
  let A : ℝ := alpha + groupA + holderA + 2 * totalSupply * groupA
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hrate_zero : Tendsto rate atTop (nhds 0) := by
    dsimp [rate]
    simpa using
      ((tendsto_rpow_neg_atTop (theorem1TailK_pos hbeta.1 hgamma)).comp
        tendsto_natCast_atTop_atTop)
  have hgroup_small : ∀ᶠ C : ℕ in atTop, groupA * rate C ≤ 1 / 2 := by
    have hstrict : ∀ᶠ C : ℕ in atTop, groupA * rate C < 1 / 2 := by
      have hlimit : Tendsto (fun C : ℕ => groupA * rate C)
          atTop (nhds (groupA * 0)) := hrate_zero.const_mul groupA
      simpa using hlimit (Iio_mem_nhds (by norm_num : groupA * 0 < (1 / 2 : ℝ)))
    filter_upwards [hstrict] with C hC
    exact le_of_lt hC
  refine ⟨A, hA_nonneg, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hgroup_rate, hholder_rate, hgroup_small] with
      C hC_one hgroup_C hholder_C hgroup_small_C a start hstart_window hdense
  have hC_pos : 0 < C := lt_of_lt_of_le Nat.zero_lt_one hC_one
  have hC_real_pos : 0 < (C : ℝ) := by exact_mod_cast hC_pos
  let deviation : ℝ :=
    AppliedModelingLib.Matching.topOrderDeviationProbability
      (Measure.pi (fun _ : Fin
        (theorem1DenseGroupIndex C beta gamma + 1) => noiseLaw))
      (theorem1DenseGroupCenter noiseLaw C beta gamma)
      (theorem1DenseDeviationRadius C beta gamma)
  have hdeviation_nonneg : 0 ≤ deviation := by
    exact theorem1_iid_topOrderDeviationProbability_nonneg
      (m := theorem1DenseGroupIndex C beta gamma + 1) noiseLaw _ _
  have hfactor_one : 1 ≤
      3 * Real.rpow (C : ℝ) (1 - theorem1TailPhi2 beta gamma) := by
    have hpower_one : 1 ≤ Real.rpow (C : ℝ)
        (1 - theorem1TailPhi2 beta gamma) :=
      Real.one_le_rpow (by exact_mod_cast hC_one)
        (theorem1Tail_one_sub_phi2_pos hbeta.1 hgamma).le
    linarith
  have hdeviation_le_envelope : deviation ≤
      (3 * Real.rpow (C : ℝ) (1 - theorem1TailPhi2 beta gamma)) *
        deviation := by
    calc
      deviation = 1 * deviation := by ring
      _ ≤ (3 * Real.rpow (C : ℝ) (1 - theorem1TailPhi2 beta gamma)) *
          deviation := mul_le_mul_of_nonneg_right hfactor_one hdeviation_nonneg
  have hdeviation_rate : deviation ≤ groupA * rate C := by
    have henvelope :
        (3 * Real.rpow (C : ℝ) (1 - theorem1TailPhi2 beta gamma)) *
          deviation ≤ groupA * rate C := by
      simpa [deviation, rate] using hgroup_C
    exact hdeviation_le_envelope.trans henvelope
  have hhigh_rate : 2 * totalSupply * deviation ≤
      (2 * totalSupply * groupA) * rate C := by
    calc
      2 * totalSupply * deviation ≤ 2 * totalSupply * (groupA * rate C) :=
        mul_le_mul_of_nonneg_left hdeviation_rate
          (mul_nonneg (by norm_num) htotalSupply_nonneg)
      _ = (2 * totalSupply * groupA) * rate C := by ring
  let upper : Finset (Fin (C + 1)) := theorem1CutoffAtOrAboveBlock
    Finset.univ (inst C a).selectedCutoffVector
    (theorem3RankedCutoffNat C (inst C a).selectedCutoffVector start)
  have hcount : (theorem1IntegerGroupCount upper
      (theorem1DenseGroupIndex C beta gamma + 1) : ℝ) ≤
      3 * Real.rpow (C : ℝ) (1 - theorem1TailPhi2 beta gamma) :=
    theorem1_dense_group_count_le_three_rpow_of_one_le
      hbeta.1 hgamma hC_one upper
  have hactual_group_le :
      (theorem1IntegerGroupCount upper
        (theorem1DenseGroupIndex C beta gamma + 1) : ℝ) * deviation ≤
      (3 * Real.rpow (C : ℝ) (1 - theorem1TailPhi2 beta gamma)) *
        deviation :=
    mul_le_mul_of_nonneg_right hcount hdeviation_nonneg
  have hstatic := theorem1_literal_selected_dense_low_matched_mass_le_of_ranked_window
    noiseLaw eta (inst C a) hbeta.1 hgamma halpha_nonneg hholder hC_pos start
    hstart_window hdense (by
      simpa [deviation] using hdeviation_rate.trans hgroup_small_C) htail_normalization
  calc
    eventMass
        ((inst C a).studentLaw.prod
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)))
        (fun outcome : StudentType C a × (Fin (C + 1) → ℝ) =>
          (inst C a).value outcome.1 ∈ Set.Iic vS ∧
            chosenInActive
              ((inst C a).literal.demand.demandAt
                (inst C a).literal.selectedCutoff)
              (Finset.univ : Finset (Fin (C + 1))) outcome) ≤
        alpha * rate C +
          (theorem1IntegerGroupCount upper
            (theorem1DenseGroupIndex C beta gamma + 1) : ℝ) * deviation +
          holderConstant * Real.rpow
            (5 * theorem1DenseDeviationRadius C beta gamma) gamma +
          2 * totalSupply * deviation := by
        simpa [upper, deviation, rate] using hstatic
    _ ≤ alpha * rate C +
          (3 * Real.rpow (C : ℝ) (1 - theorem1TailPhi2 beta gamma)) * deviation +
          holderConstant * Real.rpow
            (5 * theorem1DenseDeviationRadius C beta gamma) gamma +
          2 * totalSupply * deviation := by
        gcongr
    _ ≤ alpha * rate C + groupA * rate C + holderA * rate C +
          (2 * totalSupply * groupA) * rate C := by
        have hholder_rate' : holderConstant * Real.rpow
            (5 * theorem1DenseDeviationRadius C beta gamma) gamma ≤
            holderA * rate C := by
          simpa [rate] using hholder_C
        gcongr
    _ = A * rate C := by
      dsimp [A]
      ring

end

end PG24NoisyMatchingMarkets

end

section

open Filter Topology MeasureTheory Asymptotics
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v w

/-- Fixed-exponent form of corrected Appendix Proposition 1 at its printed
polynomial rate.  The source Holder witness is an input, so the conclusion
retains the exponent used in the printed rate. -/
theorem theorem1_literal_uniform_low_matched_mass_eventually_le_source_rate_of_fixed_holder
    {Admissible : ℕ → Type w}
    {StudentType : (C : ℕ) → Admissible C → Type u}
    [∀ (C : ℕ) (a : Admissible C), MeasurableSpace (StudentType C a)]
    {Cutoff : (C : ℕ) → Admissible C → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {maxVariance : ℕ → ℝ} {alpha beta totalSupply vS : ℝ}
    (inst : ∀ (C : ℕ) (a : Admissible C),
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentType C a) (Cutoff C a))
    (hbeta : betaMaxConcentratingVariance maxVariance beta)
    (hvariance : source_assumption_iid_beta_max_variance_bound
      noiseLaw maxVariance)
    (hone_draw : MemLp (fun x : ℝ => x) 2 noiseLaw)
    (halpha_nonneg : 0 ≤ alpha)
    (holderConstant gamma : ℝ)
    (hgamma : 0 < gamma)
    (hholder_nonneg : 0 ≤ holderConstant)
    (hholder : ∀ (x delta : ℝ), 0 < delta →
      eta.real (Set.Ioo x (x + delta)) ≤
        holderConstant * Real.rpow delta gamma)
    (htail_normalization : eta.real (Set.Ioi vS) = totalSupply) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
        eventMass
          ((inst C a).studentLaw.prod
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)))
          (fun outcome : StudentType C a × (Fin (C + 1) → ℝ) =>
            (inst C a).value outcome.1 ∈ Set.Iic vS ∧
              chosenInActive
                ((inst C a).literal.demand.demandAt
                  (inst C a).literal.selectedCutoff)
                (Finset.univ : Finset (Fin (C + 1))) outcome) ≤
          A * Real.rpow (C : ℝ) (-(theorem1TailK beta gamma)) := by
  rcases theorem1_literal_selected_dense_branch_eventually_le_source_rate_of_fixed_holder
      (Admissible := Admissible) noiseLaw eta inst holderConstant gamma hbeta hvariance
      halpha_nonneg hgamma hholder_nonneg hholder htail_normalization with
    ⟨denseA, hdenseA_nonneg, hdense_rate⟩
  rcases theorem1_literal_uniform_largeGap_low_matched_mass_eventually_le_source_rate_conditional
      (Admissible := Admissible) noiseLaw eta inst hbeta hgamma hvariance hone_draw
      halpha_nonneg htail_normalization with ⟨largeA, hlargeA_nonneg, hlarge_rate⟩
  have hgeometry := theorem1_literal_uniform_denseWindow_or_large_gap_eventually
    (Admissible := Admissible) noiseLaw eta inst hbeta.1 hgamma
  let A : ℝ := denseA + largeA
  refine ⟨A, add_nonneg hdenseA_nonneg hlargeA_nonneg, ?_⟩
  filter_upwards [hdense_rate, hlarge_rate, hgeometry] with
      C hdense_C hlarge_C hgeometry_C a
  rcases hgeometry_C a with hdense_case | hlarge_case
  · rcases hdense_case with ⟨start, hstart, hwindow⟩
    calc
      eventMass
          ((inst C a).studentLaw.prod
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)))
          (fun outcome : StudentType C a × (Fin (C + 1) → ℝ) =>
            (inst C a).value outcome.1 ∈ Set.Iic vS ∧
              chosenInActive
                ((inst C a).literal.demand.demandAt
                  (inst C a).literal.selectedCutoff)
                (Finset.univ : Finset (Fin (C + 1))) outcome) ≤
          denseA * Real.rpow (C : ℝ) (-(theorem1TailK beta gamma)) :=
        hdense_C a start hstart hwindow
      _ ≤ A * Real.rpow (C : ℝ) (-(theorem1TailK beta gamma)) := by
        dsimp [A]
        exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hlargeA_nonneg)
          (Real.rpow_nonneg (Nat.cast_nonneg C) _)
  · calc
      eventMass
          ((inst C a).studentLaw.prod
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)))
          (fun outcome : StudentType C a × (Fin (C + 1) → ℝ) =>
            (inst C a).value outcome.1 ∈ Set.Iic vS ∧
              chosenInActive
                ((inst C a).literal.demand.demandAt
                  (inst C a).literal.selectedCutoff)
                (Finset.univ : Finset (Fin (C + 1))) outcome) ≤
          largeA * Real.rpow (C : ℝ) (-(theorem1TailK beta gamma)) :=
        hlarge_C a hlarge_case
      _ ≤ A * Real.rpow (C : ℝ) (-(theorem1TailK beta gamma)) := by
        dsimp [A]
        exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hdenseA_nonneg)
          (Real.rpow_nonneg (Nat.cast_nonneg C) _)

end

end PG24NoisyMatchingMarkets

end

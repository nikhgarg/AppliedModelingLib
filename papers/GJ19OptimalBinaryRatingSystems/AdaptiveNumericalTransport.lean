import GJ19OptimalBinaryRatingSystems.LiteralTheorem32Recovery
import GJ19OptimalBinaryRatingSystems.LiteralOptimizerPrescriptionRefutation

/-! Numerical accuracy and comparison cost for the adaptive first-width-exit
program, with the original coefficients and tolerance. -/
namespace GJ19OptimalBinaryRatingSystems
noncomputable section
open Set Filter MeasureTheory Topology AppliedModelingLib AppliedModelingLib.Probability
open AppliedModelingLib.Optimization
open scoped BigOperators Classical

/-- The backward levels at an arbitrary target, using each call's own exit. -/
def adaptiveNumericalLevels (m : ℕ) (coefficient : Fin (m+2) → ℝ)
    (grid : ℝ) (hgrid : 0 < grid) (target high : ℝ) : Fin (m+2) → ℝ := fun i =>
  if i.val = 0 then 0 else literalT32BackwardFromTop m coefficient grid hgrid target high (m+1-i.val)

theorem adaptiveNumericalLevels_last (m : ℕ) (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0 < grid) (target high : ℝ) :
    adaptiveNumericalLevels m c grid hg target high (lastLevelIndex : Fin (m+2)) = 1 := by
  simp [adaptiveNumericalLevels, literalT32BackwardFromTop]

theorem adaptiveNumericalLevels_last_low {m : ℕ} (hm : 0 < m) (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0 < grid) (target high : ℝ) :
    adaptiveNumericalLevels m c grid hg target high (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) = high := by
  simp [adaptiveNumericalLevels, literalT32BackwardFromTop, adjacentLowIndex, lastAdjacentIndex,
    Nat.ne_of_gt hm]

theorem adaptiveNumericalLevels_returnedLow {m : ℕ} (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0 < grid) (target high : ℝ)
    (i : Fin (m+1)) (hfirst : i.val ≠ 0) (hlast : i.val ≠ m) :
    let level := adaptiveNumericalLevels m c grid hg target high
    let upper := level (adjacentHighIndex i)
    (realBisectionRun (theorem32InnerSourceWeightedRateAbove
      (c (adjacentHighIndex i)) (c (adjacentLowIndex i)) upper target)
      (literalT32StopDepth grid hg (upper-grid)) 0 (upper-grid)).2 = level (adjacentLowIndex i) := by
  dsimp
  have hi_lt : i.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hlast
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m-i.val ≠ 0) with ⟨d,hd⟩
  have hlo : m+1-i.val = d+2 := by omega
  have hhi : m+1-(i.val+1) = d+1 := by omega
  have hadj : (⟨m-d-1, by omega⟩ : Fin (m+1)) = i := by ext; simp; omega
  simp [adaptiveNumericalLevels, adjacentLowIndex, adjacentHighIndex, hfirst, hlo, hhi,
    literalT32BackwardFromTop, hadj]

theorem adaptiveNumericalFromTop_le_high {m : ℕ} (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0 < grid) (target : ℝ) {high : ℝ} (hh : 0 ≤ high)
    {d : ℕ} (hd : 0 < d) : literalT32BackwardFromTop m c grid hg target high d ≤ high := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases d with
      | zero => simp [literalT32BackwardFromTop]
      | succ d =>
        have hp := ih (d+1) (by omega) (by omega)
        let upper := literalT32BackwardFromTop m c grid hg target high (d+1)
        let adj : Fin (m+1) := ⟨m-d-1, by omega⟩
        let above := theorem32InnerSourceWeightedRateAbove
          (c (adjacentHighIndex adj)) (c (adjacentLowIndex adj)) upper target
        have hr := theorem32_realBisectionRun_upper_le_of_endpoints_le
          (n := literalT32StopDepth grid hg (upper-grid)) above hh
          (show upper-grid ≤ high by dsimp [upper]; linarith)
        simpa [literalT32BackwardFromTop, upper, adj, above, Nat.succ_eq_add_one,
          Nat.add_assoc] using hr

theorem adaptiveNumericalLevels_le_high {m : ℕ} (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0 < grid) (target : ℝ) {high : ℝ} (hh : 0 ≤ high)
    (i : Fin (m+2)) (hi0 : i.val ≠ 0) (hi1 : i.val ≠ m+1) :
    adaptiveNumericalLevels m c grid hg target high i ≤ high := by
  simp only [adaptiveNumericalLevels, hi0, if_false]
  exact adaptiveNumericalFromTop_le_high c grid hg target hh (by omega)

theorem adaptiveNumericalLevels_interior_strict {m : ℕ} (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0 < grid) (target high : ℝ)
    (i : Fin (m+1)) (hfirst : i.val ≠ 0) (hlast : i.val ≠ m)
    (hpos : 0 < adaptiveNumericalLevels m c grid hg target high (adjacentLowIndex i)) :
    adaptiveNumericalLevels m c grid hg target high (adjacentLowIndex i) <
      adaptiveNumericalLevels m c grid hg target high (adjacentHighIndex i) := by
  let level := adaptiveNumericalLevels m c grid hg target high
  let upper := level (adjacentHighIndex i)
  let above := theorem32InnerSourceWeightedRateAbove
    (c (adjacentHighIndex i)) (c (adjacentLowIndex i)) upper target
  let N := literalT32StopDepth grid hg (upper-grid)
  have heq := adaptiveNumericalLevels_returnedLow c grid hg target high i hfirst hlast
  have hp : 0 < (realBisectionRun above N 0 (upper-grid)).2 := by
    simpa [above,N,upper,level,heq] using hpos
  have hu := theorem32_realBisectionRun_initial_upper_pos_of_returned_upper_pos above hp
  have hb := realBisectionRun_upper_le_initial (n := N) above hu.le
  have hlow : level (adjacentLowIndex i) ≤ upper-grid := by
    simpa [above,N,upper,level,heq] using hb
  change level (adjacentLowIndex i) < upper
  linarith

theorem adaptiveNumericalLevels_pos {m : ℕ} (hm : 1 < m) (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0 < grid) (target high : ℝ)
    (hfirst : 0 < adaptiveNumericalLevels m c grid hg target high
      (adjacentHighIndex (firstAdjacentIndex : Fin (m+1))))
    (k : ℕ) (hk0 : 1 ≤ k) (hkm : k ≤ m) :
    0 < adaptiveNumericalLevels m c grid hg target high (⟨k,by omega⟩ : Fin (m+2)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst k; simpa [firstAdjacentIndex,adjacentHighIndex] using hfirst
    · have hp := ih (k-1) (by omega) (by omega) (by omega)
      let i : Fin (m+1) := ⟨k-1,by omega⟩
      have hs := adaptiveNumericalLevels_interior_strict c grid hg target high i
        (by dsimp [i]; omega) (by dsimp [i]; omega) (by simpa [i,adjacentLowIndex] using hp)
      have hk : k-1+1 = k := by omega
      simpa [i,adjacentHighIndex,hk] using hp.trans hs

theorem adaptiveNumericalLevels_feasible {m : ℕ} (hm : 1 < m) (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0 < grid) (target high : ℝ) (hh : high < 1)
    (hfirst : 0 < adaptiveNumericalLevels m c grid hg target high
      (adjacentHighIndex (firstAdjacentIndex : Fin (m+1)))) :
    BinaryEndpointLevelVector (adaptiveNumericalLevels m c grid hg target high) := by
  let level := adaptiveNumericalLevels m c grid hg target high
  refine ⟨by simp [adaptiveNumericalLevels], adaptiveNumericalLevels_last m c grid hg target high, ?_⟩
  intro i
  by_cases hi0 : i.val = 0
  · have heq : i = (firstAdjacentIndex : Fin (m+1)) := Fin.ext hi0
    subst i
    simpa [level,adaptiveNumericalLevels,adjacentLowIndex,firstAdjacentIndex] using hfirst
  · by_cases him : i.val = m
    · have heq : i = (lastAdjacentIndex : Fin (m+1)) := Fin.ext him
      subst i
      rw [adaptiveNumericalLevels_last_low (by omega : 0<m),
        show adjacentHighIndex (lastAdjacentIndex : Fin (m+1)) = lastLevelIndex from rfl,
        adaptiveNumericalLevels_last]
      exact hh
    · exact adaptiveNumericalLevels_interior_strict c grid hg target high i hi0 him
        (by simpa [adjacentLowIndex] using (adaptiveNumericalLevels_pos hm c grid hg target high
          hfirst i.val (by omega) (Nat.le_of_lt_succ i.2)))


/-- Backward shooting domination, independently of the finite depth chosen at each call. -/
theorem adaptiveNumericalLevels_comparison_domination
    {n : ℕ} (hn : 1 < n)
    (optimal sampleRate : Fin (n + 2) → ℝ)
    (hoptimalLevels : BinaryEndpointLevelVector optimal)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize optimal sampleRate)
    (hsample_pos : ∀ idx : Fin (n + 2), 0 < sampleRate idx)
    (hsample_mono :
      ∀ {a b : Fin (n + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b)
    (grid lastLow : ℝ)
    (hgrid_pos : 0 < grid)
    (hlastLow_pos : 0 < lastLow) (hlastLow_lt_one : lastLow < 1)
    (hlastLow_le_one_sub_grid : lastLow ≤ 1 - grid)
    (hoptimal_last_low_le :
      optimal (adjacentLowIndex (lastAdjacentIndex : Fin (n + 1))) ≤
        lastLow)
    (hgrid_fits :
      ∀ i : Fin (n + 1), i.val ≠ 0 → i.val ≠ n →
        optimal (adjacentLowIndex i) + grid ≤
          optimal (adjacentHighIndex i)) :
    let gLast : ℝ :=
      sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (n + 1)))
    let target : ℝ := gLast * (-Real.log lastLow)
    let returned :=
      adaptiveNumericalLevels
        n sampleRate grid hgrid_pos target lastLow
    ∀ i : Fin (n + 1), i.val ≠ 0 → i.val ≠ n →
      optimal (adjacentHighIndex i) ≤ returned (adjacentHighIndex i) ∧
        optimal (adjacentLowIndex i) ≤ returned (adjacentLowIndex i) ∧
        returned (adjacentHighIndex i) ≤ lastLow ∧
        returned (adjacentLowIndex i) ≤ lastLow := by
  let last : Fin (n + 1) := lastAdjacentIndex
  let lastLowIndex : Fin (n + 2) := adjacentLowIndex last
  let first : Fin (n + 1) := firstAdjacentIndex
  let tFirst : ℝ := optimal (adjacentHighIndex first)
  let gLast : ℝ := sampleRate lastLowIndex
  let target : ℝ := gLast * (-Real.log lastLow)
  let returned :=
    adaptiveNumericalLevels
      n sampleRate grid hgrid_pos target lastLow
  have hgLast : 0 < gLast := hsample_pos lastLowIndex
  have htFirst_pos : 0 < tFirst := by
    dsimp [tFirst, first]
    exact
      BinaryEndpointLevelVector_pos_of_not_first
        hoptimalLevels
        (adjacentHighIndex (firstAdjacentIndex : Fin (n + 1)))
        (by simp [adjacentHighIndex, firstAdjacentIndex])
  have hneglog_lastLow_pos : 0 < -Real.log lastLow := by
    exact neg_pos.mpr (Real.log_neg hlastLow_pos hlastLow_lt_one)
  have htarget_pos : 0 < target :=
    mul_pos hgLast hneglog_lastLow_pos
  have hone_sub_grid_pos : 0 < 1 - grid :=
    hlastLow_pos.trans_le hlastLow_le_one_sub_grid
  have hgrid_lt_one : grid < 1 := by linarith
  have hgrid_log_le_target :
      gLast * (-Real.log (1 - grid)) ≤ target := by
    have hlog_le : Real.log lastLow ≤ Real.log (1 - grid) :=
      Real.log_le_log hlastLow_pos hlastLow_le_one_sub_grid
    dsimp [target]
    exact mul_le_mul_of_nonneg_left (by linarith) hgLast.le
  have htarget_le_optimal_rate :
      ∀ i : Fin (n + 1),
        target ≤ binaryEndpointAwareAdjacentRate optimal sampleRate i := by
    have hoptimal_last_low_pos : 0 < optimal lastLowIndex :=
      BinaryEndpointLevelVector_pos_of_not_first
        hoptimalLevels lastLowIndex (by simp [lastLowIndex, last]; omega)
    have hlog_le :
        Real.log (optimal lastLowIndex) ≤ Real.log lastLow :=
      Real.log_le_log hoptimal_last_low_pos
        (by simpa [lastLowIndex, last] using hoptimal_last_low_le)
    have hlast_formula :
        binaryEndpointAwareAdjacentRate optimal sampleRate last =
          gLast * (-Real.log (optimal lastLowIndex)) := by
      simpa [gLast, lastLowIndex] using
        binaryEndpointAwareAdjacentRate_last optimal sampleRate last
          (by simp [last]; omega) (by simp [last])
    intro i
    calc
      target ≤ gLast * (-Real.log (optimal lastLowIndex)) := by
        dsimp [target]
        exact mul_le_mul_of_nonneg_left (by linarith) hgLast.le
      _ = binaryEndpointAwareAdjacentRate optimal sampleRate last :=
        hlast_formula.symm
      _ = binaryEndpointAwareAdjacentRate optimal sampleRate i := heq last i
  have hstep :
      ∀ d : ℕ, 1 ≤ d → d < n →
        let i : Fin (n + 1) := ⟨n - d, by omega⟩
        optimal (adjacentHighIndex i) ≤ returned (adjacentHighIndex i) ∧
          optimal (adjacentLowIndex i) ≤ returned (adjacentLowIndex i) ∧
          returned (adjacentHighIndex i) ≤ lastLow ∧
          returned (adjacentLowIndex i) ≤ lastLow := by
    intro d
    refine Nat.strong_induction_on d ?_
    intro d ih hd_pos hd_lt
    let i : Fin (n + 1) := ⟨n - d, by omega⟩
    have hi_first : i.val ≠ 0 := by
      dsimp [i]
      omega
    have hi_last : i.val ≠ n := by
      dsimp [i]
      omega
    have hhigh_data :
        optimal (adjacentHighIndex i) ≤ returned (adjacentHighIndex i) ∧
          returned (adjacentHighIndex i) ≤ lastLow := by
      by_cases hd_one : d = 1
      · subst d
        have hoptimal_high_eq :
            optimal (adjacentHighIndex i) = optimal lastLowIndex := by
          congr 1
          ext
          simp [i, lastLowIndex, last, adjacentHighIndex]
          omega
        have hreturned_high_eq :
            returned (adjacentHighIndex i) = lastLow := by
          have hidx : adjacentHighIndex i = lastLowIndex := by
            ext
            simp [i, lastLowIndex, last, adjacentHighIndex]
            omega
          rw [hidx]
          simpa [returned, target, gLast, lastLowIndex, last] using
            adaptiveNumericalLevels_last_low (Nat.lt_of_succ_lt hn)
              sampleRate grid hgrid_pos target lastLow
        constructor
        · calc
            optimal (adjacentHighIndex i) = optimal lastLowIndex :=
              hoptimal_high_eq
            _ ≤ lastLow := by
              simpa [lastLowIndex, last] using hoptimal_last_low_le
            _ = returned (adjacentHighIndex i) := hreturned_high_eq.symm
        · exact hreturned_high_eq.le
      · let j : Fin (n + 1) := ⟨n - (d - 1), by omega⟩
        have hd_pred_pos : 1 ≤ d - 1 := by omega
        have hd_pred_lt : d - 1 < n := by omega
        have hprev := ih (d - 1) (by omega) hd_pred_pos hd_pred_lt
        have hoptimal_high_eq_low :
            optimal (adjacentHighIndex i) =
              optimal (adjacentLowIndex j) := by
          congr 1
          ext
          simp [i, j, adjacentHighIndex, adjacentLowIndex]
          omega
        have hreturned_high_eq_low :
            returned (adjacentHighIndex i) =
              returned (adjacentLowIndex j) := by
          congr 1
          ext
          simp [i, j, adjacentHighIndex, adjacentLowIndex]
          omega
        constructor
        · calc
            optimal (adjacentHighIndex i) =
                optimal (adjacentLowIndex j) := hoptimal_high_eq_low
            _ ≤ returned (adjacentLowIndex j) := hprev.2.1
            _ = returned (adjacentHighIndex i) :=
              hreturned_high_eq_low.symm
        · rw [hreturned_high_eq_low]
          exact hprev.2.2.2
    have hhigh_dom := hhigh_data.1
    have hhigh_le_last := hhigh_data.2
    have hoptimal_low_pos : 0 < optimal (adjacentLowIndex i) :=
      BinaryEndpointLevelVector_pos_of_not_first
        hoptimalLevels (adjacentLowIndex i) (by exact hi_first)
    have hfloor_le_optimal_low : tFirst ≤ optimal (adjacentLowIndex i) := by
      apply BinaryEndpointLevelVector_mono hoptimalLevels
      simp [first, adjacentHighIndex, adjacentLowIndex]
      omega
    have hfloor_lt_high : tFirst < returned (adjacentHighIndex i) :=
      hfloor_le_optimal_low.trans_lt
        ((hoptimalLevels.2.2 i).trans_le hhigh_dom)
    have hreturned_high_lt_one : returned (adjacentHighIndex i) < 1 :=
      hhigh_le_last.trans_lt hlastLow_lt_one
    have hfloor_le_grid_upper :
        tFirst ≤ returned (adjacentHighIndex i) - grid := by
      have hopt_low_le_grid_upper :
          optimal (adjacentLowIndex i) ≤
            returned (adjacentHighIndex i) - grid := by
        linarith [hgrid_fits i hi_first hi_last, hhigh_dom]
      exact hfloor_le_optimal_low.trans hopt_low_le_grid_upper
    have hgrid_upper_pos :
        0 < returned (adjacentHighIndex i) - grid :=
      htFirst_pos.trans_le hfloor_le_grid_upper
    have htarget_le_comparison_rate :
        target ≤
          weightedBernoulliClosedThresholdRate
            (sampleRate (adjacentHighIndex i))
            (sampleRate (adjacentLowIndex i))
            (returned (adjacentHighIndex i))
            (optimal (adjacentLowIndex i)) := by
      have hoptimal_interior :
          binaryEndpointAwareAdjacentRate optimal sampleRate i =
            weightedBernoulliClosedThresholdRate
              (sampleRate (adjacentHighIndex i))
              (sampleRate (adjacentLowIndex i))
              (optimal (adjacentHighIndex i))
              (optimal (adjacentLowIndex i)) :=
        binaryEndpointAwareAdjacentRate_interior
          optimal sampleRate i hi_first hi_last
      have hexpand :
          weightedBernoulliClosedThresholdRate
              (sampleRate (adjacentHighIndex i))
              (sampleRate (adjacentLowIndex i))
              (optimal (adjacentHighIndex i))
              (optimal (adjacentLowIndex i)) ≤
            weightedBernoulliClosedThresholdRate
              (sampleRate (adjacentHighIndex i))
              (sampleRate (adjacentLowIndex i))
              (returned (adjacentHighIndex i))
              (optimal (adjacentLowIndex i)) := by
        exact
          weightedBernoulliClosedThresholdRate_le_of_shrink
            (hsample_pos (adjacentHighIndex i)).le
            (hsample_pos (adjacentLowIndex i)).le
            (add_pos (hsample_pos (adjacentHighIndex i))
              (hsample_pos (adjacentLowIndex i)))
            hoptimal_low_pos le_rfl
            (hoptimalLevels.2.2 i).le hhigh_dom hreturned_high_lt_one
      calc
        target ≤ binaryEndpointAwareAdjacentRate optimal sampleRate i :=
          htarget_le_optimal_rate i
        _ =
            weightedBernoulliClosedThresholdRate
              (sampleRate (adjacentHighIndex i))
              (sampleRate (adjacentLowIndex i))
              (optimal (adjacentHighIndex i))
              (optimal (adjacentLowIndex i)) := hoptimal_interior
        _ ≤
            weightedBernoulliClosedThresholdRate
              (sampleRate (adjacentHighIndex i))
              (sampleRate (adjacentLowIndex i))
              (returned (adjacentHighIndex i))
              (optimal (adjacentLowIndex i)) := hexpand
    have hsample_high_le_last :
        sampleRate (adjacentHighIndex i) ≤ gLast := by
      dsimp [gLast, lastLowIndex, last]
      apply hsample_mono
      simp [adjacentHighIndex]
      omega
    have hsample_low_le_last :
        sampleRate (adjacentLowIndex i) ≤ gLast := by
      dsimp [gLast, lastLowIndex, last]
      apply hsample_mono
      simp [adjacentLowIndex]
      omega
    have hgrid_upper_rate_le_target :
        weightedBernoulliClosedThresholdRate
            (sampleRate (adjacentHighIndex i))
            (sampleRate (adjacentLowIndex i))
            (returned (adjacentHighIndex i))
            (returned (adjacentHighIndex i) - grid) ≤
          target := by
      exact
        (theorem32_weighted_grid_interval_rate_le_last_neg_log_one_sub
          (hsample_pos (adjacentHighIndex i))
          (hsample_pos (adjacentLowIndex i)) hgLast
          hsample_high_le_last hsample_low_le_last hgrid_pos.le hgrid_lt_one
          hgrid_upper_pos hreturned_high_lt_one).trans hgrid_log_le_target
    have hlow_dom :
        optimal (adjacentLowIndex i) ≤ returned (adjacentLowIndex i) := by
      have hrun_dom :=
        theorem32InnerSourceWeightedRateRun_comparison_le_returned_upper
          (innerSteps := (literalT32StopDepth grid hgrid_pos (returned (adjacentHighIndex i) - grid)))
          (hsample_pos (adjacentHighIndex i))
          (hsample_pos (adjacentLowIndex i))
          htFirst_pos hfloor_lt_high hreturned_high_lt_one htarget_pos
          hfloor_le_optimal_low
          ((hoptimalLevels.2.2 i).le.trans hhigh_dom)
          htarget_le_comparison_rate hfloor_le_grid_upper
          (by linarith [hgrid_pos]) hgrid_upper_rate_le_target
      have hreturnedLow :=
        adaptiveNumericalLevels_returnedLow
          sampleRate grid hgrid_pos target lastLow i hi_first hi_last
      simpa [returned, target, gLast] using hrun_dom.trans_eq hreturnedLow
    have hlow_le_last : returned (adjacentLowIndex i) ≤ lastLow := by
      have hrun_upper :
          (AppliedModelingLib.Optimization.realBisectionRun
            (theorem32InnerSourceWeightedRateAbove
              (sampleRate (adjacentHighIndex i))
              (sampleRate (adjacentLowIndex i))
              (returned (adjacentHighIndex i)) target)
            (literalT32StopDepth grid hgrid_pos (returned (adjacentHighIndex i) - grid)) 0 (returned (adjacentHighIndex i) - grid)).2 ≤
            returned (adjacentHighIndex i) - grid :=
        AppliedModelingLib.Optimization.realBisectionRun_upper_le_initial
          (theorem32InnerSourceWeightedRateAbove
            (sampleRate (adjacentHighIndex i))
            (sampleRate (adjacentLowIndex i))
            (returned (adjacentHighIndex i)) target)
          hgrid_upper_pos.le
      have hreturnedLow :=
        adaptiveNumericalLevels_returnedLow
          sampleRate grid hgrid_pos target lastLow i hi_first hi_last
      rw [hreturnedLow] at hrun_upper
      linarith
    exact ⟨hhigh_dom, hlow_dom, hhigh_le_last, hlow_le_last⟩
  dsimp
  intro i hi_first hi_last
  have hd_pos : 1 ≤ n - i.val := by omega
  have hd_lt : n - i.val < n := by
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi_first
    omega
  have hi_eq : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := by
    have hval : n - (n - i.val) = i.val := by omega
    ext
    exact hval
  have h := hstep (n - i.val) hd_pos hd_lt
  simpa [returned, target, gLast, hi_eq] using h


theorem adaptiveNumericalLevels_last_rate {m : ℕ} (hm : 0 < m) (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0 < grid) (target high : ℝ) :
    binaryEndpointAwareAdjacentRate (adaptiveNumericalLevels m c grid hg target high) c
      (lastAdjacentIndex : Fin (m+1)) =
        c (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) * (-Real.log high) := by
  rw [binaryEndpointAwareAdjacentRate_last _ _ _ (by simp; omega) (by simp),
    adaptiveNumericalLevels_last_low hm]

theorem adaptiveNumericalLevels_above_of_right
    {n : ℕ} (hn : 1 < n)
    (optimal sampleRate : Fin (n + 2) → ℝ)
    (hoptimalLevels : BinaryEndpointLevelVector optimal)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize optimal sampleRate)
    (hsample_pos : ∀ idx : Fin (n + 2), 0 < sampleRate idx)
    (hsample_mono :
      ∀ {a b : Fin (n + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b)
    (grid lastLow : ℝ)
    (hgrid_pos : 0 < grid)
    (hlastLow_pos : 0 < lastLow) (hlastLow_lt_one : lastLow < 1)
    (hlastLow_le_one_sub_grid : lastLow ≤ 1 - grid)
    (hoptimal_last_low_le :
      optimal (adjacentLowIndex (lastAdjacentIndex : Fin (n + 1))) ≤
        lastLow)
    (hgrid_fits :
      ∀ i : Fin (n + 1), i.val ≠ 0 → i.val ≠ n →
        optimal (adjacentLowIndex i) + grid ≤
          optimal (adjacentHighIndex i)) :
    let gLast : ℝ :=
      sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (n + 1)))
    let target : ℝ := gLast * (-Real.log lastLow)
    let returned :=
      adaptiveNumericalLevels
        n sampleRate grid hgrid_pos target lastLow
    binaryEndpointAwareAdjacentRate returned sampleRate
        (lastAdjacentIndex : Fin (n + 1)) ≤
      binaryEndpointAwareAdjacentRate returned sampleRate
        (firstAdjacentIndex : Fin (n + 1)) := by
  let last : Fin (n + 1) := lastAdjacentIndex
  let first : Fin (n + 1) := firstAdjacentIndex
  let iOne : Fin (n + 1) := ⟨1, by omega⟩
  let lastLowIndex : Fin (n + 2) := adjacentLowIndex last
  let gLast : ℝ := sampleRate lastLowIndex
  let target : ℝ := gLast * (-Real.log lastLow)
  let returned :=
    adaptiveNumericalLevels
      n sampleRate grid hgrid_pos target lastLow
  have hiOne_first : iOne.val ≠ 0 := by simp [iOne]
  have hiOne_last : iOne.val ≠ n := by
    simp [iOne]
    omega
  have hdom :=
    adaptiveNumericalLevels_comparison_domination
      (n := n)  hn optimal sampleRate
      hoptimalLevels heq hsample_pos hsample_mono grid lastLow hgrid_pos
      hlastLow_pos hlastLow_lt_one hlastLow_le_one_sub_grid
      hoptimal_last_low_le hgrid_fits iOne hiOne_first hiOne_last
  have hfirst_dom :
      optimal (adjacentHighIndex first) ≤
        returned (adjacentHighIndex first) := by
    have hidx : adjacentLowIndex iOne = adjacentHighIndex first := by
      ext
      simp [iOne, first, adjacentLowIndex,
        adjacentHighIndex]
    simpa [returned, target, gLast, lastLowIndex, last, hidx] using hdom.2.1
  have hreturned_first_le_lastLow :
      returned (adjacentHighIndex first) ≤ lastLow := by
    have hidx : adjacentLowIndex iOne = adjacentHighIndex first := by
      ext
      simp [iOne, first, adjacentLowIndex,
        adjacentHighIndex]
    simpa [returned, target, gLast, lastLowIndex, last, hidx] using
      hdom.2.2.2
  have hoptimal_first_lt_one : optimal (adjacentHighIndex first) < 1 := by
    exact
      BinaryEndpointLevelVector_lt_one_of_not_last
        hoptimalLevels (adjacentHighIndex first) (by
          simp [first, adjacentHighIndex]
          omega)
  have hreturned_first_lt_one : returned (adjacentHighIndex first) < 1 :=
    hreturned_first_le_lastLow.trans_lt hlastLow_lt_one
  have hfirst_log :
      -Real.log (1 - optimal (adjacentHighIndex first)) ≤
        -Real.log (1 - returned (adjacentHighIndex first)) := by
    have hlog :
        Real.log (1 - returned (adjacentHighIndex first)) ≤
          Real.log (1 - optimal (adjacentHighIndex first)) :=
      Real.log_le_log (sub_pos.mpr hreturned_first_lt_one) (by linarith)
    linarith
  have hfirst_rate_ge :
      binaryEndpointAwareAdjacentRate optimal sampleRate first ≤
        binaryEndpointAwareAdjacentRate returned sampleRate first := by
    rw [binaryEndpointAwareAdjacentRate_first optimal sampleRate first
        (by simp [first]),
      binaryEndpointAwareAdjacentRate_first returned sampleRate first
        (by simp [first])]
    exact
      mul_le_mul_of_nonneg_left hfirst_log
        (hsample_pos (adjacentHighIndex first)).le
  have hoptimal_last_low_pos : 0 < optimal lastLowIndex :=
    BinaryEndpointLevelVector_pos_of_not_first
      hoptimalLevels lastLowIndex (by simp [lastLowIndex, last]; omega)
  have hlast_log :
      -Real.log lastLow ≤ -Real.log (optimal lastLowIndex) := by
    have hlog : Real.log (optimal lastLowIndex) ≤ Real.log lastLow :=
      Real.log_le_log hoptimal_last_low_pos
        (by simpa [lastLowIndex, last] using hoptimal_last_low_le)
    linarith
  have hreturned_last_formula :
      binaryEndpointAwareAdjacentRate returned sampleRate last =
        gLast * (-Real.log lastLow) := by
    simpa [returned, target, gLast, lastLowIndex, last] using
      adaptiveNumericalLevels_last_rate
        (m := n)  (Nat.lt_of_succ_lt hn)
        sampleRate grid hgrid_pos target lastLow
  have hoptimal_last_formula :
      binaryEndpointAwareAdjacentRate optimal sampleRate last =
        gLast * (-Real.log (optimal lastLowIndex)) := by
    simpa [gLast, lastLowIndex] using
      binaryEndpointAwareAdjacentRate_last optimal sampleRate last
        (by simp [last]; omega) (by simp [last])
  have hlast_rate_le :
      binaryEndpointAwareAdjacentRate returned sampleRate last ≤
        binaryEndpointAwareAdjacentRate optimal sampleRate last := by
    rw [hreturned_last_formula, hoptimal_last_formula]
    exact mul_le_mul_of_nonneg_left hlast_log
      (hsample_pos lastLowIndex).le
  calc
    binaryEndpointAwareAdjacentRate returned sampleRate last
        ≤ binaryEndpointAwareAdjacentRate optimal sampleRate last :=
      hlast_rate_le
    _ = binaryEndpointAwareAdjacentRate optimal sampleRate first :=
      heq last first
    _ ≤ binaryEndpointAwareAdjacentRate returned sampleRate first :=
      hfirst_rate_ge

/--
The literal weighted outer classifier's false branch is sound on its source
search interval: a strict `ratefirst < ratelast` test can occur only at or to
the left of the equalized optimal final-low endpoint.
-/
theorem adaptiveNumericalLevels_outer_false_sound
    {n : ℕ} (hn : 1 < n)
    (optimal sampleRate : Fin (n + 2) → ℝ)
    (hoptimalLevels : BinaryEndpointLevelVector optimal)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize optimal sampleRate)
    (hsample_pos : ∀ idx : Fin (n + 2), 0 < sampleRate idx)
    (hsample_mono :
      ∀ {a b : Fin (n + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b)
    (grid : ℝ) (hgrid_pos : 0 < grid)
    (hgrid_fits :
      ∀ i : Fin (n + 1), i.val ≠ 0 → i.val ≠ n →
        optimal (adjacentLowIndex i) + grid ≤
          optimal (adjacentHighIndex i)) :
    let gLast : ℝ :=
      sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (n + 1)))
    let candidate : ℝ → Fin (n + 2) → ℝ := fun x =>
      adaptiveNumericalLevels
        n sampleRate grid hgrid_pos (gLast * (-Real.log x)) x
    ∀ x, 0 < x → x ≤ 1 - grid →
      theorem32OuterSourceWeightedRateAbove (candidate x) sampleRate = false →
        x ≤ optimal
          (adjacentLowIndex (lastAdjacentIndex : Fin (n + 1))) := by
  let gLast : ℝ :=
    sampleRate (adjacentLowIndex (lastAdjacentIndex : Fin (n + 1)))
  let candidate : ℝ → Fin (n + 2) → ℝ := fun x =>
    adaptiveNumericalLevels
      n sampleRate grid hgrid_pos (gLast * (-Real.log x)) x
  dsimp
  intro x hx_pos hx_le_upper hfalse
  by_contra hnot
  have hoptimal_last_le :
      optimal (adjacentLowIndex (lastAdjacentIndex : Fin (n + 1))) ≤ x :=
    le_of_not_ge hnot
  have hx_lt_one : x < 1 := by linarith [hgrid_pos]
  have hlast_le_first :
      binaryEndpointAwareAdjacentRate (candidate x) sampleRate
          (lastAdjacentIndex : Fin (n + 1)) ≤
        binaryEndpointAwareAdjacentRate (candidate x) sampleRate
          (firstAdjacentIndex : Fin (n + 1)) := by
    simpa [candidate, gLast] using
      adaptiveNumericalLevels_above_of_right
        (n := n)  hn optimal sampleRate
        hoptimalLevels heq hsample_pos hsample_mono grid x hgrid_pos
        hx_pos hx_lt_one hx_le_upper hoptimal_last_le hgrid_fits
  have hfirst_lt_last :
      binaryEndpointAwareAdjacentRate (candidate x) sampleRate
          (firstAdjacentIndex : Fin (n + 1)) <
        binaryEndpointAwareAdjacentRate (candidate x) sampleRate
          (lastAdjacentIndex : Fin (n + 1)) :=
    (theorem32OuterSourceWeightedRateAbove_eq_false_iff
      (candidate x) sampleRate).mp hfalse
  exact (not_lt_of_ge hlast_le_first) hfirst_lt_last

theorem adaptiveNumericalCandidate_eq_levels (m : ℕ)
    (c : Fin (m+2) → ℝ) (grid : ℝ) (hg : 0 < grid) (high : ℝ) :
    literalT32Candidate m c grid hg high = adaptiveNumericalLevels m c grid hg
      (c (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) * (-Real.log high)) high := by
  rfl

theorem adaptiveNumericalOutput_eq_candidate {m : ℕ} (hm : 0 < m)
    (c : Fin (m+2) → ℝ) (grid : ℝ) (hg : 0 < grid) :
    literalT32Output m c grid hg = literalT32Candidate m c grid hg
      (literalT32ReturnedHigh m c grid hg) := by
  rw [literalT32Output,if_neg (Nat.ne_of_gt hm)]

theorem adaptiveNumericalOutput_eq_levels {m : ℕ} (hm : 0 < m)
    (c : Fin (m+2) → ℝ) (grid : ℝ) (hg : 0 < grid) :
    literalT32Output m c grid hg = adaptiveNumericalLevels m c grid hg
      (c (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) *
        (-Real.log (literalT32ReturnedHigh m c grid hg))) (literalT32ReturnedHigh m c grid hg) := by
  rw [adaptiveNumericalOutput_eq_candidate hm,adaptiveNumericalCandidate_eq_levels]

/-- The actual first-exit outer bracket retains a true upper endpoint and
lies within one grid width of the equalized optimal penultimate level. -/
theorem adaptiveNumerical_outer {m : ℕ} (hm : 1 < m)
    (optimal c : Fin (m+2) → ℝ) (ho : BinaryEndpointLevelVector optimal)
    (he : BinaryEndpointAwareAdjacentRatesEqualize optimal c) (hc : ∀ i, 0 < c i)
    (hmono : ∀ {i j : Fin (m+2)}, i.val ≤ j.val → c i ≤ c j)
    (grid : ℝ) (hg : 0 < grid)
    (hupper : optimal (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) ≤ 1-grid)
    (hfits : ∀ i : Fin (m+1), i.val ≠ 0 → i.val ≠ m →
      optimal (adjacentLowIndex i)+grid ≤ optimal (adjacentHighIndex i)) :
    let q := literalT32ReturnedHigh m c grid hg
    0 < q ∧ q < 1 ∧ q ≤ 1-grid ∧
      q ≤ optimal (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))+grid ∧
      binaryEndpointAwareAdjacentRate (literalT32Candidate m c grid hg q) c lastAdjacentIndex ≤
        binaryEndpointAwareAdjacentRate (literalT32Candidate m c grid hg q) c firstAdjacentIndex := by
  let lower : ℝ := 1-1/((m+1:ℕ):ℝ)
  let upper : ℝ := 1-grid
  let goal := optimal (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))
  let above := literalT32OuterAbove m c grid hg
  let N := literalT32OuterDepth m grid hg
  have hlo : 0 < lower := one_sub_inv_adjacent_count_pos (by omega : 0<m)
  have hlot : lower ≤ goal :=
    BinaryEndpointLevelVector_monotone_equalized_last_low_ge_one_sub_inv (by omega) ho he hc hmono
  have hlu : lower ≤ upper := hlot.trans hupper
  have hu0 : 0 < upper := hlo.trans_le hlu
  have hu1 : upper < 1 := by dsimp [upper]; linarith
  have hfalse : ∀ x, lower ≤ x → x ≤ upper → above x = false → x ≤ goal := by
    intro x hlx hxu hx
    simpa [above,goal,literalT32OuterAbove,literalT32Candidate,adaptiveNumericalLevels] using
      (adaptiveNumericalLevels_outer_false_sound hm optimal c ho he hc hmono grid hg hfits
        x (hlo.trans_le hlx) hxu hx)
  have hwidth : (upper-lower)/(2:ℝ)^N ≤ grid := by
    have h := (literalT32_first_width_exit grid hg above lower upper hlu).1
    rw [realBisectionRun_width_eq above hlu] at h
    change (upper-lower)/(2:ℝ)^N ≤ grid/2 at h
    linarith
  have hqtarget := theorem32_realBisectionRun_upper_le_target_add_delta_of_false_sound_on_Icc
    above hlu hlot hfalse hwidth
  have hupTrue : above upper = true := by
    change theorem32OuterSourceWeightedRateAbove (literalT32Candidate m c grid hg upper) c = true
    apply (theorem32OuterSourceWeightedRateAbove_eq_true_iff _ _).2
    rw [adaptiveNumericalCandidate_eq_levels]
    exact adaptiveNumericalLevels_above_of_right hm optimal c ho he hc hmono grid upper hg
      hu0 hu1 le_rfl hupper hfits
  have hqTrue := theorem32_realBisectionRun_upper_true_of_upper_true (n := N) (lower := lower) above hupTrue
  have hqLow := (theorem32_realBisectionRun_initial_lower_le_lower (n := N) above hlu).trans
    (realBisectionRun_lower_le_upper (n := N) above hlu)
  have hqHigh := realBisectionRun_upper_le_initial (n := N) above hlu
  refine ⟨hlo.trans_le hqLow,hqHigh.trans_lt hu1,hqHigh,hqtarget,?_⟩
  exact (theorem32OuterSourceWeightedRateAbove_eq_true_iff _ _).mp hqTrue

/-- Returned feasibility follows from the actual final branch and backward
recursion, independently of a supplied root or returned-vector certificate. -/
theorem adaptiveNumericalOutput_feasible {m : ℕ} (hm : 1 < m)
    (optimal c : Fin (m+2) → ℝ) (ho : BinaryEndpointLevelVector optimal)
    (he : BinaryEndpointAwareAdjacentRatesEqualize optimal c) (hc : ∀ i, 0 < c i)
    (hmono : ∀ {i j : Fin (m+2)}, i.val ≤ j.val → c i ≤ c j)
    (grid : ℝ) (hg : 0 < grid)
    (hupper : optimal (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) ≤ 1-grid)
    (hfits : ∀ i : Fin (m+1), i.val ≠ 0 → i.val ≠ m →
      optimal (adjacentLowIndex i)+grid ≤ optimal (adjacentHighIndex i)) :
    BinaryEndpointLevelVector (literalT32Output m c grid hg) := by
  let q := literalT32ReturnedHigh m c grid hg
  let target := c (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) * (-Real.log q)
  let level := adaptiveNumericalLevels m c grid hg target q
  have hq := adaptiveNumerical_outer hm optimal c ho he hc hmono grid hg hupper hfits
  have hle : level (adjacentHighIndex (firstAdjacentIndex : Fin (m+1))) ≤ q :=
    adaptiveNumericalLevels_le_high c grid hg target hq.1.le _ (by simp [adjacentHighIndex])
      (by simp [adjacentHighIndex]; omega)
  have hf1 : level (adjacentHighIndex (firstAdjacentIndex : Fin (m+1))) < 1 := hle.trans_lt hq.2.1
  have ht : 0 < target := mul_pos (hc _)
    (neg_pos.mpr (Real.log_neg hq.1 hq.2.1))
  have hlast : binaryEndpointAwareAdjacentRate level c lastAdjacentIndex = target :=
    adaptiveNumericalLevels_last_rate (by omega) c grid hg target q
  have hbranch : binaryEndpointAwareAdjacentRate level c lastAdjacentIndex ≤
      binaryEndpointAwareAdjacentRate level c firstAdjacentIndex := hq.2.2.2.2
  have hfpos : 0 < level (adjacentHighIndex (firstAdjacentIndex : Fin (m+1))) := by
    by_contra hn
    have harg : 1 ≤ 1-level (adjacentHighIndex (firstAdjacentIndex : Fin (m+1))) := by linarith
    have hlog := Real.log_nonneg harg
    have hfirst := binaryEndpointAwareAdjacentRate_first level c (firstAdjacentIndex : Fin (m+1)) (by rfl)
    have hfirst_nonpos : binaryEndpointAwareAdjacentRate level c firstAdjacentIndex ≤ 0 := by
      rw [hfirst]
      exact mul_nonpos_of_nonneg_of_nonpos (hc _).le (by linarith)
    linarith
  rw [adaptiveNumericalOutput_eq_levels (by omega : 0<m)]
  exact adaptiveNumericalLevels_feasible hm c grid hg target q hq.2.1 hfpos

/-- The final true branch forces the first returned level to dominate the
first equalized level, on either side of the optimal penultimate level. -/
theorem adaptiveNumericalOutput_first_ge {m : ℕ} (hm : 1 < m)
    (optimal c : Fin (m+2) → ℝ) (ho : BinaryEndpointLevelVector optimal)
    (he : BinaryEndpointAwareAdjacentRatesEqualize optimal c) (hc : ∀ i, 0 < c i)
    (hmono : ∀ {i j : Fin (m+2)}, i.val ≤ j.val → c i ≤ c j)
    (grid : ℝ) (hg : 0 < grid)
    (hupper : optimal (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) ≤ 1-grid)
    (hfits : ∀ i : Fin (m+1), i.val ≠ 0 → i.val ≠ m →
      optimal (adjacentLowIndex i)+grid ≤ optimal (adjacentHighIndex i)) :
    optimal (adjacentHighIndex (firstAdjacentIndex : Fin (m+1))) ≤
      literalT32Output m c grid hg (adjacentHighIndex firstAdjacentIndex) := by
  let returned := literalT32Output m c grid hg
  let last : Fin (m+1) := lastAdjacentIndex
  let first : Fin (m+1) := firstAdjacentIndex
  let q := literalT32ReturnedHigh m c grid hg
  have hq := adaptiveNumerical_outer hm optimal c ho he hc hmono grid hg hupper hfits
  have hr := adaptiveNumericalOutput_feasible hm optimal c ho he hc hmono grid hg hupper hfits
  have hbranch : binaryEndpointAwareAdjacentRate returned c last ≤
      binaryEndpointAwareAdjacentRate returned c first := by
    rw [show returned = literalT32Candidate m c grid hg q from
      adaptiveNumericalOutput_eq_candidate (by omega) c grid hg]
    exact hq.2.2.2.2
  have hlast : returned (adjacentLowIndex last) = q := by
    change literalT32Output m c grid hg (adjacentLowIndex last) = q
    rw [adaptiveNumericalOutput_eq_levels (by omega)]
    exact adaptiveNumericalLevels_last_low (by omega) c grid hg _ q
  by_cases hright : optimal (adjacentLowIndex last) ≤ q
  · let i : Fin (m+1) := ⟨1,by omega⟩
    have hd := adaptiveNumericalLevels_comparison_domination hm optimal c ho he hc hmono grid q hg
      hq.1 hq.2.1 hq.2.2.1 hright hfits i (by simp [i]) (by simp [i]; omega)
    have hi : adjacentLowIndex i = adjacentHighIndex first := by ext; simp [i,first,adjacentHighIndex,adjacentLowIndex]
    rw [show literalT32Output m c grid hg = adaptiveNumericalLevels m c grid hg
      (c (adjacentLowIndex last) * (-Real.log q)) q from adaptiveNumericalOutput_eq_levels (by omega) c grid hg]
    simpa [hi] using hd.2.1
  · have hlt : returned (adjacentLowIndex last) < optimal (adjacentLowIndex last) := by rw [hlast]; exact lt_of_not_ge hright
    have hlrate := binaryEndpointAwareAdjacentRate_last_lt_of_low_lt (by omega : 0<m)
      c returned optimal hr ho (hc (adjacentLowIndex last)) hlt
    have hfrate : binaryEndpointAwareAdjacentRate optimal c first <
        binaryEndpointAwareAdjacentRate returned c first :=
      (he first last).trans_lt (hlrate.trans_le hbranch)
    exact (binaryEndpointAwareAdjacentRate_first_improvement_forces_high_increase
      (by omega : 0<m) c optimal returned ho hr (hc (adjacentHighIndex first)) rfl hfrate).le


theorem adaptiveNumericalOutput_last_low {m : ℕ} (hm : 0<m)
    (c : Fin (m+2) → ℝ) (grid : ℝ) (hg : 0<grid) :
    literalT32Output m c grid hg (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) =
      literalT32ReturnedHigh m c grid hg := by
  rw [adaptiveNumericalOutput_eq_levels hm]
  exact adaptiveNumericalLevels_last_low hm c grid hg _ _

theorem adaptiveNumericalOutput_last_rate {m : ℕ} (hm : 0<m)
    (c : Fin (m+2) → ℝ) (grid : ℝ) (hg : 0<grid) :
    let returned := literalT32Output m c grid hg
    let last : Fin (m+1) := lastAdjacentIndex
    binaryEndpointAwareAdjacentRate returned c last =
      c (adjacentLowIndex last) * (-Real.log (returned (adjacentLowIndex last))) := by
  exact binaryEndpointAwareAdjacentRate_last _ _ _ (by simp; omega) (by simp)

theorem adaptiveNumericalOutput_eq_backward_levels {m : ℕ} (hm : 0<m)
    (c : Fin (m+2) → ℝ) (grid : ℝ) (hg : 0<grid) :
    let returned := literalT32Output m c grid hg
    let last : Fin (m+1) := lastAdjacentIndex
    let high := returned (adjacentLowIndex last)
    returned = adaptiveNumericalLevels m c grid hg
      (c (adjacentLowIndex last) * (-Real.log high)) high := by
  dsimp only
  rw [adaptiveNumericalOutput_last_low hm]
  exact adaptiveNumericalOutput_eq_levels hm c grid hg

theorem adaptiveNumericalOutput_inner_rate_ge_last_sub_log
    {m : ℕ} (hm : 1 < m)
    (optimal sampleRate : Fin (m + 2) → ℝ)
    (hoptimalLevels : BinaryEndpointLevelVector optimal)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize optimal sampleRate)
    (hsample_pos : ∀ idx : Fin (m + 2), 0 < sampleRate idx)
    (hsample_mono :
      ∀ {a b : Fin (m + 2)}, a.val ≤ b.val → sampleRate a ≤ sampleRate b)
    (grid : ℝ) (hgrid_pos : 0 < grid)
    (hgrid_lt_tFirst :
      grid < optimal
        (adjacentHighIndex (firstAdjacentIndex : Fin (m + 1))))
    (hoptimal_last_low_le_upper :
      optimal (adjacentLowIndex (lastAdjacentIndex : Fin (m + 1))) ≤
        1 - grid)
    (hgrid_fits :
      ∀ i : Fin (m + 1), i.val ≠ 0 → i.val ≠ m →
        optimal (adjacentLowIndex i) + grid ≤
          optimal (adjacentHighIndex i))
    :
    let returned :=
      literalT32Output
        m sampleRate grid hgrid_pos
    let last : Fin (m + 1) := lastAdjacentIndex
    let first : Fin (m + 1) := firstAdjacentIndex
    let gLast : ℝ := sampleRate (adjacentLowIndex last)
    let tFirst : ℝ := optimal (adjacentHighIndex first)
    ∀ i : Fin (m + 1),
      binaryEndpointAwareAdjacentRate returned sampleRate last -
          gLast * Real.log (tFirst / (tFirst - grid)) ≤
        binaryEndpointAwareAdjacentRate returned sampleRate i := by
  let returned :=
    literalT32Output
      m sampleRate grid hgrid_pos
  let last : Fin (m + 1) := lastAdjacentIndex
  let first : Fin (m + 1) := firstAdjacentIndex
  let gLast : ℝ := sampleRate (adjacentLowIndex last)
  let tFirst : ℝ := optimal (adjacentHighIndex first)
  let lastLow : ℝ := returned (adjacentLowIndex last)
  let target : ℝ := gLast * (-Real.log lastLow)
  have hm_pos : 0 < m := Nat.lt_of_succ_lt hm
  have hreturnedLevels : BinaryEndpointLevelVector returned := by
    simpa [returned] using
      adaptiveNumericalOutput_feasible
        (m := m)
        hm optimal sampleRate hoptimalLevels heq hsample_pos hsample_mono
        grid hgrid_pos hoptimal_last_low_le_upper hgrid_fits
  have hreturned_eq :
      returned =
        adaptiveNumericalLevels
          m sampleRate grid hgrid_pos target lastLow := by
    simpa [returned, last, gLast, lastLow, target] using
      adaptiveNumericalOutput_eq_backward_levels
        (m := m)
        hm_pos sampleRate grid hgrid_pos
  have htFirst_pos : 0 < tFirst := by
    exact
      BinaryEndpointLevelVector_pos_of_not_first
        hoptimalLevels (adjacentHighIndex first)
        (by simp [first, adjacentHighIndex])
  have hbase_pos : 0 < tFirst - grid := by
    simpa [tFirst, first] using sub_pos.mpr hgrid_lt_tFirst
  have hfirst_dom :
      tFirst ≤ returned (adjacentHighIndex first) := by
    simpa [returned, tFirst, first] using
      adaptiveNumericalOutput_first_ge
        (m := m)
        hm optimal sampleRate hoptimalLevels heq hsample_pos hsample_mono
        grid hgrid_pos hoptimal_last_low_le_upper hgrid_fits
  have hlast_rate :
      binaryEndpointAwareAdjacentRate returned sampleRate last = target := by
    simpa [returned, last, gLast, lastLow, target] using
      adaptiveNumericalOutput_last_rate
        (m := m)
        hm_pos sampleRate grid hgrid_pos
  have hlast_le_first :
      binaryEndpointAwareAdjacentRate returned sampleRate last ≤
        binaryEndpointAwareAdjacentRate returned sampleRate first := by
    rw [show returned = literalT32Candidate m sampleRate grid hgrid_pos
      (literalT32ReturnedHigh m sampleRate grid hgrid_pos) from
        adaptiveNumericalOutput_eq_candidate hm_pos sampleRate grid hgrid_pos]
    exact (adaptiveNumerical_outer hm optimal sampleRate hoptimalLevels heq hsample_pos
      hsample_mono grid hgrid_pos hoptimal_last_low_le_upper hgrid_fits).2.2.2.2
  have hcommon_ratio_ge_one : 1 ≤ tFirst / (tFirst - grid) := by
    rw [le_div_iff₀ hbase_pos]
    linarith
  have hcommon_log_nonneg :
      0 ≤ Real.log (tFirst / (tFirst - grid)) :=
    Real.log_nonneg hcommon_ratio_ge_one
  change ∀ i : Fin (m + 1),
    binaryEndpointAwareAdjacentRate returned sampleRate last -
        gLast * Real.log (tFirst / (tFirst - grid)) ≤
      binaryEndpointAwareAdjacentRate returned sampleRate i
  intro i
  by_cases hi_first : i.val = 0
  · have hi : i = first := by
      ext
      simpa [first, firstAdjacentIndex] using hi_first
    subst i
    have hpenalty_nonneg :
        0 ≤ gLast * Real.log (tFirst / (tFirst - grid)) :=
      mul_nonneg (hsample_pos (adjacentLowIndex last)).le
        hcommon_log_nonneg
    exact (sub_le_self _ hpenalty_nonneg).trans hlast_le_first
  · by_cases hi_last : i.val = m
    · have hi : i = last := by
        ext
        simpa [last, lastAdjacentIndex] using hi_last
      subst i
      exact sub_le_self _
        (mul_nonneg (hsample_pos (adjacentLowIndex last)).le
          hcommon_log_nonneg)
    · let high : ℝ := returned (adjacentHighIndex i)
      let low : ℝ := returned (adjacentLowIndex i)
      let above :=
        theorem32InnerSourceWeightedRateAbove
          (sampleRate (adjacentHighIndex i))
          (sampleRate (adjacentLowIndex i)) high target
      let run :=
        AppliedModelingLib.Optimization.realBisectionRun
          above (literalT32StopDepth grid hgrid_pos (high-grid)) 0 (high - grid)
      let runLower : ℝ := run.1
      have hfirst_to_low : returned (adjacentHighIndex first) ≤ low := by
        dsimp [low]
        apply BinaryEndpointLevelVector_mono hreturnedLevels
        simp [first, adjacentHighIndex, adjacentLowIndex]
        omega
      have htFirst_le_low : tFirst ≤ low :=
        hfirst_dom.trans hfirst_to_low
      have hlow_lt_high : low < high := by
        simpa [low, high] using hreturnedLevels.2.2 i
      have hhigh_pos : 0 < high :=
        htFirst_pos.trans_le (htFirst_le_low.trans hlow_lt_high.le)
      have hhigh_lt_one : high < 1 := by
        dsimp [high]
        exact
          BinaryEndpointLevelVector_lt_one_of_not_last
            hreturnedLevels (adjacentHighIndex i)
            (by simp [adjacentHighIndex]; omega)
      have hgrid_upper_nonneg : 0 ≤ high - grid := by
        have : grid < high := hgrid_lt_tFirst.trans_le
          (htFirst_le_low.trans hlow_lt_high.le)
        linarith
      have hreturnedLow : run.2 = low := by
        simpa [run, above, high, low, returned, hreturned_eq] using
          adaptiveNumericalLevels_returnedLow
            (m := m)
            sampleRate grid hgrid_pos target lastLow i hi_first hi_last
      have hrun_width : run.2 - run.1 ≤ grid := by
        have h := (literalT32_first_width_exit grid hgrid_pos above 0 (high-grid)
          hgrid_upper_nonneg).1
        have h' : run.2-run.1 ≤ grid/2 := by simpa only [sub_zero] using h
        linarith
      have hrunLower_ge : tFirst - grid ≤ runLower := by
        dsimp [runLower]
        rw [hreturnedLow] at hrun_width
        linarith
      have hrunLower_pos : 0 < runLower := hbase_pos.trans_le hrunLower_ge
      have hrun_lower_or_false :=
        theorem32_realBisectionRun_lower_eq_initial_or_lower_false
          (above := above) (n := (literalT32StopDepth grid hgrid_pos (high-grid))) (lower := 0)
          (upper := high - grid)
      have hrunLower_false : above runLower = false := by
        rcases hrun_lower_or_false with hzero | hfalse
        · exact False.elim (ne_of_gt hrunLower_pos (by simpa [runLower, run] using hzero))
        · simpa [runLower, run] using hfalse
      have htarget_lt_lower_rate :
          target <
            weightedBernoulliClosedThresholdRate
              (sampleRate (adjacentHighIndex i))
              (sampleRate (adjacentLowIndex i)) high runLower :=
        (theorem32InnerSourceWeightedRateAbove_eq_false_iff
          (sampleRate (adjacentHighIndex i))
          (sampleRate (adjacentLowIndex i)) high target runLower).mp
          (by simpa [above] using hrunLower_false)
      have hrunLower_le_low : runLower ≤ low := by
        have hrun_order : run.1 ≤ run.2 :=
          AppliedModelingLib.Optimization.realBisectionRun_lower_le_upper
            above hgrid_upper_nonneg
        simpa [runLower, hreturnedLow] using hrun_order
      have hlow_le_add : low ≤ runLower + grid := by
        dsimp [runLower]
        rw [hreturnedLow] at hrun_width
        linarith
      have hlow_lt_one : low < 1 := hlow_lt_high.trans hhigh_lt_one
      have hshift :=
        weightedBernoulliClosedThresholdRate_low_shift_ge_sub_log_add_div
          (hsample_pos (adjacentHighIndex i)).le
          (hsample_pos (adjacentLowIndex i)).le
          (add_pos (hsample_pos (adjacentHighIndex i))
            (hsample_pos (adjacentLowIndex i)))
          hhigh_pos hhigh_lt_one hrunLower_pos hrunLower_le_low hlow_le_add
          hlow_lt_one
      have hratio_le :
          (runLower + grid) / runLower ≤
            tFirst / (tFirst - grid) := by
        have hdiv :
            grid / runLower ≤ grid / (tFirst - grid) :=
          div_le_div_of_nonneg_left hgrid_pos.le hbase_pos hrunLower_ge
        have hleft :
            (runLower + grid) / runLower = 1 + grid / runLower := by
          field_simp [ne_of_gt hrunLower_pos]
        have hright :
            tFirst / (tFirst - grid) =
              1 + grid / (tFirst - grid) := by
          field_simp [ne_of_gt hbase_pos]
          ring
        rw [hleft, hright]
        linarith
      have hratio_pos : 0 < (runLower + grid) / runLower := by
        exact div_pos (add_pos hrunLower_pos hgrid_pos) hrunLower_pos
      have hlog_le :
          Real.log ((runLower + grid) / runLower) ≤
            Real.log (tFirst / (tFirst - grid)) :=
        Real.log_le_log hratio_pos hratio_le
      have hsample_low_le_last :
          sampleRate (adjacentLowIndex i) ≤ gLast := by
        dsimp [gLast, last]
        apply hsample_mono
        simp [adjacentLowIndex]
        omega
      have hlocal_log_nonneg :
          0 ≤ Real.log ((runLower + grid) / runLower) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hrunLower_pos]
        linarith
      have hpenalty_le :
          sampleRate (adjacentLowIndex i) *
              Real.log ((runLower + grid) / runLower) ≤
            gLast * Real.log (tFirst / (tFirst - grid)) := by
        calc
          sampleRate (adjacentLowIndex i) *
                Real.log ((runLower + grid) / runLower) ≤
              gLast * Real.log ((runLower + grid) / runLower) :=
            mul_le_mul_of_nonneg_right hsample_low_le_last
              hlocal_log_nonneg
          _ ≤ gLast * Real.log (tFirst / (tFirst - grid)) :=
            mul_le_mul_of_nonneg_left hlog_le
              (hsample_pos (adjacentLowIndex last)).le
      have hinterior :
          target - gLast * Real.log (tFirst / (tFirst - grid)) ≤
            weightedBernoulliClosedThresholdRate
              (sampleRate (adjacentHighIndex i))
              (sampleRate (adjacentLowIndex i)) high low := by
        linarith
      rw [hlast_rate]
      simpa [high, low] using
        (show
          target - gLast * Real.log (tFirst / (tFirst - grid)) ≤
            binaryEndpointAwareAdjacentRate returned sampleRate i by
          rw [binaryEndpointAwareAdjacentRate_interior
            returned sampleRate i hi_first hi_last]
          exact hinterior)


/-- Numerical loss for the actual adaptive output at any positive grid below
the explicit source gap/error budget. The equalizer is mathematical support;
it is constructed from primitive coefficients at the final boundary. -/
theorem adaptiveNumericalOutput_accuracy_of_grid_le
    {m : ℕ} (hm : 1 < m) (optimal sampleRate : Fin (m+2) → ℝ)
    (eps grid : ℝ) (hgrid_pos : 0 < grid)
    (hoptimalLevels : BinaryEndpointLevelVector optimal)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize optimal sampleRate)
    (hsample_pos : ∀ i, 0 < sampleRate i)
    (hsample_mono : ∀ {i j : Fin (m+2)}, i.val ≤ j.val → sampleRate i ≤ sampleRate j)
    (hfirst_sample : sampleRate (adjacentHighIndex (firstAdjacentIndex : Fin (m+1))) = 1)
    (heps : 0 < eps) (hgrid_le_source : grid ≤ theorem32WeightedSourceGrid sampleRate eps) :
    BinaryEndpointLevelVector (literalT32Output m sampleRate grid hgrid_pos) ∧
      binaryEndpointAwareAdjacentRateObjective optimal sampleRate -
        binaryEndpointAwareAdjacentRateObjective (literalT32Output m sampleRate grid hgrid_pos) sampleRate ≤ eps := by
  let gapMin := theorem32WeightedSourceGapMin optimal
  let lastLower : ℝ := 1 - 1 / ((m + 1 : ℕ) : ℝ)
  let sourceFirstLower : ℝ := ((1 / ((m + 1 : ℕ) : ℝ)) ^ 2) / 2
  let firstLower : ℝ := sourceFirstLower / 2
  let first : Fin (m + 1) := firstAdjacentIndex
  let last : Fin (m + 1) := lastAdjacentIndex
  let tFirst : ℝ := optimal (adjacentHighIndex first)
  let tLast : ℝ := optimal (adjacentLowIndex last)
  let gLast : ℝ := sampleRate (adjacentLowIndex last)
  let epsGrid : ℝ :=
    eps / (gLast * (lastLower⁻¹ + firstLower⁻¹))
  have hm_pos : 0 < m := Nat.lt_of_succ_lt hm
  have hgrid_spec :=
    theorem32WeightedSourceGrid_spec hm optimal sampleRate eps
      hoptimalLevels heq hsample_pos hsample_mono hfirst_sample heps
  have hgrid_le_gap_half : grid ≤ gapMin / 2 := by
    simpa [gapMin] using hgrid_le_source.trans hgrid_spec.2.1
  have hgrid_le_epsGrid : grid ≤ epsGrid := by
    simpa [epsGrid, gLast, last, lastLower, firstLower,
      sourceFirstLower] using hgrid_le_source.trans hgrid_spec.2.2
  have hgapMin_pos : 0 < gapMin := by
    simpa [gapMin] using theorem32WeightedSourceGapMin_pos optimal hoptimalLevels
  have hgapMin_le :
      ∀ i : Fin (m + 1),
        gapMin ≤
          optimal (adjacentHighIndex i) - optimal (adjacentLowIndex i) := by
    intro i
    simpa [gapMin, theorem32WeightedSourceGapMin] using
      (AppliedModelingLib.finiteMin_le
        (fun j : Fin (m + 1) =>
          optimal (adjacentHighIndex j) - optimal (adjacentLowIndex j)) i)
  have hgrid_fits :
      ∀ i : Fin (m + 1), i.val ≠ 0 → i.val ≠ m →
        optimal (adjacentLowIndex i) + grid ≤
          optimal (adjacentHighIndex i) := by
    intro i _hi_first _hi_last
    have hhalf_le : gapMin / 2 ≤ gapMin := by linarith
    linarith [hgrid_le_gap_half, hhalf_le, hgapMin_le i]
  have hfirst_gap : gapMin ≤ tFirst := by
    have h := hgapMin_le first
    have hfirst_zero : optimal (adjacentLowIndex first) = 0 := by
      simpa [first, firstAdjacentIndex, adjacentLowIndex] using hoptimalLevels.1
    simpa [tFirst, hfirst_zero] using h
  have hgrid_lt_tFirst : grid < tFirst := by
    have hhalf_lt : gapMin / 2 < gapMin := by linarith
    exact hgrid_le_gap_half.trans_lt (hhalf_lt.trans_le hfirst_gap)
  have hlast_gap : gapMin ≤ 1 - tLast := by
    have h := hgapMin_le last
    have hlast_one : optimal (adjacentHighIndex last) = 1 := by
      simpa [last, lastAdjacentIndex, adjacentHighIndex, lastLevelIndex] using
        hoptimalLevels.2.1
    simpa [tLast, hlast_one] using h
  have hoptimal_last_low_le_upper : tLast ≤ 1 - grid := by
    have hhalf_le : gapMin / 2 ≤ gapMin := by linarith
    linarith [hgrid_le_gap_half, hhalf_le, hlast_gap]
  let returned :=
    literalT32Output m sampleRate grid hgrid_pos
  have hreturnedLevels : BinaryEndpointLevelVector returned := by
    simpa [returned] using
      adaptiveNumericalOutput_feasible
        (m := m)
        hm optimal sampleRate hoptimalLevels heq hsample_pos hsample_mono
        grid hgrid_pos
        (by simpa [tLast, last] using hoptimal_last_low_le_upper)
        hgrid_fits
  have hlastLow_upper :
      returned (adjacentLowIndex last) ≤ tLast + grid := by
    change literalT32Output m sampleRate grid hgrid_pos (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) ≤ tLast+grid
    rw [adaptiveNumericalOutput_last_low hm_pos]
    exact (adaptiveNumerical_outer hm optimal sampleRate hoptimalLevels heq hsample_pos
      hsample_mono grid hgrid_pos hoptimal_last_low_le_upper hgrid_fits).2.2.2.1
  have hgLast_pos : 0 < gLast := hsample_pos (adjacentLowIndex last)
  have htLast_pos : 0 < tLast := by
    exact
      BinaryEndpointLevelVector_last_low_pos hm_pos hoptimalLevels
  have htFirst_pos : 0 < tFirst := by
    exact
      BinaryEndpointLevelVector_pos_of_not_first
        hoptimalLevels (adjacentHighIndex first)
        (by simp [first, adjacentHighIndex])
  let rStar : ℝ :=
    binaryEndpointAwareAdjacentRate optimal sampleRate last
  have hoptimal_rates :
      ∀ i : Fin (m + 1),
        binaryEndpointAwareAdjacentRate optimal sampleRate i = rStar := by
    intro i
    exact heq i last
  have hlastLoss :
      rStar - gLast * Real.log ((tLast + grid) / tLast) ≤
        binaryEndpointAwareAdjacentRate returned sampleRate last := by
    have h :=
      binaryEndpointAwareAdjacentRate_last_ge_of_upper_le_target_add_delta
        hm_pos optimal returned sampleRate hoptimalLevels hreturnedLevels
        hgLast_pos.le (by simp [gLast, last]) hlastLow_upper
    simpa [rStar, gLast, tLast, last] using h
  have hinnerGrid :
      ∀ i : Fin (m + 1),
        binaryEndpointAwareAdjacentRate returned sampleRate last -
            gLast * Real.log (tFirst / (tFirst - grid)) ≤
          binaryEndpointAwareAdjacentRate returned sampleRate i := by
    simpa [returned, last, first, gLast, tFirst] using
      adaptiveNumericalOutput_inner_rate_ge_last_sub_log
        (m := m)
        hm optimal sampleRate hoptimalLevels heq hsample_pos hsample_mono
        grid hgrid_pos
        (by simpa [tFirst, first] using hgrid_lt_tFirst)
        (by simpa [tLast, last] using hoptimal_last_low_le_upper)
        hgrid_fits
  have hlastLower_pos : 0 < lastLower := by
    simpa [lastLower] using one_sub_inv_adjacent_count_pos hm_pos
  have hsourceFirstLower_pos : 0 < sourceFirstLower := by
    dsimp [sourceFirstLower]
    positivity
  have hfirstLower_pos : 0 < firstLower := by
    dsimp [firstLower]
    positivity
  have hsourceFirstLower_le : sourceFirstLower ≤ tFirst := by
    simpa [sourceFirstLower, tFirst, first] using
      BinaryEndpointAwareAdjacentRatesEqualize_monotone_scaled_first_level_ge_half_inv_adjacent_count_sq
        hm_pos hoptimalLevels heq hsample_pos hsample_mono hfirst_sample
  have hfirstLower_le_base : firstLower ≤ tFirst - grid := by
    have hgrid_le_tFirst_half : grid ≤ tFirst / 2 := by
      exact hgrid_le_gap_half.trans
        (div_le_div_of_nonneg_right hfirst_gap (by norm_num))
    dsimp [firstLower]
    linarith
  have hlastLower_le : lastLower ≤ tLast := by
    simpa [lastLower, tLast, last] using
      BinaryEndpointLevelVector_monotone_equalized_last_low_ge_one_sub_inv
        hm_pos hoptimalLevels heq hsample_pos hsample_mono
  have hepsGrid_choice :
      epsGrid =
        eps / (gLast * (lastLower⁻¹ + firstLower⁻¹)) := rfl
  have hbudget_epsGrid :
      gLast * (epsGrid / lastLower) +
          gLast * (epsGrid / firstLower) ≤ eps := by
    exact
      binaryEndpointAwareAdjacentRateObjective_shift_linear_loss_le_of_delta_choice
        hgLast_pos heps.le hfirstLower_pos hlastLower_pos le_rfl le_rfl
        (by simpa [add_comm] using hepsGrid_choice)
  have hbudget_grid :
      gLast * (grid / lastLower) +
          gLast * (grid / firstLower) ≤ eps := by
    have hlast_term :
        gLast * (grid / lastLower) ≤
          gLast * (epsGrid / lastLower) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hgrid_le_epsGrid hlastLower_pos.le)
        hgLast_pos.le
    have hfirst_term :
        gLast * (grid / firstLower) ≤
          gLast * (epsGrid / firstLower) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hgrid_le_epsGrid hfirstLower_pos.le)
        hgLast_pos.le
    exact (add_le_add hlast_term hfirst_term).trans hbudget_epsGrid
  have hlinear :
      gLast * (grid / tLast) +
          gLast * (grid / (tFirst - grid)) ≤ eps := by
    exact
      binaryEndpointAwareAdjacentRateObjective_shift_linear_loss_le_of_lower_bounds
        hgLast_pos.le hgrid_pos.le hfirstLower_pos hlastLower_pos
        hfirstLower_le_base hlastLower_le hbudget_grid
  have hloss :
      binaryEndpointAwareAdjacentRateObjective optimal sampleRate -
          binaryEndpointAwareAdjacentRateObjective returned sampleRate ≤ eps := by
    have hgrid' :
        ∀ i : Fin (m + 1),
          binaryEndpointAwareAdjacentRate returned sampleRate last -
              gLast * Real.log (((tFirst - grid) + grid) /
                (tFirst - grid)) ≤
            binaryEndpointAwareAdjacentRate returned sampleRate i := by
      intro i
      simpa only [sub_add_cancel] using hinnerGrid i
    exact
      binaryEndpointAwareAdjacentRateObjective_loss_le_of_shift_log_certificates
        optimal returned sampleRate hgLast_pos.le
        (sub_pos.mpr hgrid_lt_tFirst) htLast_pos hgrid_pos.le
        hoptimal_rates hlastLoss hgrid' hlinear
  exact ⟨hreturnedLevels,hloss⟩

/-- Every actual call of width at most one stops no later than the unit call. -/
theorem adaptiveNumericalStopDepth_le_unit (grid : ℝ) (hg : 0<grid)
    (width : ℝ) (hw : width ≤ 1) :
    literalT32StopDepth grid hg width ≤ literalT32StopDepth grid hg 1 := by
  have hu : (1:ℝ)/(2:ℝ)^(literalT32StopDepth grid hg 1) ≤ grid/2 := by
    have h := (literalT32_first_width_exit grid hg (fun _ => false) 0 1 (by norm_num)).1
    rw [realBisectionRun_width_eq _ (by norm_num : (0:ℝ)≤1)] at h
    simpa only [sub_zero] using h
  unfold literalT32StopDepth
  apply Nat.find_min'
  exact (div_le_div_of_nonneg_right hw (pow_nonneg (by norm_num) _)).trans hu

/-- The unit-width least exit has the standard dyadic logarithmic bound. -/
theorem adaptiveNumericalStopDepth_unit_log (grid : ℝ) (hg : 0<grid) :
    ((literalT32StopDepth grid hg 1 + 1 : ℕ) : ℝ) ≤
      Real.logb 2 (max 1 (2/grid))+2 := by
  obtain ⟨N,hN,hlog⟩ := exists_nat_le_delta_mul_pow_two_and_succ_le_logb_max
    (budget := (1:ℝ)) (half_pos hg)
  have hd : literalT32StopDepth grid hg 1 ≤ N := by
    unfold literalT32StopDepth
    apply Nat.find_min'
    exact (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) N)).2 hN
  have hdcast : ((literalT32StopDepth grid hg 1+1:ℕ):ℝ) ≤ ((N+1:ℕ):ℝ) := by
    exact_mod_cast Nat.add_le_add_right hd 1
  have hdiv : (1:ℝ)/(grid/2) = 2/grid := by field_simp
  rw [hdiv] at hlog
  exact hdcast.trans hlog

/-- The computed inner count is bounded call by call, including every
backward reconstruction in the actual trace. -/
theorem adaptiveNumericalInnerCount_le_unit {m : ℕ} (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0<grid) (high : ℝ) (hh0 : 0≤high) (hh1 : high≤1) :
    literalT32InnerCount m c grid hg high ≤ (m-1)*literalT32StopDepth grid hg 1 := by
  unfold literalT32InnerCount
  calc
    _ ≤ ∑ _d ∈ Finset.range (m-1), literalT32StopDepth grid hg 1 := by
      apply Finset.sum_le_sum
      intro d _hd
      apply adaptiveNumericalStopDepth_le_unit
      have hb := adaptiveNumericalFromTop_le_high c grid hg
        (c (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) * (-Real.log high)) hh0
        (by omega : 0<d+1)
      linarith
    _ = _ := by simp

/-- Actual prefix and final-reconstruction cost of the adaptive program. -/
theorem adaptiveNumericalOperationCount_le_unit {m : ℕ} (c : Fin (m+2) → ℝ)
    (grid : ℝ) (hg : 0<grid) (hsmall : grid ≤ 1/((m+1:ℕ):ℝ)) :
    literalT32OperationCount m c grid hg ≤
      (m+2)*(literalT32StopDepth grid hg 1+1)^2 := by
  by_cases hm0 : m=0
  · simp [hm0,literalT32OperationCount]
  let D := literalT32StopDepth grid hg 1
  let lower : ℝ := 1-1/((m+1:ℕ):ℝ)
  let upper : ℝ := 1-grid
  let above := literalT32OuterAbove m c grid hg
  let N := literalT32OuterDepth m grid hg
  have hn : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤m+1)
  have hl0 : 0≤lower := by
    have hdiv := (div_le_one (by positivity : (0:ℝ)<((m+1:ℕ):ℝ))).2 hn
    dsimp [lower]; linarith
  have hlu : lower≤upper := by dsimp [lower,upper]; linarith
  have hu1 : upper≤1 := by dsimp [upper]; linarith
  have hN : N≤D := adaptiveNumericalStopDepth_le_unit grid hg (upper-lower)
    (by linarith)
  have hinner : ∀ n : ℕ,
      literalT32InnerCount m c grid hg
        (realBisectionMidpoint (realBisectionRun above n lower upper).1
          (realBisectionRun above n lower upper).2) ≤ (m-1)*D := by
    intro n
    have hbl := theorem32_realBisectionRun_initial_lower_le_lower (n := n) above hlu
    have hbu := realBisectionRun_upper_le_initial (n := n) above hlu
    have hbo := realBisectionRun_lower_le_upper (n := n) above hlu
    apply adaptiveNumericalInnerCount_le_unit
    · exact hl0.trans (hbl.trans (realBisectionMidpoint_lower_le hbo))
    · exact (realBisectionMidpoint_le_upper hbo).trans (hbu.trans hu1)
  have hq0 : 0≤literalT32ReturnedHigh m c grid hg :=
    hl0.trans ((theorem32_realBisectionRun_initial_lower_le_lower (n := N) above hlu).trans
      (realBisectionRun_lower_le_upper (n := N) above hlu))
  have hq1 : literalT32ReturnedHigh m c grid hg≤1 :=
    (realBisectionRun_upper_le_initial (n := N) above hlu).trans hu1
  have hfinal := adaptiveNumericalInnerCount_le_unit c grid hg _ hq0 hq1
  have hsum : (Finset.range N).sum (fun n => 1+literalT32InnerCount m c grid hg
      (realBisectionMidpoint (realBisectionRun above n lower upper).1
        (realBisectionRun above n lower upper).2)) ≤ N*(1+(m-1)*D) := by
    calc
      _ ≤ ∑ _n ∈ Finset.range N, (1+(m-1)*D) := by
        apply Finset.sum_le_sum
        intro n _hn
        exact Nat.add_le_add_left (hinner n) 1
      _ = _ := by simp
  rw [literalT32OperationCount,if_neg hm0]
  change (Finset.range N).sum (fun n => 1+literalT32InnerCount m c grid hg
      (realBisectionMidpoint (realBisectionRun above n lower upper).1
        (realBisectionRun above n lower upper).2)) +
    literalT32InnerCount m c grid hg (literalT32ReturnedHigh m c grid hg) ≤ (m+2)*(D+1)^2
  calc
    _ ≤ N*(1+(m-1)*D)+(m-1)*D := Nat.add_le_add hsum hfinal
    _ ≤ D*(1+(m-1)*D)+(m-1)*D :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hN) _
    _ = D+(m-1)*D*(D+1) := by ring
    _ ≤ (D+1)^2+(m-1)*(D+1)*(D+1) := Nat.add_le_add (by nlinarith)
      (Nat.mul_le_mul_right (D+1) (Nat.mul_le_mul_left (m-1) (Nat.le_succ D)))
    _ = ((m-1)+1)*(D+1)^2 := by ring
    _ ≤ (m+2)*(D+1)^2 := Nat.mul_le_mul_right _ (by omega)

/-- A common positive coefficient scale leaves every adaptive backward call
unchanged when its target is expressed in the corresponding units. -/
theorem adaptiveNumericalFromTop_scale {s : ℝ} (hs : 0<s) (m : ℕ)
    (c : Fin (m+2) → ℝ) (grid : ℝ) (hg : 0<grid) (target high : ℝ) (d : ℕ) :
    literalT32BackwardFromTop m (fun i => s*c i) grid hg (s*target) high d =
      literalT32BackwardFromTop m c grid hg target high d := by
  induction d using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more d _ih0 ih1 =>
    simp only [literalT32BackwardFromTop,ih1,theorem32InnerSourceWeightedRateAbove_mul_weights hs]

theorem adaptiveNumericalCandidate_scale {s : ℝ} (hs : 0<s) (m : ℕ)
    (c : Fin (m+2) → ℝ) (grid : ℝ) (hg : 0<grid) (high : ℝ) :
    literalT32Candidate m (fun i => s*c i) grid hg high = literalT32Candidate m c grid hg high := by
  funext i
  simp only [literalT32Candidate,mul_assoc,adaptiveNumericalFromTop_scale hs]

theorem adaptiveNumericalOutput_scale {s : ℝ} (hs : 0<s) (m : ℕ)
    (c : Fin (m+2) → ℝ) (grid : ℝ) (hg : 0<grid) :
    literalT32Output m (fun i => s*c i) grid hg = literalT32Output m c grid hg := by
  have habove : literalT32OuterAbove m (fun i => s*c i) grid hg = literalT32OuterAbove m c grid hg := by
    funext high
    simp only [literalT32OuterAbove,adaptiveNumericalCandidate_scale hs,
      theorem32OuterSourceWeightedRateAbove_mul_sampleRate hs]
  have hhigh : literalT32ReturnedHigh m (fun i => s*c i) grid hg = literalT32ReturnedHigh m c grid hg := by
    simp only [literalT32ReturnedHigh,habove]
  simp only [literalT32Output,hhigh,adaptiveNumericalCandidate_scale hs]

/-- A source-family grid, with one primitive lower bound shared before the
number of cells, the particular coefficient vector and epsilon vary. -/
def adaptiveNumericalSourceGrid {m : ℕ} (cLow : ℝ) (coefficient : Fin (m+2) → ℝ)
    (eps : ℝ) : ℝ :=
  min eps 1 / (coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))) *
    ((((m+1:ℕ):ℝ)/(m:ℝ))+(4/cLow)*(((m+2:ℕ):ℝ)^3)))

theorem adaptiveNumericalSourceGrid_pos {m : ℕ} {cLow eps : ℝ}
    (coefficient : Fin (m+2) → ℝ) (hc : 0<cLow) (he : 0<eps)
    (hlast : 0<coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))) :
    0<adaptiveNumericalSourceGrid cLow coefficient eps := by
  unfold adaptiveNumericalSourceGrid
  positivity

theorem adaptiveNumericalSourceGrid_calibrated {m : ℕ} {cLow eps : ℝ}
    (coefficient : Fin (m+2) → ℝ) (hc : 0<cLow) (he : 0<eps)
    (hlast : 0<coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))) :
    literalT32Calibrated coefficient (4/cLow) eps (adaptiveNumericalSourceGrid cLow coefficient eps) := by
  intro _hm
  unfold adaptiveNumericalSourceGrid
  apply div_le_div_of_nonneg_right (min_le_left eps 1)
  positivity

/-- The grid's first upper bound controls source gap feasibility without
consulting an unknown optimizer. -/
theorem adaptiveNumericalSourceGrid_upper {m : ℕ} {cLow eps : ℝ}
    (coefficient : Fin (m+2) → ℝ) (hc : 0<cLow)
    (hlast : 0<coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))) :
    adaptiveNumericalSourceGrid cLow coefficient eps ≤
      cLow/(4*coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))*(((m+2:ℕ):ℝ)^3)) := by
  let g := coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))
  let M : ℝ := ((m+2:ℕ):ℝ)
  let r : ℝ := ((m+1:ℕ):ℝ)/(m:ℝ)
  have hr : 0≤r := by dsimp [r]; positivity
  have hg : 0<g := hlast
  have hM : 0<M := by dsimp [M]; positivity
  have hsub : 0<g*((4/cLow)*M^3) := by positivity
  have hden : g*((4/cLow)*M^3) ≤ g*(r+(4/cLow)*M^3) := by nlinarith
  change min eps 1/(g*(r+(4/cLow)*M^3)) ≤ cLow/(4*g*M^3)
  calc
    _ ≤ 1/(g*(r+(4/cLow)*M^3)) :=
      div_le_div_of_nonneg_right (min_le_right eps 1) (by positivity)
    _ ≤ 1/(g*((4/cLow)*M^3)) := one_div_le_one_div_of_le hsub hden
    _ = _ := by field_simp [hc.ne',hg.ne',hM.ne'] <;> ring

/-- A polynomial lower grid bound gives one logarithmic constant for the
whole source family rather than a constant chosen from the current grid. -/
theorem adaptiveNumericalSourceGrid_lower {m : ℕ} (hm : 0<m) {cLow eps : ℝ}
    (coefficient : Fin (m+2) → ℝ) (hc : 0<cLow) (hc1 : cLow≤1) (he : 0<eps)
    (hlast : 0<coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))))
    (hlast1 : coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))≤1) :
    cLow*min eps 1/(6*(((m+2:ℕ):ℝ)^3)) ≤ adaptiveNumericalSourceGrid cLow coefficient eps := by
  let g := coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))
  let M : ℝ := ((m+2:ℕ):ℝ)
  let r : ℝ := ((m+1:ℕ):ℝ)/(m:ℝ)
  have hm0 : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hM1 : (1:ℝ)≤M := by dsimp [M]; exact_mod_cast (by omega : 1≤m+2)
  have hM3 : (1:ℝ)≤M^3 := by
    nlinarith [mul_nonneg (by linarith : 0≤M-1) (sq_nonneg M),sq_nonneg (M-1)]
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hr2 : r≤2 := by
    have hm1 : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    apply (div_le_iff₀ hm0).2
    norm_num
    linarith
  have hg : 0<g := hlast
  have he0 : 0<min eps 1 := lt_min he (by norm_num)
  have hden : g*(r+(4/cLow)*M^3)≤6*M^3/cLow := by
    calc
      _ ≤ r+(4/cLow)*M^3 := by
        exact (mul_le_mul_of_nonneg_right hlast1 (by positivity)).trans_eq (one_mul _)
      _ ≤ 6*M^3/cLow := by
        apply (le_div_iff₀ hc).2
        have heq : ((4/cLow)*M^3)*cLow = 4*M^3 := by field_simp [hc.ne']
        have hrc := mul_le_mul_of_nonneg_right hr2 hc.le
        nlinarith
  have hd : 0<g*(r+(4/cLow)*M^3) := by positivity
  have h := div_le_div_of_nonneg_left he0.le hd hden
  have heq : min eps 1/(6*M^3/cLow) = cLow*min eps 1/(6*M^3) := by field_simp [hc.ne',(zero_lt_one.trans_le hM1).ne'] <;> ring
  rw [heq] at h
  exact h

/-- The actual comparison count has a uniform family constant whenever the
source-family grid has its primitive cubic lower bound. -/
theorem adaptiveNumericalOperationCount_uniform_log {m : ℕ} (hm : 0<m)
    (coefficient : Fin (m+2) → ℝ) {cLow eps grid : ℝ}
    (hc : 0<cLow) (hc1 : cLow≤1) (heps : 0<eps) (hg : 0<grid)
    (hsmall : grid≤1/((m+1:ℕ):ℝ))
    (hlower : cLow*min eps 1/(6*(((m+2:ℕ):ℝ)^3))≤grid) :
    ((literalT32OperationCount m coefficient grid hg:ℕ):ℝ) ≤
      ((m+2:ℕ):ℝ)*(10+Real.logb 2 (1/cLow))^2*
        (Real.logb 2 (((m+2:ℕ):ℝ)/min eps 1))^2 := by
  let M : ℝ := ((m+2:ℕ):ℝ)
  let e : ℝ := min eps 1
  let D := literalT32StopDepth grid hg 1
  let L := Real.logb 2 (M/e)
  let G := Real.logb 2 (1/cLow)
  have he : 0<e := lt_min heps (by norm_num)
  have he1 : e≤1 := min_le_right _ _
  have hM : 2≤M := by dsimp [M]; exact_mod_cast (by omega : 2≤m+2)
  have hM0 : 0<M := by linarith
  have hM3 : 1≤M^3 := by
    nlinarith [mul_nonneg (by linarith : 0≤M-1) (sq_nonneg M),sq_nonneg (M-1)]
  have hce : cLow*e≤1 := by
    have h := mul_le_mul_of_nonneg_right hc1 he.le
    nlinarith
  have hinv : 1/grid≤6*M^3/(cLow*e) := by
    have h := one_div_le_one_div_of_le (by positivity : 0<cLow*e/(6*M^3)) hlower
    simpa only [one_div_div] using h
  have htwo : 2/grid≤12*M^3/(cLow*e) := by
    calc
      _ = 2*(1/grid) := by ring
      _ ≤ 2*(6*M^3/(cLow*e)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = _ := by ring
  have hB1 : 1≤12*M^3/(cLow*e) := by
    apply (le_div_iff₀ (mul_pos hc he)).2
    nlinarith
  have hlog : Real.logb 2 (max 1 (2/grid))≤Real.logb 2 (12*M^3/(cLow*e)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (max_le hB1 htwo)
  have h16 : Real.logb 2 (16:ℝ)=4 := by
    rw [show (16:ℝ)=2^(4:ℕ) by norm_num,Real.logb_pow]
    norm_num
  have h12 : Real.logb 2 (12:ℝ)≤4 :=
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num : (0:ℝ)<12)
      (by norm_num : (12:ℝ)≤16)).trans_eq h16
  have hexpand : Real.logb 2 (12*M^3/(cLow*e)) =
      Real.logb 2 (12:ℝ)+3*Real.logb 2 M+G-Real.logb 2 e := by
    rw [Real.logb_div (by positivity) (mul_pos hc he).ne',
      Real.logb_mul (by norm_num) (pow_ne_zero 3 hM0.ne'),Real.logb_pow,
      Real.logb_mul hc.ne' he.ne']
    simp only [G,one_div,Real.logb_inv]
    ring
  have heLog : Real.logb 2 e≤0 :=
    (Real.logb_nonpos_iff (by norm_num) he).2 he1
  have hG : 0≤G := Real.logb_nonneg (by norm_num)
    ((le_div_iff₀ hc).2 (by simpa using hc1))
  have hL : L=Real.logb 2 M-Real.logb 2 e := Real.logb_div hM0.ne' he.ne'
  have hMe : 2≤M/e := by apply (le_div_iff₀ he).2; linarith
  have hL1 : 1≤L := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by norm_num : (0:ℝ)<2) hMe
    simpa [L] using h
  have hD := adaptiveNumericalStopDepth_unit_log grid hg
  have hDmajor : ((D+1:ℕ):ℝ)≤(10+G)*L := by
    rw [hexpand] at hlog
    have hlin : Real.logb 2 (max 1 (2/grid))+2≤6+G+3*L := by
      rw [hL]
      linarith
    have hconst : 6+G≤(6+G)*L := by
      nlinarith [mul_nonneg (by linarith : 0≤6+G) (by linarith : 0≤L-1)]
    change ((D+1:ℕ):ℝ)≤_ at hD
    nlinarith
  have hcount : ((literalT32OperationCount m coefficient grid hg:ℕ):ℝ) ≤
      M*((D+1:ℕ):ℝ)^2 := by
    dsimp only [M,D]
    exact_mod_cast adaptiveNumericalOperationCount_le_unit coefficient grid hg hsmall
  have hsquare := mul_self_le_mul_self (by positivity : (0:ℝ)≤((D+1:ℕ):ℝ)) hDmajor
  calc
    _ ≤ M*((D+1:ℕ):ℝ)^2 := hcount
    _ ≤ M*((10+G)*L)^2 := mul_le_mul_of_nonneg_left (by simpa only [pow_two] using hsquare) hM0.le
    _ = _ := by ring

/-- The common-family calibration fits the normalized gap/error grid while
the requested numerical tolerance is divided by exactly the coefficient scale. -/
theorem adaptiveNumericalSourceGrid_le_normalized {m : ℕ} (hm : 1<m)
    {cLow eps : ℝ} (coefficient : Fin (m+2) → ℝ) (hc : 0<cLow) (hc1 : cLow≤1)
    (heps : 0<eps) (hclower : ∀ i, cLow≤coefficient i) :
    let s := coefficient (adjacentHighIndex (firstAdjacentIndex : Fin (m+1)))
    adaptiveNumericalSourceGrid cLow coefficient eps ≤
      theorem32WeightedSourceGrid (fun i => coefficient i/s) (min eps 1/s) := by
  let s := coefficient (adjacentHighIndex (firstAdjacentIndex : Fin (m+1)))
  let g := coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))
  let n : ℝ := ((m+1:ℕ):ℝ)
  let M : ℝ := ((m+2:ℕ):ℝ)
  let e := min eps 1
  have hs : 0<s := hc.trans_le (hclower _)
  have hg : 0<g := hc.trans_le (hclower _)
  have hn : 0<n := by dsimp [n]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  have hm0 : (0:ℝ)<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hnEq : n=(m:ℝ)+1 := by dsimp [n]; push_cast; ring
  have hpoly : 2*n^2≤M^3 := by
    have hmNN : (0:ℝ)≤(m:ℝ) := by positivity
    dsimp [n,M]
    push_cast
    nlinarith [mul_nonneg hmNN (sq_nonneg (m:ℝ))]
  have hpoly0 : n^2≤M^3 := by nlinarith [sq_nonneg n]
  have he : 0<e := lt_min heps (by norm_num)
  have hfrac : 1-1/n=(m:ℝ)/n := by
    apply (eq_div_iff hn.ne').2
    have hcancel : (1/n)*n=(1:ℝ) := div_mul_cancel₀ _ hn.ne'
    nlinarith
  have hratio : (1-1/n)⁻¹=n/(m:ℝ) := by rw [hfrac,inv_div]
  change adaptiveNumericalSourceGrid cLow coefficient eps ≤
    theorem32WeightedSourceGrid (fun i => coefficient i/s) (e/s)
  rw [theorem32WeightedSourceGrid_eq_min_reciprocal hm]
  change adaptiveNumericalSourceGrid cLow coefficient eps ≤
    min (1/(8*(g/s)*n^2)) ((e/s)/((g/s)*((1-1/n)⁻¹+4*n^2)))
  have hfirst : 1/(8*(g/s)*n^2)=s/(8*g*n^2) := by
    field_simp [hs.ne',hg.ne',hn.ne'] <;> ring
  have hB : 0<n/(m:ℝ)+4*n^2 := by positivity
  have hsecond : (e/s)/((g/s)*((1-1/n)⁻¹+4*n^2)) = e/(g*(n/(m:ℝ)+4*n^2)) := by
    rw [hratio]
    field_simp [hs.ne',hg.ne',hB.ne'] <;> ring
  rw [hfirst,hsecond]
  apply le_min
  · have hden : 8*g*n^2≤4*g*M^3 := by
      have h := mul_le_mul_of_nonneg_left hpoly (by positivity : 0≤4*g)
      nlinarith
    calc
      _ ≤ cLow/(4*g*M^3) := adaptiveNumericalSourceGrid_upper coefficient hc hg
      _ ≤ cLow/(8*g*n^2) := div_le_div_of_nonneg_left hc.le (by positivity) hden
      _ ≤ s/(8*g*n^2) := div_le_div_of_nonneg_right (hclower _) (by positivity)
  · have hC : (4:ℝ)≤4/cLow := (le_div_iff₀ hc).2 (by linarith)
    have hterm : 4*n^2≤(4/cLow)*M^3 :=
      (mul_le_mul_of_nonneg_left hpoly0 (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hC (by positivity))
    have hden : g*(n/(m:ℝ)+4*n^2)≤g*(n/(m:ℝ)+(4/cLow)*M^3) :=
      mul_le_mul_of_nonneg_left (by linarith :
        n/(m:ℝ)+4*n^2≤n/(m:ℝ)+(4/cLow)*M^3) hg.le
    exact div_le_div_of_nonneg_left he.le (by positivity) hden

/-- Accuracy in the original coefficient units. Normalization is internal;
its epsilon is divided by the same positive scale and then transported back. -/
theorem adaptiveNumericalSourceGrid_accuracy {m : ℕ} (hm : 1<m)
    {cLow eps : ℝ} (optimal coefficient : Fin (m+2) → ℝ) (hc : 0<cLow) (hc1 : cLow≤1)
    (heps : 0<eps) (hclower : ∀ i, cLow≤coefficient i)
    (hmono : ∀ {i j : Fin (m+2)}, i.val≤j.val → coefficient i≤coefficient j)
    (ho : BinaryEndpointLevelVector optimal)
    (heq : BinaryEndpointAwareAdjacentRatesEqualize optimal coefficient) :
    let grid := adaptiveNumericalSourceGrid cLow coefficient eps
    let hg := adaptiveNumericalSourceGrid_pos coefficient hc heps (hc.trans_le (hclower _))
    BinaryEndpointLevelVector (literalT32Output m coefficient grid hg) ∧
      binaryEndpointAwareAdjacentRateObjective optimal coefficient -
        binaryEndpointAwareAdjacentRateObjective (literalT32Output m coefficient grid hg) coefficient ≤ eps := by
  let s := coefficient (adjacentHighIndex (firstAdjacentIndex : Fin (m+1)))
  let normalized : Fin (m+2) → ℝ := fun i => coefficient i/s
  let e := min eps 1
  let grid := adaptiveNumericalSourceGrid cLow coefficient eps
  have hs : 0<s := hc.trans_le (hclower _)
  have hg : 0<grid := adaptiveNumericalSourceGrid_pos coefficient hc heps (hc.trans_le (hclower _))
  have he : 0<e := lt_min heps (by norm_num)
  have hpos : ∀ i, 0<normalized i := fun i => div_pos (hc.trans_le (hclower i)) hs
  have hmonoN : ∀ {i j : Fin (m+2)}, i.val≤j.val → normalized i≤normalized j := by
    intro i j hij
    exact div_le_div_of_nonneg_right (hmono hij) hs.le
  have hfirstN : normalized (adjacentHighIndex (firstAdjacentIndex : Fin (m+1)))=1 := div_self hs.ne'
  have heqN := BinaryEndpointAwareAdjacentRatesEqualize_div_sampleRate hs heq
  have hgridBound : grid≤theorem32WeightedSourceGrid normalized (e/s) :=
    adaptiveNumericalSourceGrid_le_normalized hm coefficient hc hc1 heps hclower
  obtain ⟨hfeas,hloss⟩ := adaptiveNumericalOutput_accuracy_of_grid_le hm optimal normalized
    (e/s) grid hg ho heqN hpos hmonoN hfirstN (div_pos he hs) hgridBound
  have hscale : (fun i => s*normalized i)=coefficient := by
    funext i
    dsimp [normalized]
    field_simp
  have hOut : literalT32Output m coefficient grid hg=literalT32Output m normalized grid hg := by
    have h := adaptiveNumericalOutput_scale hs m normalized grid hg
    rw [hscale] at h
    exact h
  have hObj : ∀ level : Fin (m+2) → ℝ,
      binaryEndpointAwareAdjacentRateObjective level coefficient =
        s*binaryEndpointAwareAdjacentRateObjective level normalized := by
    intro level
    have h := binaryEndpointAwareAdjacentRateObjective_mul_sampleRate hs level normalized
    rw [hscale] at h
    exact h
  refine ⟨?_,?_⟩
  · rw [hOut]
    exact hfeas
  · calc
      _ = s*(binaryEndpointAwareAdjacentRateObjective optimal normalized -
          binaryEndpointAwareAdjacentRateObjective (literalT32Output m normalized grid hg) normalized) := by
        rw [hOut,hObj,hObj]
        ring
      _ ≤ s*(e/s) := mul_le_mul_of_nonneg_left hloss hs.le
      _ = e := by field_simp
      _ ≤ eps := min_le_left _ _

/-- The one-interior-level call has no backward subroutine. Its actual first
exit returns within the prescribed width of the half-level optimum. -/
theorem adaptiveNumericalOutput_one_accuracy (coefficient : Fin (1+2) → ℝ)
    (hc : ∀ i, 0<coefficient i) (grid : ℝ) (hg : 0<grid) (hsmall : grid≤1/2)
    {eps : ℝ} (hbudget : 2*coefficient 1*grid≤eps) :
    BinaryEndpointLevelVector (literalT32Output 1 coefficient grid hg) ∧
      binaryEndpointAwareAdjacentRateObjective binaryEndpointOneInteriorHalfLevel coefficient -
        binaryEndpointAwareAdjacentRateObjective (literalT32Output 1 coefficient grid hg) coefficient ≤ eps := by
  let above := literalT32OuterAbove 1 coefficient grid hg
  let upper := 1-grid
  let N := literalT32StopDepth grid hg (upper-1/2)
  let q := literalT32ReturnedHigh 1 coefficient grid hg
  let returned := literalT32Output 1 coefficient grid hg
  have hlu : (1/2:ℝ)≤upper := by dsimp [upper]; linarith
  have hu1 : upper<1 := by dsimp [upper]; linarith
  have hqEq : q=(realBisectionRun above N (1/2) upper).2 := by
    dsimp [q,literalT32ReturnedHigh,literalT32OuterDepth,N,upper,above]
    norm_num
  have hfirst (x : ℝ) : binaryEndpointAwareAdjacentRate
      (literalT32Candidate 1 coefficient grid hg x) coefficient (firstAdjacentIndex : Fin 2) =
        coefficient 1*(-Real.log (1-x)) := by
    simp [binaryEndpointAwareAdjacentRate,literalT32Candidate,literalT32BackwardFromTop,
      firstAdjacentIndex,adjacentHighIndex]
  have hlast (x : ℝ) : binaryEndpointAwareAdjacentRate
      (literalT32Candidate 1 coefficient grid hg x) coefficient (lastAdjacentIndex : Fin 2) =
        coefficient 1*(-Real.log x) := by
    simp [binaryEndpointAwareAdjacentRate,literalT32Candidate,literalT32BackwardFromTop,
      lastAdjacentIndex,adjacentLowIndex]
  have htrue : ∀ x : ℝ, (1/2:ℝ)≤x → x<1 → above x=true := by
    intro x hx hx1
    apply (theorem32OuterSourceWeightedRateAbove_eq_true_iff _ _).2
    rw [hfirst,hlast]
    have hl := Real.log_le_log (sub_pos.mpr hx1) (show 1-x≤x by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (hc 1).le
  have hfalse : ∀ x : ℝ, (1/2:ℝ)≤x → x≤upper → above x=false → x≤1/2 := by
    intro x hx hxu hxf
    have ht := htrue x hx (hxu.trans_lt hu1)
    rw [ht] at hxf
    cases hxf
  have hwidth : (upper-1/2)/(2:ℝ)^N≤grid := by
    have h := (literalT32_first_width_exit grid hg above (1/2) upper hlu).1
    rw [realBisectionRun_width_eq above hlu] at h
    linarith
  have hqUpper : q≤1/2+grid := by
    rw [hqEq]
    exact theorem32_realBisectionRun_upper_le_target_add_delta_of_false_sound_on_Icc
      above hlu le_rfl hfalse hwidth
  have hqLow : (1/2:ℝ)≤q := by
    rw [hqEq]
    exact (theorem32_realBisectionRun_initial_lower_le_lower (n := N) above hlu).trans
      (realBisectionRun_lower_le_upper (n := N) above hlu)
  have hqOne : q<1 := by
    rw [hqEq]
    exact (realBisectionRun_upper_le_initial (n := N) above hlu).trans_lt hu1
  have hreturn : returned=(fun i : Fin 3 => if i.val=0 then 0 else if i.val=1 then q else 1) := by
    funext i
    fin_cases i <;> simp [returned,literalT32Output,literalT32Candidate,literalT32BackwardFromTop,q]
  have hfeas : BinaryEndpointLevelVector returned := by
    rw [hreturn]
    refine ⟨by rfl,by rfl,?_⟩
    intro i
    fin_cases i
    · change 0<q
      linarith
    · change q<1
      exact hqOne
  have hbranch : binaryEndpointAwareAdjacentRate returned coefficient (lastAdjacentIndex : Fin 2) ≤
      binaryEndpointAwareAdjacentRate returned coefficient (firstAdjacentIndex : Fin 2) := by
    rw [show returned=literalT32Candidate 1 coefficient grid hg q from
      adaptiveNumericalOutput_eq_candidate (by norm_num) coefficient grid hg]
    exact (theorem32OuterSourceWeightedRateAbove_eq_true_iff _ _).mp (htrue q hqLow hqOne)
  have hmin : binaryEndpointAwareAdjacentRate returned coefficient (lastAdjacentIndex : Fin 2) ≤
      binaryEndpointAwareAdjacentRateObjective returned coefficient := by
    apply le_finiteMin
    intro i
    fin_cases i
    · exact hbranch
    · exact le_rfl
  have hhalf : binaryEndpointAwareAdjacentRateObjective binaryEndpointOneInteriorHalfLevel coefficient =
      coefficient 1*(-Real.log (1/2:ℝ)) := by
    rw [binaryEndpointAwareAdjacentRateObjective_eq_rate_of_equalizes _ _
      (binaryEndpointOneInteriorHalfLevel_equalizes coefficient) (lastAdjacentIndex : Fin 2)]
    simp [binaryEndpointAwareAdjacentRate,binaryEndpointOneInteriorHalfLevel,lastAdjacentIndex,adjacentLowIndex]
  have hlastReturn : binaryEndpointAwareAdjacentRate returned coefficient (lastAdjacentIndex : Fin 2) =
      coefficient 1*(-Real.log q) := by
    rw [show returned=literalT32Candidate 1 coefficient grid hg q from
      adaptiveNumericalOutput_eq_candidate (by norm_num) coefficient grid hg,hlast]
  have hlog : Real.log q-Real.log (1/2:ℝ)≤2*grid := by
    have hq0 : 0<q := by linarith
    have hl := Real.log_le_log hq0 hqUpper
    have hratio : 0<((1/2:ℝ)+grid)/(1/2:ℝ) := by positivity
    have hs := Real.log_le_sub_one_of_pos hratio
    have hright : (((1/2:ℝ)+grid)/(1/2:ℝ))-1=2*grid := by ring
    rw [hright,Real.log_div (by positivity) (by norm_num)] at hs
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (hc 1).le
  refine ⟨hfeas,?_⟩
  rw [hhalf]
  rw [hlastReturn] at hmin
  nlinarith

theorem adaptiveNumericalSourceGrid_small {m : ℕ} (hm : 0<m) {cLow eps : ℝ}
    (coefficient : Fin (m+2) → ℝ) (hc : 0<cLow) (hclower : ∀ i, cLow≤coefficient i) :
    adaptiveNumericalSourceGrid cLow coefficient eps≤1/((m+1:ℕ):ℝ) := by
  let g := coefficient (adjacentLowIndex (lastAdjacentIndex : Fin (m+1)))
  let n : ℝ := ((m+1:ℕ):ℝ)
  let M : ℝ := ((m+2:ℕ):ℝ)
  have hg : 0<g := hc.trans_le (hclower _)
  have hn : 0<n := by dsimp [n]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  have hn1 : 1≤n := by dsimp [n]; exact_mod_cast (by omega : 1≤m+1)
  have hpoly : n≤4*M^3 := by
    have hmNN : (0:ℝ)≤(m:ℝ) := by positivity
    dsimp [n,M]
    push_cast
    nlinarith [mul_nonneg hmNN (sq_nonneg (m:ℝ))]
  calc
    _ ≤ cLow/(4*g*M^3) := adaptiveNumericalSourceGrid_upper coefficient hc hg
    _ ≤ 1/(4*M^3) := by
      apply (div_le_div_iff₀ (by positivity : 0<4*g*M^3) (by positivity : 0<4*M^3)).2
      have h := mul_le_mul_of_nonneg_right (hclower (adjacentLowIndex (lastAdjacentIndex : Fin (m+1))))
        (by positivity : 0≤4*M^3)
      nlinarith
    _ ≤ 1/n := one_div_le_one_div_of_le hn hpoly

/-- Genuine support infinities give exact numerical perfect separation. -/
theorem adaptiveNumerical_KL_perfect {gHi gLo : ℝ} (hHi : 0<gHi) (hLo : 0<gLo) :
    literalWeightedKLInf gHi gLo 1 0=⊤ := by
  apply le_antisymm le_top
  apply le_iInf
  intro a
  by_cases ha : a∈Icc (0:ℝ) 1
  · by_cases ha0 : a=0
    · subst a
      simp [literalBernoulliKL,EReal.coe_mul_top_of_pos hHi]
    · by_cases ha1 : a=1
      · subst a
        simp [literalBernoulliKL,EReal.coe_mul_top_of_pos hLo]
      · simp [literalBernoulliKL,ha,ha0,ha1,EReal.coe_mul_top_of_pos hHi,
          EReal.coe_mul_top_of_pos hLo]
  · simp [literalBernoulliKL,ha,EReal.coe_mul_top_of_pos hHi,EReal.coe_mul_top_of_pos hLo]

theorem adaptiveNumericalOutput_two_KL_top (coefficient : Fin (0+2) → ℝ)
    (hc : ∀ i, 0<coefficient i) (grid : ℝ) (hg : 0<grid) :
    literalNumericalAdjacentKLRate (literalT32Output 0 coefficient grid hg) coefficient=⊤ := by
  apply le_antisymm le_top
  apply Finset.le_inf
  rintro ⟨i,j⟩ _
  fin_cases i <;> fin_cases j <;>
    simp [literalT32Output,adaptiveNumerical_KL_perfect (hc 1) (hc 0)]

/-- A transparent conclusion about the actual adaptive program, its computed
cost, and every strict bounded comparison vector. No output, optimizer or
numerical-error certificate is supplied as an input. -/
def AdaptiveNumericalAccuracyAndRuntime (C K : ℝ) {m : ℕ}
    (coefficient : Fin (m+2) → ℝ) (eps : ℝ) : Prop :=
  ∃ grid : ℝ, ∃ hg : 0<grid,
    literalT32Calibrated coefficient C eps grid ∧
    let returned := literalT32Output m coefficient grid hg
    ∃ hreturned : literalStrictProbabilityLevels returned,
      ((literalT32OperationCount m coefficient grid hg:ℕ):ℝ)≤
        ((m+2:ℕ):ℝ)*K*(Real.logb 2 (((m+2:ℕ):ℝ)/min eps 1))^2 ∧
      ∀ (level : Fin (m+2) → ℝ), literalStrictProbabilityLevels level →
        literalNumericalAdjacentKLRate level coefficient ≤
          literalNumericalAdjacentKLRate returned coefficient+(eps:EReal)

/-- One calibration/runtime pair, chosen from the common primitive lower
bound, applies before the level count, coefficient vector and tolerance vary. -/
theorem adaptiveNumerical_uniform_family (cLow : ℝ) (hc : 0<cLow) (hc1 : cLow≤1) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧
      ∀ (m : ℕ) (coefficient : Fin (m+2) → ℝ),
        (∀ i, cLow≤coefficient i) → (∀ i, coefficient i≤1) →
        (∀ {i j : Fin (m+2)}, i.val≤j.val → coefficient i≤coefficient j) →
        ∀ eps : ℝ, 0<eps → AdaptiveNumericalAccuracyAndRuntime C K coefficient eps := by
  have hlog : 0≤Real.logb 2 (1/cLow) := Real.logb_nonneg (by norm_num)
    ((le_div_iff₀ hc).2 (by simpa using hc1))
  refine ⟨4/cLow,(10+Real.logb 2 (1/cLow))^2,by positivity,
    sq_pos_of_pos (by linarith),?_⟩
  intro m coefficient hlower hupper hmono eps heps
  have hpos : ∀ i, 0<coefficient i := fun i => hc.trans_le (hlower i)
  by_cases hm0 : m=0
  · subst m
    let grid : ℝ := 1/2
    have hg : 0<grid := by norm_num [grid]
    have hfeas : BinaryEndpointLevelVector (literalT32Output 0 coefficient grid hg) :=
      sourceTwoLevelEndpointLevels_feasible
    have ht := adaptiveNumericalOutput_two_KL_top coefficient hpos grid hg
    refine ⟨grid,hg,?_,⟨sourceEndpointLevels_strictMono hfeas,
      sourceEndpointLevels_probability_bounds hfeas⟩,?_,?_⟩
    · intro h; omega
    · simpa [literalT32OperationCount] using
        mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2)
          (sq_nonneg (10+Real.logb 2 (1/cLow))))
          (sq_nonneg (Real.logb 2 ((2:ℝ)/min eps 1)))
    · intro level _hlevel
      rw [ht]
      simp
  · have hm : 0<m := Nat.pos_of_ne_zero hm0
    let grid := adaptiveNumericalSourceGrid cLow coefficient eps
    have hg : 0<grid := adaptiveNumericalSourceGrid_pos coefficient hc heps (hpos _)
    have hsmall := adaptiveNumericalSourceGrid_small hm coefficient hc hlower (eps := eps)
    have hgridLower := adaptiveNumericalSourceGrid_lower hm coefficient hc hc1 heps (hpos _) (hupper _)
    have hcount := adaptiveNumericalOperationCount_uniform_log hm coefficient hc hc1 heps hg hsmall hgridLower
    have hcal := adaptiveNumericalSourceGrid_calibrated coefficient hc heps (hpos _)
    obtain ⟨optimal,ho,heq,haccuracy⟩ : ∃ optimal : Fin (m+2) → ℝ,
        BinaryEndpointLevelVector optimal ∧ BinaryEndpointAwareAdjacentRatesEqualize optimal coefficient ∧
        BinaryEndpointLevelVector (literalT32Output m coefficient grid hg) ∧
          binaryEndpointAwareAdjacentRateObjective optimal coefficient -
            binaryEndpointAwareAdjacentRateObjective (literalT32Output m coefficient grid hg) coefficient≤eps := by
      by_cases hmLarge : 1<m
      · have hnat : ∀ k : ℕ, k<m+2 → 0<binaryEndpointSampleRateNat coefficient k := by
          intro k hk
          rw [binaryEndpointSampleRateNat_of_lt _ hk]
          exact hpos ⟨k,hk⟩
        obtain ⟨optimal,hoptimal,_⟩ := binaryEndpointAwareAdjacentRatesEqualize_existsUnique_of_forward_clipped
          hmLarge coefficient hnat
        exact ⟨optimal,hoptimal.1,hoptimal.2,
          adaptiveNumericalSourceGrid_accuracy hmLarge optimal coefficient hc hc1 heps hlower hmono hoptimal.1 hoptimal.2⟩
      · have hm1 : m=1 := by omega
        subst m
        have hsmallHalf : grid≤1/2 := hsmall
        have hcalBound := hcal (by norm_num : 0<1)
        norm_num [adjacentLowIndex,lastAdjacentIndex] at hcalBound
        have hcoef : 0<coefficient 1 := hpos 1
        have hden : 0<coefficient 1*((2:ℝ)+(4/cLow)*27) := by positivity
        have hb := (le_div_iff₀ hden).1 hcalBound
        have hbudget : 2*coefficient 1*grid≤eps := by
          have hnonneg : 0≤coefficient 1*((4/cLow)*27)*grid := by positivity
          nlinarith
        exact ⟨binaryEndpointOneInteriorHalfLevel,binaryEndpointOneInteriorHalfLevel_isEndpointLevelVector,
          binaryEndpointOneInteriorHalfLevel_equalizes coefficient,
          adaptiveNumericalOutput_one_accuracy coefficient hpos grid hg hsmallHalf hbudget⟩
    have hreturned := haccuracy.1
    have hreturnedStrict : literalStrictProbabilityLevels (literalT32Output m coefficient grid hg) :=
      ⟨sourceEndpointLevels_strictMono hreturned,sourceEndpointLevels_probability_bounds hreturned⟩
    have hmax := binaryEndpointAwareAdjacentRateObjective_isMaximizerOn_of_pairwise_equalized hm
      coefficient optimal ho (fun i => hpos (adjacentHighIndex i)) (fun i => hpos (adjacentLowIndex i)) heq
    have hglobal := literalEndpointMaximizer_global_closed hm coefficient optimal hpos hmax
    refine ⟨grid,hg,hcal,hreturnedStrict,hcount,?_⟩
    intro level hlevel
    rw [literalNumericalAdjacentKLRate_eq_closed hm level coefficient hlevel hpos,
      literalNumericalAdjacentKLRate_eq_closed hm _ coefficient hreturnedStrict hpos,
      literalGeneralClosedObjective_eq_endpoint hm _ coefficient hreturned hpos,←EReal.coe_add]
    have hbound := hglobal.2 level hlevel
    dsimp only at hbound
    rw [literalGeneralClosedObjective_eq_endpoint hm optimal coefficient ho hpos] at hbound
    exact EReal.coe_le_coe_iff.mpr (by linarith [hbound,haccuracy.2])

/-- The complete raw numerical statement for the original lower-cut input
family. Its calibration and complexity constants precede all sizes and cuts.
This mathematical conclusion makes no source-reading or population-rate claim. -/
theorem literal_source_theorem32_raw_numerical_algorithm_proved :
    PaperInterface.literal_source_theorem32_raw_numerical_algorithmSpec := by
  intro g hg
  obtain ⟨cLow,hc,hLower⟩ := hg.2.2
  have hzeroMem : (0:ℝ)∈sourceQualityDomain := ⟨le_rfl,by norm_num⟩
  have hc1 : cLow≤1 := (hLower 0 hzeroMem).le.trans (hg.2.1 0 hzeroMem)
  obtain ⟨C,K,hC,hK,H⟩ := adaptiveNumerical_uniform_family cLow hc hc1
  refine ⟨C,K,hC,hK,?_⟩
  intro m cut hcut hzero hone eps heps
  let coefficient := literalT32SourceCoefficients cut g
  have hmem : ∀ i : Fin (m+2), cut i.castSucc∈sourceQualityDomain := by
    intro i
    exact (sourceEssentialCell_closed_cell_subset cut hcut hzero hone i)
      ⟨le_rfl,(hcut Fin.castSucc_lt_succ).le⟩
  have hlower : ∀ i, cLow≤coefficient i := fun i => (hLower _ (hmem i)).le
  have hupper : ∀ i, coefficient i≤1 := fun i => hg.2.1 _ (hmem i)
  have hmono : ∀ {i j : Fin (m+2)}, i.val≤j.val → coefficient i≤coefficient j := by
    intro i j hij
    exact hg.1 (hmem i) (hmem j) (hcut.monotone (show i.castSucc≤j.castSucc from hij))
  obtain ⟨grid,hgrid,hcal,hreturned,hcount,hnum⟩ := H m coefficient hlower hupper hmono eps heps
  refine ⟨grid,hgrid,hcal,hreturned,hcount,?_⟩
  intro level hlevel
  change literalRawSourceDesignRate (by omega : 0<m+2) cut level g ≤
    literalRawSourceDesignRate (by omega : 0<m+2) cut
      (literalT32Output m coefficient grid hgrid) g+(eps:EReal)
  rw [literalRawSourceDesignRate_eq_numerical (by omega) cut hcut hzero hone level hlevel g hg,
    literalRawSourceDesignRate_eq_numerical (by omega) cut hcut hzero hone
      (literalT32Output m coefficient grid hgrid) hreturned g hg]
  exact hnum level hlevel

/-- The essential-coefficient family inherits one primitive lower
bound from the fixed source matching law. The same constants therefore work
before M, proper cuts and epsilon vary, for the actual adaptive first exits
and the full strict bounded numerical level domain. -/
theorem SourceMatchingFunction_adaptive_essential_uniform_numerical
    {g : ℝ → ℝ} (hg : SourceMatchingFunction g) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧
      ∀ (m : ℕ) (cut : Fin ((m+2)+1) → ℝ), StrictMono cut →
        cut 0=0 → cut (Fin.last (m+2))=1 →
        ∀ eps : ℝ, 0<eps →
          AdaptiveNumericalAccuracyAndRuntime C K (sourceEssentialCellCoefficients cut g) eps := by
  obtain ⟨cLow,hc,hc1,hlower⟩ := SourceMatchingFunction_exists_uniform_essential_cell_lower_bound hg
  obtain ⟨C,K,hC,hK,H⟩ := adaptiveNumerical_uniform_family cLow hc hc1
  refine ⟨C,K,hC,hK,?_⟩
  intro m cut hcut hzero hone eps heps
  exact H m (sourceEssentialCellCoefficients cut g) (hlower (m+2) cut hcut hzero hone)
    (fun i => (sourceEssentialCellCoefficients_bounds cut hcut hzero hone g hg i).2)
    (fun hij => sourceEssentialCellCoefficients_monotone cut hcut hzero hone g hg hij) eps heps

end
end GJ19OptimalBinaryRatingSystems

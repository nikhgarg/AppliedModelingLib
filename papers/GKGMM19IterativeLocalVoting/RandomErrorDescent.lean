import AppliedModelingLib.Foundations.Optimization.StochasticSubgradient
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Conditional descent with pathwise summable adapted errors

The accumulated error is localized before the next adapted error would exceed a
fixed budget. The resulting stopped compensated process is a nonnegative
supermartingale. Finite pathwise error sums are covered by integer budgets.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory NNReal ENNReal

namespace GKGMM19IterativeLocalVoting

/-- The potential compensated by accumulated losses and adapted errors. -/
def randomDescentControl {Omega : Type*}
    (potential loss error : ℕ → Omega → ℝ) (n : ℕ) (omega : Omega) : ℝ :=
  potential n omega + ∑ i ∈ Finset.range n, loss i omega -
    ∑ i ∈ Finset.range n, error i omega

private theorem stronglyAdapted_sum_range
    {Omega : Type*} {mOmega : MeasurableSpace Omega}
    {filtration : Filtration (Ω := Omega) ℕ mOmega}
    {f : ℕ → Omega → ℝ} (hf : StronglyAdapted filtration f) :
    StronglyAdapted filtration (fun n omega => ∑ i ∈ Finset.range n, f i omega) := by
  intro n
  convert Finset.stronglyMeasurable_sum (Finset.range n) (fun i hi =>
    (hf i).mono (filtration.mono (Nat.le_of_lt (Finset.mem_range.mp hi)))) using 1
  funext omega
  simp

private theorem integrable_sum_range
    {Omega : Type*} {mOmega : MeasurableSpace Omega} {mu : Measure Omega}
    {f : ℕ → Omega → ℝ} (hf : ∀ n, Integrable (f n) mu) (n : ℕ) :
    Integrable (fun omega => ∑ i ∈ Finset.range n, f i omega) mu :=
  integrable_finset_sum _ fun i _ => hf i

/-- Adapted additive error compensation preserves the supermartingale inequality. -/
theorem supermartingale_randomDescentControl
    {Omega : Type*} {mOmega : MeasurableSpace Omega} {mu : Measure Omega}
    [IsFiniteMeasure mu]
    {filtration : Filtration (Ω := Omega) ℕ mOmega}
    {potential loss error : ℕ → Omega → ℝ}
    (hpotential_adapted : StronglyAdapted filtration potential)
    (hloss_adapted : StronglyAdapted filtration loss)
    (herror_adapted : StronglyAdapted filtration error)
    (hpotential_integrable : ∀ n, Integrable (potential n) mu)
    (hloss_integrable : ∀ n, Integrable (loss n) mu)
    (herror_integrable : ∀ n, Integrable (error n) mu)
    (hstep : ∀ n, mu[potential (n + 1) | filtration n] ≤ᵐ[mu]
      fun omega => potential n omega + error n omega - loss n omega) :
    Supermartingale (randomDescentControl potential loss error) filtration mu := by
  have hadapted : StronglyAdapted filtration (randomDescentControl potential loss error) :=
    fun n => ((hpotential_adapted n).add
      (stronglyAdapted_sum_range hloss_adapted n)).sub
      (stronglyAdapted_sum_range herror_adapted n)
  have hintegrable : ∀ n,
      Integrable (randomDescentControl potential loss error n) mu :=
    fun n => ((hpotential_integrable n).add (integrable_sum_range hloss_integrable n)).sub
      (integrable_sum_range herror_integrable n)
  apply supermartingale_nat hadapted hintegrable
  intro n
  let rest : Omega → ℝ := fun omega =>
    (∑ i ∈ Finset.range (n + 1), loss i omega) -
      ∑ i ∈ Finset.range (n + 1), error i omega
  have hsum_measurable {f : ℕ → Omega → ℝ} (hf : StronglyAdapted filtration f) :
      StronglyMeasurable[filtration n]
        (fun omega => ∑ i ∈ Finset.range (n + 1), f i omega) := by
    convert Finset.stronglyMeasurable_sum (Finset.range (n + 1)) (fun i hi =>
      (hf i).mono (filtration.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) using 1
    funext omega
    simp
  have hrest_measurable : StronglyMeasurable[filtration n] rest :=
    (hsum_measurable hloss_adapted).sub (hsum_measurable herror_adapted)
  have hrest_integrable : Integrable rest mu :=
    (integrable_sum_range hloss_integrable (n + 1)).sub
      (integrable_sum_range herror_integrable (n + 1))
  have hsucc : randomDescentControl potential loss error (n + 1) =
      fun omega => potential (n + 1) omega + rest omega := by
    funext omega
    dsimp [randomDescentControl, rest]
    ring
  calc
    mu[randomDescentControl potential loss error (n + 1) | filtration n] =ᵐ[mu]
        mu[potential (n + 1) | filtration n] + rest := by
      rw [hsucc]
      exact (condExp_add (hpotential_integrable (n + 1)) hrest_integrable _).trans (by
        filter_upwards [] with omega
        rw [condExp_of_stronglyMeasurable (filtration.le n) hrest_measurable hrest_integrable])
    _ ≤ᵐ[mu] fun omega =>
        (potential n omega + error n omega - loss n omega) + rest omega := by
      filter_upwards [hstep n] with omega homega
      change mu[potential (n + 1) | filtration n] omega + rest omega ≤
        potential n omega + error n omega - loss n omega + rest omega
      linarith
    _ =ᵐ[mu] randomDescentControl potential loss error n := by
      filter_upwards [] with omega
      dsimp [randomDescentControl, rest]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ring

private theorem ae_tendsto_of_nonneg_supermartingale
    {Omega : Type*} {mOmega : MeasurableSpace Omega} {mu : Measure Omega}
    [IsFiniteMeasure mu]
    {filtration : Filtration (Ω := Omega) ℕ mOmega} {control : ℕ → Omega → ℝ}
    (hcontrol : Supermartingale control filtration mu)
    (hnonneg : ∀ n, ∀ᵐ omega ∂mu, 0 ≤ control n omega) :
    ∀ᵐ omega ∂mu, ∃ limit : ℝ,
      Tendsto (fun n => control n omega) atTop (nhds limit) := by
  have hnorm : ∀ n, eLpNorm (control n) 1 mu ≤
      ENNReal.ofReal (∫ omega, control 0 omega ∂mu) := by
    intro n
    have hintegral : (∫ omega, control n omega ∂mu) ≤
        ∫ omega, control 0 omega ∂mu := by
      simpa using hcontrol.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    calc
      eLpNorm (control n) 1 mu =
          ∫⁻ omega, ENNReal.ofReal (control n omega) ∂mu := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        apply lintegral_congr_ae
        filter_upwards [hnonneg n] with omega homega
        rw [Real.enorm_eq_ofReal homega]
      _ = ENNReal.ofReal (∫ omega, control n omega ∂mu) :=
        (ofReal_integral_eq_lintegral_ofReal (hcontrol.integrable n) (hnonneg n)).symm
      _ ≤ ENNReal.ofReal (∫ omega, control 0 omega ∂mu) :=
        ENNReal.ofReal_le_ofReal hintegral
  have hinit : 0 ≤ ∫ omega, control 0 omega ∂mu := integral_nonneg_of_ae (hnonneg 0)
  let R : ℝ≥0 := ⟨∫ omega, control 0 omega ∂mu, hinit⟩
  have htendsto := hcontrol.neg.exists_ae_tendsto_of_bdd (R := R) (by
    intro n
    simpa only [Pi.neg_apply, eLpNorm_neg, ENNReal.ofReal_eq_coe_nnreal hinit] using hnorm n)
  filter_upwards [htendsto] with omega ⟨limit, hlimit⟩
  exact ⟨-limit, by simpa only [Pi.neg_apply, neg_neg] using hlimit.neg⟩

/--
Conditional additive descent with pathwise summable adapted errors gives a finite
potential limit and pathwise summability of the nonnegative losses.

The stopping time uses the cumulative error through the current index, which is
measurable in the current filtration. It stops the compensation before that
error is added; no future error is used in the stopping decision.
-/
theorem ae_tendsto_potential_and_summable_loss_of_random_condExp_descent
    {Omega : Type*} {mOmega : MeasurableSpace Omega} {mu : Measure Omega}
    [IsProbabilityMeasure mu]
    {filtration : Filtration (Ω := Omega) ℕ mOmega}
    {potential loss error : ℕ → Omega → ℝ}
    (hpotential_adapted : StronglyAdapted filtration potential)
    (hloss_adapted : StronglyAdapted filtration loss)
    (herror_adapted : StronglyAdapted filtration error)
    (hpotential_integrable : ∀ n, Integrable (potential n) mu)
    (hloss_integrable : ∀ n, Integrable (loss n) mu)
    (herror_integrable : ∀ n, Integrable (error n) mu)
    (hpotential_nonneg : ∀ n, ∀ᵐ omega ∂mu, 0 ≤ potential n omega)
    (hloss_nonneg : ∀ n, ∀ᵐ omega ∂mu, 0 ≤ loss n omega)
    (herror_nonneg : ∀ n, ∀ᵐ omega ∂mu, 0 ≤ error n omega)
    (hstep : ∀ n, mu[potential (n + 1) | filtration n] ≤ᵐ[mu]
      fun omega => potential n omega + error n omega - loss n omega)
    (herror : ∀ᵐ omega ∂mu, Summable (fun n => error n omega)) :
    ∀ᵐ omega ∂mu, (∃ limit : ℝ,
      Tendsto (fun n => potential n omega) atTop (nhds limit)) ∧
      Summable (fun n => loss n omega) := by
  let q := randomDescentControl potential loss error
  let budget : ℕ → Omega → ℝ := fun n omega =>
    ∑ i ∈ Finset.range (n + 1), error i omega
  let stop : ℕ → Omega → WithTop ℕ := fun K => hittingAfter budget (Set.Ioi (K : ℝ)) 0
  have hq : Supermartingale q filtration mu :=
    supermartingale_randomDescentControl hpotential_adapted hloss_adapted herror_adapted
      hpotential_integrable hloss_integrable herror_integrable hstep
  have hbudget : StronglyAdapted filtration budget := by
    intro n
    convert Finset.stronglyMeasurable_sum (Finset.range (n + 1)) (fun i hi =>
      (herror_adapted i).mono
        (filtration.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) using 1
    funext omega
    simp [budget]
  have hstop (K : ℕ) : IsStoppingTime filtration (stop K) :=
    hbudget.adapted.isStoppingTime_hittingAfter measurableSet_Ioi
  have hlocalized (K : ℕ) : ∀ᵐ omega ∂mu, ∃ limit : ℝ,
      Tendsto (fun n => stoppedProcess q (stop K) n omega + (K : ℝ)) atTop (nhds limit) := by
    have hstopped : Supermartingale (stoppedProcess q (stop K)) filtration mu := by
      have h := (hq.neg.stoppedProcess (hstop K)).neg
      have heq : -stoppedProcess (-q) (stop K) = stoppedProcess q (stop K) := by
        funext n omega
        simp only [Pi.neg_apply, stoppedProcess, neg_neg]
      rw [heq] at h
      exact h
    have hcontrol : Supermartingale
        (fun n omega => stoppedProcess q (stop K) n omega + (K : ℝ)) filtration mu :=
      hstopped.add_martingale (martingale_const filtration mu (K : ℝ))
    apply ae_tendsto_of_nonneg_supermartingale hcontrol
    intro n
    filter_upwards [ae_all_iff.2 hpotential_nonneg, ae_all_iff.2 hloss_nonneg]
      with omega hpotential hloss
    have hbound (k : ℕ) (hk : (k : WithTop ℕ) ≤ stop K omega) :
        (∑ i ∈ Finset.range k, error i omega) ≤ (K : ℝ) := by
      cases k with
      | zero => simp
      | succ j =>
        have hj : (j : WithTop ℕ) < stop K omega :=
          lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hk
        have hnot := notMem_of_lt_hittingAfter hj (Nat.zero_le j)
        exact le_of_not_gt hnot
    have hnonneg (k : ℕ) (hk : (k : WithTop ℕ) ≤ stop K omega) : 0 ≤ q k omega + (K : ℝ) := by
      have hp := hpotential k
      have hl : 0 ≤ ∑ i ∈ Finset.range k, loss i omega :=
        Finset.sum_nonneg fun i _ => hloss i
      have he := hbound k hk
      dsimp [q, randomDescentControl]
      linarith
    cases hvalue : stop K omega with
    | top => simpa [stoppedProcess, hvalue] using hnonneg n (by simp [hvalue])
    | coe k =>
      have hk : ((min n k : ℕ) : WithTop ℕ) ≤ stop K omega := by
        rw [hvalue]
        exact WithTop.coe_le_coe.mpr (min_le_right n k)
      simpa [stoppedProcess, hvalue, ← WithTop.coe_min] using hnonneg (min n k) hk
  filter_upwards [ae_all_iff.2 hlocalized, herror, ae_all_iff.2 herror_nonneg,
    ae_all_iff.2 hpotential_nonneg, ae_all_iff.2 hloss_nonneg]
      with omega hlocalized_omega herror_omega herror_pos hpotential hloss
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' i, error i omega)
  have hstop_top : stop K omega = ⊤ := by
    apply hittingAfter_eq_top_iff.mpr
    intro j _
    change ¬ (K : ℝ) < ∑ i ∈ Finset.range (j + 1), error i omega
    exact not_lt_of_ge ((herror_omega.sum_le_tsum (Finset.range (j + 1))
      (fun i _ => herror_pos i)).trans hK)
  obtain ⟨limit, hlimit⟩ := hlocalized_omega K
  have hq_tendsto : Tendsto (fun n => q n omega) atTop (nhds (limit - (K : ℝ))) := by
    have h := hlimit.sub_const (K : ℝ)
    simpa [stoppedProcess, hstop_top] using h
  have he_tendsto := herror_omega.hasSum.tendsto_sum_nat
  have htotal : Tendsto
      (fun n => potential n omega + ∑ i ∈ Finset.range n, loss i omega) atTop
      (nhds (limit - (K : ℝ) + ∑' i, error i omega)) := by
    simpa only [q, randomDescentControl, sub_add_cancel] using hq_tendsto.add he_tendsto
  have hloss_summable : Summable (fun n => loss n omega) := by
    obtain ⟨upper, hupper⟩ := htotal.bddAbove_range
    apply summable_of_sum_range_le hloss (c := upper)
    intro n
    have ht := hupper ⟨n, rfl⟩
    linarith [hpotential n]
  refine ⟨⟨limit - (K : ℝ) + ∑' i, error i omega - ∑' i, loss i omega, ?_⟩,
    hloss_summable⟩
  have h := htotal.sub hloss_summable.hasSum.tendsto_sum_nat
  simpa using h

end GKGMM19IterativeLocalVoting

import GGSG19TopThree.GeneralSourceBridge
import GGSG19TopThree.MallowsBoundary
import GGSG19TopThree.ProofBridge

/-!
# Theorem 2: actual pairwise-error rate bridge

The source's Theorem 2 randomizes the K-Approval rule independently for each
voter, then compares the large-deviation rate of the resulting *pairwise
mistake probability* to that of one static rule.  `GeneralSourceBridge` proves
the closed-form extended-rate inequality, and `MallowsBoundary` already
constructs the actual randomized one-voter law.  This module supplies the
remaining boundary-aware identification between a ternary pairwise-error
sequence and the source closed form.

The final source-shaped theorem deliberately exposes the source scope which
the older algebra-only `PaperInterface` target suppresses: proper K cutoffs and
an oriented (higher-tier/lower-tier) pair.  It also represents the source's
uniform tie breaking at the pairwise level: a strict reversal is an error and
a score tie contributes one half of its probability.  The rate-preservation
step is a proved constant-factor sandwich, rather than an identification of a
tie-inclusive error event with the source error event.

`SupplementaryResults` imports this file for Theorem 2.
The rate calculation treats strict reversals and ties separately
and combines them under uniform tie breaking.
-/

open scoped BigOperators

namespace GGSG19TopThree

noncomputable section

open AppliedModelingLib
open AppliedModelingLib.Probability
open AppliedModelingLib.SocialChoice.Ranking

/--
Under a uniformly sampled full ranking, either member of a distinct candidate
pair precedes the other with probability one half.  The involution swaps their
positions and exchanges the two complementary order events.
-/
private theorem uniformTieRanking_pairwiseOrder_prob_eq_half
    {n : ℕ} (hi lo : Candidate n) (hne : hi ≠ lo) :
    pmfProb (PMF.uniformOfFintype (Ranking n))
        (fun tie => rankOf tie lo < rankOf tie hi) = (1 / 2 : ℝ) := by
  classical
  let p : Ranking n → Prop := fun tie => rankOf tie lo < rankOf tie hi
  have huniform : PMF.uniformOfFintype (Ranking n) =
      AppliedModelingLib.uniformPMF (Ranking n) := by
    ext tie
    simp [AppliedModelingLib.uniformPMF]
  rw [huniform]
  have hswap :
      pmfProb (AppliedModelingLib.uniformPMF (Ranking n)) p =
        pmfProb (AppliedModelingLib.uniformPMF (Ranking n)) (fun tie => ¬ p tie) := by
    apply AppliedModelingLib.pmfProb_uniformPMF_eq_of_comp_equiv
      (swapCandidatePositionsEquiv hi lo) p (fun tie => ¬ p tie)
    intro tie
    change
      rankOf (swapCandidatePositions tie hi lo) lo <
          rankOf (swapCandidatePositions tie hi lo) hi ↔
        ¬ rankOf tie lo < rankOf tie hi
    rw [rankOf_swapCandidatePositions_right, rankOf_swapCandidatePositions_left]
    constructor
    · intro h hreverse
      exact (lt_asymm h hreverse).elim
    · intro hnot
      have hrank_ne : rankOf tie hi ≠ rankOf tie lo := by
        intro heq
        exact hne (AppliedModelingLib.SocialChoice.Ranking.eq_of_rankOf_eq tie heq)
      exact lt_of_le_of_ne (le_of_not_gt hnot) hrank_ne
  have hcompl :=
    AppliedModelingLib.pmfProb_compl (AppliedModelingLib.uniformPMF (Ranking n)) p
  have hfixed :
      pmfProb (AppliedModelingLib.uniformPMF (Ranking n)) p =
        1 - pmfProb (AppliedModelingLib.uniformPMF (Ranking n)) p :=
    hswap.trans hcompl
  change pmfProb (AppliedModelingLib.uniformPMF (Ranking n)) p = (1 / 2 : ℝ)
  linarith

/--
The actual fixed-pair error probability induced by the source's full uniform
tie-ranking convention.  A fresh uniformly sampled `Ranking n` is the same
full tie object used by `rankingUniformTieSignalLaw`: a strict score reversal
is an error, and an equal score is resolved by that ranking's order of the
selected pair.
-/
noncomputable def fullUniformTiePairwiseErrorProb
    {n : ℕ} {Signal : Type*} [Fintype Signal]
    (law : PMF Signal) (hiScore loScore : Signal → ℝ)
    (hi lo : Candidate n) : ℕ → ℝ := by
  classical
  exact fun sampleSize =>
    let gap : Signal → ℝ := fun signal => hiScore signal - loScore signal
    let scoreSampleLaw := pmfProduct (Fin sampleSize) Signal law
    pmfProb
      (AppliedModelingLib.pmfProd scoreSampleLaw (PMF.uniformOfFintype (Ranking n)))
      (fun outcome =>
        finiteIidScoreSum gap outcome.1 < 0 ∨
          (finiteIidScoreSum gap outcome.1 = 0 ∧
            rankOf outcome.2 lo < rankOf outcome.2 hi))

/-- The three probabilities of a finite ternary score gap sum to one. -/
private theorem ternaryGap_probability_sum_one
    {Signal : Type*} [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (hiScore loScore : Signal → ℝ)
    {pUp pDown pZero : ℝ}
    (hscore :
      ∀ signal,
        hiScore signal - loScore signal = 1 ∨
          hiScore signal - loScore signal = 0 ∨
            hiScore signal - loScore signal = -1)
    (hUpProb :
      pmfProb law (fun signal => hiScore signal - loScore signal = 1) = pUp)
    (hDownProb :
      pmfProb law (fun signal => hiScore signal - loScore signal = -1) = pDown)
    (hZeroProb :
      pmfProb law (fun signal => hiScore signal - loScore signal = 0) = pZero) :
    pUp + pDown + pZero = 1 := by
  let gap : Signal → ℝ := fun signal => hiScore signal - loScore signal
  let up : Signal → Prop := fun signal => gap signal = 1
  let down : Signal → Prop := fun signal => gap signal = -1
  have hdisjoint : ∀ signal, up signal → down signal → False := by
    intro signal hup hdown
    change gap signal = 1 at hup
    change gap signal = -1 at hdown
    have h : (1 : ℝ) = -1 := hup.symm.trans hdown
    norm_num at h
  have hzero_event :
      pmfProb law (fun signal => gap signal = 0) =
        pmfProb law (fun signal => ¬ up signal ∧ ¬ down signal) := by
    refine pmfProb_congr law ?_
    intro signal
    constructor
    · intro hzero
      change gap signal = 0 at hzero
      constructor
      · intro hup
        change gap signal = 1 at hup
        have h : (1 : ℝ) = 0 := hup.symm.trans hzero
        norm_num at h
      · intro hdown
        change gap signal = -1 at hdown
        have h : (-1 : ℝ) = 0 := hdown.symm.trans hzero
        norm_num at h
    · rintro ⟨hnotUp, hnotDown⟩
      rcases hscore signal with hpos | hzero | hneg
      · apply False.elim
        apply hnotUp
        change gap signal = 1
        exact hpos
      · exact hzero
      · apply False.elim
        apply hnotDown
        change gap signal = -1
        exact hneg
  have hnot_up_down :
      pmfProb law (fun signal => ¬ up signal ∧ ¬ down signal) =
        1 - pUp - pDown := by
    simpa [up, down, gap, hUpProb, hDownProb] using
      (pmfProb_not_and_not_eq_one_sub_add_of_disjoint law up down hdisjoint)
  have hpzero : pZero = 1 - pUp - pDown := by
    calc
      pZero = pmfProb law (fun signal => gap signal = 0) := by
        simpa [gap] using hZeroProb.symm
      _ = pmfProb law (fun signal => ¬ up signal ∧ ¬ down signal) := hzero_event
      _ = 1 - pUp - pDown := hnot_up_down
  linarith

/--
Pairwise error probability after the source's uniform score-tie convention.
A strict reversal contributes one, while a score tie contributes one half:
under a uniform random order within a tied score class, either member of an
ordered pair is below the other with conditional probability one half.
-/
def uniformTiePairwiseErrorProb {Signal : Type*} [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (hiScore loScore : Signal → ℝ) (n : ℕ) : ℝ :=
  let gap : Signal → ℝ := fun signal => hiScore signal - loScore signal
  let μ := pmfProduct (Fin n) Signal law
  pmfProb μ (fun sample => finiteIidScoreSum gap sample < 0) +
    (1 / 2 : ℝ) * pmfProb μ (fun sample => finiteIidScoreSum gap sample = 0)

/--
The pairwise marginal of the source's full uniform tie ranking is exactly the
one-half-on-a-score-tie probability used by the rate proof.  Thus this is an
identity of finite-sample error probabilities, not merely an exponential-rate
sandwich.
-/
theorem fullUniformTiePairwiseErrorProb_eq_uniformTiePairwiseErrorProb
    {n : ℕ} {Signal : Type*} [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (hiScore loScore : Signal → ℝ)
    (hi lo : Candidate n) (hne : hi ≠ lo) :
    fullUniformTiePairwiseErrorProb law hiScore loScore hi lo =
      uniformTiePairwiseErrorProb law hiScore loScore := by
  funext sampleSize
  classical
  let gap : Signal → ℝ := fun signal => hiScore signal - loScore signal
  let scoreSampleLaw := pmfProduct (Fin sampleSize) Signal law
  let tieLaw := PMF.uniformOfFintype (Ranking n)
  let strict : (Fin sampleSize → Signal) → Prop :=
    fun sample => finiteIidScoreSum gap sample < 0
  let tied : (Fin sampleSize → Signal) → Prop :=
    fun sample => finiteIidScoreSum gap sample = 0
  let tieWrong : Ranking n → Prop := fun tie => rankOf tie lo < rankOf tie hi
  have htie : pmfProb tieLaw tieWrong = (1 / 2 : ℝ) := by
    simpa [tieLaw, tieWrong] using
      (uniformTieRanking_pairwiseOrder_prob_eq_half hi lo hne)
  have hdisjoint : ∀ outcome : (Fin sampleSize → Signal) × Ranking n,
      strict outcome.1 → tied outcome.1 ∧ tieWrong outcome.2 → False := by
    intro outcome hstrict htied
    linarith [hstrict, htied.1]
  change
    pmfProb (AppliedModelingLib.pmfProd scoreSampleLaw tieLaw)
        (fun outcome => strict outcome.1 ∨ tied outcome.1 ∧ tieWrong outcome.2) =
      pmfProb scoreSampleLaw strict + (1 / 2 : ℝ) * pmfProb scoreSampleLaw tied
  calc
    pmfProb (AppliedModelingLib.pmfProd scoreSampleLaw tieLaw)
        (fun outcome => strict outcome.1 ∨ tied outcome.1 ∧ tieWrong outcome.2) =
        pmfProb (AppliedModelingLib.pmfProd scoreSampleLaw tieLaw)
            (fun outcome => strict outcome.1) +
          pmfProb (AppliedModelingLib.pmfProd scoreSampleLaw tieLaw)
            (fun outcome => tied outcome.1 ∧ tieWrong outcome.2) :=
      AppliedModelingLib.pmfProb_or_eq_add_of_disjoint
        (AppliedModelingLib.pmfProd scoreSampleLaw tieLaw)
        (fun outcome => strict outcome.1)
        (fun outcome => tied outcome.1 ∧ tieWrong outcome.2) hdisjoint
    _ = pmfProb scoreSampleLaw strict +
          pmfProb scoreSampleLaw tied * pmfProb tieLaw tieWrong := by
      rw [AppliedModelingLib.pmfProb_pmfProd_fst_eq scoreSampleLaw tieLaw strict,
        AppliedModelingLib.pmfProb_pmfProd_and_eq_mul_pmfProb
          scoreSampleLaw tieLaw tied tieWrong]
    _ = pmfProb scoreSampleLaw strict +
          (1 / 2 : ℝ) * pmfProb scoreSampleLaw tied := by
      rw [htie]
      ring

/--
The uniform-tie pairwise error is between one half and one times the
tie-inclusive left-tail error.  Thus uniform tie breaking preserves every
finite exponential rate and the eventually-zero boundary.
-/
theorem uniformTiePairwiseErrorProb_const_sandwich
    {Signal : Type*} [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (hiScore loScore : Signal → ℝ) (n : ℕ) :
    (1 / 2 : ℝ) * pairwiseScoringErrorProb law hiScore loScore n ≤
      uniformTiePairwiseErrorProb law hiScore loScore n ∧
    uniformTiePairwiseErrorProb law hiScore loScore n ≤
      pairwiseScoringErrorProb law hiScore loScore n := by
  classical
  let gap : Signal → ℝ := fun signal => hiScore signal - loScore signal
  let μ := pmfProduct (Fin n) Signal law
  let strict : ℝ :=
    pmfProb μ (fun sample => finiteIidScoreSum gap sample < 0)
  let tied : ℝ :=
    pmfProb μ (fun sample => finiteIidScoreSum gap sample = 0)
  let tail : ℝ :=
    pmfProb μ (fun sample => finiteIidScoreSum gap sample ≤ 0)
  have hdisjoint : ∀ sample : Fin n → Signal, finiteIidScoreSum gap sample < 0 →
      finiteIidScoreSum gap sample = 0 → False := by
    intro sample hlt heq
    rw [heq] at hlt
    exact lt_irrefl 0 hlt
  have htail : tail = strict + tied := by
    calc
      tail = pmfProb μ (fun sample =>
          finiteIidScoreSum gap sample < 0 ∨ finiteIidScoreSum gap sample = 0) := by
        refine pmfProb_congr μ ?_
        intro sample
        constructor
        · intro hle
          exact lt_or_eq_of_le hle
        · rintro (hlt | heq)
          · exact hlt.le
          · exact le_of_eq heq
      _ = strict + tied := by
        exact pmfProb_or_eq_add_of_disjoint μ
          (fun sample => finiteIidScoreSum gap sample < 0)
          (fun sample => finiteIidScoreSum gap sample = 0) hdisjoint
  have hstrict_nonneg : 0 ≤ strict := by
    exact pmfProb_nonneg μ (fun sample => finiteIidScoreSum gap sample < 0)
  have htied_nonneg : 0 ≤ tied := by
    exact pmfProb_nonneg μ (fun sample => finiteIidScoreSum gap sample = 0)
  have hineq :
      (1 / 2 : ℝ) * tail ≤ strict + (1 / 2 : ℝ) * tied ∧
      strict + (1 / 2 : ℝ) * tied ≤ tail := by
    rw [htail]
    constructor <;> nlinarith
  simpa only [uniformTiePairwiseErrorProb, pairwiseScoringErrorProb,
    finiteIidScoreGapLeftTailProb, finiteIidScoreLeftTailProb,
    gap, μ, strict, tied, tail] using hineq

private theorem uniformTiePairwiseErrorProb_nonneg
    {Signal : Type*} [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (hiScore loScore : Signal → ℝ) (n : ℕ) :
    0 ≤ uniformTiePairwiseErrorProb law hiScore loScore n := by
  unfold uniformTiePairwiseErrorProb
  exact add_nonneg
    (pmfProb_nonneg _ _)
    (mul_nonneg (by norm_num) (pmfProb_nonneg _ _))

/--
Boundary-aware exact rate for a finite ternary score gap.  This is the source
rate convention: a deterministic eventually-error-free boundary has extended
rate `⊤`; otherwise the real closed form is the actual iid error exponent.
-/
theorem approvalPairwiseError_hasExtendedExponentialRate_at_extendedRate_of_ternary_scores
    {Signal : Type*} [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (hiScore loScore : Signal → ℝ)
    {pUp pDown pZero : ℝ}
    (hle : pDown ≤ pUp)
    (hscore :
      ∀ signal,
        hiScore signal - loScore signal = 1 ∨
          hiScore signal - loScore signal = 0 ∨
            hiScore signal - loScore signal = -1)
    (hUpProb :
      pmfProb law (fun signal => hiScore signal - loScore signal = 1) = pUp)
    (hDownProb :
      pmfProb law (fun signal => hiScore signal - loScore signal = -1) = pDown)
    (hZeroProb :
      pmfProb law (fun signal => hiScore signal - loScore signal = 0) = pZero) :
    HasExtendedExponentialRate
      (pairwiseScoringErrorProb law hiScore loScore)
      (approvalPairwiseExtendedRate pUp pDown) := by
  classical
  have hsum := ternaryGap_probability_sum_one law hiScore loScore
    hscore hUpProb hDownProb hZeroProb
  have hDown_nonneg : 0 ≤ pDown := by
    rw [← hDownProb]
    exact pmfProb_nonneg law (fun signal => hiScore signal - loScore signal = -1)
  have hZero_nonneg : 0 ≤ pZero := by
    rw [← hZeroProb]
    exact pmfProb_nonneg law (fun signal => hiScore signal - loScore signal = 0)
  by_cases hDown_pos : 0 < pDown
  · have hUp_pos : 0 < pUp := lt_of_lt_of_le hDown_pos hle
    have hbase_pos : 0 < approvalPairwiseBase pUp pDown :=
      approvalPairwiseBase_pos_of_pos_sum_le hUp_pos hDown_pos (by linarith)
    rw [approvalPairwiseExtendedRate, if_neg (ne_of_gt hbase_pos)]
    exact HasExtendedExponentialRate.finite
      (approvalPairwiseError_exponentialRateCertificate_of_ternary_scores
        law hiScore loScore hUp_pos hDown_pos hle hscore hUpProb hDownProb).has_rate
  · have hDown_zero : pDown = 0 :=
      le_antisymm (le_of_not_gt hDown_pos) hDown_nonneg
    have hDownZero :
        pmfProb law (fun signal => hiScore signal - loScore signal = -1) = 0 := by
      simpa [hDown_zero] using hDownProb
    by_cases hZero_pos : 0 < pZero
    · have hbase_eq : approvalPairwiseBase pUp pDown = pZero := by
        rw [hDown_zero, approvalPairwiseBase_zero_down_eq_one_sub_up]
        linarith
      rw [approvalPairwiseExtendedRate, hbase_eq, if_neg (ne_of_gt hZero_pos),
        hDown_zero]
      exact HasExtendedExponentialRate.finite
        (approvalPairwiseError_exponentialRateCertificate_of_ternary_scores_down_zero
          law hiScore loScore hscore hUpProb hZeroProb hZero_pos hDownZero).has_rate
    · have hZero_zero : pZero = 0 :=
        le_antisymm (le_of_not_gt hZero_pos) hZero_nonneg
      have hbase_zero : approvalPairwiseBase pUp pDown = 0 := by
        rw [hDown_zero, approvalPairwiseBase_zero_down_eq_one_sub_up]
        have hpUp_one : pUp = 1 := by linarith
        rw [hpUp_one]
        norm_num
      rw [approvalPairwiseExtendedRate, hbase_zero]
      simp only
      exact HasExtendedExponentialRate.infinite
        (approvalPairwiseError_eventually_zero_of_ternary_scores_down_zero_zero_zero
          law hiScore loScore hscore
          (by simpa [hZero_zero] using hZeroProb) hDownZero)

private theorem uniformTiePairwiseError_exponentialRateCertificate_of_const_sandwich
    {Signal : Type*} [Fintype Signal] [DecidableEq Signal]
    {rate : ℝ} (law : PMF Signal) (hiScore loScore : Signal → ℝ)
    (h : ExponentialRateCertificate (pairwiseScoringErrorProb law hiScore loScore) rate) :
    ExponentialRateCertificate (uniformTiePairwiseErrorProb law hiScore loScore) rate := by
  apply ExponentialRateCertificate.of_eventually_const_sandwich h
    (lower := (1 / 2 : ℝ)) (upper := 1)
  · norm_num
  · norm_num
  · filter_upwards [Filter.Eventually.of_forall
      (uniformTiePairwiseErrorProb_const_sandwich law hiScore loScore)] with n hsandwich
    simpa using hsandwich

/--
Exact extended rate for the source's uniform-tie pairwise error.  This is the
same rate as the tie-inclusive left-tail proxy, but is proved by the explicit
one-half/one sandwich rather than by conflating the two finite-sample events.
-/
theorem uniformTiePairwiseError_hasExtendedExponentialRate_at_extendedRate_of_ternary_scores
    {Signal : Type*} [Fintype Signal] [DecidableEq Signal]
    (law : PMF Signal) (hiScore loScore : Signal → ℝ)
    {pUp pDown pZero : ℝ}
    (hle : pDown ≤ pUp)
    (hscore :
      ∀ signal,
        hiScore signal - loScore signal = 1 ∨
          hiScore signal - loScore signal = 0 ∨
            hiScore signal - loScore signal = -1)
    (hUpProb :
      pmfProb law (fun signal => hiScore signal - loScore signal = 1) = pUp)
    (hDownProb :
      pmfProb law (fun signal => hiScore signal - loScore signal = -1) = pDown)
    (hZeroProb :
      pmfProb law (fun signal => hiScore signal - loScore signal = 0) = pZero) :
    HasExtendedExponentialRate
      (uniformTiePairwiseErrorProb law hiScore loScore)
      (approvalPairwiseExtendedRate pUp pDown) := by
  classical
  have hsum := ternaryGap_probability_sum_one law hiScore loScore
    hscore hUpProb hDownProb hZeroProb
  have hDown_nonneg : 0 ≤ pDown := by
    rw [← hDownProb]
    exact pmfProb_nonneg law (fun signal => hiScore signal - loScore signal = -1)
  have hZero_nonneg : 0 ≤ pZero := by
    rw [← hZeroProb]
    exact pmfProb_nonneg law (fun signal => hiScore signal - loScore signal = 0)
  by_cases hDown_pos : 0 < pDown
  · have hUp_pos : 0 < pUp := lt_of_lt_of_le hDown_pos hle
    have hbase_pos : 0 < approvalPairwiseBase pUp pDown :=
      approvalPairwiseBase_pos_of_pos_sum_le hUp_pos hDown_pos (by linarith)
    rw [approvalPairwiseExtendedRate, if_neg (ne_of_gt hbase_pos)]
    exact HasExtendedExponentialRate.finite
      (uniformTiePairwiseError_exponentialRateCertificate_of_const_sandwich
        law hiScore loScore
        (approvalPairwiseError_exponentialRateCertificate_of_ternary_scores
          law hiScore loScore hUp_pos hDown_pos hle hscore hUpProb hDownProb)).has_rate
  · have hDown_zero : pDown = 0 :=
      le_antisymm (le_of_not_gt hDown_pos) hDown_nonneg
    have hDownZero :
        pmfProb law (fun signal => hiScore signal - loScore signal = -1) = 0 := by
      simpa [hDown_zero] using hDownProb
    by_cases hZero_pos : 0 < pZero
    · have hbase_eq : approvalPairwiseBase pUp pDown = pZero := by
        rw [hDown_zero, approvalPairwiseBase_zero_down_eq_one_sub_up]
        linarith
      rw [approvalPairwiseExtendedRate, hbase_eq, if_neg (ne_of_gt hZero_pos),
        hDown_zero]
      exact HasExtendedExponentialRate.finite
        (uniformTiePairwiseError_exponentialRateCertificate_of_const_sandwich
          law hiScore loScore
          (approvalPairwiseError_exponentialRateCertificate_of_ternary_scores_down_zero
            law hiScore loScore hscore hUpProb hZeroProb hZero_pos hDownZero)).has_rate
    · have hZero_zero : pZero = 0 :=
        le_antisymm (le_of_not_gt hZero_pos) hZero_nonneg
      have hbase_zero : approvalPairwiseBase pUp pDown = 0 := by
        rw [hDown_zero, approvalPairwiseBase_zero_down_eq_one_sub_up]
        have hpUp_one : pUp = 1 := by linarith
        rw [hpUp_one]
        norm_num
      rw [approvalPairwiseExtendedRate, hbase_zero]
      simp only
      apply HasExtendedExponentialRate.infinite
      filter_upwards
        [approvalPairwiseError_eventually_zero_of_ternary_scores_down_zero_zero_zero
          law hiScore loScore hscore
          (by simpa [hZero_zero] using hZeroProb) hDownZero]
        with n htail_zero
      have hsandwich :=
        (uniformTiePairwiseErrorProb_const_sandwich law hiScore loScore n).2
      apply le_antisymm
      · simpa [htail_zero] using hsandwich
      · exact uniformTiePairwiseErrorProb_nonneg law hiScore loScore n

/-- Exact extended source rate for an oriented static K-Approval pair. -/
theorem kApprovalPairwiseError_hasExtendedExponentialRate_at_approvalPairwiseExtendedRate
    {n : ℕ} (law : PMF (Ranking n)) (K : ℕ) (hi lo : Candidate n)
    (hle : kApprovalPairDownProb law K hi lo ≤ kApprovalPairUpProb law K hi lo) :
    HasExtendedExponentialRate
      (pairwiseScoringErrorProb law
        (fun ranking => kApprovalScore K ranking hi)
        (fun ranking => kApprovalScore K ranking lo))
      (approvalPairwiseExtendedRate
        (kApprovalPairUpProb law K hi lo)
        (kApprovalPairDownProb law K hi lo)) := by
  apply approvalPairwiseError_hasExtendedExponentialRate_at_extendedRate_of_ternary_scores
    law
    (fun ranking => kApprovalScore K ranking hi)
    (fun ranking => kApprovalScore K ranking lo)
    hle
  · intro ranking
    exact kApprovalScore_gap_ternary K ranking hi lo
  · exact (kApprovalPairUpProb_eq_score_gap_one law K hi lo).symm
  · exact (kApprovalPairDownProb_eq_score_gap_neg_one law K hi lo).symm
  · rfl

/-- Exact extended source rate for an oriented static K-Approval pair with uniform ties. -/
theorem kApprovalUniformTiePairwiseError_hasExtendedExponentialRate_at_approvalPairwiseExtendedRate
    {n : ℕ} (law : PMF (Ranking n)) (K : ℕ) (hi lo : Candidate n)
    (hle : kApprovalPairDownProb law K hi lo ≤ kApprovalPairUpProb law K hi lo) :
    HasExtendedExponentialRate
      (uniformTiePairwiseErrorProb law
        (fun ranking => kApprovalScore K ranking hi)
        (fun ranking => kApprovalScore K ranking lo))
      (approvalPairwiseExtendedRate
        (kApprovalPairUpProb law K hi lo)
        (kApprovalPairDownProb law K hi lo)) := by
  apply uniformTiePairwiseError_hasExtendedExponentialRate_at_extendedRate_of_ternary_scores
    law
    (fun ranking => kApprovalScore K ranking hi)
    (fun ranking => kApprovalScore K ranking lo)
    hle
  · intro ranking
    exact kApprovalScore_gap_ternary K ranking hi lo
  · exact (kApprovalPairUpProb_eq_score_gap_one law K hi lo).symm
  · exact (kApprovalPairDownProb_eq_score_gap_neg_one law K hi lo).symm
  · rfl

/-- Exact extended source rate for the actual per-voter randomized K-Approval law. -/
theorem randomizedKApprovalPairwiseError_hasExtendedExponentialRate_at_mixedRate
    {n : ℕ} {Rule : Type*} [Fintype Rule] [DecidableEq Rule]
    (law : PMF (Ranking n)) (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hi lo : Candidate n)
    (hordered : ∀ rule,
      kApprovalPairDownProb law (K rule) hi lo ≤
        kApprovalPairUpProb law (K rule) hi lo) :
    HasExtendedExponentialRate
      (pairwiseScoringErrorProb
        (randomizedKApprovalSamplingLaw law weight hweight hsum)
        (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 hi)
        (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 lo))
      (approvalPairwiseExtendedRate
        (∑ rule : Rule, weight rule * kApprovalPairUpProb law (K rule) hi lo)
        (∑ rule : Rule, weight rule * kApprovalPairDownProb law (K rule) hi lo)) := by
  apply approvalPairwiseError_hasExtendedExponentialRate_at_extendedRate_of_ternary_scores
    (randomizedKApprovalSamplingLaw law weight hweight hsum)
    (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 hi)
    (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 lo)
    (randomizedKApproval_mixedPairDownProb_le_upProb
      law K weight hweight hi lo hordered)
  · intro signal
    exact kApprovalScore_gap_ternary (K signal.1) signal.2 hi lo
  · exact randomizedKApprovalSamplingLaw_upProb law K weight hweight hsum hi lo
  · exact randomizedKApprovalSamplingLaw_downProb law K weight hweight hsum hi lo
  · rfl

/--
Exact extended source rate for the actual per-voter randomized K-Approval law
when score ties are broken uniformly at the pairwise level.
-/
theorem randomizedKApprovalUniformTiePairwiseError_hasExtendedExponentialRate_at_mixedRate
    {n : ℕ} {Rule : Type*} [Fintype Rule] [DecidableEq Rule]
    (law : PMF (Ranking n)) (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hi lo : Candidate n)
    (hordered : ∀ rule,
      kApprovalPairDownProb law (K rule) hi lo ≤
        kApprovalPairUpProb law (K rule) hi lo) :
    HasExtendedExponentialRate
      (uniformTiePairwiseErrorProb
        (randomizedKApprovalSamplingLaw law weight hweight hsum)
        (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 hi)
        (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 lo))
      (approvalPairwiseExtendedRate
        (∑ rule : Rule, weight rule * kApprovalPairUpProb law (K rule) hi lo)
        (∑ rule : Rule, weight rule * kApprovalPairDownProb law (K rule) hi lo)) := by
  apply uniformTiePairwiseError_hasExtendedExponentialRate_at_extendedRate_of_ternary_scores
    (randomizedKApprovalSamplingLaw law weight hweight hsum)
    (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 hi)
    (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 lo)
    (randomizedKApproval_mixedPairDownProb_le_upProb
      law K weight hweight hi lo hordered)
  · intro signal
    exact kApprovalScore_gap_ternary (K signal.1) signal.2 hi lo
  · exact randomizedKApprovalSamplingLaw_upProb law K weight hweight hsum hi lo
  · exact randomizedKApprovalSamplingLaw_downProb law K weight hweight hsum hi lo
  · rfl

/--
The source's actual randomized K-Approval pairwise error sequence, with
uniform score-tie breaking. Classical decidable equality enumerates the finite
rule menu internally, so that implementation device is not exposed in a
source-facing theorem boundary.
-/
noncomputable def randomizedKApprovalUniformTiePairwiseErrorProb
    {n : ℕ} {Rule : Type*} [Fintype Rule]
    (law : PMF (Ranking n)) (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hi lo : Candidate n) : ℕ → ℝ := by
  classical
  exact uniformTiePairwiseErrorProb
    (randomizedKApprovalSamplingLaw law weight hweight hsum)
    (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 hi)
    (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 lo)

/--
The source-level randomized K-Approval error sequence with its literal full
uniform tie ranking.  As for the existing marginal wrapper, classical
decidable equality enumerates the finite rule menu internally and is not a
source-facing premise.
-/
noncomputable def randomizedKApprovalFullUniformTiePairwiseErrorProb
    {n : ℕ} {Rule : Type*} [Fintype Rule]
    (law : PMF (Ranking n)) (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hi lo : Candidate n) : ℕ → ℝ := by
  classical
  exact fullUniformTiePairwiseErrorProb
    (randomizedKApprovalSamplingLaw law weight hweight hsum)
    (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 hi)
    (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 lo)
    hi lo

/--
The full uniform-tie randomized sequence has the existing one-half-on-tie
marginal representation at every finite sample size.
-/
theorem randomizedKApprovalFullUniformTiePairwiseErrorProb_eq_uniformTie
    {n : ℕ} {Rule : Type*} [Fintype Rule]
    (law : PMF (Ranking n)) (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hi lo : Candidate n) (hne : hi ≠ lo) :
    randomizedKApprovalFullUniformTiePairwiseErrorProb
        law K weight hweight hsum hi lo =
      randomizedKApprovalUniformTiePairwiseErrorProb
        law K weight hweight hsum hi lo := by
  classical
  simpa [randomizedKApprovalFullUniformTiePairwiseErrorProb,
    randomizedKApprovalUniformTiePairwiseErrorProb] using
    (fullUniformTiePairwiseErrorProb_eq_uniformTiePairwiseErrorProb
      (randomizedKApprovalSamplingLaw law weight hweight hsum)
      (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 hi)
      (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 lo)
      hi lo hne)

/--
The source's strict top-prefix condition makes every proper K-Approval rule
orient a higher-tier/lower-tier pair correctly.  This is the direct bridge
from Proposition 1's design-invariance condition to the `t^j_ij < t^i_ij`
premise used by Propositions 2--3 and Theorem 2.
-/
theorem strictTopPrefixDominance_kApprovalPairDownProb_lt_upProb
    {n : ℕ} (law : PMF (Ranking n)) (K : ℕ) (hi lo : Candidate n)
    (hK_pos : 0 < K) (hK_lt : K < n + 2)
    (hdominance : StrictTopPrefixDominance (rankingTopPrefixProb law) hi lo) :
    kApprovalPairDownProb law K hi lo < kApprovalPairUpProb law K hi lo := by
  let cut : RankingProperPrefixCut n := ⟨K - 1, by omega⟩
  have htop : rankingTopPrefixProb law lo cut <
      rankingTopPrefixProb law hi cut := hdominance cut
  have hcut_hi :
      rankingTopPrefixProb law hi cut =
        pmfProb law (fun ranking => approvedByK K ranking hi) := by
    unfold rankingTopPrefixProb prefixProbFromEvent rankingInTopPrefix approvedByK
    refine pmfProb_congr law ?_
    intro ranking
    change (rankOf ranking hi).val ≤ cut.val ↔ (rankOf ranking hi).val < K
    change (rankOf ranking hi).val ≤ K - 1 ↔ (rankOf ranking hi).val < K
    omega
  have hcut_lo :
      rankingTopPrefixProb law lo cut =
        pmfProb law (fun ranking => approvedByK K ranking lo) := by
    unfold rankingTopPrefixProb prefixProbFromEvent rankingInTopPrefix approvedByK
    refine pmfProb_congr law ?_
    intro ranking
    change (rankOf ranking lo).val ≤ cut.val ↔ (rankOf ranking lo).val < K
    change (rankOf ranking lo).val ≤ K - 1 ↔ (rankOf ranking lo).val < K
    omega
  have happroved :
      pmfProb law (fun ranking => approvedByK K ranking lo) <
        pmfProb law (fun ranking => approvedByK K ranking hi) := by
    rw [← hcut_lo, ← hcut_hi]
    exact htop
  have hgap_pos :
      0 < pmfExp law
        (fun ranking => kApprovalScore K ranking hi - kApprovalScore K ranking lo) := by
    rw [pmfExp_sub]
    change 0 <
      pmfProb law (fun ranking => approvedByK K ranking hi) -
        pmfProb law (fun ranking => approvedByK K ranking lo)
    linarith
  rw [kApprovalScoreGap_pmfExp_eq_upProb_sub_downProb] at hgap_pos
  linarith

/--
Theorem 2 for the source's pairwise uniform-tie convention.  `hproper` states
that every member of the finite randomized menu is a proper K-Approval cutoff;
`hdominance` is the source's ordered cross-tier asymptotic-design-invariance
condition.  No optimality assumption is used.

The source describes a full uniform ranking of each score-tie class.  This
lower-level theorem uses its pairwise marginal (one half on a score tie); the
source-facing theorem below identifies that marginal with the full uniform
tie-ranking error probability at every finite sample size.
-/
theorem source_theorem2_uniformTie_fixedPair_noRandomizationImprovement
    {n : ℕ} {Rule : Type*} [Fintype Rule] [Nonempty Rule] [DecidableEq Rule]
    (law : PMF (Ranking n)) (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hi lo : Candidate n)
    (hproper : ∀ rule, 0 < K rule ∧ K rule < n + 2)
    (hdominance : StrictTopPrefixDominance (rankingTopPrefixProb law) hi lo) :
    ∃ rule : Rule,
      HasExtendedExponentialRate
        (uniformTiePairwiseErrorProb
          (randomizedKApprovalSamplingLaw law weight hweight hsum)
          (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 hi)
          (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 lo))
        (approvalPairwiseExtendedRate
          (∑ rule : Rule, weight rule * kApprovalPairUpProb law (K rule) hi lo)
          (∑ rule : Rule, weight rule * kApprovalPairDownProb law (K rule) hi lo)) ∧
      HasExtendedExponentialRate
        (uniformTiePairwiseErrorProb law
          (fun ranking => kApprovalScore (K rule) ranking hi)
          (fun ranking => kApprovalScore (K rule) ranking lo))
        (approvalPairwiseExtendedRate
          (kApprovalPairUpProb law (K rule) hi lo)
          (kApprovalPairDownProb law (K rule) hi lo)) ∧
      approvalPairwiseExtendedRate
          (∑ candidate : Rule,
            weight candidate * kApprovalPairUpProb law (K candidate) hi lo)
          (∑ candidate : Rule,
            weight candidate * kApprovalPairDownProb law (K candidate) hi lo) ≤
        approvalPairwiseExtendedRate
          (kApprovalPairUpProb law (K rule) hi lo)
          (kApprovalPairDownProb law (K rule) hi lo) := by
  have hordered : ∀ rule,
      kApprovalPairDownProb law (K rule) hi lo ≤
        kApprovalPairUpProb law (K rule) hi lo := by
    intro rule
    exact le_of_lt
      (strictTopPrefixDominance_kApprovalPairDownProb_lt_upProb
        law (K rule) hi lo (hproper rule).1 (hproper rule).2 hdominance)
  rcases source_randomizedKApproval_extendedRate_le_static
      law K weight hweight hsum hi lo with ⟨rule, hcompare⟩
  exact ⟨rule,
    randomizedKApprovalUniformTiePairwiseError_hasExtendedExponentialRate_at_mixedRate
      law K weight hweight hsum hi lo hordered,
    kApprovalUniformTiePairwiseError_hasExtendedExponentialRate_at_approvalPairwiseExtendedRate
      law (K rule) hi lo (hordered rule),
    hcompare⟩

/--
Theorem 2 under the source's global design-invariance premise, specialized to
one selected higher-tier/lower-tier pair.  Proposition 1 turns that source
premise into the strict top-prefix dominance required by the fixed-pair rate
theorem above; no unrecorded orientation assumption is added.  For the source
tier reading, `targetPrefix stage` is instantiated by a cumulative upper-tier
prefix.  The formal implication remains valid for any family of selected sets,
but that broader carrier is not itself a representation of source tiers.
-/
theorem source_theorem2_uniformTie_crossTier_noRandomizationImprovement
    {n Stage : ℕ} {Rule : Type*}
    [Fintype Rule] [Nonempty Rule] [DecidableEq Rule]
    (law : PMF (Ranking n))
    (targetPrefix : Fin Stage → Finset (Candidate n))
    (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hdesignInvariant : PropositionOneUniformTieConsistency law targetPrefix)
    (stage : Fin Stage) (hi lo : Candidate n)
    (hhi : hi ∈ targetPrefix stage) (hlo : lo ∉ targetPrefix stage)
    (hproper : ∀ rule, 0 < K rule ∧ K rule < n + 2) :
    ∃ rule : Rule,
      HasExtendedExponentialRate
        (uniformTiePairwiseErrorProb
          (randomizedKApprovalSamplingLaw law weight hweight hsum)
          (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 hi)
          (fun signal : Rule × Ranking n => kApprovalScore (K signal.1) signal.2 lo))
        (approvalPairwiseExtendedRate
          (∑ rule : Rule, weight rule * kApprovalPairUpProb law (K rule) hi lo)
          (∑ rule : Rule, weight rule * kApprovalPairDownProb law (K rule) hi lo)) ∧
      HasExtendedExponentialRate
        (uniformTiePairwiseErrorProb law
          (fun ranking => kApprovalScore (K rule) ranking hi)
          (fun ranking => kApprovalScore (K rule) ranking lo))
        (approvalPairwiseExtendedRate
          (kApprovalPairUpProb law (K rule) hi lo)
          (kApprovalPairDownProb law (K rule) hi lo)) ∧
      approvalPairwiseExtendedRate
          (∑ candidate : Rule,
            weight candidate * kApprovalPairUpProb law (K candidate) hi lo)
          (∑ candidate : Rule,
            weight candidate * kApprovalPairDownProb law (K candidate) hi lo) ≤
        approvalPairwiseExtendedRate
          (kApprovalPairUpProb law (K rule) hi lo)
          (kApprovalPairDownProb law (K rule) hi lo) := by
  have hsourceDominance :
      (∀ stage : Fin Stage,
        ∀ hi lo : Candidate n,
          hi ∈ targetPrefix stage →
            lo ∉ targetPrefix stage →
              ∀ cut : RankingProperPrefixCut n,
                rankingTopPrefixProb law lo cut < rankingTopPrefixProb law hi cut) ↔
        PropositionOneUniformTieConsistency law targetPrefix :=
    ProofBridge.source_proposition1_thm_consistency_tiered law targetPrefix
  apply source_theorem2_uniformTie_fixedPair_noRandomizationImprovement
    law K weight hweight hsum hi lo hproper
  intro cut
  exact (hsourceDominance.mpr hdesignInvariant) stage hi lo hhi hlo cut

/--
Finite source-tier representation by cumulative upper-tier candidate sets.
For a source tier map numbered from higher to lower tiers, the selected set at
each boundary contains exactly the tiers at or above that boundary.
-/
def CumulativeUpperTierPrefixes {n Stage : ℕ}
    (targetPrefix : Fin Stage → Finset (Candidate n)) : Prop :=
  ∃ tier : Candidate n → Fin (Stage + 1),
    ∀ stage candidate,
      candidate ∈ targetPrefix stage ↔ (tier candidate).val ≤ stage.val

/--
Source-facing Theorem 2 with the source's finite randomized menu and actual
uniform-tie pairwise error sequence. The cumulative-prefix premise records
the source tier representation behind the selected higher/lower pair, while
the rate proof uses the resulting design-invariance premise.
-/
theorem source_theorem2_uniformTie_crossTier_noRandomizationImprovement_source
    {n Stage : ℕ} {Rule : Type*} [Fintype Rule] [Nonempty Rule]
    (law : PMF (Ranking n))
    (targetPrefix : Fin Stage → Finset (Candidate n))
    (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (htiers : CumulativeUpperTierPrefixes targetPrefix)
    (hdesignInvariant : PropositionOneUniformTieConsistency law targetPrefix)
    (stage : Fin Stage) (hi lo : Candidate n)
    (hhi : hi ∈ targetPrefix stage) (hlo : lo ∉ targetPrefix stage)
    (hproper : ∀ rule, 0 < K rule ∧ K rule < n + 2) :
    ∃ rule : Rule,
      HasExtendedExponentialRate
        (randomizedKApprovalUniformTiePairwiseErrorProb
          law K weight hweight hsum hi lo)
        (approvalPairwiseExtendedRate
          (∑ rule : Rule, weight rule * kApprovalPairUpProb law (K rule) hi lo)
          (∑ rule : Rule, weight rule * kApprovalPairDownProb law (K rule) hi lo)) ∧
      HasExtendedExponentialRate
        (uniformTiePairwiseErrorProb law
          (fun ranking => kApprovalScore (K rule) ranking hi)
          (fun ranking => kApprovalScore (K rule) ranking lo))
        (approvalPairwiseExtendedRate
          (kApprovalPairUpProb law (K rule) hi lo)
          (kApprovalPairDownProb law (K rule) hi lo)) ∧
      approvalPairwiseExtendedRate
          (∑ candidate : Rule,
            weight candidate * kApprovalPairUpProb law (K candidate) hi lo)
          (∑ candidate : Rule,
            weight candidate * kApprovalPairDownProb law (K candidate) hi lo) ≤
        approvalPairwiseExtendedRate
          (kApprovalPairUpProb law (K rule) hi lo)
          (kApprovalPairDownProb law (K rule) hi lo) := by
  classical
  simpa [randomizedKApprovalUniformTiePairwiseErrorProb] using
    (source_theorem2_uniformTie_crossTier_noRandomizationImprovement
      law targetPrefix K weight hweight hsum hdesignInvariant stage hi lo hhi hlo
      hproper)

/--
Source-facing Theorem 2 stated with the literal full uniform tie ranking from
the outcome model.  The preceding theorem supplies the rate comparison after
its pairwise marginal is identified; this theorem records that identification
at both the randomized and static error sequences.
-/
theorem source_theorem2_fullUniformTie_crossTier_noRandomizationImprovement_source
    {n Stage : ℕ} {Rule : Type*} [Fintype Rule] [Nonempty Rule]
    (law : PMF (Ranking n))
    (targetPrefix : Fin Stage → Finset (Candidate n))
    (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (htiers : CumulativeUpperTierPrefixes targetPrefix)
    (hdesignInvariant : PropositionOneUniformTieConsistency law targetPrefix)
    (stage : Fin Stage) (hi lo : Candidate n)
    (hhi : hi ∈ targetPrefix stage) (hlo : lo ∉ targetPrefix stage)
    (hproper : ∀ rule, 0 < K rule ∧ K rule < n + 2) :
    ∃ rule : Rule,
      HasExtendedExponentialRate
        (randomizedKApprovalFullUniformTiePairwiseErrorProb
          law K weight hweight hsum hi lo)
        (approvalPairwiseExtendedRate
          (∑ rule : Rule, weight rule * kApprovalPairUpProb law (K rule) hi lo)
          (∑ rule : Rule, weight rule * kApprovalPairDownProb law (K rule) hi lo)) ∧
      HasExtendedExponentialRate
        (fullUniformTiePairwiseErrorProb law
          (fun ranking => kApprovalScore (K rule) ranking hi)
          (fun ranking => kApprovalScore (K rule) ranking lo)
          hi lo)
        (approvalPairwiseExtendedRate
          (kApprovalPairUpProb law (K rule) hi lo)
          (kApprovalPairDownProb law (K rule) hi lo)) ∧
      approvalPairwiseExtendedRate
          (∑ candidate : Rule,
            weight candidate * kApprovalPairUpProb law (K candidate) hi lo)
          (∑ candidate : Rule,
            weight candidate * kApprovalPairDownProb law (K candidate) hi lo) ≤
        approvalPairwiseExtendedRate
          (kApprovalPairUpProb law (K rule) hi lo)
          (kApprovalPairDownProb law (K rule) hi lo) := by
  classical
  have hne : hi ≠ lo := by
    intro heq
    subst lo
    exact hlo hhi
  obtain ⟨rule, hrandom, hstatic, hcompare⟩ :=
    source_theorem2_uniformTie_crossTier_noRandomizationImprovement_source
      law targetPrefix K weight hweight hsum htiers hdesignInvariant stage hi lo hhi hlo
      hproper
  refine ⟨rule, ?_, ?_, hcompare⟩
  · rw [randomizedKApprovalFullUniformTiePairwiseErrorProb_eq_uniformTie
      law K weight hweight hsum hi lo hne]
    exact hrandom
  · rw [fullUniformTiePairwiseErrorProb_eq_uniformTiePairwiseErrorProb
      law
      (fun ranking => kApprovalScore (K rule) ranking hi)
      (fun ranking => kApprovalScore (K rule) ranking lo)
      hi lo hne]
    exact hstatic

end

end GGSG19TopThree

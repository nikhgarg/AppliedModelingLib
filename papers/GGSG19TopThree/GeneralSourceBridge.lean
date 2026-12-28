import GGSG19TopThree.MainTheorems

/-!
# Extended-rate boundary for randomized approval

The source proof of Theorem 2 (`lem:randomizenotbetterapproval`, source archive
lines 1498–1527) extends `-log` by infinity at a nonpositive base. On the actual
probability simplex that base is nonnegative. This file handles the zero-base
mixed boundary from the mixture probabilities themselves; the existing
positive-base comparison supplies the other case. It preserves the actual
finite family of scoring rules and does not assume an optimal static rule.

These are comparisons of the source closed-form extended exponents. Their
interpretation as pairwise error rates uses the source ordering/consistency
conditions supplied by the existing probability-law results, and is not asserted
for a reversed candidate pair merely from the symmetric closed form.
-/

open scoped BigOperators
namespace GGSG19TopThree
noncomputable section

/-- Every positive-weight component of a valid mixture with zero approval base
has zero base. Concavity and nonnegativity force each contributing term to vanish. -/
theorem source_approvalBase_zero_of_positive_weight
    {Rule : Type*} [Fintype Rule]
    (weight pUp pDown : Rule → ℝ) {mixedUp mixedDown : ℝ}
    (hmixedUp : mixedUp = ∑ rule : Rule, weight rule * pUp rule)
    (hmixedDown : mixedDown = ∑ rule : Rule, weight rule * pDown rule)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hUp : ∀ rule, 0 ≤ pUp rule)
    (hDown : ∀ rule, 0 ≤ pDown rule)
    (hprob : ∀ rule, pUp rule + pDown rule ≤ 1)
    (hzero : approvalPairwiseBase mixedUp mixedDown = 0)
    (rule : Rule) (hpos : 0 < weight rule) :
    approvalPairwiseBase (pUp rule) (pDown rule) = 0 := by
  have hbase : ∀ r, 0 ≤ approvalPairwiseBase (pUp r) (pDown r) := fun r =>
    (approvalPairwiseBase_mem_Icc_of_probabilities (hUp r) (hDown r) (hprob r)).1
  have hsumBase := approvalPairwiseBase_weighted_le
    weight pUp pDown hmixedUp hmixedDown hweight hsum hUp hDown
  rw [hzero] at hsumBase
  have hterm := Finset.single_le_sum
    (fun r (_ : r ∈ (Finset.univ : Finset Rule)) => mul_nonneg (hweight r) (hbase r))
    (Finset.mem_univ rule)
  have hproduct : weight rule * approvalPairwiseBase (pUp rule) (pDown rule) = 0 :=
    le_antisymm (hterm.trans hsumBase) (mul_nonneg (hweight rule) (hbase rule))
  exact (mul_eq_zero.mp hproduct).resolve_left (ne_of_gt hpos)

/-- At a zero-base mixed boundary, a static rule in the actual support of the
randomization has the same infinite extended rate. No zero-weight infinity
arithmetic is required. -/
theorem source_approvalBase_zero_exists_positive_component
    {Rule : Type*} [Fintype Rule]
    (weight pUp pDown : Rule → ℝ) {mixedUp mixedDown : ℝ}
    (hmixedUp : mixedUp = ∑ rule : Rule, weight rule * pUp rule)
    (hmixedDown : mixedDown = ∑ rule : Rule, weight rule * pDown rule)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hUp : ∀ rule, 0 ≤ pUp rule)
    (hDown : ∀ rule, 0 ≤ pDown rule)
    (hprob : ∀ rule, pUp rule + pDown rule ≤ 1)
    (hzero : approvalPairwiseBase mixedUp mixedDown = 0) :
    ∃ rule, 0 < weight rule ∧ approvalPairwiseBase (pUp rule) (pDown rule) = 0 := by
  classical
  have hpos : ∃ rule, 0 < weight rule := by
    by_contra h
    push Not at h
    have hnonpos := Finset.sum_nonpos (s := (Finset.univ : Finset Rule))
      (fun r _ => h r)
    rw [hsum] at hnonpos
    linarith
  obtain ⟨rule, hpos⟩ := hpos
  exact ⟨rule, hpos, source_approvalBase_zero_of_positive_weight
    weight pUp pDown hmixedUp hmixedDown hweight hsum hUp hDown hprob hzero rule hpos⟩

/-- The source extended-value comparison, including an infinite mixed rate.
For positive mixed base, the existing finite-rate theorem applies; at zero,
the positive-weight component constructed above has infinite rate as well. -/
theorem source_randomizedApproval_extendedRate_le_static
    {Rule : Type*} [Fintype Rule] [Nonempty Rule]
    (weight pUp pDown : Rule → ℝ) {mixedUp mixedDown : ℝ}
    (hmixedUp : mixedUp = ∑ rule : Rule, weight rule * pUp rule)
    (hmixedDown : mixedDown = ∑ rule : Rule, weight rule * pDown rule)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hUp : ∀ rule, 0 ≤ pUp rule)
    (hDown : ∀ rule, 0 ≤ pDown rule)
    (hprob : ∀ rule, pUp rule + pDown rule ≤ 1) :
    ∃ rule : Rule, approvalPairwiseExtendedRate mixedUp mixedDown ≤
      approvalPairwiseExtendedRate (pUp rule) (pDown rule) := by
  by_cases hzero : approvalPairwiseBase mixedUp mixedDown = 0
  · obtain ⟨rule, _, hstatic⟩ := source_approvalBase_zero_exists_positive_component
      weight pUp pDown hmixedUp hmixedDown hweight hsum hUp hDown hprob hzero
    exact ⟨rule, by simp [approvalPairwiseExtendedRate, hstatic]⟩
  · obtain ⟨rule, hcompare⟩ :=
      randomizedApproval_pairwiseRate_le_static_extended_of_valid_probabilities
        weight pUp pDown hmixedUp hmixedDown hweight hsum hUp hDown hprob
    exact ⟨rule, by simpa [approvalPairwiseExtendedRate, hzero] using hcompare⟩

/-- Theorem 2's full extended-value comparison for the actual ranking law and
finite randomization over K-approval rules. In particular, an infinite mixed
closed-form rate is bounded by an infinite static rate. -/
theorem source_randomizedKApproval_extendedRate_le_static
    {n : ℕ} {Rule : Type*} [Fintype Rule] [Nonempty Rule]
    (law : PMF (AppliedModelingLib.SocialChoice.Ranking.Ranking n))
    (K : Rule → ℕ) (weight : Rule → ℝ)
    (hweight : ∀ rule, 0 ≤ weight rule)
    (hsum : (∑ rule : Rule, weight rule) = 1)
    (hi lo : AppliedModelingLib.SocialChoice.Ranking.Candidate n) :
    ∃ rule : Rule,
      approvalPairwiseExtendedRate
        (∑ r : Rule, weight r *
          AppliedModelingLib.SocialChoice.Ranking.kApprovalPairUpProb law (K r) hi lo)
        (∑ r : Rule, weight r *
          AppliedModelingLib.SocialChoice.Ranking.kApprovalPairDownProb law (K r) hi lo) ≤
      approvalPairwiseExtendedRate
        (AppliedModelingLib.SocialChoice.Ranking.kApprovalPairUpProb law (K rule) hi lo)
        (AppliedModelingLib.SocialChoice.Ranking.kApprovalPairDownProb law (K rule) hi lo) :=
  source_randomizedApproval_extendedRate_le_static weight
    (fun r => AppliedModelingLib.SocialChoice.Ranking.kApprovalPairUpProb law (K r) hi lo)
    (fun r => AppliedModelingLib.SocialChoice.Ranking.kApprovalPairDownProb law (K r) hi lo)
    rfl rfl hweight hsum
    (fun r => AppliedModelingLib.SocialChoice.Ranking.kApprovalPairUpProb_nonneg
      law (K r) hi lo)
    (fun r => AppliedModelingLib.SocialChoice.Ranking.kApprovalPairDownProb_nonneg
      law (K r) hi lo)
    (fun r => AppliedModelingLib.SocialChoice.Ranking.kApprovalPairUpProb_add_downProb_le_one
      law (K r) hi lo)

end
end GGSG19TopThree

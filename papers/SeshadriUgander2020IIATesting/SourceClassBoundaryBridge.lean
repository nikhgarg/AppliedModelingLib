import SeshadriUgander2020IIATesting.AppendixConvexHull
import SeshadriUgander2020IIATesting.FullSourceTesting

/-!
# Positive sampling weights and separation from IIA

On a finite observed choice frame, an IIA joint law with strictly positive
Luce scores can be approximated by laws with positive sampling of every set,
without changing those scores. Consequently, allowing zero sampling weights
in the null does not change a weak total-variation separation inequality.
The alternative retains the source's positive-set-mass condition.
-/

namespace SeshadriUgander2020IIATesting

open scoped BigOperators

namespace SourceClassBoundaryBridge

open ChoiceSystem

variable {F : ChoiceFrame}

private noncomputable def setWeights (q : ChoiceSystem F) :
    FiniteDistribution F.SetId where
  mass := q.setMass
  nonneg := q.setMass_nonneg
  sum_one := by
    change (∑ C, ∑ x : {x : F.Item // x ∈ F.members C}, q.mass ⟨C, x⟩) = 1
    rw [← Fintype.sum_sigma]
    exact q.sum_one

private noncomputable def uniformSetWeights (F : ChoiceFrame) :
    FiniteDistribution F.SetId where
  mass _ := 1 / (Fintype.card F.SetId : ℝ)
  nonneg _ := by positivity
  sum_one := by
    letI : Nonempty F.SetId := F.nonempty_sets
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [div_eq_mul_inv, one_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos))

private theorem uniformSetWeights_mass_pos (F : ChoiceFrame) (C : F.SetId) :
    0 < (uniformSetWeights F).mass C := by
  letI : Nonempty F.SetId := F.nonempty_sets
  change 0 < 1 / (Fintype.card F.SetId : ℝ)
  exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos)

private theorem totalVariation_le_one (p q : ChoiceSystem F) :
    ChoiceSystem.totalVariation p q ≤ 1 := by
  have hsum : (∑ o, |p.mass o - q.mass o|) ≤ 2 := by
    calc
      (∑ o, |p.mass o - q.mass o|) ≤ ∑ o, (p.mass o + q.mass o) := by
        apply Finset.sum_le_sum
        intro o _
        exact abs_le.mpr ⟨by linarith [p.nonneg o, q.nonneg o],
          by linarith [p.nonneg o, q.nonneg o]⟩
      _ = 2 := by rw [Finset.sum_add_distrib, p.sum_one, q.sum_one]; norm_num
  unfold ChoiceSystem.totalVariation
  linarith

/-- Sampling weights may be made strictly positive while preserving a fixed
strictly positive score representation and approximating the joint law. -/
theorem exists_positiveSetMass_close_with_scores (q : ChoiceSystem F)
    (γ : F.Item → ℝ) (hγ : ∀ x, 0 < γ x)
    (hrepr : ∀ C x, q.mass ⟨C, x⟩ =
      q.setMass C * γ x.1 / ∑ z ∈ F.members C, γ z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ChoiceSystem F, p.PositiveSetMass ∧
      (∀ C x, p.mass ⟨C, x⟩ =
        p.setMass C * γ x.1 / ∑ z ∈ F.members C, γ z) ∧
      totalVariation p q < ε := by
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_one : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hη_ε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let w : FiniteDistribution F.SetId :=
    { mass := fun C => (1 - η) * (setWeights q).mass C +
          η * (uniformSetWeights F).mass C
      nonneg := fun C => add_nonneg
        (mul_nonneg (sub_nonneg.mpr hη_one) ((setWeights q).nonneg C))
        (mul_nonneg hη.le ((uniformSetWeights F).nonneg C))
      sum_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, (setWeights q).sum_one,
          ← Finset.mul_sum, (uniformSetWeights F).sum_one]
        ring }
  let p := luceJoint w γ hγ
  let r := luceJoint (uniformSetWeights F) γ hγ
  have hp_positive : p.PositiveSetMass := by
    intro C
    change 0 < (luceJoint w γ hγ).setMass C
    rw [luceJoint_setMass]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hη_one) ((setWeights q).nonneg C))
      (mul_pos hη (uniformSetWeights_mass_pos F C))
  have hp_repr : ∀ C x, p.mass ⟨C, x⟩ =
      p.setMass C * γ x.1 / ∑ z ∈ F.members C, γ z := by
    intro C x
    change (luceJoint w γ hγ).mass ⟨C, x⟩ = _
    rw [luceJoint_setMass]
    rfl
  have hdiff : ∀ o, p.mass o - q.mass o = η * (r.mass o - q.mass o) := by
    intro o
    have hqo := hrepr o.1 o.2
    change q.mass o = q.setMass o.1 * γ o.2.1 / luceDenominator γ o.1 at hqo
    change ((1 - η) * q.setMass o.1 + η * (uniformSetWeights F).mass o.1) *
        γ o.2.1 / luceDenominator γ o.1 - q.mass o =
      η * ((uniformSetWeights F).mass o.1 * γ o.2.1 /
        luceDenominator γ o.1 - q.mass o)
    rw [hqo]
    ring
  have heq : totalVariation p q = η * totalVariation r q := by
    unfold totalVariation
    simp_rw [hdiff, abs_mul, abs_of_nonneg hη.le]
    rw [← Finset.mul_sum]
    ring
  refine ⟨p, hp_positive, hp_repr, ?_⟩
  rw [heq]
  calc
    η * totalVariation r q ≤ η * 1 :=
      mul_le_mul_of_nonneg_left (totalVariation_le_one r q) hη.le
    _ < ε := by simpa using hη_ε

/-- Every represented IIA law is a total-variation limit of source-admissible
IIA laws. Only sampling weights are perturbed, not the positive Luce scores. -/
theorem exists_interior_iia_close (q : ChoiceSystem F)
    (hq : q.SatisfiesIIA) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ChoiceSystem F, p.IIAInterior ∧ totalVariation p q < ε := by
  obtain ⟨γ, hγ, hrepr⟩ := hq
  obtain ⟨p, hp, hp_repr, hnear⟩ :=
    exists_positiveSetMass_close_with_scores q γ hγ hrepr ε hε
  exact ⟨p, ⟨⟨γ, hγ, hp_repr⟩, hp⟩, hnear⟩

private theorem totalVariation_triangle (p q r : ChoiceSystem F) :
    totalVariation p r ≤ totalVariation p q + totalVariation q r := by
  unfold totalVariation
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun o _ => abs_sub_le (p.mass o) (q.mass o) (r.mass o))
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- At the same separation radius, allowing null laws with zero set sampling
mass is equivalent to testing against every positive-set-mass IIA law. -/
theorem separatedFromIIA_iff_interior (q : ChoiceSystem F) (δ : ℝ) :
    SeparatedFromIIA q δ ↔
      ∀ p : ChoiceSystem F, p.IIAInterior → δ ≤ totalVariation q p := by
  constructor
  · intro h p hp
    exact h p hp.1
  · intro h p hp
    by_contra hnot
    have hgap : 0 < δ - totalVariation q p := sub_pos.mpr (lt_of_not_ge hnot)
    obtain ⟨r, hr, hnear⟩ := exists_interior_iia_close p hp
      (δ - totalVariation q p) hgap
    have hlower := h r hr
    have htriangle := totalVariation_triangle q p r
    rw [totalVariation_comm p r] at htriangle
    linarith

/-- The modeled alternative requires positive sampling mass for `q`,
even though its separation may equivalently quantify all represented nulls. -/
theorem mem_alternativeClass_iff (q : ChoiceSystem F) (δ : ℝ) :
    q ∈ FullSourceTesting.AlternativeClass F δ ↔
      q.PositiveSetMass ∧ SeparatedFromIIA q δ := by
  change (q.PositiveSetMass ∧
    ∀ p : ChoiceSystem F, p.IIAInterior → δ ≤ totalVariation q p) ↔ _
  rw [← separatedFromIIA_iff_interior]

/-- Lemma 2's mixture-to-component reduction stays inside both source model
classes. A component, rather than the mixture, is the admissible alternative.
The product experiment retains the arbitrary sample count `N`. -/
theorem lemma2_fullSource_testing_reduction
    (D : ChoiceSystem.CycleDecomposition F) (W : D.AlternatingCycleWitness)
    (ε δ : ℝ) (hε_nonneg : 0 ≤ ε) (hε_le_one : ε ≤ 1)
    (hδ_nonneg : 0 ≤ δ) (hscale : 2 * D.cycleMean * δ ≤ ε) (N : ℕ) :
    uniform F ∈ FullSourceTesting.NullClass F ∧
      (∀ a : D.Cycle → Bool,
        perturb (D.orientedSign a) ε hε_nonneg hε_le_one ∈
          FullSourceTesting.AlternativeClass F δ) ∧
      ∀ φ : FiniteDistribution.Test (Fin N → F.Observation),
        ∃ q ∈ FullSourceTesting.AlternativeClass F δ,
          FiniteDistribution.binaryError
            (FiniteDistribution.product (asFiniteDistribution (uniform F)) N)
            (FiniteDistribution.mixtureOfProducts
              (Finset.univ : Finset (D.Cycle → Bool)) Finset.univ_nonempty
              (fun a => asFiniteDistribution
                (perturb (D.orientedSign a) ε hε_nonneg hε_le_one)) N) φ ≤
            FullSourceTesting.binaryRisk N (uniform F) q φ := by
  have hnative := D.lemma2_testing_reduction W ε δ hε_nonneg hε_le_one
    hδ_nonneg hscale N
  have hmember : ∀ a : D.Cycle → Bool,
      perturb (D.orientedSign a) ε hε_nonneg hε_le_one ∈
        FullSourceTesting.AlternativeClass F δ := by
    intro a
    apply (mem_alternativeClass_iff _ _).2
    exact ⟨perturb_positiveSetMass _ _ _ _, hnative.1 a⟩
  refine ⟨FullSourceTesting.uniform_mem_nullClass F, hmember, ?_⟩
  intro φ
  obtain ⟨a, herror⟩ := hnative.2 φ
  exact ⟨perturb (D.orientedSign a) ε hε_nonneg hε_le_one, hmember a, herror⟩

end SourceClassBoundaryBridge

end SeshadriUgander2020IIATesting

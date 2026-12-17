import KR21Monoculture.Sequential

/-!
# Appendix D. Mallows likelihood ratios

We compare the first remaining candidate under two identity-centred Mallows
distributions. In the parameterization `q = φ⁻¹`, a more accurate distribution
has a smaller parameter. The results below compare the resulting fibre masses.
-/

open scoped BigOperators
open AppliedModelingLib

namespace KR21Monoculture

def AppendixDCorrectedMallowsMLR
    (n : ℕ) (qAccurate qNoisy : ℝ) : Prop :=
  ∀ {remaining : Finset (Candidate n)}, remaining.Nonempty →
    ∀ {better worse : Candidate n},
      better ∈ remaining → worse ∈ remaining → better < worse →
        0 ≤
          reflMallowsBestInSetWeight n qAccurate remaining better *
              reflMallowsBestInSetWeight n qNoisy remaining worse -
            reflMallowsBestInSetWeight n qAccurate remaining worse *
              reflMallowsBestInSetWeight n qNoisy remaining better

theorem appendixD_correctedMallowsMLR_iff_reflMallowsBestInSetWeightMLR
    (n : ℕ) (qAccurate qNoisy : ℝ) :
    AppendixDCorrectedMallowsMLR n qAccurate qNoisy ↔
      ReflMallowsBestInSetWeightMLR n qAccurate qNoisy :=
  Iff.rfl

theorem appendixD_corrected_mlr_pair_strict
    (n : ℕ) {qAccurate qNoisy : ℝ} (hqAccurate_pos : 0 < qAccurate)
    (hq_lt : qAccurate < qNoisy) {better worse : Candidate n}
    (hbetter_worse : better < worse) :
    0 <
      reflMallowsBestInSetWeight n qAccurate
          ({better, worse} : Finset (Candidate n)) better *
        reflMallowsBestInSetWeight n qNoisy
          ({better, worse} : Finset (Candidate n)) worse -
      reflMallowsBestInSetWeight n qAccurate
          ({better, worse} : Finset (Candidate n)) worse *
        reflMallowsBestInSetWeight n qNoisy
          ({better, worse} : Finset (Candidate n)) better :=
  reflMallowsBestInSetWeight_pair_cross_pos
    n hqAccurate_pos hq_lt hbetter_worse

theorem appendixD_corrected_mlr_centerConvex
    (n : ℕ) {qAccurate qNoisy : ℝ} (hqAccurate_pos : 0 < qAccurate)
    (hq_lt : qAccurate < qNoisy) {remaining : Finset (Candidate n)}
    (hremaining : remaining.Nonempty) (hconvex : CenterConvex remaining)
    {better worse : Candidate n} (hbetter : better ∈ remaining)
    (hworse : worse ∈ remaining) (hbetter_worse : better < worse) :
    0 ≤
      reflMallowsBestInSetWeight n qAccurate remaining better *
          reflMallowsBestInSetWeight n qNoisy remaining worse -
        reflMallowsBestInSetWeight n qAccurate remaining worse *
          reflMallowsBestInSetWeight n qNoisy remaining better :=
  reflMallowsBestInSetWeight_cross_nonneg_centerConvex
    n hqAccurate_pos hq_lt hremaining hconvex hbetter hworse hbetter_worse

theorem appendixD_corrected_mlr_three_candidates
    {qAccurate qNoisy : ℝ} (hqAccurate_pos : 0 < qAccurate)
    (hq_lt : qAccurate < qNoisy) :
    AppendixDCorrectedMallowsMLR 1 qAccurate qNoisy :=
  reflMallowsBestInSetWeightMLR_one hqAccurate_pos hq_lt

/--
When every candidate remains, the Appendix D likelihood-ratio direction
reduces to the first-choice Mallows calculation for every finite universe.
-/
theorem appendixD_corrected_mlr_full_remaining
    (n : ℕ) {qAccurate qNoisy : ℝ} (hqAccurate_pos : 0 < qAccurate)
    (hq_lt : qAccurate < qNoisy) {better worse : Candidate n}
    (hbetter_worse : better < worse) :
    0 ≤
      reflMallowsBestInSetWeight n qAccurate Finset.univ better *
          reflMallowsBestInSetWeight n qNoisy Finset.univ worse -
        reflMallowsBestInSetWeight n qAccurate Finset.univ worse *
          reflMallowsBestInSetWeight n qNoisy Finset.univ better :=
  reflMallowsBestInSetWeight_univ_cross_nonneg
    n hqAccurate_pos hq_lt hbetter_worse

def AppendixDPrintedReverseMLR
    (n : ℕ) (qAccurate qNoisy : ℝ) : Prop :=
  ∀ {remaining : Finset (Candidate n)}, remaining.Nonempty →
    ∀ {better worse : Candidate n},
      better ∈ remaining → worse ∈ remaining → better < worse →
        reflMallowsBestInSetWeight n qAccurate remaining better *
            reflMallowsBestInSetWeight n qNoisy remaining worse -
          reflMallowsBestInSetWeight n qAccurate remaining worse *
            reflMallowsBestInSetWeight n qNoisy remaining better ≤ 0

/-- Likelihood ratios with two candidates. -/
theorem appendixD_two_candidate_ratio_comparison :
    ¬ AppendixDPrintedReverseMLR 0 ((1 : ℝ) / 2) ((3 : ℝ) / 4) := by
  intro hreverse
  have hpositive :=
    appendixD_corrected_mlr_pair_strict 0 (qAccurate := (1 : ℝ) / 2)
      (qNoisy := (3 : ℝ) / 4) (by norm_num) (by norm_num)
      (better := (0 : Candidate 0)) (worse := (1 : Candidate 0)) (by norm_num)
  have hnonpositive :=
    hreverse (remaining := ({(0 : Candidate 0), (1 : Candidate 0)} : Finset _))
      (better := (0 : Candidate 0)) (worse := (1 : Candidate 0))
      (by simp) (by simp) (by simp) (by norm_num)
  linarith

end KR21Monoculture

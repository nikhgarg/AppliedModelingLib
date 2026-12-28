import AppliedModelingLib.Foundations.Probability.EuclideanShellConcentration
import AppliedModelingLib.Foundations.Probability.EuclideanEmpiricalWasserstein
import AppliedModelingLib.Foundations.Math.Asymptotics

/-!
# Conditional concentration on Euclidean dyadic shells

This module connects the source cube-shell resampling law to the existing
finite compact dyadic-partition concentration theorem.  It keeps the tail
event measurable by using the partition statistic rather than a full
Wasserstein event.

The constituent conditional-IID, shell-normalization, measurable-map, and
compact concentration APIs are local checked results.  Their exact pinned
Mathlib Apache-2.0 provenance is recorded in their owning modules and in
`docs/UPSTREAM_LEAN_SOURCES.md`; no external Lean source is imported, copied,
or ported here.
-/

namespace AppliedModelingLib
namespace Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/--
For finite extended nonnegative reals, the max-minus-min encoding of an
absolute difference has the expected real-valued form.  This lets the source
shell-coupling discrepancy interface consume the real empirical-frequency
bound without any coercion shortcut.

Library provenance: this directly uses Mathlib's `ENNReal.toReal_sub_of_le`
from [`Data/ENNReal/Operations.lean`](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/Data/ENNReal/Operations.lean)
and `ENNReal.toReal_mono` from
[`Data/ENNReal/Real.lean`](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/Data/ENNReal/Real.lean),
at the pinned Apache-2.0 Mathlib commit. No external Lean source is copied or
ported.
-/
theorem ENNReal_toReal_max_sub_min_eq_abs_sub
    (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (max a b - min a b).toReal = |a.toReal - b.toReal| := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left hab, ENNReal.toReal_sub_of_le hab hb]
    rw [abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono hb hab))]
    ring
  · rw [max_eq_left hba, min_eq_right hba, ENNReal.toReal_sub_of_le hba ha]
    rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono ha hba))]

/--
The `p = 1`, `eta = 1` relative shell tolerance from Fournier--Guillin
Lemma 13, with its fixed coefficient `1 - 2⁻¹ = 1/2`.  It is only evaluated
on positive-mass shells; null shells are handled by totalization below.
-/
def pOneFournierGuillinShellTolerance
    (deviation shellMass : ℝ) (shell : ℕ) : ℝ :=
  deviation / (2 * (4 : ℝ) ^ shell * shellMass)

/--
The source's `p = 1` shell allocation with an explicit auxiliary `eta > 0`.
Fournier--Guillin choose this parameter small enough relative to the available
tail exponent; retaining it is necessary for their full `alpha > 1`
exponential-moment branch.  The fixed allocation above is its `eta = 1`
specialization.

Library provenance: the real-power operations used in this source-shaped
weight directly reuse Mathlib's `Real.rpow` interface from
[`Analysis/SpecialFunctions/Pow/Real.lean`](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean)
([official documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Pow/Real.html)),
at the pinned Apache-2.0 Mathlib commit. No external Lean source is copied or
ported.
-/
def pOneFournierGuillinShellCoefficient (eta : ℝ) : ℝ :=
  1 - Real.rpow 2 (-eta)

/-- The source's `p = 1` shell allocation weight at one dyadic scale. -/
def pOneFournierGuillinShellWeight
    (eta deviation : ℝ) (shell : ℕ) : ℝ :=
  pOneFournierGuillinShellCoefficient eta * deviation *
    Real.rpow 2 (-((1 + eta) * (shell : ℝ)))

/--
A concrete source-admissible auxiliary exponent for the `p = 1` exponential
moment regime.  The source permits any sufficiently small `eta`; this choice
is positive, at most one, and satisfies `1 + eta < alpha` whenever
`alpha > 1`.
-/
def pOneFournierGuillinAdmissibleEta (alpha : ℝ) : ℝ :=
  min 1 (alpha - 1) / 2

/-- The canonical allocation exponent is admissible in the source regime. -/
theorem pOneFournierGuillinAdmissibleEta_spec {alpha : ℝ} (halpha : 1 < alpha) :
    0 < pOneFournierGuillinAdmissibleEta alpha ∧
      pOneFournierGuillinAdmissibleEta alpha ≤ 1 ∧
        1 + pOneFournierGuillinAdmissibleEta alpha < alpha := by
  unfold pOneFournierGuillinAdmissibleEta
  have hmin_pos : 0 < min 1 (alpha - 1) := by
    exact lt_min zero_lt_one (sub_pos.mpr halpha)
  have hmin_one : min 1 (alpha - 1) ≤ 1 := min_le_left _ _
  have hmin_alpha : min 1 (alpha - 1) ≤ alpha - 1 := min_le_right _ _
  have hhalf_lt : min 1 (alpha - 1) / 2 < min 1 (alpha - 1) := by
    nlinarith
  constructor
  · positivity
  constructor
  · nlinarith
  · linarith

/-- A positive deviation gives every parameterized source shell positive weight. -/
theorem pOneFournierGuillinShellCoefficient_pos {eta : ℝ} (heta : 0 < eta) :
    0 < pOneFournierGuillinShellCoefficient eta := by
  unfold pOneFournierGuillinShellCoefficient
  exact sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr heta))

/-- A positive deviation gives every parameterized source shell positive weight. -/
theorem pOneFournierGuillinShellWeight_pos
    {eta deviation : ℝ} (shell : ℕ) (heta : 0 < eta) (hdeviation : 0 < deviation) :
    0 < pOneFournierGuillinShellWeight eta deviation shell := by
  unfold pOneFournierGuillinShellWeight
  apply mul_pos
  · apply mul_pos
    · exact pOneFournierGuillinShellCoefficient_pos heta
    · exact hdeviation
  · exact Real.rpow_pos_of_pos (by norm_num) _

/--
A concrete logarithmic shell cutoff for the large-deviation finite head.  Its
exponent is tuned so the source shell weight retains a square-root factor of
the target deviation.  This is a valid explicit alternative to the printed
log-log cutoff, with the same role in the finite-head rate argument.
-/
def pOneFournierGuillinHeadCutoff (eta deviation : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2
    (Real.rpow deviation (-(1 / (2 * (1 + eta))))))

/--
The small-deviation radius at which the explicit finite-head cutoff is at
least a prescribed exponential-moment gate scale.  The gate scale is allowed
to depend on the underlying law; this radius is the corresponding source
``small x'' regime.
-/
def pOneFournierGuillinHeadGateRadius (eta : ℝ) (gateScale : ℕ) : ℝ :=
  Real.rpow ((2 : ℝ) ^ gateScale) (-(2 * (1 + eta)))

/--
Below the gate radius, the explicit finite-head cutoff is beyond any fixed
moment-driven shell gate.  This is the bridge that lets the finite `J_n` head
and the exponential-moment post-tail share one cutoff in a genuine
small-deviation regime.
-/
theorem pOneFournierGuillinGateScale_le_headCutoff_of_le_gateRadius
    {eta deviation : ℝ} (gateScale : ℕ) (heta : 0 < eta)
    (hdeviation_pos : 0 < deviation)
    (hdeviation_le : deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale) :
    gateScale ≤ pOneFournierGuillinHeadCutoff eta deviation := by
  let exponent : ℝ := 1 + eta
  let threshold : ℝ := Real.rpow deviation (-(1 / (2 * exponent)))
  let gateBase : ℝ := (2 : ℝ) ^ gateScale
  have hexponent_pos : 0 < exponent := by
    dsimp [exponent]
    linarith
  have hgateBase_pos : 0 < gateBase := by
    dsimp [gateBase]
    positivity
  have hgateRadius_pos : 0 < pOneFournierGuillinHeadGateRadius eta gateScale := by
    unfold pOneFournierGuillinHeadGateRadius
    exact Real.rpow_pos_of_pos (pow_pos (by norm_num) _) _
  have hthreshold_pos : 0 < threshold := by
    dsimp [threshold]
    exact Real.rpow_pos_of_pos hdeviation_pos _
  have hgatePower : gateBase ≤ threshold := by
    have hnonpos : -(1 / (2 * exponent)) ≤ 0 := by
      apply neg_nonpos.mpr
      positivity
    have hmono := Real.rpow_le_rpow_of_nonpos hdeviation_pos
      hdeviation_le hnonpos
    have hgateRadius_power :
        pOneFournierGuillinHeadGateRadius eta gateScale ^
          (-(1 / (2 * exponent))) = gateBase := by
      unfold pOneFournierGuillinHeadGateRadius
      dsimp [gateBase]
      calc
        (Real.rpow ((2 : ℝ) ^ gateScale) (-(2 * (1 + eta)))) ^
            (-(1 / (2 * exponent))) =
            Real.rpow ((2 : ℝ) ^ gateScale)
              (-(2 * (1 + eta)) * (-(1 / (2 * exponent)))) := by
          exact (Real.rpow_mul hgateBase_pos.le
            (-(2 * (1 + eta))) (-(1 / (2 * exponent)))).symm
        _ = Real.rpow ((2 : ℝ) ^ gateScale) 1 := by
          congr 1
          dsimp [exponent]
          field_simp [hexponent_pos.ne']
        _ = gateBase := by
          dsimp [gateBase]
          norm_num
    dsimp [threshold]
    rw [hgateRadius_power] at hmono
    exact hmono
  have hheadPower := AppliedModelingLib.Math.le_pow_natCeil_logb
    (base := (2 : ℝ)) (threshold := threshold) (by norm_num) hthreshold_pos
  have hcutoff_eq : pOneFournierGuillinHeadCutoff eta deviation =
      Nat.ceil (Real.logb 2 threshold) := by
    simp only [pOneFournierGuillinHeadCutoff]
    dsimp [threshold, exponent]
  have hpow : (2 : ℝ) ^ gateScale ≤
      (2 : ℝ) ^ pOneFournierGuillinHeadCutoff eta deviation := by
    exact (calc
      (2 : ℝ) ^ gateScale = gateBase := by rfl
      _ ≤ threshold := hgatePower
      _ ≤ (2 : ℝ) ^ Nat.ceil (Real.logb 2 threshold) := hheadPower
      _ = (2 : ℝ) ^ pOneFournierGuillinHeadCutoff eta deviation := by
        rw [hcutoff_eq])
  apply (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).mp
  exact_mod_cast hpow

/--
The concrete head cutoff converts the deviation's negative logarithm into a
linear shell-index budget.  This is the numerical bridge needed to make the
large-shell moment gate uniform over the small-deviation regime.
-/
theorem neg_log_deviation_le_two_mul_headCutoff_mul_log_two
    {eta deviation : ℝ} (heta : 0 < eta) (hdeviation_pos : 0 < deviation) :
    -Real.log deviation ≤ 2 * (1 + eta) *
      (pOneFournierGuillinHeadCutoff eta deviation : ℝ) * Real.log 2 := by
  let exponent : ℝ := 1 + eta
  let delta : ℝ := 1 / (2 * exponent)
  let threshold : ℝ := Real.rpow deviation (-delta)
  have hexponent_pos : 0 < exponent := by
    dsimp [exponent]
    linarith
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    positivity
  have hthreshold_pos : 0 < threshold := by
    dsimp [threshold]
    exact Real.rpow_pos_of_pos hdeviation_pos _
  have hheadPower := AppliedModelingLib.Math.le_pow_natCeil_logb
    (base := (2 : ℝ)) (threshold := threshold) (by norm_num) hthreshold_pos
  have hcutoff_eq : pOneFournierGuillinHeadCutoff eta deviation =
      Nat.ceil (Real.logb 2 threshold) := by
    simp only [pOneFournierGuillinHeadCutoff]
    dsimp [threshold, delta, exponent]
  have hpower : threshold ≤ (2 : ℝ) ^ pOneFournierGuillinHeadCutoff eta deviation := by
    calc
      threshold ≤ (2 : ℝ) ^ Nat.ceil (Real.logb 2 threshold) := hheadPower
      _ = (2 : ℝ) ^ pOneFournierGuillinHeadCutoff eta deviation := by
        rw [hcutoff_eq]
  have hlog := Real.log_le_log hthreshold_pos hpower
  have hpow_eq : (2 : ℝ) ^ pOneFournierGuillinHeadCutoff eta deviation =
      Real.rpow 2 (pOneFournierGuillinHeadCutoff eta deviation : ℝ) := by
    norm_num [Real.rpow_natCast]
  have hlog' : -delta * Real.log deviation ≤
      (pOneFournierGuillinHeadCutoff eta deviation : ℝ) * Real.log 2 := by
    calc
      -delta * Real.log deviation = Real.log threshold := by
        dsimp [threshold]
        exact (Real.log_rpow hdeviation_pos (-delta)).symm
      _ ≤ Real.log (Real.rpow 2
          (pOneFournierGuillinHeadCutoff eta deviation : ℝ)) := by
        rw [← hpow_eq]
        exact hlog
      _ = (pOneFournierGuillinHeadCutoff eta deviation : ℝ) * Real.log 2 :=
        Real.log_rpow (by norm_num) _
  have hscaled := mul_le_mul_of_nonneg_left hlog'
    (show 0 ≤ 2 * exponent by positivity)
  calc
    -Real.log deviation = (2 * exponent) * (-delta * Real.log deviation) := by
      dsimp [delta]
      field_simp [hexponent_pos.ne']
    _ ≤ (2 * exponent) *
        ((pOneFournierGuillinHeadCutoff eta deviation : ℝ) * Real.log 2) := hscaled
    _ = 2 * (1 + eta) *
        (pOneFournierGuillinHeadCutoff eta deviation : ℝ) * Real.log 2 := by
      dsimp [exponent]
      ring

/--
The concrete finite-head cutoff itself is strictly below twice its defining
deviation power.

Library provenance: this directly reuses Lean core's `Nat.lt_two_pow_self`
from
[`Init/Data/Nat/Lemmas.lean`](https://github.com/leanprover/lean4/blob/3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc/src/Init/Data/Nat/Lemmas.lean)
([official documentation](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Lemmas)).
Lean core and the already credited logarithmic-cutoff Mathlib declarations
are Apache-2.0; no external Lean source is copied or ported.
-/
theorem pOneFournierGuillinHeadCutoff_lt_two_mul_rpow_neg
    {eta deviation : ℝ} (heta : 0 < eta) (hdeviation_pos : 0 < deviation)
    (hdeviation_le_one : deviation ≤ 1) :
    (pOneFournierGuillinHeadCutoff eta deviation : ℝ) <
      2 * Real.rpow deviation (-(1 / (2 * (1 + eta)))) := by
  let threshold : ℝ := Real.rpow deviation (-(1 / (2 * (1 + eta))))
  have hexponent_pos : 0 < 1 + eta := by linarith
  have hneg_exponent : -(1 / (2 * (1 + eta))) ≤ 0 := by
    apply neg_nonpos.mpr
    positivity
  have hthreshold_one : 1 ≤ threshold := by
    dsimp [threshold]
    calc
      1 = Real.rpow deviation 0 := (Real.rpow_zero deviation).symm
      _ ≤ Real.rpow deviation (-(1 / (2 * (1 + eta)))) :=
        Real.rpow_le_rpow_of_exponent_ge hdeviation_pos hdeviation_le_one
          hneg_exponent
  have hpower := AppliedModelingLib.Math.pow_natCeil_logb_lt_mul
    (base := (2 : ℝ)) (threshold := threshold) (by norm_num) hthreshold_one
  have hindex : (pOneFournierGuillinHeadCutoff eta deviation : ℝ) ≤
      (2 : ℝ) ^ pOneFournierGuillinHeadCutoff eta deviation := by
    norm_cast
    exact Nat.le_of_lt Nat.lt_two_pow_self
  have hcutoff_eq : pOneFournierGuillinHeadCutoff eta deviation =
      Nat.ceil (Real.logb 2 threshold) := by
    simp only [pOneFournierGuillinHeadCutoff]
    dsimp [threshold]
  calc
    (pOneFournierGuillinHeadCutoff eta deviation : ℝ) ≤
        (2 : ℝ) ^ pOneFournierGuillinHeadCutoff eta deviation := hindex
    _ < 2 * threshold := by
      rw [hcutoff_eq]
      exact hpower
    _ = 2 * Real.rpow deviation (-(1 / (2 * (1 + eta)))) := by
      dsimp [threshold]

/--
The logarithmic cutoff prefactor is exponentially absorbable whenever half of
the available rate dominates twice the inverse square-root deviation.  This
isolates the elementary numerical condition that will later be derived from a
source sample-size lower bound.
-/
theorem two_mul_pOneFournierGuillinHeadPower_le_exp_of_two_mul_rpow_neg_half_le
    {eta deviation allowance : ℝ} (heta : 0 < eta) (hdeviation_pos : 0 < deviation)
    (hdeviation_le_one : deviation ≤ 1)
    (hallowance : 2 * Real.rpow deviation (-(1 / 2)) ≤ allowance) :
    2 * Real.rpow deviation (-(1 / (2 * (1 + eta)))) ≤ Real.exp allowance := by
  have hdenom_pos : 0 < 2 * (1 + eta) := by positivity
  have hdelta_le_half : 1 / (2 * (1 + eta)) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hdenom_pos).mpr
    nlinarith
  have hpower : Real.rpow deviation (-(1 / (2 * (1 + eta)))) ≤
      Real.rpow deviation (-(1 / 2)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hdeviation_pos hdeviation_le_one
    linarith
  have hinv_nonneg : 0 ≤ Real.rpow deviation (-(1 / 2)) :=
    (Real.rpow_pos_of_pos hdeviation_pos _).le
  have hlinear : 2 * Real.rpow deviation (-(1 / 2)) ≤
      Real.exp (2 * Real.rpow deviation (-(1 / 2))) := by
    have hexp := Real.add_one_le_exp (2 * Real.rpow deviation (-(1 / 2)))
    linarith
  calc
    2 * Real.rpow deviation (-(1 / (2 * (1 + eta)))) ≤
        2 * Real.rpow deviation (-(1 / 2)) :=
      mul_le_mul_of_nonneg_left hpower (by norm_num)
    _ ≤ Real.exp (2 * Real.rpow deviation (-(1 / 2))) := hlinear
    _ ≤ Real.exp allowance := Real.exp_le_exp.mpr hallowance

/--
A source-shaped quadratic sample-rate lower bound supplies the
inverse-square-root condition needed to absorb the finite `J_n` head.  This
is the exact algebraic `deviation^2` to `deviation^(3/2)` conversion, with no
asymptotic notation or omitted coefficient.
-/
theorem two_mul_rpow_neg_half_le_pOneFournierGuillinHeadRate_half_of_squareRate
    (count : ℕ) {eta deviation : ℝ} (hdeviation_pos : 0 < deviation)
    (hsquare : 1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8) :
    2 * Real.rpow deviation (-(1 / 2)) ≤
      ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2) / 2 := by
  have hinv_nonneg : 0 ≤ 2 * Real.rpow deviation (-(1 / 2)) := by
    exact mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hdeviation_pos _).le
  have hscaled := mul_le_mul_of_nonneg_left hsquare hinv_nonneg
  have hpower : Real.rpow deviation (-(1 / 2)) * deviation ^ 2 =
      deviation * Real.sqrt deviation := by
    calc
      Real.rpow deviation (-(1 / 2)) * deviation ^ 2 =
          Real.rpow deviation (-(1 / 2)) * Real.rpow deviation (2 : ℝ) := by
        norm_num [Real.rpow_natCast]
      _ = Real.rpow deviation ((-(1 / 2)) + 2) :=
        (Real.rpow_add hdeviation_pos (-(1 / 2)) (2 : ℝ)).symm
      _ = Real.rpow deviation (1 + (1 / 2 : ℝ)) := by
        congr 1
        ring
      _ = Real.rpow deviation 1 * Real.rpow deviation (1 / 2 : ℝ) :=
        Real.rpow_add hdeviation_pos 1 (1 / 2)
      _ = deviation * Real.sqrt deviation := by
        norm_num [Real.sqrt_eq_rpow]
  calc
    2 * Real.rpow deviation (-(1 / 2)) =
        (2 * Real.rpow deviation (-(1 / 2))) * 1 := by ring
    _ ≤ (2 * Real.rpow deviation (-(1 / 2))) *
        ((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8) := hscaled
    _ = ((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * Real.log 9 / 4) *
          (Real.rpow deviation (-(1 / 2)) * deviation ^ 2) := by ring
    _ = ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2) / 2 := by
      rw [hpower]
      ring

/--
At the concrete finite-head cutoff, the dyadic shell-weight decay is at least
its first-scale factor times `sqrt deviation`.  This is the quantitative
replacement for the source's intermediate `n_1` lower bound.
-/
theorem pOneFournierGuillinHeadCutoff_decay_lower
    {eta deviation : ℝ} (heta : 0 < eta) (hdeviation_pos : 0 < deviation)
    (hdeviation_le_one : deviation ≤ 1) :
    Real.rpow 2 (-((1 + eta) *
      (pOneFournierGuillinHeadCutoff eta deviation : ℝ))) ≥
      Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation := by
  let exponent : ℝ := 1 + eta
  let threshold : ℝ := Real.rpow deviation (-(1 / (2 * exponent)))
  have hexponent_pos : 0 < exponent := by
    dsimp [exponent]
    linarith
  have hdelta_pos : 0 < 1 / (2 * exponent) := by positivity
  have hthreshold_one : 1 ≤ threshold := by
    dsimp [threshold]
    calc
      1 = Real.rpow deviation 0 := (Real.rpow_zero deviation).symm
      _ ≤ Real.rpow deviation (-(1 / (2 * exponent))) :=
        Real.rpow_le_rpow_of_exponent_ge hdeviation_pos hdeviation_le_one
          (by linarith)
  have hcutoff := AppliedModelingLib.Math.mul_rpow_neg_le_rpow_neg_mul_natCeil_logb
    (base := (2 : ℝ)) (threshold := threshold) (exponent := exponent)
    (by norm_num) hthreshold_one hexponent_pos.le
  have hthreshold_power : threshold ^ (-exponent) = Real.sqrt deviation := by
    dsimp [threshold]
    calc
      (Real.rpow deviation (-(1 / (2 * exponent)))) ^ (-exponent) =
          Real.rpow deviation (-(1 / (2 * exponent)) * (-exponent)) := by
        exact (Real.rpow_mul hdeviation_pos.le
          (-(1 / (2 * exponent))) (-exponent)).symm
      _ = Real.rpow deviation (1 / 2) := by
        congr 1
        field_simp [hexponent_pos.ne']
      _ = Real.sqrt deviation := (Real.sqrt_eq_rpow deviation).symm
  rw [hthreshold_power] at hcutoff
  calc
    Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation =
        Real.rpow 2 (-exponent) * Real.sqrt deviation := by
      congr 1
    _ ≤ Real.rpow 2 (-exponent *
        ((Nat.ceil (Real.logb 2 threshold) : ℕ) : ℝ)) := hcutoff
    _ = Real.rpow 2 (-((1 + eta) *
        (pOneFournierGuillinHeadCutoff eta deviation : ℝ))) := by
      simp only [pOneFournierGuillinHeadCutoff]
      dsimp [exponent, threshold]
      congr 1
      ring

/--
The explicit finite-head cutoff leaves a quantitative shell-mass allocation:
the target deviation retains a square-root factor after the dyadic decay.
-/
theorem pOneFournierGuillinShellWeight_headCutoff_lower
    {eta deviation : ℝ} (heta : 0 < eta) (hdeviation_pos : 0 < deviation)
    (hdeviation_le_one : deviation ≤ 1) :
    pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) ≤
      pOneFournierGuillinShellWeight eta deviation
        (pOneFournierGuillinHeadCutoff eta deviation) := by
  have hfactor_nonneg : 0 ≤ pOneFournierGuillinShellCoefficient eta * deviation := by
    exact (mul_pos (pOneFournierGuillinShellCoefficient_pos heta) hdeviation_pos).le
  have hdecay := pOneFournierGuillinHeadCutoff_decay_lower
    heta hdeviation_pos hdeviation_le_one
  calc
    pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) =
        (pOneFournierGuillinShellCoefficient eta * deviation) *
          (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) := by ring
    _ ≤ (pOneFournierGuillinShellCoefficient eta * deviation) *
          Real.rpow 2 (-((1 + eta) *
            (pOneFournierGuillinHeadCutoff eta deviation : ℝ))) :=
      mul_le_mul_of_nonneg_left hdecay hfactor_nonneg
    _ = pOneFournierGuillinShellWeight eta deviation
        (pOneFournierGuillinHeadCutoff eta deviation) := by
      rfl

/-- The canonical source exponent produces positive shell weights. -/
theorem pOneFournierGuillinAdmissibleEta_shellWeight_pos
    {alpha deviation : ℝ} (shell : ℕ) (halpha : 1 < alpha) (hdeviation : 0 < deviation) :
    0 < pOneFournierGuillinShellWeight
      (pOneFournierGuillinAdmissibleEta alpha) deviation shell := by
  exact pOneFournierGuillinShellWeight_pos shell
    (pOneFournierGuillinAdmissibleEta_spec halpha).1 hdeviation

/--
When the source allocation has `eta ≤ 1`, the fifth-order shell envelope
still leaves at least one growing dyadic factor after the squared relative
tolerance is inserted.  This is the numerical core of the `I_n` allocation.

Library provenance: this directly reuses Mathlib's `Real.rpow_natCast`,
`Real.rpow_add`, `Real.rpow_mul_natCast`, and
`Real.rpow_le_rpow_of_exponent_le` from
[`Analysis/SpecialFunctions/Pow/Real.lean`](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean)
([official documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Pow/Real.html)),
at the pinned Apache-2.0 Mathlib commit. No external Lean source is copied or
ported.
-/
theorem two_pow_le_pOneFournierGuillin_etaDecay_sq_mul_fifth
    {eta : ℝ} (shell : ℕ) (heta_le_one : eta ≤ 1) :
    (2 : ℝ) ^ shell ≤
      Real.rpow 2 (-((1 + eta) * (shell : ℝ))) ^ 2 * (2 : ℝ) ^ (5 * shell) := by
  have hshell_nonneg : 0 ≤ (shell : ℝ) := Nat.cast_nonneg _
  have hfactor : 1 ≤ 3 - 2 * eta := by linarith
  have hexponent : (shell : ℝ) ≤ (3 - 2 * eta) * (shell : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hfactor hshell_nonneg
  calc
    (2 : ℝ) ^ shell = Real.rpow 2 (shell : ℝ) := (Real.rpow_natCast 2 shell).symm
    _ ≤ Real.rpow 2 ((3 - 2 * eta) * (shell : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
    _ = Real.rpow 2 (-((1 + eta) * (shell : ℝ)) * 2 +
        ((5 * shell : ℕ) : ℝ)) := by
      congr 1
      push_cast
      ring
    _ = Real.rpow 2 (-((1 + eta) * (shell : ℝ)) * 2) *
        Real.rpow 2 ((5 * shell : ℕ) : ℝ) := by
      exact Real.rpow_add (by norm_num) _ _
    _ = Real.rpow 2 (-((1 + eta) * (shell : ℝ))) ^ 2 * (2 : ℝ) ^ (5 * shell) := by
      congr 1
      · convert Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)
          (-((1 + eta) * (shell : ℝ))) 2 using 1
      · exact Real.rpow_natCast 2 (5 * shell)

/-- The radius of a dyadic source cube has the expected radial power. -/
theorem euclideanDyadicCubeRadius_rpow_eq_rpow_pow
    (alpha : ℝ) (shell : ℕ) :
    Real.rpow (euclideanDyadicCubeRadius shell) alpha =
      Real.rpow 2 alpha ^ shell := by
  unfold euclideanDyadicCubeRadius
  rw [Nat.cast_pow]
  calc
    Real.rpow ((2 : ℝ) ^ shell) alpha =
        (Real.rpow 2 alpha) ^ shell :=
      by
        simpa only [Real.rpow_eq_pow] using
          (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) alpha shell).symm
    _ = Real.rpow 2 (alpha * (shell : ℝ)) :=
      by
        simpa only [Real.rpow_eq_pow] using
          (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) alpha shell).symm
    _ = Real.rpow 2 alpha ^ shell := by
      simpa only [Real.rpow_eq_pow] using
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) alpha shell

/--
The moment contribution to a parameterized source shell has the geometric
base `2^(alpha - 1 - eta)` that governs the post-cutoff `J_n` sum.
-/
theorem pOneFournierGuillinShellWeight_mul_euclideanDyadicCubeRadius_rpow
    (eta deviation alpha : ℝ) (shell : ℕ) :
    pOneFournierGuillinShellWeight eta deviation shell *
      Real.rpow (euclideanDyadicCubeRadius shell) alpha =
        pOneFournierGuillinShellCoefficient eta * deviation *
          Real.rpow 2 (alpha - 1 - eta) ^ shell := by
  have hradial : Real.rpow ((2 : ℝ) ^ shell) alpha =
      Real.rpow 2 ((shell : ℝ) * alpha) := by
    calc
      Real.rpow ((2 : ℝ) ^ shell) alpha =
          (Real.rpow 2 alpha) ^ shell :=
        by
          simpa only [Real.rpow_eq_pow] using
            (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) alpha shell).symm
      _ = Real.rpow 2 (alpha * (shell : ℝ)) :=
        by
          simpa only [Real.rpow_eq_pow] using
            (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) alpha shell).symm
      _ = Real.rpow 2 ((shell : ℝ) * alpha) := by
        congr 1
        ring
  have hadd : Real.rpow 2 (-((1 + eta) * (shell : ℝ))) *
      Real.rpow 2 ((shell : ℝ) * alpha) =
        Real.rpow 2 ((alpha - 1 - eta) * (shell : ℝ)) := by
    calc
      Real.rpow 2 (-((1 + eta) * (shell : ℝ))) *
          Real.rpow 2 ((shell : ℝ) * alpha) =
          Real.rpow 2 (-((1 + eta) * (shell : ℝ)) + (shell : ℝ) * alpha) := by
        simpa only [Real.rpow_eq_pow] using
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2)
            (-((1 + eta) * (shell : ℝ))) ((shell : ℝ) * alpha)).symm
      _ = Real.rpow 2 ((alpha - 1 - eta) * (shell : ℝ)) := by
        congr 1
        ring
  have hpow : Real.rpow 2 ((alpha - 1 - eta) * (shell : ℝ)) =
      Real.rpow 2 (alpha - 1 - eta) ^ shell := by
    simpa only [Real.rpow_eq_pow] using
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)
        (alpha - 1 - eta) shell
  unfold pOneFournierGuillinShellWeight euclideanDyadicCubeRadius
  rw [Nat.cast_pow]
  calc
    (pOneFournierGuillinShellCoefficient eta * deviation *
        Real.rpow 2 (-((1 + eta) * (shell : ℝ)))) *
        Real.rpow ((2 : ℝ) ^ shell) alpha =
        pOneFournierGuillinShellCoefficient eta * deviation *
          (Real.rpow 2 (-((1 + eta) * (shell : ℝ))) *
            Real.rpow 2 ((shell : ℝ) * alpha)) := by
      rw [hradial]
      ring
    _ = pOneFournierGuillinShellCoefficient eta * deviation *
        Real.rpow 2 ((alpha - 1 - eta) * (shell : ℝ)) := by
      rw [hadd]
    _ = pOneFournierGuillinShellCoefficient eta * deviation *
        Real.rpow 2 (alpha - 1 - eta) ^ shell := by rw [hpow]

/--
The p-one shell allocation spends exactly one target-deviation unit after the
dyadic transport radius is restored.  This is the deterministic mass-error
budget in the source shell coupling; its geometric normalization is explicit.
-/
theorem tsum_pOneFournierGuillinShellWeight_mul_euclideanDyadicCubeRadius
    (dimension : ℕ) {eta deviation : ℝ} (heta_pos : 0 < eta) :
    ∑' shell : ℕ,
      pOneFournierGuillinShellWeight eta deviation shell *
        (Real.sqrt dimension * euclideanDyadicCubeRadius shell) =
      Real.sqrt dimension * deviation := by
  let ratio : ℝ := Real.rpow 2 (-eta)
  have hratio_pos : 0 < ratio := by
    dsimp [ratio]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hratio_lt_one : ratio < 1 := by
    dsimp [ratio]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr heta_pos)
  have hratio_norm : ‖ratio‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hratio_pos]
    exact hratio_lt_one
  have hsum : ∑' shell : ℕ, ratio ^ shell = (1 - ratio)⁻¹ :=
    tsum_geometric_of_norm_lt_one hratio_norm
  have hterm : ∀ shell : ℕ,
      pOneFournierGuillinShellWeight eta deviation shell *
          (Real.sqrt dimension * euclideanDyadicCubeRadius shell) =
        (Real.sqrt dimension * deviation * pOneFournierGuillinShellCoefficient eta) *
          ratio ^ shell := by
    intro shell
    have hweight := pOneFournierGuillinShellWeight_mul_euclideanDyadicCubeRadius_rpow
      eta deviation 1 shell
    calc
      pOneFournierGuillinShellWeight eta deviation shell *
          (Real.sqrt dimension * euclideanDyadicCubeRadius shell) =
          Real.sqrt dimension *
            (pOneFournierGuillinShellWeight eta deviation shell *
              Real.rpow (euclideanDyadicCubeRadius shell) 1) := by
            have hrpow_one : Real.rpow (euclideanDyadicCubeRadius shell) (1 : ℝ) =
                euclideanDyadicCubeRadius shell := by
              simpa only using Real.rpow_one (euclideanDyadicCubeRadius shell)
            rw [hrpow_one]
            ring
      _ = Real.sqrt dimension *
          (pOneFournierGuillinShellCoefficient eta * deviation *
            Real.rpow 2 (1 - 1 - eta) ^ shell) := by rw [hweight]
      _ = (Real.sqrt dimension * deviation * pOneFournierGuillinShellCoefficient eta) *
          ratio ^ shell := by
            dsimp [ratio]
            ring
  calc
    ∑' shell : ℕ,
        pOneFournierGuillinShellWeight eta deviation shell *
          (Real.sqrt dimension * euclideanDyadicCubeRadius shell) =
        ∑' shell : ℕ,
          (Real.sqrt dimension * deviation * pOneFournierGuillinShellCoefficient eta) *
            ratio ^ shell := by
          apply tsum_congr
          exact hterm
    _ = (Real.sqrt dimension * deviation * pOneFournierGuillinShellCoefficient eta) *
          (∑' shell : ℕ, ratio ^ shell) := by rw [tsum_mul_left]
    _ = (Real.sqrt dimension * deviation * pOneFournierGuillinShellCoefficient eta) *
          (1 - ratio)⁻¹ := by rw [hsum]
    _ = Real.sqrt dimension * deviation := by
      have hnonzero : 1 - ratio ≠ 0 := sub_ne_zero.mpr (ne_of_gt hratio_lt_one)
      have hcancel : (1 - ratio) * (1 - ratio)⁻¹ = 1 :=
        mul_inv_cancel₀ hnonzero
      unfold pOneFournierGuillinShellCoefficient
      dsimp [ratio]
      calc
        Real.sqrt dimension * deviation * (1 - Real.rpow 2 (-eta)) *
            (1 - Real.rpow 2 (-eta))⁻¹ =
            Real.sqrt dimension * deviation *
              ((1 - Real.rpow 2 (-eta)) * (1 - Real.rpow 2 (-eta))⁻¹) := by ring
        _ = Real.sqrt dimension * deviation := by rw [hcancel]; ring

/--
The logarithm of a positive parameterized shell weight is affine in the shell
index.  This is the numerical term that the radial exponential moment must
eventually dominate in the source's `J_n` cutoff.
-/
theorem log_pOneFournierGuillinShellWeight
    {eta deviation : ℝ} (shell : ℕ)
    (heta_pos : 0 < eta) (hdeviation_pos : 0 < deviation) :
    Real.log (pOneFournierGuillinShellWeight eta deviation shell) =
      Real.log (pOneFournierGuillinShellCoefficient eta * deviation) -
        (1 + eta) * (shell : ℝ) * Real.log 2 := by
  have hcoefficient_pos : 0 < pOneFournierGuillinShellCoefficient eta :=
    pOneFournierGuillinShellCoefficient_pos heta_pos
  have hproduct_ne : pOneFournierGuillinShellCoefficient eta * deviation ≠ 0 :=
    mul_ne_zero hcoefficient_pos.ne' hdeviation_pos.ne'
  have hrpow_ne : Real.rpow 2 (-((1 + eta) * (shell : ℝ))) ≠ 0 := by
    rw [Real.rpow_eq_pow]
    exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
  unfold pOneFournierGuillinShellWeight
  calc
    Real.log (pOneFournierGuillinShellCoefficient eta * deviation *
        Real.rpow 2 (-((1 + eta) * (shell : ℝ)))) =
        Real.log (pOneFournierGuillinShellCoefficient eta * deviation) +
          Real.log (Real.rpow 2 (-((1 + eta) * (shell : ℝ)))) := by
      exact Real.log_mul hproduct_ne hrpow_ne
    _ = Real.log (pOneFournierGuillinShellCoefficient eta * deviation) +
        (-((1 + eta) * (shell : ℝ))) * Real.log 2 := by
      rw [Real.rpow_eq_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    _ = Real.log (pOneFournierGuillinShellCoefficient eta * deviation) -
        (1 + eta) * (shell : ℝ) * Real.log 2 := by ring

/-- Positive source shell weights decrease with the dyadic shell index. -/
theorem pOneFournierGuillinShellWeight_le_of_le
    {eta deviation : ℝ} {lower upper : ℕ}
    (heta_pos : 0 < eta) (hdeviation_pos : 0 < deviation)
    (hle : lower ≤ upper) :
    pOneFournierGuillinShellWeight eta deviation upper ≤
      pOneFournierGuillinShellWeight eta deviation lower := by
  have hfactor_pos : 0 < pOneFournierGuillinShellCoefficient eta * deviation :=
    mul_pos (pOneFournierGuillinShellCoefficient_pos heta_pos) hdeviation_pos
  have hcast : (lower : ℝ) ≤ (upper : ℝ) := by exact_mod_cast hle
  have heta_one_nonneg : 0 ≤ 1 + eta := by linarith
  have hforward : (1 + eta) * (lower : ℝ) ≤ (1 + eta) * (upper : ℝ) :=
    mul_le_mul_of_nonneg_left hcast heta_one_nonneg
  have hexponent : -((1 + eta) * (upper : ℝ)) ≤ -((1 + eta) * (lower : ℝ)) :=
    neg_le_neg hforward
  have hrpow : Real.rpow 2 (-((1 + eta) * (upper : ℝ))) ≤
      Real.rpow 2 (-((1 + eta) * (lower : ℝ)) ) := by
    simpa only [Real.rpow_eq_pow] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexponent
  unfold pOneFournierGuillinShellWeight
  exact mul_le_mul_of_nonneg_left hrpow hfactor_pos.le

/-- The relative shell tolerance corresponding to the source's `eta` weight. -/
def pOneFournierGuillinShellToleranceWithEta
    (eta deviation shellMass : ℝ) (shell : ℕ) : ℝ :=
  pOneFournierGuillinShellWeight eta deviation shell / shellMass

/--
Shifting a source shell from `scale` to `scale + 1` is exactly equivalent to
scaling the deviation parameter by one geometric source-allocation factor.
This identity keeps the all-shell convention aligned with the noncentral
offset convention used by the original shell-union estimates.
-/
theorem pOneFournierGuillinShellToleranceWithEta_succ_eq_scaled
    (eta deviation shellMass : ℝ) (scale : ℕ) :
    pOneFournierGuillinShellToleranceWithEta eta deviation shellMass (scale + 1) =
      pOneFournierGuillinShellToleranceWithEta eta
        (deviation * Real.rpow 2 (-(1 + eta))) shellMass scale := by
  unfold pOneFournierGuillinShellToleranceWithEta pOneFournierGuillinShellWeight
  have hexponent : -((1 + eta) * ((scale + 1 : ℕ) : ℝ)) =
      -(1 + eta) + (-((1 + eta) * (scale : ℝ))) := by
    norm_num
    ring
  rw [hexponent]
  have hrpow : Real.rpow 2 (-(1 + eta) + (-((1 + eta) * (scale : ℝ)))) =
      Real.rpow 2 (-(1 + eta)) * Real.rpow 2 (-((1 + eta) * (scale : ℝ))) := by
    exact Real.rpow_add (by norm_num) _ _
  rw [hrpow]
  ring

/--
On every source shell, the realized mass-error contribution is bounded by its
p-one allocation weight.  Summing after the transport-radius factor therefore
costs at most `sqrt dimension * deviation`, including population-null shells.
-/
theorem tsum_pOneFournierGuillin_relativeMassBudget_mul_euclideanDyadicCubeRadius_le
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta deviation : ℝ} (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation) :
    (∑' shell : ℕ,
      ENNReal.ofReal
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) *
          pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell) *
        ENNReal.ofReal (Real.sqrt dimension * euclideanDyadicCubeRadius shell)) ≤
      ENNReal.ofReal (Real.sqrt dimension * deviation) := by
  have hweight_nonneg : ∀ shell : ℕ,
      0 ≤ pOneFournierGuillinShellWeight eta deviation shell := by
    intro shell
    unfold pOneFournierGuillinShellWeight
    exact mul_nonneg
      (mul_nonneg (pOneFournierGuillinShellCoefficient_pos heta_pos).le hdeviation_nonneg)
      (Real.rpow_pos_of_pos (by norm_num) _).le
  have hscale_nonneg : ∀ shell : ℕ,
      0 ≤ Real.sqrt dimension * euclideanDyadicCubeRadius shell := by
    intro shell
    exact mul_nonneg (Real.sqrt_nonneg _) (euclideanDyadicCubeRadius_pos shell).le
  have hrelative : ∀ shell : ℕ,
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) *
          pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell) ≤
        pOneFournierGuillinShellWeight eta deviation shell := by
    intro shell
    let mass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell)
    let weight : ℝ := pOneFournierGuillinShellWeight eta deviation shell
    change mass * (weight / mass) ≤ weight
    by_cases hmass : mass = 0
    · simp only [hmass]
      simpa [weight] using hweight_nonneg shell
    · have heq : mass * (weight / mass) = weight := by
        calc
          mass * (weight / mass) = weight * (mass * mass⁻¹) := by
            rw [div_eq_mul_inv]
            ring
          _ = weight := by rw [mul_inv_cancel₀ hmass, mul_one]
      exact heq.le
  have hrelative_nonneg : ∀ shell : ℕ,
      0 ≤ (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) *
          pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell := by
    intro shell
    unfold pOneFournierGuillinShellToleranceWithEta
    exact mul_nonneg measureReal_nonneg
      (div_nonneg (hweight_nonneg shell) measureReal_nonneg)
  have hterm_nonneg : ∀ shell : ℕ,
      0 ≤ pOneFournierGuillinShellWeight eta deviation shell *
        (Real.sqrt dimension * euclideanDyadicCubeRadius shell) := by
    intro shell
    exact mul_nonneg (hweight_nonneg shell) (hscale_nonneg shell)
  have hterm_summable : Summable (fun shell : ℕ =>
      pOneFournierGuillinShellWeight eta deviation shell *
        (Real.sqrt dimension * euclideanDyadicCubeRadius shell)) := by
    let ratio : ℝ := Real.rpow 2 (-eta)
    have hratio_pos : 0 < ratio := by
      dsimp [ratio]
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hratio_lt_one : ratio < 1 := by
      dsimp [ratio]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr heta_pos)
    have hratio_norm : ‖ratio‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hratio_pos]
      exact hratio_lt_one
    have hgeometric : Summable (fun shell : ℕ => ratio ^ shell) :=
      summable_geometric_of_norm_lt_one hratio_norm
    have hfunction : (fun shell : ℕ =>
        pOneFournierGuillinShellWeight eta deviation shell *
          (Real.sqrt dimension * euclideanDyadicCubeRadius shell)) =
        fun shell : ℕ =>
          (Real.sqrt dimension * deviation * pOneFournierGuillinShellCoefficient eta) *
            ratio ^ shell := by
      funext shell
      have hweight := pOneFournierGuillinShellWeight_mul_euclideanDyadicCubeRadius_rpow
        eta deviation 1 shell
      have hrpow_one : Real.rpow (euclideanDyadicCubeRadius shell) (1 : ℝ) =
          euclideanDyadicCubeRadius shell := by
        simpa only using Real.rpow_one (euclideanDyadicCubeRadius shell)
      rw [hrpow_one] at hweight
      calc
        pOneFournierGuillinShellWeight eta deviation shell *
            (Real.sqrt dimension * euclideanDyadicCubeRadius shell) =
            Real.sqrt dimension *
              (pOneFournierGuillinShellWeight eta deviation shell *
                euclideanDyadicCubeRadius shell) := by ring
        _ = Real.sqrt dimension *
            (pOneFournierGuillinShellCoefficient eta * deviation *
              Real.rpow 2 (1 - 1 - eta) ^ shell) := by rw [hweight]
        _ = (Real.sqrt dimension * deviation * pOneFournierGuillinShellCoefficient eta) *
            ratio ^ shell := by
              dsimp [ratio]
              ring
    rw [hfunction]
    exact hgeometric.mul_left _
  calc
    (∑' shell : ℕ,
        ENNReal.ofReal
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell) *
            pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell)) shell) *
          ENNReal.ofReal (Real.sqrt dimension * euclideanDyadicCubeRadius shell)) ≤
        ∑' shell : ℕ,
          ENNReal.ofReal
            (pOneFournierGuillinShellWeight eta deviation shell *
              (Real.sqrt dimension * euclideanDyadicCubeRadius shell)) := by
      apply ENNReal.tsum_le_tsum
      intro shell
      rw [← ENNReal.ofReal_mul (hrelative_nonneg shell)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hrelative shell) (hscale_nonneg shell))
    _ = ENNReal.ofReal (∑' shell : ℕ,
          pOneFournierGuillinShellWeight eta deviation shell *
            (Real.sqrt dimension * euclideanDyadicCubeRadius shell)) := by
      symm
      exact ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hterm_summable
    _ = ENNReal.ofReal (Real.sqrt dimension * deviation) := by
      rw [tsum_pOneFournierGuillinShellWeight_mul_euclideanDyadicCubeRadius
        dimension heta_pos]

/-- The parameterized source tolerance cancels the positive shell mass. -/
theorem shellMass_mul_pOneFournierGuillinShellToleranceWithEta
    {eta deviation shellMass : ℝ} (shell : ℕ) (hshellMass_pos : 0 < shellMass) :
    shellMass * pOneFournierGuillinShellToleranceWithEta eta deviation shellMass shell =
      pOneFournierGuillinShellWeight eta deviation shell := by
  unfold pOneFournierGuillinShellToleranceWithEta
  field_simp [hshellMass_pos.ne']

/--
The fifth-order source shell-mass envelope gives a growing dyadic quadratic
rate for every parameterized allocation with `eta ≤ 1`.  This is the
source's `I_n` exponent before its probability bound is applied.
-/
theorem pOneFournierGuillinShellToleranceWithEta_quadraticExponent_lower
    {eta deviation shellMass massConstant : ℝ} (shell : ℕ)
    (heta_le_one : eta ≤ 1)
    (hshellMass_pos : 0 < shellMass) (hmassConstant_pos : 0 < massConstant)
    (hshellMass : shellMass ≤ massConstant / (2 : ℝ) ^ (5 * shell)) :
    pOneFournierGuillinShellCoefficient eta ^ 2 * deviation ^ 2 * (2 : ℝ) ^ shell /
        (4 * massConstant) ≤
      shellMass *
        (pOneFournierGuillinShellToleranceWithEta eta deviation shellMass shell ^ 2 / 4) := by
  let coefficient := pOneFournierGuillinShellCoefficient eta
  let decay := Real.rpow 2 (-((1 + eta) * (shell : ℝ)))
  let weight := pOneFournierGuillinShellWeight eta deviation shell
  have htwo_fifth_pos : 0 < (2 : ℝ) ^ (5 * shell) := pow_pos (by norm_num) _
  have hmass_scaled : shellMass * (2 : ℝ) ^ (5 * shell) ≤ massConstant := by
    apply (le_div_iff₀ htwo_fifth_pos).mp
    exact hshellMass
  have hinv : (2 : ℝ) ^ (5 * shell) / massConstant ≤ 1 / shellMass := by
    apply (div_le_div_iff₀ hmassConstant_pos hshellMass_pos).mpr
    simpa [mul_comm] using hmass_scaled
  have hdecay : (2 : ℝ) ^ shell ≤ decay ^ 2 * (2 : ℝ) ^ (5 * shell) := by
    simpa [decay] using
      (two_pow_le_pOneFournierGuillin_etaDecay_sq_mul_fifth shell heta_le_one)
  have hcoefficient_deviation_nonneg : 0 ≤ coefficient ^ 2 * deviation ^ 2 := by positivity
  have hweight_scale : coefficient ^ 2 * deviation ^ 2 * (2 : ℝ) ^ shell ≤
      weight ^ 2 * (2 : ℝ) ^ (5 * shell) := by
    calc
      coefficient ^ 2 * deviation ^ 2 * (2 : ℝ) ^ shell ≤
          (coefficient ^ 2 * deviation ^ 2) *
            (decay ^ 2 * (2 : ℝ) ^ (5 * shell)) :=
        mul_le_mul_of_nonneg_left hdecay hcoefficient_deviation_nonneg
      _ = weight ^ 2 * (2 : ℝ) ^ (5 * shell) := by
        dsimp [coefficient, decay, weight, pOneFournierGuillinShellWeight]
        ring
  have htolerance : shellMass *
      (pOneFournierGuillinShellToleranceWithEta eta deviation shellMass shell ^ 2 / 4) =
        weight ^ 2 / (4 * shellMass) := by
    dsimp [weight, pOneFournierGuillinShellToleranceWithEta]
    field_simp [hshellMass_pos.ne']
  calc
    pOneFournierGuillinShellCoefficient eta ^ 2 * deviation ^ 2 * (2 : ℝ) ^ shell /
        (4 * massConstant) =
        coefficient ^ 2 * deviation ^ 2 * (2 : ℝ) ^ shell /
          (4 * massConstant) := by rfl
    _ ≤ weight ^ 2 * (2 : ℝ) ^ (5 * shell) / (4 * massConstant) :=
      div_le_div_of_nonneg_right hweight_scale (by positivity)
    _ = (weight ^ 2 / 4) * ((2 : ℝ) ^ (5 * shell) / massConstant) := by ring
    _ ≤ (weight ^ 2 / 4) * (1 / shellMass) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = weight ^ 2 / (4 * shellMass) := by ring
    _ = shellMass *
        (pOneFournierGuillinShellToleranceWithEta eta deviation shellMass shell ^ 2 / 4) :=
      htolerance.symm

/--
The source p-one tolerance cancels the positive shell mass in the Bennett
exponent.  This algebraic identity isolates the shell-scale term that drives
the large-deviation allocation.
-/
theorem shellMass_mul_pOneFournierGuillinShellTolerance
    {deviation shellMass : ℝ} (shell : ℕ) (hshellMass_pos : 0 < shellMass) :
    shellMass * pOneFournierGuillinShellTolerance deviation shellMass shell =
      deviation / (2 * (4 : ℝ) ^ shell) := by
  unfold pOneFournierGuillinShellTolerance
  have hfour_pow_pos : 0 < (4 : ℝ) ^ shell := pow_pos (by norm_num) _
  field_simp [hshellMass_pos.ne', hfour_pow_pos.ne']

/--
The small-deviation exponent generated by the `p = 1`, `eta = 1` source
tolerance.  A fifth-order dyadic source-mass bound turns its inverse shell
mass into a growing `2^n` exponent, exactly the first numerical step in
Fournier--Guillin Lemma 13.
-/
theorem pOneFournierGuillinShellTolerance_quadraticExponent_lower
    {deviation shellMass massConstant : ℝ} (shell : ℕ)
    (hshellMass_pos : 0 < shellMass) (hmassConstant_pos : 0 < massConstant)
    (hshellMass : shellMass ≤ massConstant / (2 : ℝ) ^ (5 * shell)) :
    deviation ^ 2 * (2 : ℝ) ^ shell / (16 * massConstant) ≤
      shellMass * (pOneFournierGuillinShellTolerance deviation shellMass shell ^ 2 / 4) := by
  have htwo_pow_pos : 0 < (2 : ℝ) ^ shell := pow_pos (by norm_num) _
  have hsixteen_pow_pos : 0 < (16 : ℝ) ^ shell := pow_pos (by norm_num) _
  have hthirtyTwo_pow_pos : 0 < (32 : ℝ) ^ shell := pow_pos (by norm_num) _
  have htwo_fifth_pow : (2 : ℝ) ^ (5 * shell) = (32 : ℝ) ^ shell := by
    rw [pow_mul]
    norm_num
  have hshellMass' : shellMass ≤ massConstant / (32 : ℝ) ^ shell := by
    rw [← htwo_fifth_pow]
    exact hshellMass
  have hscaled_mass : shellMass * (32 : ℝ) ^ shell ≤ massConstant := by
    apply (le_div_iff₀ hthirtyTwo_pow_pos).mp
    exact hshellMass'
  have hpow : (32 : ℝ) ^ shell = (2 : ℝ) ^ shell * (16 : ℝ) ^ shell := by
    rw [← mul_pow]
    norm_num
  have hden_bound : (2 : ℝ) ^ shell * ((16 : ℝ) ^ shell * shellMass) ≤ massConstant := by
    calc
      (2 : ℝ) ^ shell * ((16 : ℝ) ^ shell * shellMass) =
          ((2 : ℝ) ^ shell * (16 : ℝ) ^ shell) * shellMass := by ring
      _ = (32 : ℝ) ^ shell * shellMass := by rw [← hpow]
      _ = shellMass * (32 : ℝ) ^ shell := by ring
      _ ≤ massConstant := hscaled_mass
  have hden_pos : 0 < (16 : ℝ) ^ shell * shellMass :=
    mul_pos hsixteen_pow_pos hshellMass_pos
  have hinv_bound : (2 : ℝ) ^ shell / massConstant ≤
      1 / ((16 : ℝ) ^ shell * shellMass) := by
    rw [div_le_div_iff₀ hmassConstant_pos hden_pos]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hden_bound
  have hdev_sq_nonneg : 0 ≤ deviation ^ 2 := sq_nonneg _
  have hfour_pow_mul : (4 : ℝ) ^ (shell * 2) = (16 : ℝ) ^ shell := by
    calc
      (4 : ℝ) ^ (shell * 2) = (4 : ℝ) ^ (2 * shell) := by rw [Nat.mul_comm]
      _ = ((4 : ℝ) ^ 2) ^ shell := by rw [pow_mul]
      _ = (16 : ℝ) ^ shell := by norm_num
  have hfour_pow_sq : ((4 : ℝ) ^ shell) ^ 2 = (16 : ℝ) ^ shell := by
    rw [← pow_mul]
    exact hfour_pow_mul
  calc
    deviation ^ 2 * (2 : ℝ) ^ shell / (16 * massConstant) =
        (deviation ^ 2 / 16) * ((2 : ℝ) ^ shell / massConstant) := by ring
    _ ≤ (deviation ^ 2 / 16) * (1 / ((16 : ℝ) ^ shell * shellMass)) :=
      mul_le_mul_of_nonneg_left hinv_bound (by positivity)
    _ = shellMass *
        (pOneFournierGuillinShellTolerance deviation shellMass shell ^ 2 / 4) := by
      unfold pOneFournierGuillinShellTolerance
      field_simp [hshellMass_pos.ne', hsixteen_pow_pos.ne']
      rw [hfour_pow_sq]
      ring

/--
The literal relative empirical-mass failure event for one source cube shell.
It is stated using real shell masses and empirical frequency so that no
division by a possibly null shell mass is introduced.
-/
def finiteIIDEuclideanDyadicCubeShellMassRelativeTail
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (z : ℝ) : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
  {sample | (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell) * z ≤
    |finiteIIDCellFrequency count (euclideanDyadicCubeShell dimension shell) sample -
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)|}

/-- A literal relative shell-mass failure event is measurable in the IID sample. -/
theorem measurableSet_finiteIIDEuclideanDyadicCubeShellMassRelativeTail
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (z : ℝ) :
    MeasurableSet (finiteIIDEuclideanDyadicCubeShellMassRelativeTail
      dimension law count shell z) := by
  unfold finiteIIDEuclideanDyadicCubeShellMassRelativeTail
  exact measurableSet_Ici.preimage
    ((measurable_finiteIIDCellFrequency count
      (euclideanDyadicCubeShell dimension shell)
      (measurableSet_euclideanDyadicCubeShell dimension shell)).sub measurable_const).abs

/--
The source's small-deviation shell-count estimate, before selecting the
shell-dependent `z_n`.  The prefactor and exponent are explicit, and the
`z ≤ 1` gate is retained rather than being silently discharged by a later
schedule choice.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_exp_quadratic
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (hcount : 0 < count)
    (z : ℝ) (hz_nonneg : 0 ≤ z) (hz_le_two : z ≤ 2) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
      2 * Real.exp (-((count : ℝ) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) * (z ^ 2 / 4))) := by
  dsimp [finiteIIDEuclideanDyadicCubeShellMassRelativeTail]
  exact measure_finiteIIDCellFrequency_relativeTail_le_exp_quadratic law count hcount
    (euclideanDyadicCubeShell dimension shell)
    (measurableSet_euclideanDyadicCubeShell dimension shell) z hz_nonneg hz_le_two

/--
The fixed-tilt quadratic shell estimate in the bounded transition band
`2 ≤ z ≤ 9`.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_exp_quadratic_of_two_le_of_le_nine
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (hcount : 0 < count)
    (z : ℝ) (hz_two : 2 ≤ z) (hz_nine : z ≤ 9) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
      Real.exp (-((count : ℝ) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) * (z ^ 2 / 18))) := by
  dsimp [finiteIIDEuclideanDyadicCubeShellMassRelativeTail]
  exact measure_finiteIIDCellFrequency_relativeTail_le_exp_quadratic_of_two_le_of_le_nine
    law count hcount (euclideanDyadicCubeShell dimension shell)
      (measurableSet_euclideanDyadicCubeShell dimension shell) z hz_two hz_nine

/--
Uniform bounded-relative-deviation shell estimate.  The two source regimes
`z ≤ 2` and `2 ≤ z ≤ 9` share the coarser denominator `18`, so a later
allocation can handle their union without a hidden transition case.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_two_exp_quadratic_of_le_nine
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (hcount : 0 < count)
    (z : ℝ) (hz_nonneg : 0 ≤ z) (hz_nine : z ≤ 9) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
      2 * Real.exp (-((count : ℝ) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) * (z ^ 2 / 18))) := by
  by_cases hsmall : z ≤ 2
  · have hquadratic :=
      measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_exp_quadratic
        dimension law count shell hcount z hz_nonneg hsmall
    calc
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
          2 * Real.exp (-((count : ℝ) *
            (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell) * (z ^ 2 / 4))) := hquadratic
      _ ≤ 2 * Real.exp (-((count : ℝ) *
          (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell) * (z ^ 2 / 18))) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hscale_nonneg : 0 ≤ (count : ℝ) *
            (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell) := by positivity
        have hsquare_nonneg : 0 ≤ z ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg hscale_nonneg hsquare_nonneg]
  · have htwo : 2 ≤ z := le_of_lt (lt_of_not_ge hsmall)
    have hmiddle :=
      measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_exp_quadratic_of_two_le_of_le_nine
        dimension law count shell hcount z htwo hz_nine
    exact hmiddle.trans (by
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))

/--
The totalized shell-mass failure event.  On a population-null shell, the raw
relative event would have zero threshold and hence be vacuous; it is replaced
by the actual event that an iid observation enters that null shell.  This is
the version that can be unioned over all countably many source shells.
-/
def finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (z : ℝ) : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) := by
  classical
  exact if law.toFiniteMeasure.restrict (euclideanDyadicCubeShell dimension shell) = 0 then
    {sample | ∃ index, sample index ∈ euclideanDyadicCubeShell dimension shell}
  else finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z

/-- The null-shell totalization preserves measurability of a shell-mass event. -/
theorem measurableSet_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (z : ℝ) :
    MeasurableSet (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
      dimension law count shell z) := by
  classical
  unfold finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
  split_ifs with hzero
  · have hentry : {sample : Fin count → EuclideanSpace ℝ (Fin dimension) |
        ∃ index, sample index ∈ euclideanDyadicCubeShell dimension shell} =
        ⋃ index, (fun sample : Fin count → EuclideanSpace ℝ (Fin dimension) =>
          sample index) ⁻¹' euclideanDyadicCubeShell dimension shell := by
      ext sample
      simp
    rw [hentry]
    exact MeasurableSet.iUnion fun index =>
      (measurableSet_euclideanDyadicCubeShell dimension shell).preimage
        (measurable_pi_apply index)
  · exact measurableSet_finiteIIDEuclideanDyadicCubeShellMassRelativeTail
      dimension law count shell z

/--
A totalized shell-mass event is null when the source shell itself is null.
The proof retains the actual sample-entry event; it does not identify a
measure-zero event with the empty set.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (z : ℝ)
    (hzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) = 0) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell z) = 0 := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let shellSet := euclideanDyadicCubeShell dimension shell
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hmass_zero : (law : Measure (EuclideanSpace ℝ (Fin dimension))) shellSet = 0 := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    apply ENNReal.coe_eq_zero.mpr
    exact (FiniteMeasure.restrict_eq_zero_iff _ _).mp hzero
  rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_pos hzero]
  apply le_antisymm
  · calc
      sampleLaw.real {sample | ∃ index, sample index ∈ shellSet} ≤
          count * (law : Measure (EuclideanSpace ℝ (Fin dimension))).real shellSet :=
        measure_finiteIID_exists_coordinate_mem_le
          (law : Measure (EuclideanSpace ℝ (Fin dimension))) count shellSet
          (measurableSet_euclideanDyadicCubeShell dimension shell)
      _ = 0 := by simp [Measure.real, hmass_zero]
  · exact measureReal_nonneg

/--
A nonzero normalized source cube-shell restriction has strictly positive real
mass.  This is the reusable coercion bridge required by both large-deviation
shell-count estimates.
-/
theorem euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0) :
    0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell) := by
  let shellSet := euclideanDyadicCubeShell dimension shell
  have hmass_ne_zero :
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real shellSet ≠ 0 := by
    intro hmass_zero
    apply hnonzero
    apply (FiniteMeasure.restrict_eq_zero_iff _ _).mpr
    apply ENNReal.coe_eq_zero.mp
    calc
      ↑(law.toFiniteMeasure shellSet) =
          (law.toFiniteMeasure : Measure (EuclideanSpace ℝ (Fin dimension))) shellSet :=
        FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ _
      _ = (law : Measure (EuclideanSpace ℝ (Fin dimension))) shellSet := by
        rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
      _ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hmass_zero
  exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hmass_ne_zero)

/--
The exponential radial shell-mass envelope becomes a lower bound on the
logarithmic factor of the p-one tolerance.  This is the exact bridge from the
source's moment assumption to the unbounded Bennett regime; it does not yet
choose the source's cutoff or sum its resulting terms.
-/
theorem log_pOneFournierGuillinShellTolerance_lower_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (scale : ℕ) {deviation alpha gamma : ℝ}
    (hdeviation_pos : 0 < deviation) (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0) :
    Real.log (pOneFournierGuillinShellTolerance deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale) ≥
      Real.log (deviation / (2 * (4 : ℝ) ^ scale)) +
        gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha -
          Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
            Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
              (law : Measure (EuclideanSpace ℝ (Fin dimension))) ) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension (scale + 1))
  let moment : ℝ := ∫ x : EuclideanSpace ℝ (Fin dimension),
    Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
      (law : Measure (EuclideanSpace ℝ (Fin dimension)))
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension (scale + 1) law hnonzero
  have hmoment_pos : 0 < moment := by
    exact lt_of_lt_of_le zero_lt_one
      (one_le_exponentialRadialMomentIntegral law hgamma hmoment)
  have hshellMass_le : shellMass ≤
      Real.exp (-(gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha)) * moment := by
    simpa [shellMass, moment] using
      (measureReal_euclideanDyadicCubeShell_succ_le_exponentialRadialMoment
        dimension scale law halpha hgamma hmoment)
  have hlog := AppliedModelingLib.Math.log_div_mul_lower_of_le_mul_exp_neg
    hdeviation_pos (show 0 < 2 * (4 : ℝ) ^ scale by positivity)
    hshellMass_pos hmoment_pos (by
      simpa [mul_comm] using hshellMass_le)
  simpa [pOneFournierGuillinShellTolerance, shellMass, moment] using hlog

/--
The exponential radial shell-mass envelope for the parameterized source
allocation.  Positivity of the source weight is kept explicit so this
algebraic bridge can be used independently of a particular admissible choice
of `eta`.
-/
theorem log_pOneFournierGuillinShellToleranceWithEta_lower_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (scale : ℕ) {eta deviation alpha gamma : ℝ}
    (hweight_pos : 0 < pOneFournierGuillinShellWeight eta deviation scale)
    (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0) :
    Real.log (pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale) ≥
      Real.log (pOneFournierGuillinShellWeight eta deviation scale) +
        gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha -
          Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
            Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
              (law : Measure (EuclideanSpace ℝ (Fin dimension))) ) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension (scale + 1))
  let moment : ℝ := ∫ x : EuclideanSpace ℝ (Fin dimension),
    Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
      (law : Measure (EuclideanSpace ℝ (Fin dimension)))
  let weight := pOneFournierGuillinShellWeight eta deviation scale
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension (scale + 1) law hnonzero
  have hmoment_pos : 0 < moment := by
    exact lt_of_lt_of_le zero_lt_one
      (one_le_exponentialRadialMomentIntegral law hgamma hmoment)
  have hshellMass_le : shellMass ≤
      Real.exp (-(gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha)) * moment := by
    simpa [shellMass, moment] using
      (measureReal_euclideanDyadicCubeShell_succ_le_exponentialRadialMoment
        dimension scale law halpha hgamma hmoment)
  have hlog := AppliedModelingLib.Math.log_div_mul_lower_of_le_mul_exp_neg
    hweight_pos (show 0 < (1 : ℝ) by norm_num) hshellMass_pos hmoment_pos (by
      simpa [mul_comm] using hshellMass_le)
  simpa [pOneFournierGuillinShellToleranceWithEta, shellMass, moment, weight] using hlog

/--
The large-relative-deviation branch for a positive source cube shell.  It is
the shell specialization of the raw `N μ(B_n)` bound from Lemma 12(b), with
the totalized event reducing definitionally to the non-null relative event.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_count_mul
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (hcount : 0 < count)
    (z : ℝ) (hz_one_lt : 1 < z)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
    (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell z) ≤
      count * (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell) := by
  let shellSet := euclideanDyadicCubeShell dimension shell
  have hmass_pos : 0 <
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real shellSet :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension shell law hnonzero
  rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hnonzero]
  exact measure_finiteIIDCellFrequency_relativeTail_le_count_mul law count hcount shellSet
    (measurableSet_euclideanDyadicCubeShell dimension shell) z hz_one_lt hmass_pos

/--
The large-relative-deviation Bennett branch for a positive source cube shell.
It retains the logarithmic rate used in Fournier--Guillin Lemma 13 rather than
only its coarser occupancy consequence.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_exp_bennett
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (hcount : 0 < count)
    (z : ℝ) (hz_one_lt : 1 < z)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell z) ≤
      Real.exp (-((count : ℝ) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) *
        ((1 + z) * Real.log (1 + z) - z))) := by
  let shellSet := euclideanDyadicCubeShell dimension shell
  rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hnonzero]
  exact measure_finiteIIDCellFrequency_relativeTail_le_exp_bennett_of_one_lt
    law count hcount shellSet
      (measurableSet_euclideanDyadicCubeShell dimension shell) z hz_one_lt

/--
For the truly large relative-error regime, expose the `z log z` portion of
the checked Bennett rate.  The bound is deliberately separate from the exact
Bennett theorem so later source schedules can retain either form.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_exp_half_mul_mul_log_of_nine_le
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (hcount : 0 < count)
    (z : ℝ) (hz_nine : 9 ≤ z)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell z) ≤
      Real.exp (-((count : ℝ) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) *
        ((1 / 2 : ℝ) * z * Real.log z))) := by
  have hz_one_lt : 1 < z := by linarith
  have hrate := half_mul_mul_log_le_bennettRate_of_nine_le z hz_nine
  have hscale_nonneg : 0 ≤ (count : ℝ) *
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell) := by positivity
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell z) ≤
        Real.exp (-((count : ℝ) *
          (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell) *
          ((1 + z) * Real.log (1 + z) - z))) :=
      measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_exp_bennett
        dimension law count shell hcount z hz_one_lt hnonzero
    _ ≤ Real.exp (-((count : ℝ) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) *
        ((1 / 2 : ℝ) * z * Real.log z))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hrate hscale_nonneg]

/--
For a noncentral source shell in the genuinely large-relative-deviation
regime, the Bennett rate is bounded below by the explicit logarithmic
allocation forced by the exponential radial moment.  This is the per-shell
`J_n` estimate in Fournier--Guillin Lemma 13 before choosing their numerical
cutoff; keeping that cutoff external makes the result usable with other
summation schedules.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneLargeLogBudget_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count scale : ℕ) (hcount : 0 < count)
    {deviation alpha gamma : ℝ} (hdeviation_pos : 0 < deviation)
    (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0)
    (hlarge : 9 ≤ pOneFournierGuillinShellTolerance deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellTolerance deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      Real.exp (-((count : ℝ) * deviation / (4 * (4 : ℝ) ^ scale) *
        (Real.log (deviation / (2 * (4 : ℝ) ^ scale)) +
          gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha -
            Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
              Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
                (law : Measure (EuclideanSpace ℝ (Fin dimension))))))) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension (scale + 1))
  let z := pOneFournierGuillinShellTolerance deviation shellMass scale
  let logBudget := Real.log (deviation / (2 * (4 : ℝ) ^ scale)) +
    gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha -
      Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
        Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
          (law : Measure (EuclideanSpace ℝ (Fin dimension))) )
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension (scale + 1) law hnonzero
  have hmass_z : shellMass * z = deviation / (2 * (4 : ℝ) ^ scale) := by
    simpa [z] using
      (shellMass_mul_pOneFournierGuillinShellTolerance scale hshellMass_pos)
  have hlog : logBudget ≤ Real.log z := by
    simpa [z, shellMass, logBudget] using
      (log_pOneFournierGuillinShellTolerance_lower_of_exponentialRadialMoment
        dimension law scale hdeviation_pos halpha hgamma hmoment hnonzero)
  have hrate_eq :
      (count : ℝ) * shellMass * ((1 / 2 : ℝ) * z * Real.log z) =
        (count : ℝ) * deviation / (4 * (4 : ℝ) ^ scale) * Real.log z := by
    calc
      (count : ℝ) * shellMass * ((1 / 2 : ℝ) * z * Real.log z) =
          (count : ℝ) * (shellMass * z) / 2 * Real.log z := by ring
      _ = (count : ℝ) * deviation / (4 * (4 : ℝ) ^ scale) * Real.log z := by
        rw [hmass_z]
        ring
  have hcoefficient_nonneg : 0 ≤ (count : ℝ) * deviation / (4 * (4 : ℝ) ^ scale) := by
    positivity
  have hlarge' : 9 ≤ z := by simpa [z, shellMass] using hlarge
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1) z) ≤
        Real.exp (-((count : ℝ) * shellMass *
          ((1 / 2 : ℝ) * z * Real.log z))) :=
      measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_exp_half_mul_mul_log_of_nine_le
        dimension law count (scale + 1) hcount z hlarge' hnonzero
    _ = Real.exp (-((count : ℝ) * deviation / (4 * (4 : ℝ) ^ scale) *
          Real.log z)) := by rw [hrate_eq]
    _ ≤ Real.exp (-((count : ℝ) * deviation / (4 * (4 : ℝ) ^ scale) * logBudget)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hlog hcoefficient_nonneg]
    _ = Real.exp (-((count : ℝ) * deviation / (4 * (4 : ℝ) ^ scale) *
        (Real.log (deviation / (2 * (4 : ℝ) ^ scale)) +
          gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha -
            Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
              Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
                (law : Measure (EuclideanSpace ℝ (Fin dimension))))))) := by
      rfl

/--
The source's large-shell `J_n` probability bound with an explicit admissible
allocation parameter `eta`.  Unlike the fixed `eta = 1` specialization, this
form is compatible with every exponential-moment exponent `alpha > 1` once a
later cutoff chooses `eta < alpha - 1`.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneLargeLogBudgetWithEta_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count scale : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (hweight_pos : 0 < pOneFournierGuillinShellWeight eta deviation scale)
    (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0)
    (hlarge : 9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation scale / 2 *
        (Real.log (pOneFournierGuillinShellWeight eta deviation scale) +
          gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha -
            Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
              Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
                (law : Measure (EuclideanSpace ℝ (Fin dimension))))))) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension (scale + 1))
  let weight := pOneFournierGuillinShellWeight eta deviation scale
  let z := pOneFournierGuillinShellToleranceWithEta eta deviation shellMass scale
  let logBudget := Real.log weight +
    gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha -
      Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
        Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
          (law : Measure (EuclideanSpace ℝ (Fin dimension))) )
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension (scale + 1) law hnonzero
  have hmass_z : shellMass * z = weight := by
    simpa [z, shellMass, weight] using
      (shellMass_mul_pOneFournierGuillinShellToleranceWithEta scale hshellMass_pos)
  have hlog : logBudget ≤ Real.log z := by
    simpa [z, shellMass, weight, logBudget] using
      (log_pOneFournierGuillinShellToleranceWithEta_lower_of_exponentialRadialMoment
        dimension law scale hweight_pos halpha hgamma hmoment hnonzero)
  have hrate_eq :
      (count : ℝ) * shellMass * ((1 / 2 : ℝ) * z * Real.log z) =
        (count : ℝ) * weight / 2 * Real.log z := by
    calc
      (count : ℝ) * shellMass * ((1 / 2 : ℝ) * z * Real.log z) =
          (count : ℝ) * (shellMass * z) / 2 * Real.log z := by ring
      _ = (count : ℝ) * weight / 2 * Real.log z := by rw [hmass_z]
  have hcoefficient_nonneg : 0 ≤ (count : ℝ) * weight / 2 := by positivity
  have hlarge' : 9 ≤ z := by simpa [z, shellMass] using hlarge
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1) z) ≤
        Real.exp (-((count : ℝ) * shellMass *
          ((1 / 2 : ℝ) * z * Real.log z))) :=
      measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_exp_half_mul_mul_log_of_nine_le
        dimension law count (scale + 1) hcount z hlarge' hnonzero
    _ = Real.exp (-((count : ℝ) * weight / 2 * Real.log z)) := by rw [hrate_eq]
    _ ≤ Real.exp (-((count : ℝ) * weight / 2 * logBudget)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hlog hcoefficient_nonneg]
    _ = Real.exp (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation scale / 2 *
        (Real.log (pOneFournierGuillinShellWeight eta deviation scale) +
          gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha -
            Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
              Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
                (law : Measure (EuclideanSpace ℝ (Fin dimension))))))) := by
      rfl

/--
Before the moment-driven cutoff, every genuinely large relative shell
deviation has a uniform Bennett budget obtained by replacing `log z_n` with
`log 9`.  This is the finite-head input in the source's `J_n` split.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneLargeSimpleBudgetWithEta
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count scale : ℕ) (hcount : 0 < count)
    {eta deviation : ℝ}
    (hweight_pos : 0 < pOneFournierGuillinShellWeight eta deviation scale)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0)
    (hlarge : 9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation scale *
        Real.log 9 / 2)) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension (scale + 1))
  let weight := pOneFournierGuillinShellWeight eta deviation scale
  let z := pOneFournierGuillinShellToleranceWithEta eta deviation shellMass scale
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension (scale + 1) law hnonzero
  have hmass_z : shellMass * z = weight := by
    simpa [z, shellMass, weight] using
      shellMass_mul_pOneFournierGuillinShellToleranceWithEta scale hshellMass_pos
  have hlog : Real.log 9 ≤ Real.log z := by
    apply Real.log_le_log (by norm_num : (0 : ℝ) < 9)
    simpa [z, shellMass] using hlarge
  have hrate_eq : (count : ℝ) * shellMass *
      ((1 / 2 : ℝ) * z * Real.log z) =
        (count : ℝ) * weight * Real.log z / 2 := by
    calc
      (count : ℝ) * shellMass * ((1 / 2 : ℝ) * z * Real.log z) =
          (count : ℝ) * (shellMass * z) * Real.log z / 2 := by ring
      _ = (count : ℝ) * weight * Real.log z / 2 := by rw [hmass_z]
  have hcoefficient_nonneg : 0 ≤ (count : ℝ) * weight / 2 := by
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hweight_pos.le) (by norm_num)
  have hlarge' : 9 ≤ z := by simpa [z, shellMass] using hlarge
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1) z) ≤
        Real.exp (-((count : ℝ) * shellMass *
          ((1 / 2 : ℝ) * z * Real.log z))) :=
      measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_exp_half_mul_mul_log_of_nine_le
        dimension law count (scale + 1) hcount z hlarge' hnonzero
    _ = Real.exp (-((count : ℝ) * weight * Real.log z / 2)) := by rw [hrate_eq]
    _ ≤ Real.exp (-((count : ℝ) * weight * Real.log 9 / 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hlog hcoefficient_nonneg]
    _ = Real.exp (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation scale *
        Real.log 9 / 2)) := by rfl

/--
The source's genuinely large `J_n` shell event.  It is empty outside the
large-relative-deviation regime, so a finite union may safely split this
branch from the bounded `I_n`/transition allocation.
-/
def pOneFournierGuillinLargeShellMassTailWithEta
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation : ℝ) (scale : ℕ) :
    Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
  if 9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale then
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (scale + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale)
  else ∅

/-- The complementary bounded-relative-deviation shell event in the source split. -/
def pOneFournierGuillinBoundedShellMassTailWithEta
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation : ℝ) (scale : ℕ) :
    Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
  if pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale ≤ 9 then
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (scale + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale)
  else ∅

/--
Every source shell-mass failure is covered by either its bounded or genuinely
large relative-deviation event.  At the endpoint `z_n = 9` both filtered
events agree with the raw event, which is harmless for the ensuing union.
-/
theorem finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_subset_pOneFournierGuillinBounded_or_large
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation : ℝ) (scale : ℕ) :
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (scale + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale) ⊆
      pOneFournierGuillinBoundedShellMassTailWithEta dimension law count eta deviation scale ∪
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale := by
  intro sample hsample
  rcases le_total
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale) 9 with hbounded | hlarge
  · apply Set.mem_union_left
    unfold pOneFournierGuillinBoundedShellMassTailWithEta
    rw [if_pos hbounded]
    exact hsample
  · apply Set.mem_union_right
    unfold pOneFournierGuillinLargeShellMassTailWithEta
    rw [if_pos hlarge]
    exact hsample

/-- The filtered large-shell event is always contained in its raw totalized event. -/
theorem pOneFournierGuillinLargeShellMassTailWithEta_subset_totalized
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation : ℝ) (scale : ℕ) :
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale ⊆
      finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
        (scale + 1)
        (pOneFournierGuillinShellToleranceWithEta eta deviation
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) scale) := by
  unfold pOneFournierGuillinLargeShellMassTailWithEta
  split_ifs <;> simp

/--
The finite head of the source's `J_n` allocation is bounded by its last
shell's uniform large-deviation Bennett budget.  This statement is deliberately
finite and does not presume the later moment-driven cutoff.

Library provenance: this directly reuses Mathlib's
`measureReal_biUnion_finset_le` from
[`MeasureTheory/Measure/Real.lean`](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/MeasureTheory/Measure/Real.lean)
at the pinned Apache-2.0 Mathlib commit. No external Lean source is copied or
ported.
-/
theorem measureReal_biUnion_range_pOneFournierGuillinLargeShellMassTailWithEta_le
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count cutoff : ℕ) (hcount : 0 < count)
    {eta deviation : ℝ} (heta_pos : 0 < eta) (hdeviation_pos : 0 < deviation) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ scale ∈ Finset.range cutoff,
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
      cutoff * Real.exp (-((count : ℝ) *
        pOneFournierGuillinShellWeight eta deviation cutoff * Real.log 9 / 2)) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun scale =>
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale
  let budget : ℝ := Real.exp (-((count : ℝ) *
    pOneFournierGuillinShellWeight eta deviation cutoff * Real.log 9 / 2))
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hbudget_nonneg : 0 ≤ budget := (Real.exp_pos _).le
  have hterm : ∀ scale ∈ Finset.range cutoff,
      sampleLaw.real (tail scale) ≤ budget := by
    intro scale hscale
    dsimp [tail, pOneFournierGuillinLargeShellMassTailWithEta]
    by_cases hlarge : 9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale
    · rw [if_pos hlarge]
      by_cases hzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension (scale + 1)) = 0
      · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
          dimension law count (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale) hzero]
        exact hbudget_nonneg
      · have hsimple :=
          measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneLargeSimpleBudgetWithEta
            dimension law count scale hcount
            (pOneFournierGuillinShellWeight_pos scale heta_pos hdeviation_pos)
            hzero hlarge
        have hscale_le_cutoff : scale ≤ cutoff :=
          Nat.le_of_lt (Finset.mem_range.mp hscale)
        have hweight_le := pOneFournierGuillinShellWeight_le_of_le heta_pos hdeviation_pos
          hscale_le_cutoff
        have hfactor_nonneg : 0 ≤ (count : ℝ) * Real.log 9 / 2 := by
          exact div_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) (by norm_num)
        have hscaled := mul_le_mul_of_nonneg_right hweight_le hfactor_nonneg
        calc
          sampleLaw.real
              (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                (scale + 1)
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
              Real.exp (-((count : ℝ) *
                pOneFournierGuillinShellWeight eta deviation scale * Real.log 9 / 2)) := by
            simpa [sampleLaw] using hsimple
          _ ≤ budget := by
            dsimp [budget]
            apply Real.exp_le_exp.mpr
            nlinarith
    · rw [if_neg hlarge]
      simpa using hbudget_nonneg
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale ∈ Finset.range cutoff,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) =
        sampleLaw.real (⋃ scale ∈ Finset.range cutoff, tail scale) := by rfl
    _ ≤ ∑ scale ∈ Finset.range cutoff, sampleLaw.real (tail scale) :=
      measureReal_biUnion_finset_le (μ := sampleLaw) (Finset.range cutoff) tail
    _ ≤ ∑ _scale ∈ Finset.range cutoff, budget := by
      exact Finset.sum_le_sum fun scale hscale => hterm scale hscale
    _ = cutoff * budget := by simp [nsmul_eq_mul]
    _ = cutoff * Real.exp (-((count : ℝ) *
        pOneFournierGuillinShellWeight eta deviation cutoff * Real.log 9 / 2)) := by rfl

/--
At the concrete logarithmic finite-head cutoff, the large-shell Bennett union
has an explicit `count * deviation^(3/2)` exponent.  The remaining cutoff
prefactor is intentionally retained here; its absorption is a separate
numerical rate step.
-/
theorem measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation : ℝ} (heta : 0 < eta) (hdeviation_pos : 0 < deviation)
    (hdeviation_le_one : deviation ≤ 1) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ scale ∈ Finset.range (pOneFournierGuillinHeadCutoff eta deviation),
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
      pOneFournierGuillinHeadCutoff eta deviation *
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2)) := by
  have hweight := pOneFournierGuillinShellWeight_headCutoff_lower
    heta hdeviation_pos hdeviation_le_one
  have hfactor_nonneg : 0 ≤ (count : ℝ) * Real.log 9 / 2 := by
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) (by norm_num)
  have hscaled := mul_le_mul_of_nonneg_left hweight hfactor_nonneg
  have hrate : (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
      (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2 ≤
      (count : ℝ) * pOneFournierGuillinShellWeight eta deviation
        (pOneFournierGuillinHeadCutoff eta deviation) * Real.log 9 / 2 := by
    calc
      (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2 =
          ((count : ℝ) * Real.log 9 / 2) *
            (pOneFournierGuillinShellCoefficient eta * deviation *
              (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation)) := by ring
      _ ≤ ((count : ℝ) * Real.log 9 / 2) *
          pOneFournierGuillinShellWeight eta deviation
            (pOneFournierGuillinHeadCutoff eta deviation) := hscaled
      _ = (count : ℝ) * pOneFournierGuillinShellWeight eta deviation
          (pOneFournierGuillinHeadCutoff eta deviation) * Real.log 9 / 2 := by ring
  have hhead := measureReal_biUnion_range_pOneFournierGuillinLargeShellMassTailWithEta_le
    dimension law count (pOneFournierGuillinHeadCutoff eta deviation) hcount heta hdeviation_pos
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale ∈ Finset.range (pOneFournierGuillinHeadCutoff eta deviation),
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
        pOneFournierGuillinHeadCutoff eta deviation *
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation
            (pOneFournierGuillinHeadCutoff eta deviation) * Real.log 9 / 2)) := hhead
    _ ≤ pOneFournierGuillinHeadCutoff eta deviation *
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.exp_le_exp.mpr (neg_le_neg hrate)
      · exact Nat.cast_nonneg _

/--
The finite `J_n` head is a pure exponential once the concrete cutoff's
elementary prefactor fits into half of its Bennett rate.  The displayed
premise is separated so the subsequent source-rate algebra can prove it from
whichever sample-size regime it uses.
-/
theorem measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le_exp_halfRate
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation : ℝ} (heta : 0 < eta) (hdeviation_pos : 0 < deviation)
    (hdeviation_le_one : deviation ≤ 1)
    (habsorb : 2 * Real.rpow deviation (-(1 / (2 * (1 + eta)))) ≤
      Real.exp (((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2) / 2)) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ scale ∈ Finset.range (pOneFournierGuillinHeadCutoff eta deviation),
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2) / 2) := by
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
    (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2
  have hcutoff_lt := pOneFournierGuillinHeadCutoff_lt_two_mul_rpow_neg
    heta hdeviation_pos hdeviation_le_one
  have hcutoff : (pOneFournierGuillinHeadCutoff eta deviation : ℝ) ≤ Real.exp (rate / 2) :=
    (le_of_lt hcutoff_lt).trans (by simpa [rate] using habsorb)
  have hhead := measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le
    dimension law count hcount heta hdeviation_pos hdeviation_le_one
  have habsorbed := AppliedModelingLib.Math.mul_exp_neg_le_exp_neg_sub_of_le_exp
    (prefactor := pOneFournierGuillinHeadCutoff eta deviation) (allowance := rate / 2)
    (rate := rate) hcutoff
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale ∈ Finset.range (pOneFournierGuillinHeadCutoff eta deviation),
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
        pOneFournierGuillinHeadCutoff eta deviation * Real.exp (-rate) := by
      simpa [rate] using hhead
    _ ≤ Real.exp (-(rate - rate / 2)) := habsorbed
    _ = Real.exp (-rate / 2) := by congr 1; ring
    _ = Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2) / 2) := by
      congr 1

/--
The explicit finite-head bound needs only a direct inverse-square-root rate
condition.  This removes the cutoff and its prefactor from the probability
conclusion while retaining the source coefficient and all finite constants.
-/
theorem measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le_exp_halfRate_of_halfInverseSqrtRate
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation : ℝ} (heta : 0 < eta) (hdeviation_pos : 0 < deviation)
    (hdeviation_le_one : deviation ≤ 1)
    (hsample : 2 * Real.rpow deviation (-(1 / 2)) ≤
      ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2) / 2) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ scale ∈ Finset.range (pOneFournierGuillinHeadCutoff eta deviation),
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2) / 2) := by
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
    (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2
  have habsorb : 2 * Real.rpow deviation (-(1 / (2 * (1 + eta)))) ≤
      Real.exp (rate / 2) :=
    two_mul_pOneFournierGuillinHeadPower_le_exp_of_two_mul_rpow_neg_half_le
      heta hdeviation_pos hdeviation_le_one (by simpa [rate] using hsample)
  simpa [rate] using
    (measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le_exp_halfRate
      dimension law count hcount heta hdeviation_pos hdeviation_le_one habsorb)

/--
The concrete finite `J_n` head has the source-shaped quadratic-deviation
exponential rate under an explicit source-coefficient sample-size condition.
This is a complete finite-head estimate; the separate post-cutoff occupancy
tail is still required for the full noncentral shell union.
-/
theorem measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le_exp_squareRate
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation : ℝ} (heta : 0 < eta) (hdeviation_pos : 0 < deviation)
    (hdeviation_le_one : deviation ≤ 1)
    (hsquare : 1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ scale ∈ Finset.range (pOneFournierGuillinHeadCutoff eta deviation),
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) := by
  have hinverse := two_mul_rpow_neg_half_le_pOneFournierGuillinHeadRate_half_of_squareRate
    count hdeviation_pos hsquare
  have hhead :=
    measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le_exp_halfRate_of_halfInverseSqrtRate
      dimension law count hcount heta hdeviation_pos hdeviation_le_one hinverse
  have hsqrt_nonneg : 0 ≤ Real.sqrt deviation := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt deviation ^ 2 = deviation := Real.sq_sqrt hdeviation_pos.le
  have hdeviation_le_sqrt : deviation ≤ Real.sqrt deviation := by
    nlinarith
  have hweight : deviation ^ 2 ≤ deviation * Real.sqrt deviation := by
    calc
      deviation ^ 2 = deviation * deviation := by ring
      _ ≤ deviation * Real.sqrt deviation :=
        mul_le_mul_of_nonneg_left hdeviation_le_sqrt hdeviation_pos.le
  have hfactor_nonneg : 0 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      Real.rpow 2 (-(1 + eta)) * Real.log 9 / 4 := by
    exact div_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _)
            (pOneFournierGuillinShellCoefficient_pos heta).le)
          (Real.rpow_pos_of_pos (by norm_num) _).le)
        (Real.log_nonneg (by norm_num)))
      (by norm_num)
  have hrate : (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4 ≤
      (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2 / 2 := by
    calc
      (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4 =
          ((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * Real.log 9 / 4) * deviation ^ 2 := by ring
      _ ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * Real.log 9 / 4) *
            (deviation * Real.sqrt deviation) :=
        mul_le_mul_of_nonneg_left hweight hfactor_nonneg
      _ = (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2 / 2 := by
        ring
  have hrate' : (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4 ≤
      ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2) / 2 := by
    convert hrate using 1
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale ∈ Finset.range (pOneFournierGuillinHeadCutoff eta deviation),
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          (Real.rpow 2 (-(1 + eta)) * Real.sqrt deviation) * Real.log 9 / 2) / 2) := hhead
    _ ≤ Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) :=
      by
        apply Real.exp_le_exp.mpr
        have hneg := neg_le_neg hrate'
        convert hneg using 1; ring

/--
Once the logarithmic cutoff makes the non-moment part of the source `J_n`
budget no worse than half the radial-moment contribution, the remaining
large-shell tail has the geometric base `2^(alpha - 1 - eta)`.  The source's
explicit cutoff is established separately; this lemma records its exact
per-shell consequence without replacing that numerical obligation.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneLargeGeometricBudgetWithEta_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count scale : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (hweight_pos : 0 < pOneFournierGuillinShellWeight eta deviation scale)
    (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0)
    (hlarge : 9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale)
    (hcut : -(gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha) / 2 ≤
      Real.log (pOneFournierGuillinShellWeight eta deviation scale) -
        Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
          Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
            (law : Measure (EuclideanSpace ℝ (Fin dimension)))) ) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ scale)) := by
  let moment := ∫ x : EuclideanSpace ℝ (Fin dimension),
    Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂ (law : Measure (EuclideanSpace ℝ (Fin dimension)))
  let radiusMoment := gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha
  let logBudget := Real.log (pOneFournierGuillinShellWeight eta deviation scale) +
    radiusMoment - Real.log moment
  have hbudget : radiusMoment / 2 ≤ logBudget := by
    have hcut' := hcut
    simp only [Real.rpow_eq_pow] at hcut'
    dsimp [radiusMoment, logBudget, moment]
    linarith [hcut']
  have hcoefficient_nonneg : 0 ≤ (count : ℝ) *
      pOneFournierGuillinShellWeight eta deviation scale / 2 := by
    positivity
  have hrate_eq : (count : ℝ) * pOneFournierGuillinShellWeight eta deviation scale / 2 *
      (radiusMoment / 2) =
        (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation * gamma / 4 *
          Real.rpow 2 (alpha - 1 - eta) ^ scale := by
    calc
      (count : ℝ) * pOneFournierGuillinShellWeight eta deviation scale / 2 *
          (radiusMoment / 2) =
          (count : ℝ) * gamma / 4 *
            (pOneFournierGuillinShellWeight eta deviation scale *
              Real.rpow (euclideanDyadicCubeRadius scale) alpha) := by
        dsimp [radiusMoment]
        ring
      _ = (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation * gamma / 4 *
          Real.rpow 2 (alpha - 1 - eta) ^ scale := by
        rw [pOneFournierGuillinShellWeight_mul_euclideanDyadicCubeRadius_rpow]
        ring
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation scale / 2 *
          logBudget)) := by
      simpa [logBudget, radiusMoment, moment] using
        (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneLargeLogBudgetWithEta_of_exponentialRadialMoment
          dimension law count scale hcount hweight_pos halpha hgamma hmoment hnonzero hlarge)
    _ ≤ Real.exp (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation scale / 2 *
        (radiusMoment / 2))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hbudget hcoefficient_nonneg]
    _ = Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ scale)) := by rw [hrate_eq]

/--
For every positive exponential-moment exponent, a finite source-shell cutoff
makes both large-`z_n` premises of the parameterized `J_n` bound hold at all
later shells.  The construction is deliberately existential: it proves the
source's eventual numerical mechanism, while the separately recorded
source-specific `n_1` formula is needed for a sharp displayed constant.
-/
theorem exists_pOneFournierGuillin_largeShellCutoff
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (hdeviation_pos : 0 < deviation)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ cutoff : ℕ, ∀ offset,
      law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) ≠ 0 →
      9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
        (cutoff + offset) ∧
      -(gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha) / 2 ≤
        Real.log (pOneFournierGuillinShellWeight eta deviation (cutoff + offset)) -
          Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
            Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
              (law : Measure (EuclideanSpace ℝ (Fin dimension)))) := by
  let moment := ∫ x : EuclideanSpace ℝ (Fin dimension),
    Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂ (law : Measure (EuclideanSpace ℝ (Fin dimension)))
  let logCore := Real.log (pOneFournierGuillinShellCoefficient eta * deviation)
  let affineIntercept : ℝ := 2 / gamma * (Real.log moment - logCore)
  let affineSlope : ℝ := 2 / gamma * ((1 + eta) * Real.log 2)
  let largeIntercept : ℝ := 2 / gamma * Real.log 9
  let intercept : ℝ := max affineIntercept largeIntercept
  let slope : ℝ := max affineSlope 0
  let halfBase : ℝ := Real.rpow 2 (alpha / 2)
  have hhalfBase : 1 < halfBase := by
    dsimp [halfBase]
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < alpha / 2)
  have hhalfBase_sq : halfBase ^ 2 = Real.rpow 2 alpha := by
    dsimp [halfBase]
    calc
      (Real.rpow 2 (alpha / 2)) ^ 2 = Real.rpow 2 ((alpha / 2) * (2 : ℝ)) := by
        simpa only [Real.rpow_eq_pow] using
          (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (alpha / 2) 2).symm
      _ = Real.rpow 2 alpha := by
        congr 1
        ring
  obtain ⟨cutoff, hcutoff⟩ :=
    AppliedModelingLib.Math.exists_cutoff_affine_cutoff_add_le_sq_pow
      (a := intercept) (b := slope) hhalfBase
  refine ⟨cutoff, fun offset hnonzero => ?_⟩
  have hraw := hcutoff offset
  rw [hhalfBase_sq] at hraw
  have hslope_nonneg : 0 ≤ slope := le_max_right _ _
  have hlinear : affineIntercept + affineSlope *
      (((cutoff + offset : ℕ) : ℝ)) ≤
        Real.rpow 2 alpha ^ (cutoff + offset) := by
    have hintercept : affineIntercept ≤ intercept := le_max_left _ _
    have hslope : affineSlope ≤ slope := le_max_left _ _
    have hscaled := mul_le_mul_of_nonneg_right hslope
      (Nat.cast_nonneg (cutoff + offset))
    calc
      affineIntercept + affineSlope * (((cutoff + offset : ℕ) : ℝ)) ≤
          intercept + slope * (((cutoff + offset : ℕ) : ℝ)) := by linarith
      _ ≤ Real.rpow 2 alpha ^ (cutoff + offset) := hraw
  have hlargeLinear : largeIntercept ≤ Real.rpow 2 alpha ^ (cutoff + offset) := by
    calc
      largeIntercept ≤ intercept := le_max_right _ _
      _ ≤ intercept + slope * (((cutoff + offset : ℕ) : ℝ)) := by
        have hmul : 0 ≤ slope * (((cutoff + offset : ℕ) : ℝ)) :=
          mul_nonneg hslope_nonneg (Nat.cast_nonneg _)
        linarith
      _ ≤ Real.rpow 2 alpha ^ (cutoff + offset) := hraw
  have hlinearScaled := mul_le_mul_of_nonneg_left hlinear (show 0 ≤ gamma / 2 by positivity)
  have hlinear_eq : gamma / 2 *
      (affineIntercept + affineSlope * (((cutoff + offset : ℕ) : ℝ)) ) =
        Real.log moment - logCore +
          (1 + eta) * (((cutoff + offset : ℕ) : ℝ)) * Real.log 2 := by
    dsimp [affineIntercept, affineSlope]
    field_simp [hgamma_pos.ne']
  have hpower_eq : gamma / 2 * Real.rpow 2 alpha ^ (cutoff + offset) =
      gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha / 2 := by
    rw [euclideanDyadicCubeRadius_rpow_eq_rpow_pow]
    ring
  have hdominates : Real.log moment - logCore +
      (1 + eta) * (((cutoff + offset : ℕ) : ℝ)) * Real.log 2 ≤
        gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha / 2 := by
    calc
      Real.log moment - logCore +
          (1 + eta) * (((cutoff + offset : ℕ) : ℝ)) * Real.log 2 =
          gamma / 2 * (affineIntercept + affineSlope *
            (((cutoff + offset : ℕ) : ℝ))) := hlinear_eq.symm
      _ ≤ gamma / 2 * Real.rpow 2 alpha ^ (cutoff + offset) := hlinearScaled
      _ = gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha / 2 :=
        hpower_eq
  have hcut : -(gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha) / 2 ≤
      Real.log (pOneFournierGuillinShellWeight eta deviation (cutoff + offset)) -
        Real.log moment := by
    have hweightLog := log_pOneFournierGuillinShellWeight (cutoff + offset)
      heta_pos hdeviation_pos
    dsimp [logCore] at hdominates
    rw [hweightLog]
    linarith
  have hlargeScaled := mul_le_mul_of_nonneg_left hlargeLinear
    (show 0 ≤ gamma / 2 by positivity)
  have hlarge_eq : gamma / 2 * largeIntercept = Real.log 9 := by
    dsimp [largeIntercept]
    field_simp [hgamma_pos.ne']
  have hlargeMoment : Real.log 9 ≤
      gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha / 2 := by
    calc
      Real.log 9 = gamma / 2 * largeIntercept := hlarge_eq.symm
      _ ≤ gamma / 2 * Real.rpow 2 alpha ^ (cutoff + offset) := hlargeScaled
      _ = gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha / 2 :=
        hpower_eq
  have hweight_pos : 0 < pOneFournierGuillinShellWeight eta deviation
      (cutoff + offset) :=
    pOneFournierGuillinShellWeight_pos (cutoff + offset) heta_pos hdeviation_pos
  have hlogTolerance :=
    log_pOneFournierGuillinShellToleranceWithEta_lower_of_exponentialRadialMoment
      dimension law (cutoff + offset) hweight_pos halpha_pos.le hgamma_pos.le hmoment hnonzero
  have hlogLarge : Real.log 9 ≤
      Real.log (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
        (cutoff + offset)) := by
    have hhalfBudget : gamma *
        Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha / 2 ≤
        Real.log (pOneFournierGuillinShellWeight eta deviation (cutoff + offset)) +
          gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha -
            Real.log moment := by
      linarith
    calc
      Real.log 9 ≤ gamma *
          Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha / 2 := hlargeMoment
      _ ≤ Real.log (pOneFournierGuillinShellWeight eta deviation (cutoff + offset)) +
          gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha -
            Real.log moment := hhalfBudget
      _ ≤ Real.log (pOneFournierGuillinShellToleranceWithEta eta deviation
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
          (cutoff + offset)) := by
        simpa [moment] using hlogTolerance
  have hshellMass_pos : 0 <
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (cutoff + offset + 1))) :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension
      (cutoff + offset + 1) law hnonzero
  have htolerance_pos : 0 < pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
      (cutoff + offset) := by
    dsimp [pOneFournierGuillinShellToleranceWithEta]
    exact div_pos hweight_pos hshellMass_pos
  have hlarge : 9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
      (cutoff + offset) := by
    have hexp := Real.exp_le_exp.mpr hlogLarge
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 9), Real.exp_log htolerance_pos] at hexp
    exact hexp
  exact ⟨hlarge, by simpa [moment] using hcut⟩

/--
There is a moment-dependent shell scale such that, once the concrete
finite-head cutoff reaches it, all later positive-mass shells satisfy the
large-`z_n` and residual-log Bennett gates.  The proof explicitly absorbs the
deviation logarithm into the head index instead of assuming a cutoff
certificate.
-/
theorem exists_pOneFournierGuillin_headCutoffLargeShellGateScale
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta alpha gamma : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ gateScale : ℕ, ∀ {deviation : ℝ}, 0 < deviation →
      gateScale ≤ pOneFournierGuillinHeadCutoff eta deviation →
      ∀ offset, law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension
          (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)) ≠ 0 →
      9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension
            (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
        (pOneFournierGuillinHeadCutoff eta deviation + offset) ∧
      -(gamma * Real.rpow (euclideanDyadicCubeRadius
        (pOneFournierGuillinHeadCutoff eta deviation + offset)) alpha) / 2 ≤
        Real.log (pOneFournierGuillinShellWeight eta deviation
          (pOneFournierGuillinHeadCutoff eta deviation + offset)) -
          Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
            Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
              (law : Measure (EuclideanSpace ℝ (Fin dimension)))) := by
  let moment := ∫ x : EuclideanSpace ℝ (Fin dimension),
    Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂ (law : Measure (EuclideanSpace ℝ (Fin dimension)))
  let logCoefficient := Real.log (pOneFournierGuillinShellCoefficient eta)
  let intercept : ℝ := 2 / gamma * max (Real.log moment - logCoefficient) (Real.log 9)
  let slope : ℝ := 2 / gamma * (3 * (1 + eta) * Real.log 2)
  let halfBase : ℝ := Real.rpow 2 (alpha / 2)
  have hhalfBase : 1 < halfBase := by
    dsimp [halfBase]
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < alpha / 2)
  have hhalfBase_sq : halfBase ^ 2 = Real.rpow 2 alpha := by
    dsimp [halfBase]
    calc
      (Real.rpow 2 (alpha / 2)) ^ 2 = Real.rpow 2 ((alpha / 2) * (2 : ℝ)) := by
        simpa only [Real.rpow_eq_pow] using
          (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (alpha / 2) 2).symm
      _ = Real.rpow 2 alpha := by
        congr 1
        ring
  obtain ⟨gateScale, hgateScale⟩ :=
    AppliedModelingLib.Math.exists_cutoff_affine_cutoff_add_le_sq_pow
      (a := intercept) (b := slope) hhalfBase
  refine ⟨gateScale, fun {deviation} hdeviation_pos hgate_le offset hnonzero => ?_⟩
  obtain ⟨shift, hhead_eq⟩ := Nat.exists_eq_add_of_le hgate_le
  let scale : ℕ := pOneFournierGuillinHeadCutoff eta deviation + offset
  have hlinear : intercept + slope * (scale : ℝ) ≤
      Real.rpow 2 alpha ^ scale := by
    have hraw := hgateScale (shift + offset)
    rw [hhalfBase_sq] at hraw
    simpa [scale, hhead_eq, Nat.add_assoc] using hraw
  have hlinearScaled := mul_le_mul_of_nonneg_left hlinear
    (show 0 ≤ gamma / 2 by positivity)
  have hlinear_eq : gamma / 2 * (intercept + slope * (scale : ℝ)) =
      max (Real.log moment - logCoefficient) (Real.log 9) +
        3 * (1 + eta) * (scale : ℝ) * Real.log 2 := by
    dsimp [intercept, slope]
    field_simp [hgamma_pos.ne']
  have hpower_eq : gamma / 2 * Real.rpow 2 alpha ^ scale =
      gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
    rw [euclideanDyadicCubeRadius_rpow_eq_rpow_pow]
    ring
  have hdominates : max (Real.log moment - logCoefficient) (Real.log 9) +
      3 * (1 + eta) * (scale : ℝ) * Real.log 2 ≤
      gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
    calc
      max (Real.log moment - logCoefficient) (Real.log 9) +
          3 * (1 + eta) * (scale : ℝ) * Real.log 2 =
          gamma / 2 * (intercept + slope * (scale : ℝ)) := hlinear_eq.symm
      _ ≤ gamma / 2 * Real.rpow 2 alpha ^ scale := hlinearScaled
      _ = gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := hpower_eq
  have hhead_le_scale : (pOneFournierGuillinHeadCutoff eta deviation : ℝ) ≤
      (scale : ℝ) := by
    exact_mod_cast Nat.le_add_right (pOneFournierGuillinHeadCutoff eta deviation) offset
  have hlogDeviation := neg_log_deviation_le_two_mul_headCutoff_mul_log_two
    heta_pos hdeviation_pos
  have hfactor_nonneg : 0 ≤ 2 * (1 + eta) * Real.log 2 := by positivity
  have hlogDeviation_scale : -Real.log deviation ≤
      2 * (1 + eta) * (scale : ℝ) * Real.log 2 := by
    calc
      -Real.log deviation ≤ 2 * (1 + eta) *
          (pOneFournierGuillinHeadCutoff eta deviation : ℝ) * Real.log 2 := hlogDeviation
      _ = (2 * (1 + eta) * Real.log 2) *
          (pOneFournierGuillinHeadCutoff eta deviation : ℝ) := by ring
      _ ≤ (2 * (1 + eta) * Real.log 2) * (scale : ℝ) :=
        mul_le_mul_of_nonneg_left hhead_le_scale hfactor_nonneg
      _ = 2 * (1 + eta) * (scale : ℝ) * Real.log 2 := by ring
  have hcore : Real.log moment - logCoefficient +
      3 * (1 + eta) * (scale : ℝ) * Real.log 2 ≤
      gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
    calc
      Real.log moment - logCoefficient +
          3 * (1 + eta) * (scale : ℝ) * Real.log 2 ≤
          max (Real.log moment - logCoefficient) (Real.log 9) +
            3 * (1 + eta) * (scale : ℝ) * Real.log 2 := by
              gcongr
              exact le_max_left _ _
      _ ≤ gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := hdominates
  have hcutCore : Real.log moment - logCoefficient - Real.log deviation +
      (1 + eta) * (scale : ℝ) * Real.log 2 ≤
      gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
    linarith
  have hcoefficient_pos : 0 < pOneFournierGuillinShellCoefficient eta :=
    pOneFournierGuillinShellCoefficient_pos heta_pos
  have hcoefficientLog : Real.log
      (pOneFournierGuillinShellCoefficient eta * deviation) =
      logCoefficient + Real.log deviation := by
    dsimp [logCoefficient]
    exact Real.log_mul hcoefficient_pos.ne' hdeviation_pos.ne'
  have hweightLog := log_pOneFournierGuillinShellWeight scale heta_pos hdeviation_pos
  have hcut : -(gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha) / 2 ≤
      Real.log (pOneFournierGuillinShellWeight eta deviation scale) - Real.log moment := by
    rw [hweightLog, hcoefficientLog]
    linarith
  have hterm_nonneg : 0 ≤ 3 * (1 + eta) * (scale : ℝ) * Real.log 2 := by positivity
  have hlargeMoment : Real.log 9 ≤
      gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
    calc
      Real.log 9 ≤ max (Real.log moment - logCoefficient) (Real.log 9) := le_max_right _ _
      _ ≤ max (Real.log moment - logCoefficient) (Real.log 9) +
          3 * (1 + eta) * (scale : ℝ) * Real.log 2 := by linarith
      _ ≤ gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := hdominates
  have hweight_pos : 0 < pOneFournierGuillinShellWeight eta deviation scale :=
    pOneFournierGuillinShellWeight_pos scale heta_pos hdeviation_pos
  have hlogTolerance :=
    log_pOneFournierGuillinShellToleranceWithEta_lower_of_exponentialRadialMoment
      dimension law scale hweight_pos halpha_pos.le hgamma_pos.le hmoment hnonzero
  have hhalfBudget : gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 ≤
      Real.log (pOneFournierGuillinShellWeight eta deviation scale) +
        gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha - Real.log moment := by
    linarith
  have hlogLarge : Real.log 9 ≤
      Real.log (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale) := by
    calc
      Real.log 9 ≤ gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := hlargeMoment
      _ ≤ Real.log (pOneFournierGuillinShellWeight eta deviation scale) +
          gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha - Real.log moment := hhalfBudget
      _ ≤ Real.log (pOneFournierGuillinShellToleranceWithEta eta deviation
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) scale) := by
        simpa [moment] using hlogTolerance
  have hshellMass_pos : 0 <
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension
      (scale + 1) law hnonzero
  have htolerance_pos : 0 < pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale := by
    dsimp [pOneFournierGuillinShellToleranceWithEta]
    exact div_pos hweight_pos hshellMass_pos
  have hlarge : 9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale := by
    have hexp := Real.exp_le_exp.mpr hlogLarge
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 9), Real.exp_log htolerance_pos] at hexp
    exact hexp
  simpa [scale] using ⟨hlarge, hcut⟩

/--
A single large-shell gate scale works for every Euclidean law with the same
bounded exponential radial moment.  This is the uniform form needed before a
history-dependent adaptive sampler can use one deterministic empirical-W₁
schedule.  It strengthens the pointwise gate construction above without
identifying a law-valued deployment map with a measurable kernel.
-/
theorem exists_pOneFournierGuillin_uniformHeadCutoffLargeShellGateScale
    (dimension : ℕ) {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma) :
    ∃ gateScale : ℕ, ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      ∀ {deviation : ℝ}, 0 < deviation →
        gateScale ≤ pOneFournierGuillinHeadCutoff eta deviation →
        ∀ offset, law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension
            (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)) ≠ 0 →
          9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension
                (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
            (pOneFournierGuillinHeadCutoff eta deviation + offset) ∧
          -(gamma * Real.rpow (euclideanDyadicCubeRadius
            (pOneFournierGuillinHeadCutoff eta deviation + offset)) alpha) / 2 ≤
            Real.log (pOneFournierGuillinShellWeight eta deviation
              (pOneFournierGuillinHeadCutoff eta deviation + offset)) -
              Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
                Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂(law : Measure _)) := by
  by_cases hbound : 1 ≤ momentBound
  · let logCoefficient := Real.log (pOneFournierGuillinShellCoefficient eta)
    let intercept : ℝ := 2 / gamma * max (Real.log momentBound - logCoefficient) (Real.log 9)
    let slope : ℝ := 2 / gamma * (3 * (1 + eta) * Real.log 2)
    let halfBase : ℝ := Real.rpow 2 (alpha / 2)
    have hbound_pos : 0 < momentBound := lt_of_lt_of_le zero_lt_one hbound
    have hhalfBase : 1 < halfBase := by
      dsimp [halfBase]
      simpa only [Real.rpow_eq_pow] using
        Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < alpha / 2)
    have hhalfBase_sq : halfBase ^ 2 = Real.rpow 2 alpha := by
      dsimp [halfBase]
      calc
        (Real.rpow 2 (alpha / 2)) ^ 2 = Real.rpow 2 ((alpha / 2) * (2 : ℝ)) := by
          simpa only [Real.rpow_eq_pow] using
            (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (alpha / 2) 2).symm
        _ = Real.rpow 2 alpha := by
          congr 1
          ring
    obtain ⟨gateScale, hgateScale⟩ :=
      AppliedModelingLib.Math.exists_cutoff_affine_cutoff_add_le_sq_pow
        (a := intercept) (b := slope) hhalfBase
    refine ⟨gateScale, fun law hmoment {deviation} hdeviation_pos hgate_le offset hnonzero => ?_⟩
    let moment := ∫ x : EuclideanSpace ℝ (Fin dimension),
      Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂ (law : Measure _)
    obtain ⟨shift, hhead_eq⟩ := Nat.exists_eq_add_of_le hgate_le
    let scale : ℕ := pOneFournierGuillinHeadCutoff eta deviation + offset
    have hmoment_lower : 1 ≤ moment := by
      simpa [moment] using
        (one_le_exponentialRadialMomentIntegral law hgamma_pos.le
          hmoment.hasExponentialRadialMoment)
    have hmoment_pos : 0 < moment := lt_of_lt_of_le zero_lt_one hmoment_lower
    have hmoment_le : moment ≤ momentBound := by
      simpa [moment] using hmoment.integral_le
    have hlog_moment_le : Real.log moment ≤ Real.log momentBound :=
      Real.log_le_log hmoment_pos hmoment_le
    have hlinear : intercept + slope * (scale : ℝ) ≤
        Real.rpow 2 alpha ^ scale := by
      have hraw := hgateScale (shift + offset)
      rw [hhalfBase_sq] at hraw
      simpa [scale, hhead_eq, Nat.add_assoc] using hraw
    have hlinearScaled := mul_le_mul_of_nonneg_left hlinear
      (show 0 ≤ gamma / 2 by positivity)
    have hlinear_eq : gamma / 2 * (intercept + slope * (scale : ℝ)) =
        max (Real.log momentBound - logCoefficient) (Real.log 9) +
          3 * (1 + eta) * (scale : ℝ) * Real.log 2 := by
      dsimp [intercept, slope]
      field_simp [hgamma_pos.ne']
    have hpower_eq : gamma / 2 * Real.rpow 2 alpha ^ scale =
        gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
      rw [euclideanDyadicCubeRadius_rpow_eq_rpow_pow]
      ring
    have hdominates : max (Real.log momentBound - logCoefficient) (Real.log 9) +
        3 * (1 + eta) * (scale : ℝ) * Real.log 2 ≤
        gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
      calc
        max (Real.log momentBound - logCoefficient) (Real.log 9) +
            3 * (1 + eta) * (scale : ℝ) * Real.log 2 =
            gamma / 2 * (intercept + slope * (scale : ℝ)) := hlinear_eq.symm
        _ ≤ gamma / 2 * Real.rpow 2 alpha ^ scale := hlinearScaled
        _ = gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := hpower_eq
    have hhead_le_scale : (pOneFournierGuillinHeadCutoff eta deviation : ℝ) ≤
        (scale : ℝ) := by
      exact_mod_cast Nat.le_add_right (pOneFournierGuillinHeadCutoff eta deviation) offset
    have hlogDeviation := neg_log_deviation_le_two_mul_headCutoff_mul_log_two
      heta_pos hdeviation_pos
    have hfactor_nonneg : 0 ≤ 2 * (1 + eta) * Real.log 2 := by positivity
    have hlogDeviation_scale : -Real.log deviation ≤
        2 * (1 + eta) * (scale : ℝ) * Real.log 2 := by
      calc
        -Real.log deviation ≤ 2 * (1 + eta) *
            (pOneFournierGuillinHeadCutoff eta deviation : ℝ) * Real.log 2 := hlogDeviation
        _ = (2 * (1 + eta) * Real.log 2) *
            (pOneFournierGuillinHeadCutoff eta deviation : ℝ) := by ring
        _ ≤ (2 * (1 + eta) * Real.log 2) * (scale : ℝ) :=
          mul_le_mul_of_nonneg_left hhead_le_scale hfactor_nonneg
        _ = 2 * (1 + eta) * (scale : ℝ) * Real.log 2 := by ring
    have hcoreBound : Real.log momentBound - logCoefficient +
        3 * (1 + eta) * (scale : ℝ) * Real.log 2 ≤
        gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
      calc
        Real.log momentBound - logCoefficient +
            3 * (1 + eta) * (scale : ℝ) * Real.log 2 ≤
            max (Real.log momentBound - logCoefficient) (Real.log 9) +
              3 * (1 + eta) * (scale : ℝ) * Real.log 2 := by
              gcongr
              exact le_max_left _ _
        _ ≤ gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := hdominates
    have hcutCoreBound : Real.log momentBound - logCoefficient - Real.log deviation +
        (1 + eta) * (scale : ℝ) * Real.log 2 ≤
        gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
      linarith
    have hcutCore : Real.log moment - logCoefficient - Real.log deviation +
        (1 + eta) * (scale : ℝ) * Real.log 2 ≤
        gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
      linarith
    have hcoefficient_pos : 0 < pOneFournierGuillinShellCoefficient eta :=
      pOneFournierGuillinShellCoefficient_pos heta_pos
    have hcoefficientLog : Real.log
        (pOneFournierGuillinShellCoefficient eta * deviation) =
        logCoefficient + Real.log deviation := by
      dsimp [logCoefficient]
      exact Real.log_mul hcoefficient_pos.ne' hdeviation_pos.ne'
    have hweightLog := log_pOneFournierGuillinShellWeight scale heta_pos hdeviation_pos
    have hcut : -(gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha) / 2 ≤
        Real.log (pOneFournierGuillinShellWeight eta deviation scale) - Real.log moment := by
      rw [hweightLog, hcoefficientLog]
      linarith
    have hterm_nonneg : 0 ≤ 3 * (1 + eta) * (scale : ℝ) * Real.log 2 := by positivity
    have hlargeMoment : Real.log 9 ≤
        gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := by
      calc
        Real.log 9 ≤ max (Real.log momentBound - logCoefficient) (Real.log 9) :=
          le_max_right _ _
        _ ≤ max (Real.log momentBound - logCoefficient) (Real.log 9) +
            3 * (1 + eta) * (scale : ℝ) * Real.log 2 := by linarith
        _ ≤ gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 := hdominates
    have hweight_pos : 0 < pOneFournierGuillinShellWeight eta deviation scale :=
      pOneFournierGuillinShellWeight_pos scale heta_pos hdeviation_pos
    have hlogTolerance :=
      log_pOneFournierGuillinShellToleranceWithEta_lower_of_exponentialRadialMoment
        dimension law scale hweight_pos halpha_pos.le hgamma_pos.le
          hmoment.hasExponentialRadialMoment hnonzero
    have hhalfBudget : gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 ≤
        Real.log (pOneFournierGuillinShellWeight eta deviation scale) +
          gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha - Real.log moment := by
      linarith
    have hlogLarge : Real.log 9 ≤
        Real.log (pOneFournierGuillinShellToleranceWithEta eta deviation
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) scale) := by
      calc
        Real.log 9 ≤ gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha / 2 :=
          hlargeMoment
        _ ≤ Real.log (pOneFournierGuillinShellWeight eta deviation scale) +
            gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha - Real.log moment :=
          hhalfBudget
        _ ≤ Real.log (pOneFournierGuillinShellToleranceWithEta eta deviation
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) scale) := by
          simpa [moment] using hlogTolerance
    have hshellMass_pos : 0 <
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) :=
      euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension
        (scale + 1) law hnonzero
    have htolerance_pos : 0 < pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale := by
      dsimp [pOneFournierGuillinShellToleranceWithEta]
      exact div_pos hweight_pos hshellMass_pos
    have hlarge : 9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale := by
      have hexp := Real.exp_le_exp.mpr hlogLarge
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 9), Real.exp_log htolerance_pos] at hexp
      exact hexp
    simpa [scale, moment] using ⟨hlarge, hcut⟩
  · refine ⟨0, fun law hmoment {deviation} _ _ _ _ => ?_⟩
    have hmoment_lower : 1 ≤ ∫ x : EuclideanSpace ℝ (Fin dimension),
        Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂ (law : Measure _) :=
      one_le_exponentialRadialMomentIntegral law hgamma_pos.le
        hmoment.hasExponentialRadialMoment
    have hcontr : False := (not_le_of_gt (lt_of_not_ge hbound))
      (hmoment_lower.trans hmoment.integral_le)
    exact hcontr.elim

/--
The exponential-moment large-shell gates hold at the explicit finite-head
cutoff throughout a concrete nonempty small-deviation regime.  Its radius is
constructed from the moment-dependent gate scale, not postulated.
-/
theorem exists_pOneFournierGuillin_headCutoffLargeShellGates_smallDeviation
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta alpha gamma : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ gateScale : ℕ, ∀ {deviation : ℝ}, 0 < deviation →
      deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      ∀ offset, law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension
          (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)) ≠ 0 →
      9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension
            (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
        (pOneFournierGuillinHeadCutoff eta deviation + offset) ∧
      -(gamma * Real.rpow (euclideanDyadicCubeRadius
        (pOneFournierGuillinHeadCutoff eta deviation + offset)) alpha) / 2 ≤
        Real.log (pOneFournierGuillinShellWeight eta deviation
          (pOneFournierGuillinHeadCutoff eta deviation + offset)) -
          Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
            Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
              (law : Measure (EuclideanSpace ℝ (Fin dimension)))) := by
  obtain ⟨gateScale, hgate⟩ := exists_pOneFournierGuillin_headCutoffLargeShellGateScale
    dimension law heta_pos halpha_pos hgamma_pos hmoment
  refine ⟨gateScale, fun {deviation} hdeviation_pos hdeviation_le offset hnonzero => ?_⟩
  exact hgate hdeviation_pos
    (pOneFournierGuillinGateScale_le_headCutoff_of_le_gateRadius
      gateScale heta_pos hdeviation_pos hdeviation_le)
    offset hnonzero

/--
The finite-head large-shell gates admit one deterministic small-deviation
radius for every law in a uniformly bounded exponential-moment class.  This
is the form that can be passed through an adaptive sampling kernel.
-/
theorem exists_pOneFournierGuillin_uniformHeadCutoffLargeShellGates_smallDeviation
    (dimension : ℕ) {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma) :
    ∃ gateScale : ℕ, ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      ∀ {deviation : ℝ}, 0 < deviation →
        deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
        ∀ offset, law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension
            (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)) ≠ 0 →
          9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension
                (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
            (pOneFournierGuillinHeadCutoff eta deviation + offset) ∧
          -(gamma * Real.rpow (euclideanDyadicCubeRadius
            (pOneFournierGuillinHeadCutoff eta deviation + offset)) alpha) / 2 ≤
            Real.log (pOneFournierGuillinShellWeight eta deviation
              (pOneFournierGuillinHeadCutoff eta deviation + offset)) -
              Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
                Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂(law : Measure _)) := by
  obtain ⟨gateScale, hgate⟩ :=
    exists_pOneFournierGuillin_uniformHeadCutoffLargeShellGateScale
      dimension heta_pos halpha_pos hgamma_pos
  refine ⟨gateScale, fun law hmoment {deviation} hdeviation_pos hdeviation_le offset hnonzero => ?_⟩
  exact hgate law hmoment hdeviation_pos
    (pOneFournierGuillinGateScale_le_headCutoff_of_le_gateRadius
      gateScale heta_pos hdeviation_pos hdeviation_le)
    offset hnonzero

/--
The exact large-shell count budget retained by the source: the minimum of the
optimized Bennett rate and the literal sparse-cell occupancy rate.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_min_bennett_count
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (hcount : 0 < count)
    (z : ℝ) (hz_one_lt : 1 < z)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell z) ≤
      min
        (Real.exp (-((count : ℝ) *
          (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell) *
          ((1 + z) * Real.log (1 + z) - z))))
        (count * (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell)) := by
  exact le_min
    (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_exp_bennett
      dimension law count shell hcount z hz_one_lt hnonzero)
    (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_count_mul
      dimension law count shell hcount z hz_one_lt hnonzero)

/--
The filtered source `J_n` event retains the exact minimum of the optimized
Bennett and sparse-occupancy bounds.  This lets a later cutoff allocation use
the two source branches at different shell scales without reintroducing the
raw relative-deviation event.
-/
theorem measureReal_pOneFournierGuillinLargeShellMassTailWithEta_le_min_bennett_count
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation : ℝ} (scale : ℕ) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
      min
        (Real.exp (-((count : ℝ) *
          (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1)) *
          ((1 + pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale) *
            Real.log (1 + pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale) -
              pOneFournierGuillinShellToleranceWithEta eta deviation
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension (scale + 1))) scale))))
        (count * (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) := by
  let z := pOneFournierGuillinShellToleranceWithEta eta deviation
    ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension (scale + 1))) scale
  by_cases hlarge : 9 ≤ z
  · rw [pOneFournierGuillinLargeShellMassTailWithEta, if_pos hlarge]
    by_cases hzero : law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension (scale + 1)) = 0
    · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
        dimension law count (scale + 1) z hzero]
      exact le_min (Real.exp_pos _).le (by positivity)
    · simpa [z] using
        (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_min_bennett_count
          dimension law count (scale + 1) hcount z (by linarith) hzero)
  · rw [pOneFournierGuillinLargeShellMassTailWithEta, if_neg hlarge]
    rw [measureReal_empty]
    exact le_min (Real.exp_pos _).le (by positivity)

/--
The sparse-occupancy side of the filtered `J_n` event is controlled by the
source's exponential radial moment at the cube shell's inner radius.  Unlike
the Bennett branch, this estimate has no relative-error factor and is the
tail ingredient used by the source's second cutoff comparison.
-/
theorem measureReal_pOneFournierGuillinLargeShellMassTailWithEta_le_count_mul_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ} (scale : ℕ)
    (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
      (count : ℝ) *
        (Real.exp (-(gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha)) *
          ∫ x : EuclideanSpace ℝ (Fin dimension),
            Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
              (law : Measure (EuclideanSpace ℝ (Fin dimension)))) := by
  let z := pOneFournierGuillinShellToleranceWithEta eta deviation
    ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension (scale + 1))) scale
  by_cases hlarge : 9 ≤ z
  · rw [pOneFournierGuillinLargeShellMassTailWithEta, if_pos hlarge]
    by_cases hzero : law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension (scale + 1)) = 0
    · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
        dimension law count (scale + 1) z hzero]
      positivity
    · have hcountBound :=
        measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_count_mul
          dimension law count (scale + 1) hcount z (by linarith) hzero
      have hmassBound :=
        measureReal_euclideanDyadicCubeShell_succ_le_exponentialRadialMoment
          dimension scale law halpha hgamma hmoment
      calc
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
              (scale + 1) z) ≤
            (count : ℝ) * (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1)) := by
          simpa [z] using hcountBound
        _ ≤ (count : ℝ) *
            (Real.exp (-(gamma * Real.rpow (euclideanDyadicCubeRadius scale) alpha)) *
              ∫ x : EuclideanSpace ℝ (Fin dimension),
                Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
                  (law : Measure (EuclideanSpace ℝ (Fin dimension)))) := by
          exact mul_le_mul_of_nonneg_left hmassBound (Nat.cast_nonneg _)
  · rw [pOneFournierGuillinLargeShellMassTailWithEta, if_neg hlarge]
    rw [measureReal_empty]
    positivity

/--
After any cutoff, the sparse-occupancy branch of the source's `J_n` shell
allocation has an explicit exponential-moment tail.  Its geometric base is
`2^alpha`, so this is available for every positive radial-moment exponent.
-/
theorem measureReal_iUnion_cutoff_add_pOneFournierGuillinLargeShellMassTailWithEta_le_count_mul_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count cutoff : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation
            (cutoff + offset)) ≤
      (count : ℝ) *
        (∫ x : EuclideanSpace ℝ (Fin dimension),
          Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
            (law : Measure (EuclideanSpace ℝ (Fin dimension)))) *
          (Real.exp (-(gamma * Real.rpow 2 alpha ^ cutoff)) /
            (1 - Real.exp (-(gamma * Real.rpow 2 alpha ^ cutoff *
              (Real.rpow 2 alpha - 1))))) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun offset =>
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation
      (cutoff + offset)
  let base : ℝ := Real.rpow 2 alpha
  let rate : ℝ := gamma * base ^ cutoff
  let moment : ℝ := ∫ x : EuclideanSpace ℝ (Fin dimension),
    Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
      (law : Measure (EuclideanSpace ℝ (Fin dimension)))
  let coefficient : ℝ := (count : ℝ) * moment
  let budget : ℕ → ℝ := fun offset => coefficient * Real.exp (-rate * base ^ offset)
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hbase : 1 < base := by
    dsimp [base]
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) halpha_pos
  have hmoment_nonneg : 0 ≤ moment := by
    dsimp [moment]
    apply integral_nonneg
    intro x
    exact (Real.exp_pos _).le
  have hcoefficient_nonneg : 0 ≤ coefficient := by
    dsimp [coefficient]
    positivity
  have hrate_pos : 0 < rate := by
    dsimp [rate]
    positivity
  have hbudget_nonneg : ∀ offset, 0 ≤ budget offset := by
    intro offset
    dsimp [budget]
    positivity
  have hsum : (∑' offset, ENNReal.ofReal (budget offset)) ≠ ⊤ := by
    exact (AppliedModelingLib.Math.summable_exp_neg_mul_pow hrate_pos hbase).mul_left coefficient |>.tsum_ofReal_ne_top
  have hiUnion := measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget
    hbudget_nonneg (fun offset => by
      dsimp [sampleLaw, tail]
      have htail :=
        measureReal_pOneFournierGuillinLargeShellMassTailWithEta_le_count_mul_exponentialRadialMoment
          dimension law count hcount (eta := eta) (deviation := deviation) (cutoff + offset)
          halpha_pos.le hgamma_pos.le hmoment
      calc
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation
              (cutoff + offset)) ≤
            (count : ℝ) *
              (Real.exp (-(gamma * Real.rpow
                (euclideanDyadicCubeRadius (cutoff + offset)) alpha)) * moment) := by
          simpa [moment] using htail
        _ = budget offset := by
          dsimp [budget, coefficient, rate, base]
          rw [← Real.rpow_eq_pow, euclideanDyadicCubeRadius_rpow_eq_rpow_pow, pow_add,
            ← Real.rpow_eq_pow (2 : ℝ) alpha]
          ring) hsum
  have htsum_real :
      (∑' offset, ENNReal.ofReal (budget offset)).toReal = ∑' offset, budget offset := by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro offset
    exact ENNReal.toReal_ofReal (hbudget_nonneg offset)
  have hseries :=
    AppliedModelingLib.Math.tsum_exp_neg_mul_pow_le_exp_neg_div_one_sub_exp_neg
      hrate_pos le_rfl hbase
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation
            (cutoff + offset)) = sampleLaw.real (⋃ offset, tail offset) := by rfl
    _ ≤ (∑' offset, ENNReal.ofReal (budget offset)).toReal := hiUnion
    _ = ∑' offset, budget offset := htsum_real
    _ = coefficient * ∑' offset, Real.exp (-rate * base ^ offset) := by
      rw [tsum_mul_left]
    _ ≤ coefficient *
        (Real.exp (-rate) /
          (1 - Real.exp (-(rate * (base - 1))))) := by
      exact mul_le_mul_of_nonneg_left hseries hcoefficient_nonneg
    _ = (count : ℝ) *
        (∫ x : EuclideanSpace ℝ (Fin dimension),
          Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
            (law : Measure (EuclideanSpace ℝ (Fin dimension)))) *
          (Real.exp (-(gamma * Real.rpow 2 alpha ^ cutoff)) /
            (1 - Real.exp (-(gamma * Real.rpow 2 alpha ^ cutoff *
              (Real.rpow 2 alpha - 1))))) := by
      rfl

/--
The checked small-`z_n` shell failure bound after inserting the fifth-order
source-mass envelope and the `p = 1`, `eta = 1` tolerance.  It is the concrete
`I_n` summand before the final geometric-series summation.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneSmallBudget
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell : ℕ) (hcount : 0 < count)
    {deviation massConstant : ℝ} (hdeviation_nonneg : 0 ≤ deviation)
    (hmassConstant_pos : 0 < massConstant)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (hshellMass : (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell) ≤
        massConstant / (2 : ℝ) ^ (5 * shell))
    (hsmall : pOneFournierGuillinShellTolerance deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) shell ≤ 2) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
          (pOneFournierGuillinShellTolerance deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell)) ≤
      2 * Real.exp (-((count : ℝ) * deviation ^ 2 * (2 : ℝ) ^ shell /
        (16 * massConstant))) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension shell)
  let z := pOneFournierGuillinShellTolerance deviation shellMass shell
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension shell law hnonzero
  have hquadratic :=
    measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_exp_quadratic
      dimension law count shell hcount z (by
        unfold z pOneFournierGuillinShellTolerance
        exact div_nonneg hdeviation_nonneg (by positivity))
      (by simpa [z, shellMass] using hsmall)
  have hquadratic' :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        2 * Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 4))) := by
    simpa [shellMass] using hquadratic
  have hlower := pOneFournierGuillinShellTolerance_quadraticExponent_lower
    (deviation := deviation) (shellMass := shellMass) (massConstant := massConstant) shell
      hshellMass_pos hmassConstant_pos (by simpa [shellMass] using hshellMass)
  have hlower' : deviation ^ 2 * (2 : ℝ) ^ shell / (16 * massConstant) ≤
      shellMass * (z ^ 2 / 4) := by
    simpa [z] using hlower
  change (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
    (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell z) ≤ _
  rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hnonzero]
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        2 * Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 4))) := hquadratic'
    _ ≤ 2 * Real.exp (-((count : ℝ) * deviation ^ 2 * (2 : ℝ) ^ shell /
        (16 * massConstant))) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hcount_nonneg : 0 ≤ (count : ℝ) := Nat.cast_nonneg _
      have hscaled_lower := mul_le_mul_of_nonneg_left hlower' hcount_nonneg
      have hneg := neg_le_neg hscaled_lower
      convert hneg using 1 <;> ring

/--
Scale-indexed form of the `I_n` summand.  The source numbers the noncentral
cube shell by `n + 1` while its radius and tolerance use scale `n`, so this
version keeps the event shell separate from the dyadic allocation scale.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneSmallBudget_atScale
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell scale : ℕ) (hcount : 0 < count)
    {deviation massConstant : ℝ} (hdeviation_nonneg : 0 ≤ deviation)
    (hmassConstant_pos : 0 < massConstant)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (hshellMass : (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell) ≤
        massConstant / (2 : ℝ) ^ (5 * scale))
    (hsmall : pOneFournierGuillinShellTolerance deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) scale ≤ 2) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
          (pOneFournierGuillinShellTolerance deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) scale)) ≤
      2 * Real.exp (-((count : ℝ) * deviation ^ 2 * (2 : ℝ) ^ scale /
        (16 * massConstant))) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension shell)
  let z := pOneFournierGuillinShellTolerance deviation shellMass scale
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension shell law hnonzero
  have hquadratic :=
    measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_exp_quadratic
      dimension law count shell hcount z (by
        unfold z pOneFournierGuillinShellTolerance
        exact div_nonneg hdeviation_nonneg (by positivity))
      (by simpa [z, shellMass] using hsmall)
  have hquadratic' :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        2 * Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 4))) := by
    simpa [shellMass] using hquadratic
  have hlower := pOneFournierGuillinShellTolerance_quadraticExponent_lower
    (deviation := deviation) (shellMass := shellMass) (massConstant := massConstant) scale
      hshellMass_pos hmassConstant_pos (by simpa [shellMass] using hshellMass)
  have hlower' : deviation ^ 2 * (2 : ℝ) ^ scale / (16 * massConstant) ≤
      shellMass * (z ^ 2 / 4) := by
    simpa [z] using hlower
  change (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
    (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell z) ≤ _
  rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hnonzero]
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        2 * Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 4))) := hquadratic'
    _ ≤ 2 * Real.exp (-((count : ℝ) * deviation ^ 2 * (2 : ℝ) ^ scale /
        (16 * massConstant))) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hcount_nonneg : 0 ≤ (count : ℝ) := Nat.cast_nonneg _
      have hscaled_lower := mul_le_mul_of_nonneg_left hlower' hcount_nonneg
      have hneg := neg_le_neg hscaled_lower
      convert hneg using 1 <;> ring

/--
Parameterized source `I_n` summand.  The `eta ≤ 1` gate is exactly what lets
the fixed fifth-order shell envelope retain a dyadic rate for the full
`alpha > 1` exponential-moment branch.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneSmallBudgetWithEta_atScale
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell scale : ℕ) (hcount : 0 < count)
    {eta deviation massConstant : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) (hdeviation_pos : 0 < deviation)
    (hmassConstant_pos : 0 < massConstant)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (hshellMass : (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell) ≤
        massConstant / (2 : ℝ) ^ (5 * scale))
    (hsmall : pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) scale ≤ 2) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) scale)) ≤
      2 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 * (2 : ℝ) ^ scale / (4 * massConstant))) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension shell)
  let z := pOneFournierGuillinShellToleranceWithEta eta deviation shellMass scale
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension shell law hnonzero
  have hz_pos : 0 < z := by
    exact div_pos
      (pOneFournierGuillinShellWeight_pos scale heta_pos hdeviation_pos) hshellMass_pos
  have hquadratic :=
    measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_exp_quadratic
      dimension law count shell hcount z hz_pos.le (by simpa [z, shellMass] using hsmall)
  have hquadratic' :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        2 * Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 4))) := by
    simpa [shellMass] using hquadratic
  have hlower := pOneFournierGuillinShellToleranceWithEta_quadraticExponent_lower
    (eta := eta) (deviation := deviation) (shellMass := shellMass)
    (massConstant := massConstant) scale heta_le_one hshellMass_pos hmassConstant_pos
      (by simpa [shellMass] using hshellMass)
  have hlower' : pOneFournierGuillinShellCoefficient eta ^ 2 * deviation ^ 2 *
      (2 : ℝ) ^ scale / (4 * massConstant) ≤ shellMass * (z ^ 2 / 4) := by
    simpa [z] using hlower
  change (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
    (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell z) ≤ _
  rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hnonzero]
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        2 * Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 4))) := hquadratic'
    _ ≤ 2 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 * (2 : ℝ) ^ scale / (4 * massConstant))) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hcount_nonneg : 0 ≤ (count : ℝ) := Nat.cast_nonneg _
      have hscaled_lower := mul_le_mul_of_nonneg_left hlower' hcount_nonneg
      have hneg := neg_le_neg hscaled_lower
      convert hneg using 1 <;> ring

/--
Parameterized bounded-shell allocation, jointly covering the source's
quadratic `z ≤ 2` branch and the finite transition band `2 ≤ z ≤ 9`.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneBoundedBudgetWithEta_atScale
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell scale : ℕ) (hcount : 0 < count)
    {eta deviation massConstant : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) (hdeviation_pos : 0 < deviation)
    (hmassConstant_pos : 0 < massConstant)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (hshellMass : (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell) ≤
        massConstant / (2 : ℝ) ^ (5 * scale))
    (hbounded : pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) scale ≤ 9) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) scale)) ≤
      2 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 * (2 : ℝ) ^ scale / (18 * massConstant))) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension shell)
  let z := pOneFournierGuillinShellToleranceWithEta eta deviation shellMass scale
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension shell law hnonzero
  have hz_pos : 0 < z := by
    exact div_pos
      (pOneFournierGuillinShellWeight_pos scale heta_pos hdeviation_pos) hshellMass_pos
  have hquadratic :=
    measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_two_exp_quadratic_of_le_nine
      dimension law count shell hcount z hz_pos.le (by simpa [z, shellMass] using hbounded)
  have hquadratic' :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        2 * Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 18))) := by
    simpa [shellMass] using hquadratic
  have hlower := pOneFournierGuillinShellToleranceWithEta_quadraticExponent_lower
    (eta := eta) (deviation := deviation) (shellMass := shellMass)
    (massConstant := massConstant) scale heta_le_one hshellMass_pos hmassConstant_pos
      (by simpa [shellMass] using hshellMass)
  have hlower' : pOneFournierGuillinShellCoefficient eta ^ 2 * deviation ^ 2 *
      (2 : ℝ) ^ scale / (18 * massConstant) ≤ shellMass * (z ^ 2 / 18) := by
    calc
      pOneFournierGuillinShellCoefficient eta ^ 2 * deviation ^ 2 *
          (2 : ℝ) ^ scale / (18 * massConstant) =
          (2 / 9 : ℝ) *
            (pOneFournierGuillinShellCoefficient eta ^ 2 * deviation ^ 2 *
              (2 : ℝ) ^ scale / (4 * massConstant)) := by ring
      _ ≤ (2 / 9 : ℝ) * (shellMass * (z ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left hlower (by norm_num)
      _ = shellMass * (z ^ 2 / 18) := by ring
  change (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
    (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell z) ≤ _
  rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hnonzero]
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        2 * Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 18))) := hquadratic'
    _ ≤ 2 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 * (2 : ℝ) ^ scale / (18 * massConstant))) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hcount_nonneg : 0 ≤ (count : ℝ) := Nat.cast_nonneg _
      have hscaled_lower := mul_le_mul_of_nonneg_left hlower' hcount_nonneg
      have hneg := neg_le_neg hscaled_lower
      convert hneg using 1 <;> ring

/--
The bounded middle band `2 ≤ z_n ≤ 9` can still be charged to a quadratic
shell budget using the fixed Chernoff tilt.  Keeping it separate makes the
eventual `z_n > 9` Bennett/occupancy allocation explicit rather than silently
extending the source's `z_n ≤ 2` estimate.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneMiddleBudget_atScale
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell scale : ℕ) (hcount : 0 < count)
    {deviation massConstant : ℝ}
    (hmassConstant_pos : 0 < massConstant)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (hshellMass : (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell) ≤
        massConstant / (2 : ℝ) ^ (5 * scale))
    (hmiddle_lower : 2 ≤ pOneFournierGuillinShellTolerance deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) scale)
    (hmiddle_upper : pOneFournierGuillinShellTolerance deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) scale ≤ 9) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
          (pOneFournierGuillinShellTolerance deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) scale)) ≤
      Real.exp (-((count : ℝ) * deviation ^ 2 * (2 : ℝ) ^ scale /
        (72 * massConstant))) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension shell)
  let z := pOneFournierGuillinShellTolerance deviation shellMass scale
  have hshellMass_pos : 0 < shellMass :=
    euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension shell law hnonzero
  have hmiddle :=
    measure_finiteIIDCellFrequency_relativeTail_le_exp_quadratic_of_two_le_of_le_nine
      law count hcount (euclideanDyadicCubeShell dimension shell)
      (measurableSet_euclideanDyadicCubeShell dimension shell) z
      (by simpa [z, shellMass] using hmiddle_lower)
      (by simpa [z, shellMass] using hmiddle_upper)
  have hmiddle' :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 18))) := by
    simpa [shellMass] using hmiddle
  have hlower := pOneFournierGuillinShellTolerance_quadraticExponent_lower
    (deviation := deviation) (shellMass := shellMass) (massConstant := massConstant) scale
      hshellMass_pos hmassConstant_pos (by simpa [shellMass] using hshellMass)
  have hlower' : deviation ^ 2 * (2 : ℝ) ^ scale / (72 * massConstant) ≤
      shellMass * (z ^ 2 / 18) := by
    calc
      deviation ^ 2 * (2 : ℝ) ^ scale / (72 * massConstant) =
          (2 / 9 : ℝ) * (deviation ^ 2 * (2 : ℝ) ^ scale /
            (16 * massConstant)) := by ring
      _ ≤ (2 / 9 : ℝ) * (shellMass * (z ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (by simpa [z] using hlower) (by norm_num)
      _ = shellMass * (z ^ 2 / 18) := by ring
  change (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
    (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell z) ≤ _
  rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hnonzero]
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTail dimension law count shell z) ≤
        Real.exp (-((count : ℝ) * shellMass * (z ^ 2 / 18))) := hmiddle'
    _ ≤ Real.exp (-((count : ℝ) * deviation ^ 2 * (2 : ℝ) ^ scale /
        (72 * massConstant))) := by
      apply Real.exp_le_exp.mpr
      have hcount_nonneg : 0 ≤ (count : ℝ) := Nat.cast_nonneg _
      have hscaled_lower := mul_le_mul_of_nonneg_left hlower' hcount_nonneg
      have hneg := neg_le_neg hscaled_lower
      convert hneg using 1 <;> ring

/--
The central source cube needs no radial tail estimate: its probability mass is
at most one.  This is the p-one small-deviation bound at scale zero, stated
with an arbitrary source constant at least one so it composes with a common
noncentral tail constant later.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_zero_le_pOneSmallBudget
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {deviation massConstant : ℝ} (hdeviation_nonneg : 0 ≤ deviation)
    (hmassConstant_one : 1 ≤ massConstant)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension 0) ≠ 0)
    (hsmall : pOneFournierGuillinShellTolerance deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension 0)) 0 ≤ 2) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count 0
          (pOneFournierGuillinShellTolerance deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension 0)) 0)) ≤
      2 * Real.exp (-((count : ℝ) * deviation ^ 2 / (16 * massConstant))) := by
  have hmassConstant_pos : 0 < massConstant :=
    lt_of_lt_of_le (by norm_num) hmassConstant_one
  have hshellMass : (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension 0) ≤ massConstant / (2 : ℝ) ^ (5 * 0) := by
    simpa using (measureReal_le_one (μ := (law : Measure
      (EuclideanSpace ℝ (Fin dimension)))) (s := euclideanDyadicCubeShell dimension 0)).trans
        hmassConstant_one
  simpa using
    (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneSmallBudget_atScale
      dimension law count 0 0 hcount hdeviation_nonneg hmassConstant_pos hnonzero hshellMass hsmall)

/--
The central totalized relative-mass event also admits a mass-independent
absolute Hoeffding bound whenever its displayed relative threshold equals a
fixed absolute error.  This treats a population-null central shell directly
through totalization and otherwise invokes the checked one-cell two-sided
finite-IID estimate.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_zero_le_absoluteBudget
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count) (z error : ℝ) (herror : 0 ≤ error)
    (hthreshold :
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension 0) * z = error) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count 0 z) ≤
      2 * Real.exp (-((count : ℝ) * error) ^ 2 /
        (2 * (count : ℝ) * (1 / 4 : ℝ))) := by
  classical
  by_cases hzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension 0) = 0
  · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
      dimension law count 0 z hzero]
    positivity
  · rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hzero]
    have hevent : finiteIIDEuclideanDyadicCubeShellMassRelativeTail
        dimension law count 0 z =
        {sample | error ≤
          |finiteIIDCellFrequency count (euclideanDyadicCubeShell dimension 0) sample -
            (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension 0)|} := by
      ext sample
      simp only [Set.mem_setOf_eq, finiteIIDEuclideanDyadicCubeShellMassRelativeTail]
      rw [hthreshold]
    rw [hevent]
    let cell : Fin 1 → Set (EuclideanSpace ℝ (Fin dimension)) := fun _ =>
      euclideanDyadicCubeShell dimension 0
    have hcell : ∀ piece, MeasurableSet (cell piece) := by
      intro piece
      exact measurableSet_euclideanDyadicCubeShell dimension 0
    have htail := measure_finiteIID_existsCellFrequency_absDeviation_le_exp
      (Piece := Fin 1) law count hcount cell hcell error herror
    simpa [cell] using htail

/--
At the central shell, the source's eta-weighted relative tolerance has a
fixed absolute size.  The resulting totalized event therefore has an explicit
Hoeffding bound without imposing a lower bound on the central source mass.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_zero_le_pOneWithEtaAbsoluteBudget
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count) (eta deviation : ℝ)
    (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count 0
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension 0)) 0)) ≤
      2 * Real.exp
        (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
          (2 * (count : ℝ) * (1 / 4 : ℝ))) := by
  classical
  let mass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension 0)
  let z := pOneFournierGuillinShellToleranceWithEta eta deviation mass 0
  let error := pOneFournierGuillinShellWeight eta deviation 0
  by_cases hzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension 0) = 0
  · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
      dimension law count 0 z hzero]
    positivity
  · have hmass_pos : 0 < mass :=
      euclideanDyadicCubeShellMassReal_pos_of_restrict_ne_zero dimension 0 law hzero
    have hthreshold : mass * z = error :=
      shellMass_mul_pOneFournierGuillinShellToleranceWithEta 0 hmass_pos
    simpa [mass, z, error] using
      (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_zero_le_absoluteBudget
        dimension law count hcount z error (by
          dsimp [error, pOneFournierGuillinShellWeight]
          exact mul_nonneg
            (mul_nonneg (pOneFournierGuillinShellCoefficient_pos heta_pos).le
              hdeviation_nonneg)
            (Real.rpow_pos_of_pos (by norm_num) _).le) hthreshold)

/-- The noncentral source-shell union with shell-indexed tolerances is the
offset-indexed union at the geometrically scaled deviation. -/
theorem iUnion_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_pOneWithEta_eq_scaled
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation : ℝ) :
    (⋃ scale,
      finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
        (scale + 1)
        (pOneFournierGuillinShellToleranceWithEta eta deviation
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) (scale + 1))) =
      ⋃ scale,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta
            (deviation * Real.rpow 2 (-(1 + eta)))
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale) := by
  apply Set.iUnion_congr
  intro scale
  rw [pOneFournierGuillinShellToleranceWithEta_succ_eq_scaled]

/--
The complete eta-weighted shell-mass failure is the central absolute-error
event plus the already allocated noncentral union.  This is the all-shell
probability seam needed by the deterministic selected compact-head bound.
-/
theorem measureReal_iUnion_all_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_pOneWithEta_le_zero_add_noncentral
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count) (eta deviation : ℝ)
    (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    {noncentralBudget : ℝ}
    (hnoncentral :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) (scale + 1))) ≤ noncentralBudget) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell)) ≤
      2 * Real.exp
        (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
          (2 * (count : ℝ) * (1 / 4 : ℝ))) + noncentralBudget := by
  let zeroTail := finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
    dimension law count 0
    (pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension 0)) 0)
  let succTail := ⋃ scale,
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (scale + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) (scale + 1))
  have hunion :
      (⋃ shell,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell)) = zeroTail ∪ succTail := by
    ext sample
    constructor
    · intro hsample
      rcases Set.mem_iUnion.mp hsample with ⟨shell, hshell⟩
      cases shell with
      | zero =>
          exact Set.mem_union_left _ (by simpa [zeroTail] using hshell)
      | succ scale =>
          apply Set.mem_union_right
          apply Set.mem_iUnion.mpr
          exact ⟨scale, by simpa [succTail] using hshell⟩
    · intro hsample
      rcases hsample with hzero | hsucc
      · apply Set.mem_iUnion.mpr
        exact ⟨0, by simpa [zeroTail] using hzero⟩
      · rcases Set.mem_iUnion.mp hsucc with ⟨scale, hscale⟩
        apply Set.mem_iUnion.mpr
        exact ⟨scale + 1, by simpa [succTail] using hscale⟩
  rw [hunion]
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (zeroTail ∪ succTail) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real zeroTail +
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real succTail :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ 2 * Real.exp
        (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
          (2 * (count : ℝ) * (1 / 4 : ℝ))) + noncentralBudget := by
      apply add_le_add
      · simpa [zeroTail] using
          (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_zero_le_pOneWithEtaAbsoluteBudget
            dimension law count hcount eta deviation heta_pos hdeviation_nonneg)
      · simpa [succTail] using hnoncentral

/--
The all-shell mass event can reuse an offset-indexed noncentral allocation by
scaling its deviation once.  This is an exact reindexing identity, so it does
not alter the existing noncentral concentration constants or hypotheses.
-/
theorem measureReal_iUnion_all_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_pOneWithEta_le_zero_add_scaledNoncentral
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count) (eta deviation : ℝ)
    (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    {noncentralBudget : ℝ}
    (hnoncentral :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta
              (deviation * Real.rpow 2 (-(1 + eta)))
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤ noncentralBudget) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell)) ≤
      2 * Real.exp
        (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
          (2 * (count : ℝ) * (1 / 4 : ℝ))) + noncentralBudget := by
  apply measureReal_iUnion_all_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_pOneWithEta_le_zero_add_noncentral
    dimension law count hcount eta deviation heta_pos hdeviation_nonneg
  rw [iUnion_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_pOneWithEta_eq_scaled]
  exact hnoncentral

/--
The concrete small-deviation `I_n` summand under the source's exponential
radial-moment hypothesis.  The displayed constant is the named fifth-order
tail constant, with no hidden rate parameter.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneSmallBudget_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count scale : ℕ) (hcount : 0 < count)
    {deviation alpha gamma : ℝ} (hdeviation_nonneg : 0 ≤ deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0)
    (hsmall : pOneFournierGuillinShellTolerance deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale ≤ 2) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellTolerance deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      2 * Real.exp (-((count : ℝ) * deviation ^ 2 * (2 : ℝ) ^ scale /
        (16 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  apply measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneSmallBudget_atScale
    dimension law count (scale + 1) scale hcount hdeviation_nonneg
    (fifthOrderExponentialRadialTailConstant_pos law hgamma hmoment) hnonzero
  · exact measureReal_euclideanDyadicCubeShell_succ_le_fifthOrderExponentialRadialTailConstant
      dimension scale law halpha hgamma hmoment
  · exact hsmall

/--
The parameterized `I_n` summand under the source's exponential radial-moment
hypothesis.  Its rate retains the explicit source allocation coefficient.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneSmallBudgetWithEta_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count scale : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) (hdeviation_pos : 0 < deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0)
    (hsmall : pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale ≤ 2) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      2 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 * (2 : ℝ) ^ scale /
          (4 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  apply measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneSmallBudgetWithEta_atScale
    dimension law count (scale + 1) scale hcount heta_pos heta_le_one hdeviation_pos
    (fifthOrderExponentialRadialTailConstant_pos law hgamma hmoment) hnonzero
  · exact measureReal_euclideanDyadicCubeShell_succ_le_fifthOrderExponentialRadialTailConstant
      dimension scale law halpha hgamma hmoment
  · exact hsmall

/-- The parameterized bounded-relative-deviation source summand. -/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneBoundedBudgetWithEta_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count scale : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) (hdeviation_pos : 0 < deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0)
    (hbounded : pOneFournierGuillinShellToleranceWithEta eta deviation
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) scale ≤ 9) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      2 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 * (2 : ℝ) ^ scale /
          (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  apply measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneBoundedBudgetWithEta_atScale
    dimension law count (scale + 1) scale hcount heta_pos heta_le_one hdeviation_pos
    (fifthOrderExponentialRadialTailConstant_pos law hgamma hmoment) hnonzero
  · exact measureReal_euclideanDyadicCubeShell_succ_le_fifthOrderExponentialRadialTailConstant
      dimension scale law halpha hgamma hmoment
  · exact hbounded

/--
The source's `I_n` small-deviation allocation is summable across all
noncentral cube shells once its p-one tolerance is in the quadratic regime.
The central shell is intentionally not folded into this successor-indexed
statement, because it has a distinct source mass estimate.

This is a direct application of the local reusable dyadic exponential-series
lemma `AppliedModelingLib.Math.tsum_exp_neg_mul_two_pow_le_four_mul_exp_neg`; its
Mathlib and Lean-core provenance and Apache-2.0 status are recorded beside
that lemma and in `docs/UPSTREAM_LEAN_SOURCES.md`. No external Lean source is
copied or ported here.
-/
theorem measureReal_iUnion_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneSmallBudgets_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {deviation alpha gamma : ℝ} (hdeviation_nonneg : 0 ≤ deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hsmall : ∀ scale, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0 →
      pOneFournierGuillinShellTolerance deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale ≤ 2)
    (hrate : 1 ≤ (count : ℝ) * deviation ^ 2 /
      (16 * fifthOrderExponentialRadialTailConstant law alpha gamma)) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ scale,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellTolerance deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      4 * Real.exp (-((count : ℝ) * deviation ^ 2 /
        (16 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  let tail := fun scale =>
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (scale + 1)
      (pOneFournierGuillinShellTolerance deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale)
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  let rate : ℝ := (count : ℝ) * deviation ^ 2 / (16 * tailConstant)
  let budget : ℕ → ℝ := fun scale =>
    2 * Real.exp (-rate * (2 : ℝ) ^ scale)
  have hbudget_nonneg : ∀ scale, 0 ≤ budget scale := by
    intro scale
    dsimp [budget]
    positivity
  have hrate' : 1 ≤ rate := by
    simpa [rate, tailConstant] using hrate
  have hsum : (∑' scale, ENNReal.ofReal (budget scale)) ≠ ⊤ := by
    dsimp only [budget]
    exact (AppliedModelingLib.Math.summable_two_mul_exp_neg_mul_two_pow hrate').tsum_ofReal_ne_top
  have hiUnion := measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget
    hbudget_nonneg (fun scale => by
      dsimp [sampleLaw, tail]
      by_cases hzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension (scale + 1)) = 0
      · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
          dimension law count (scale + 1)
          (pOneFournierGuillinShellTolerance deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale) hzero]
        exact hbudget_nonneg scale
      · have hsmall' := hsmall scale hzero
        have htail :=
          measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneSmallBudget_of_exponentialRadialMoment
            dimension law count scale hcount hdeviation_nonneg halpha hgamma hmoment hzero hsmall'
        calc
          (finiteIIDSampleLaw
              (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
              (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                (scale + 1)
                (pOneFournierGuillinShellTolerance deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
              2 * Real.exp (-((count : ℝ) * deviation ^ 2 * (2 : ℝ) ^ scale /
                (16 * tailConstant))) := by
            simpa [tailConstant] using htail
          _ = budget scale := by
            dsimp [budget, rate]
            ring) hsum
  have htsum_real :
      (∑' scale, ENNReal.ofReal (budget scale)).toReal = ∑' scale, budget scale := by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro scale
    exact ENNReal.toReal_ofReal (hbudget_nonneg scale)
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellTolerance deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) =
        sampleLaw.real (⋃ scale, tail scale) := by rfl
    _ ≤ (∑' scale, ENNReal.ofReal (budget scale)).toReal := hiUnion
    _ = ∑' scale, budget scale := htsum_real
    _ ≤ 4 * Real.exp (-rate) := by
      exact AppliedModelingLib.Math.tsum_exp_neg_mul_two_pow_le_four_mul_exp_neg hrate'
    _ = 4 * Real.exp (-((count : ℝ) * deviation ^ 2 /
        (16 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by rfl

/--
The parameterized source `I_n` allocation is summable across all noncentral
cube shells.  The probability statement keeps the literal totalized events,
including the population-null-shell branch.
-/
theorem measureReal_iUnion_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneSmallBudgetsWithEta_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) (hdeviation_pos : 0 < deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hsmall : ∀ scale, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0 →
      pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale ≤ 2)
    (hrate : 1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
      deviation ^ 2 / (4 * fifthOrderExponentialRadialTailConstant law alpha gamma)) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ scale,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (4 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  let tail := fun scale =>
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (scale + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale)
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
    deviation ^ 2 / (4 * tailConstant)
  let budget : ℕ → ℝ := fun scale =>
    2 * Real.exp (-rate * (2 : ℝ) ^ scale)
  have hbudget_nonneg : ∀ scale, 0 ≤ budget scale := by
    intro scale
    dsimp [budget]
    positivity
  have hrate' : 1 ≤ rate := by
    simpa [rate, tailConstant] using hrate
  have hsum : (∑' scale, ENNReal.ofReal (budget scale)) ≠ ⊤ := by
    dsimp only [budget]
    exact (AppliedModelingLib.Math.summable_two_mul_exp_neg_mul_two_pow hrate').tsum_ofReal_ne_top
  have hiUnion := measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget
    hbudget_nonneg (fun scale => by
      dsimp [sampleLaw, tail]
      by_cases hzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension (scale + 1)) = 0
      · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
          dimension law count (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale) hzero]
        exact hbudget_nonneg scale
      · have hsmall' := hsmall scale hzero
        have htail :=
          measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneSmallBudgetWithEta_of_exponentialRadialMoment
            dimension law count scale hcount heta_pos heta_le_one hdeviation_pos halpha hgamma
              hmoment hzero hsmall'
        calc
          (finiteIIDSampleLaw
              (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
              (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                (scale + 1)
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
              2 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
                deviation ^ 2 * (2 : ℝ) ^ scale / (4 * tailConstant))) := by
            simpa [tailConstant] using htail
          _ = budget scale := by
            dsimp [budget, rate]
            ring) hsum
  have htsum_real :
      (∑' scale, ENNReal.ofReal (budget scale)).toReal = ∑' scale, budget scale := by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro scale
    exact ENNReal.toReal_ofReal (hbudget_nonneg scale)
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) =
        sampleLaw.real (⋃ scale, tail scale) := by rfl
    _ ≤ (∑' scale, ENNReal.ofReal (budget scale)).toReal := hiUnion
    _ = ∑' scale, budget scale := htsum_real
    _ ≤ 4 * Real.exp (-rate) := by
      exact AppliedModelingLib.Math.tsum_exp_neg_mul_two_pow_le_four_mul_exp_neg hrate'
    _ = 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (4 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      rfl

/--
The parameterized bounded-relative-deviation events are summable across all
noncentral source shells.  This combines the source's small branch with its
finite transition band before the truly large `J_n` tail is handled.
-/
theorem measureReal_iUnion_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneBoundedBudgetsWithEta_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) (hdeviation_pos : 0 < deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hbounded : ∀ scale, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (scale + 1)) ≠ 0 →
      pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale ≤ 9)
    (hrate : 1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
      deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma)) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ scale,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
      4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  let tail := fun scale =>
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (scale + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) scale)
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
    deviation ^ 2 / (18 * tailConstant)
  let budget : ℕ → ℝ := fun scale =>
    2 * Real.exp (-rate * (2 : ℝ) ^ scale)
  have hbudget_nonneg : ∀ scale, 0 ≤ budget scale := by
    intro scale
    dsimp [budget]
    positivity
  have hrate' : 1 ≤ rate := by
    simpa [rate, tailConstant] using hrate
  have hsum : (∑' scale, ENNReal.ofReal (budget scale)) ≠ ⊤ := by
    dsimp only [budget]
    exact (AppliedModelingLib.Math.summable_two_mul_exp_neg_mul_two_pow hrate').tsum_ofReal_ne_top
  have hiUnion := measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget
    hbudget_nonneg (fun scale => by
      dsimp [sampleLaw, tail]
      by_cases hzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension (scale + 1)) = 0
      · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
          dimension law count (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale) hzero]
        exact hbudget_nonneg scale
      · have hbounded' := hbounded scale hzero
        have htail :=
          measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneBoundedBudgetWithEta_of_exponentialRadialMoment
            dimension law count scale hcount heta_pos heta_le_one hdeviation_pos halpha hgamma
              hmoment hzero hbounded'
        calc
          (finiteIIDSampleLaw
              (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
              (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                (scale + 1)
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
              2 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
                deviation ^ 2 * (2 : ℝ) ^ scale / (18 * tailConstant))) := by
            simpa [tailConstant] using htail
          _ = budget scale := by
            dsimp [budget, rate]
            ring) hsum
  have htsum_real :
      (∑' scale, ENNReal.ofReal (budget scale)).toReal = ∑' scale, budget scale := by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro scale
    exact ENNReal.toReal_ofReal (hbudget_nonneg scale)
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) =
        sampleLaw.real (⋃ scale, tail scale) := by rfl
    _ ≤ (∑' scale, ENNReal.ofReal (budget scale)).toReal := hiUnion
    _ = ∑' scale, budget scale := htsum_real
    _ ≤ 4 * Real.exp (-rate) := by
      exact AppliedModelingLib.Math.tsum_exp_neg_mul_two_pow_le_four_mul_exp_neg hrate'
    _ = 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      rfl

/--
The bounded half of the source shell split is summable without requiring every
shell to be bounded: shells outside `z_n ≤ 9` contribute the empty event.
-/
theorem measureReal_iUnion_succ_pOneFournierGuillinBoundedShellMassTailWithEta_le_boundedBudget
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) (hdeviation_pos : 0 < deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hrate : 1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
      deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma)) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ scale,
        pOneFournierGuillinBoundedShellMassTailWithEta dimension law count eta deviation scale) ≤
      4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun scale =>
    pOneFournierGuillinBoundedShellMassTailWithEta dimension law count eta deviation scale
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
    deviation ^ 2 / (18 * tailConstant)
  let budget : ℕ → ℝ := fun scale =>
    2 * Real.exp (-rate * (2 : ℝ) ^ scale)
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hbudget_nonneg : ∀ scale, 0 ≤ budget scale := by
    intro scale
    dsimp [budget]
    positivity
  have hrate' : 1 ≤ rate := by
    simpa [rate, tailConstant] using hrate
  have hsum : (∑' scale, ENNReal.ofReal (budget scale)) ≠ ⊤ := by
    dsimp only [budget]
    exact (AppliedModelingLib.Math.summable_two_mul_exp_neg_mul_two_pow hrate').tsum_ofReal_ne_top
  have hiUnion := measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget
    hbudget_nonneg (fun scale => by
      dsimp [sampleLaw, tail, pOneFournierGuillinBoundedShellMassTailWithEta]
      by_cases hbounded : pOneFournierGuillinShellToleranceWithEta eta deviation
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) scale ≤ 9
      · rw [if_pos hbounded]
        by_cases hzero : law.toFiniteMeasure.restrict
            (euclideanDyadicCubeShell dimension (scale + 1)) = 0
        · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
            dimension law count (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale) hzero]
          exact hbudget_nonneg scale
        · have htail :=
            measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneBoundedBudgetWithEta_of_exponentialRadialMoment
              dimension law count scale hcount heta_pos heta_le_one hdeviation_pos halpha hgamma
                hmoment hzero hbounded
          calc
            (finiteIIDSampleLaw
                (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
                (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                  (scale + 1)
                  (pOneFournierGuillinShellToleranceWithEta eta deviation
                    ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                      (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
                2 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
                  deviation ^ 2 * (2 : ℝ) ^ scale / (18 * tailConstant))) := by
              simpa [tailConstant] using htail
            _ = budget scale := by
              dsimp [budget, rate]
              ring
      · rw [if_neg hbounded]
        simpa using hbudget_nonneg scale) hsum
  have htsum_real :
      (∑' scale, ENNReal.ofReal (budget scale)).toReal = ∑' scale, budget scale := by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro scale
    exact ENNReal.toReal_ofReal (hbudget_nonneg scale)
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          pOneFournierGuillinBoundedShellMassTailWithEta dimension law count eta deviation scale) =
        sampleLaw.real (⋃ scale, tail scale) := by rfl
    _ ≤ (∑' scale, ENNReal.ofReal (budget scale)).toReal := hiUnion
    _ = ∑' scale, budget scale := htsum_real
    _ ≤ 4 * Real.exp (-rate) := by
      exact AppliedModelingLib.Math.tsum_exp_neg_mul_two_pow_le_four_mul_exp_neg hrate'
    _ = 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      rfl

/--
The post-cutoff portion of the source's large-shell `J_n` allocation is a
literal countable probability union.  Its hypotheses retain both numerical
cutoff conditions at every shifted scale: the relative-deviation threshold is
large enough for Bennett, and the radial moment dominates the residual log.
The conclusion then uses the reusable arbitrary-geometric-base series bound.
-/
theorem measureReal_iUnion_cutoff_add_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneLargeGeometricBudgetsWithEta_of_exponentialRadialMoment
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count cutoff : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma rateFloor : ℝ}
    (heta_pos : 0 < eta) (hdeviation_pos : 0 < deviation)
    (halpha : 0 ≤ alpha) (hgamma_pos : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hbase : 1 < Real.rpow 2 (alpha - 1 - eta))
    (hrateFloor_pos : 0 < rateFloor)
    (hrateFloor_le : rateFloor ≤ (count : ℝ) *
      pOneFournierGuillinShellCoefficient eta * deviation * gamma / 4 *
        Real.rpow 2 (alpha - 1 - eta) ^ cutoff)
    (hlarge : ∀ offset, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) ≠ 0 →
      9 ≤ pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
        (cutoff + offset))
    (hcut : ∀ offset, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) ≠ 0 →
      -(gamma * Real.rpow (euclideanDyadicCubeRadius (cutoff + offset)) alpha) / 2 ≤
        Real.log (pOneFournierGuillinShellWeight eta deviation (cutoff + offset)) -
          Real.log (∫ x : EuclideanSpace ℝ (Fin dimension),
            Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
              (law : Measure (EuclideanSpace ℝ (Fin dimension)))) ) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ offset,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (cutoff + offset + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
            (cutoff + offset))) ≤
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
        (1 - Real.exp (-(rateFloor * (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun offset =>
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (cutoff + offset + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
        (cutoff + offset))
  let base : ℝ := Real.rpow 2 (alpha - 1 - eta)
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
    deviation * gamma / 4 * base ^ cutoff
  let budget : ℕ → ℝ := fun offset => Real.exp (-rate * base ^ offset)
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hbase' : 1 < base := by simpa [base] using hbase
  have hrateFloor_le_rate : rateFloor ≤ rate := by
    simpa [rate, base] using hrateFloor_le
  have hrate_pos : 0 < rate := lt_of_lt_of_le hrateFloor_pos hrateFloor_le_rate
  have hbudget_nonneg : ∀ offset, 0 ≤ budget offset := by
    intro offset
    dsimp [budget]
    positivity
  have hsum : (∑' offset, ENNReal.ofReal (budget offset)) ≠ ⊤ := by
    exact (AppliedModelingLib.Math.summable_exp_neg_mul_pow hrate_pos hbase').tsum_ofReal_ne_top
  have hiUnion := measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget
    hbudget_nonneg (fun offset => by
      dsimp [sampleLaw, tail]
      by_cases hzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) = 0
      · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
          dimension law count (cutoff + offset + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
            (cutoff + offset)) hzero]
        exact hbudget_nonneg offset
      · have htail :=
          measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_succ_le_pOneLargeGeometricBudgetWithEta_of_exponentialRadialMoment
            dimension law count (cutoff + offset) hcount
            (pOneFournierGuillinShellWeight_pos (cutoff + offset) heta_pos hdeviation_pos)
            halpha hgamma_pos.le hmoment hzero
            (hlarge offset hzero) (hcut offset hzero)
        calc
          (finiteIIDSampleLaw
              (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
              (finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                (cutoff + offset + 1)
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
                  (cutoff + offset))) ≤
              Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
                deviation * gamma / 4 * base ^ (cutoff + offset))) := by
            simpa [base] using htail
          _ = budget offset := by
            dsimp [budget, rate]
            rw [pow_add]
            ring) hsum
  have htsum_real :
      (∑' offset, ENNReal.ofReal (budget offset)).toReal = ∑' offset, budget offset := by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro offset
    exact ENNReal.toReal_ofReal (hbudget_nonneg offset)
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (cutoff + offset + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
              (cutoff + offset))) = sampleLaw.real (⋃ offset, tail offset) := by rfl
    _ ≤ (∑' offset, ENNReal.ofReal (budget offset)).toReal := hiUnion
    _ = ∑' offset, budget offset := htsum_real
    _ ≤ Real.exp (-rate) /
        (1 - Real.exp (-(rateFloor * (base - 1)))) := by
      exact AppliedModelingLib.Math.tsum_exp_neg_mul_pow_le_exp_neg_div_one_sub_exp_neg
        hrateFloor_pos hrateFloor_le_rate hbase'
    _ = Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
        gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
        (1 - Real.exp (-(rateFloor * (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by
      rfl

/--
In the concrete small-deviation regime, the moment-driven post-cutoff portion
of the large-shell allocation is summable from the same cutoff that controls
the finite head.  No separate existential cutoff remains in this tail bound.
-/
theorem exists_pOneFournierGuillin_headCutoffPostTail_smallDeviation
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta alpha gamma : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ gateScale : ℕ, ∀ {deviation : ℝ}, 0 < deviation →
      deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension
                  (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
              (pOneFournierGuillinHeadCutoff eta deviation + offset))) ≤
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
  obtain ⟨gateScale, hgates⟩ :=
    exists_pOneFournierGuillin_headCutoffLargeShellGates_smallDeviation
      dimension law heta_pos halpha_pos hgamma_pos hmoment
  have hbase : 1 < Real.rpow 2 (alpha - 1 - eta) := by
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  refine ⟨gateScale, fun {deviation} hdeviation_pos hdeviation_le => ?_⟩
  have hcoefficient_pos : 0 < pOneFournierGuillinShellCoefficient eta :=
    pOneFournierGuillinShellCoefficient_pos heta_pos
  have hcount_pos : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hprefix_pos : 0 < (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      deviation * gamma / 4 := by
    exact div_pos
      (mul_pos (mul_pos (mul_pos hcount_pos hcoefficient_pos) hdeviation_pos) hgamma_pos)
      (by norm_num)
  have hpow_pos : 0 < Real.rpow 2 (alpha - 1 - eta) ^
      pOneFournierGuillinHeadCutoff eta deviation := by
    apply pow_pos
    rw [Real.rpow_eq_pow]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hrate_pos : 0 < (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
        pOneFournierGuillinHeadCutoff eta deviation :=
    mul_pos hprefix_pos hpow_pos
  exact
    measureReal_iUnion_cutoff_add_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneLargeGeometricBudgetsWithEta_of_exponentialRadialMoment
      dimension law count (pOneFournierGuillinHeadCutoff eta deviation) hcount
      heta_pos hdeviation_pos halpha_pos.le hgamma_pos hmoment hbase hrate_pos le_rfl
      (fun offset hnonzero => (hgates hdeviation_pos hdeviation_le offset hnonzero).1)
      (fun offset hnonzero => (hgates hdeviation_pos hdeviation_le offset hnonzero).2)

/--
The large-shell post-tail estimate is uniform over a class with a common
bounded exponential radial moment.  Only its gate radius is new: the
underlying shell concentration estimate remains the source-faithful
single-law result.
-/
theorem exists_pOneFournierGuillin_uniformHeadCutoffPostTail_smallDeviation
    (dimension count : ℕ) (hcount : 0 < count)
    {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      ∀ {deviation : ℝ}, 0 < deviation →
        deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ offset,
            finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
              (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)
              (pOneFournierGuillinShellToleranceWithEta eta deviation
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension
                    (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
                (pOneFournierGuillinHeadCutoff eta deviation + offset))) ≤
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
            gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation)) /
            (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                pOneFournierGuillinHeadCutoff eta deviation) *
                  (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
  obtain ⟨gateScale, hgates⟩ :=
    exists_pOneFournierGuillin_uniformHeadCutoffLargeShellGates_smallDeviation
      dimension heta_pos halpha_pos hgamma_pos
  have hbase : 1 < Real.rpow 2 (alpha - 1 - eta) := by
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  refine ⟨gateScale, fun law hmoment {deviation} hdeviation_pos hdeviation_le => ?_⟩
  have hcoefficient_pos : 0 < pOneFournierGuillinShellCoefficient eta :=
    pOneFournierGuillinShellCoefficient_pos heta_pos
  have hcount_pos : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hprefix_pos : 0 < (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      deviation * gamma / 4 := by
    exact div_pos
      (mul_pos (mul_pos (mul_pos hcount_pos hcoefficient_pos) hdeviation_pos) hgamma_pos)
      (by norm_num)
  have hpow_pos : 0 < Real.rpow 2 (alpha - 1 - eta) ^
      pOneFournierGuillinHeadCutoff eta deviation := by
    apply pow_pos
    rw [Real.rpow_eq_pow]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hrate_pos : 0 < (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
        pOneFournierGuillinHeadCutoff eta deviation :=
    mul_pos hprefix_pos hpow_pos
  exact
    measureReal_iUnion_cutoff_add_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneLargeGeometricBudgetsWithEta_of_exponentialRadialMoment
      dimension law count (pOneFournierGuillinHeadCutoff eta deviation) hcount
      heta_pos hdeviation_pos halpha_pos.le hgamma_pos hmoment.hasExponentialRadialMoment
      hbase hrate_pos le_rfl
      (fun offset hnonzero => (hgates law hmoment hdeviation_pos hdeviation_le offset hnonzero).1)
      (fun offset hnonzero => (hgates law hmoment hdeviation_pos hdeviation_le offset hnonzero).2)

/-- The uniform large-shell gate is selected before the sample count, so the
resulting post-tail estimate is available simultaneously at every positive
finite count.  This makes the gate usable by a deterministic adaptive sample
schedule rather than only by a fixed-count invocation. -/
theorem exists_pOneFournierGuillin_uniformHeadCutoffPostTail_smallDeviation_allCounts
    (dimension : ℕ) {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ count : ℕ, 0 < count →
      ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        ∀ {deviation : ℝ}, 0 < deviation →
          deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (⋃ offset,
              finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension
                      (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
                  (pOneFournierGuillinHeadCutoff eta deviation + offset))) ≤
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
              gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                pOneFournierGuillinHeadCutoff eta deviation)) /
              (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
                deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                  pOneFournierGuillinHeadCutoff eta deviation) *
                    (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
  obtain ⟨gateScale, hgates⟩ :=
    exists_pOneFournierGuillin_uniformHeadCutoffLargeShellGates_smallDeviation
      dimension heta_pos halpha_pos hgamma_pos
  have hbase : 1 < Real.rpow 2 (alpha - 1 - eta) := by
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  refine ⟨gateScale, fun count hcount law hmoment {deviation} hdeviation_pos hdeviation_le => ?_⟩
  have hcoefficient_pos : 0 < pOneFournierGuillinShellCoefficient eta :=
    pOneFournierGuillinShellCoefficient_pos heta_pos
  have hcount_pos : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hprefix_pos : 0 < (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      deviation * gamma / 4 := by
    exact div_pos
      (mul_pos (mul_pos (mul_pos hcount_pos hcoefficient_pos) hdeviation_pos) hgamma_pos)
      (by norm_num)
  have hpow_pos : 0 < Real.rpow 2 (alpha - 1 - eta) ^
      pOneFournierGuillinHeadCutoff eta deviation := by
    apply pow_pos
    rw [Real.rpow_eq_pow]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hrate_pos : 0 < (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
        pOneFournierGuillinHeadCutoff eta deviation :=
    mul_pos hprefix_pos hpow_pos
  exact
    measureReal_iUnion_cutoff_add_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneLargeGeometricBudgetsWithEta_of_exponentialRadialMoment
      dimension law count (pOneFournierGuillinHeadCutoff eta deviation) hcount
      heta_pos hdeviation_pos halpha_pos.le hgamma_pos hmoment.hasExponentialRadialMoment
      hbase hrate_pos le_rfl
      (fun offset hnonzero => (hgates law hmoment hdeviation_pos hdeviation_le offset hnonzero).1)
      (fun offset hnonzero => (hgates law hmoment hdeviation_pos hdeviation_le offset hnonzero).2)

/--
At the explicit finite head cutoff, the leading geometric-tail rate is at
least its quadratic-deviation floor.  This elementary comparison is shared by
the standalone post-tail bound and the full noncentral shell union.
-/
theorem pOneFournierGuillin_squareRate_le_headCutoffTailRate
    (count : ℕ) {eta alpha gamma deviation : ℝ}
    (heta_pos : 0 < eta) (hgamma_nonneg : 0 ≤ gamma)
    (halpha_gap : 1 + eta < alpha)
    (hdeviation_pos : 0 < deviation) (hdeviation_le_one : deviation ≤ 1) :
    (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 * gamma / 4 ≤
      (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation * gamma / 4 *
        Real.rpow 2 (alpha - 1 - eta) ^ pOneFournierGuillinHeadCutoff eta deviation := by
  have hbase : 1 < Real.rpow 2 (alpha - 1 - eta) := by
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  have hpow : 1 ≤ Real.rpow 2 (alpha - 1 - eta) ^
      pOneFournierGuillinHeadCutoff eta deviation :=
    one_le_pow₀ hbase.le
  have hdeviation_sq : deviation ^ 2 ≤ deviation *
      Real.rpow 2 (alpha - 1 - eta) ^ pOneFournierGuillinHeadCutoff eta deviation := by
    calc
      deviation ^ 2 ≤ deviation * 1 := by nlinarith
      _ ≤ deviation * Real.rpow 2 (alpha - 1 - eta) ^
          pOneFournierGuillinHeadCutoff eta deviation :=
        mul_le_mul_of_nonneg_left hpow hdeviation_pos.le
  have hfactor_nonneg : 0 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      gamma / 4 := by
    exact div_nonneg
      (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pOneFournierGuillinShellCoefficient_pos heta_pos).le)
        hgamma_nonneg)
      (by norm_num)
  calc
    (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 * gamma / 4 =
        ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * gamma / 4) * deviation ^ 2 := by
      ring
    _ ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * gamma / 4) *
        (deviation * Real.rpow 2 (alpha - 1 - eta) ^
          pOneFournierGuillinHeadCutoff eta deviation) :=
      mul_le_mul_of_nonneg_left hdeviation_sq hfactor_nonneg
    _ = (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation * gamma / 4 *
        Real.rpow 2 (alpha - 1 - eta) ^ pOneFournierGuillinHeadCutoff eta deviation := by
      ring

/--
Under a first-rate lower bound, the common-cutoff post-tail is a fixed
constant multiple of a quadratic-deviation exponential.  This discharges the
geometric-series denominator rather than leaving it in the paper-facing rate.
-/
theorem exists_pOneFournierGuillin_headCutoffPostTail_smallDeviation_squareRate
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta alpha gamma : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ gateScale : ℕ, ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
      deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
        gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension
                  (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
              (pOneFournierGuillinHeadCutoff eta deviation + offset))) ≤
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
          gamma / 4)) / (1 - Real.exp (-1)) := by
  obtain ⟨gateScale, hpost⟩ :=
    exists_pOneFournierGuillin_headCutoffPostTail_smallDeviation
      dimension law count hcount heta_pos halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨gateScale, fun {deviation} hdeviation_pos hdeviation_le_one hdeviation_gate
    hfloor_large => ?_⟩
  let base : ℝ := Real.rpow 2 (alpha - 1 - eta)
  let floor : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
    gamma / 4
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
    gamma / 4 * base ^ pOneFournierGuillinHeadCutoff eta deviation
  have hbase : 1 < base := by
    dsimp [base]
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  have hpow : 1 ≤ base ^ pOneFournierGuillinHeadCutoff eta deviation :=
    one_le_pow₀ hbase.le
  have hdeviation_sq : deviation ^ 2 ≤ deviation * base ^
      pOneFournierGuillinHeadCutoff eta deviation := by
    calc
      deviation ^ 2 ≤ deviation * 1 := by nlinarith
      _ ≤ deviation * base ^ pOneFournierGuillinHeadCutoff eta deviation :=
        mul_le_mul_of_nonneg_left hpow hdeviation_pos.le
  have hfactor_nonneg : 0 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      gamma / 4 := by
    exact div_nonneg
      (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pOneFournierGuillinShellCoefficient_pos heta_pos).le)
        hgamma_pos.le)
      (by norm_num)
  have hfloor_le_rate : floor ≤ rate := by
    calc
      floor = ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * gamma / 4) *
          deviation ^ 2 := by dsimp [floor]; ring
      _ ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * gamma / 4) *
          (deviation * base ^ pOneFournierGuillinHeadCutoff eta deviation) :=
        mul_le_mul_of_nonneg_left hdeviation_sq hfactor_nonneg
      _ = rate := by dsimp [rate]; ring
  have hpost' := hpost hdeviation_pos hdeviation_gate
  have hpostRate :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension
                  (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
              (pOneFournierGuillinHeadCutoff eta deviation + offset))) ≤
        Real.exp (-rate) / (1 - Real.exp (-(rate * (base - 1)))) := by
    simpa [rate, base] using hpost'
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension
                  (pOneFournierGuillinHeadCutoff eta deviation + offset + 1)))
              (pOneFournierGuillinHeadCutoff eta deviation + offset))) ≤
        Real.exp (-rate) / (1 - Real.exp (-(rate * (base - 1)))) := hpostRate
    _ ≤ Real.exp (-floor) / (1 - Real.exp (-1)) :=
      AppliedModelingLib.Math.exp_neg_div_one_sub_exp_neg_mul_le_exp_neg_div_one_sub_exp_neg_one
        hfloor_le_rate hbase (by simpa [floor, base] using hfloor_large)
    _ = Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
        gamma / 4)) / (1 - Real.exp (-1)) := by rfl

/--
The source's parameterized large-shell failures have a summable post-cutoff
union under every `1 + eta < alpha` exponential moment.  This is an exact
finite cutoff statement; obtaining the paper's sharper displayed rate still
requires its explicit cutoff and finite-head estimates.
-/
theorem exists_pOneFournierGuillin_postCutoffLargeGeometricUnion
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (hdeviation_pos : 0 < deviation)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ cutoff : ℕ,
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (cutoff + offset + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
              (cutoff + offset))) ≤
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff) *
              (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by
  obtain ⟨cutoff, hcutoff⟩ := exists_pOneFournierGuillin_largeShellCutoff
    dimension law heta_pos hdeviation_pos halpha_pos hgamma_pos hmoment
  have hbase : 1 < Real.rpow 2 (alpha - 1 - eta) := by
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < alpha - 1 - eta)
  have hcoefficient_pos : 0 < pOneFournierGuillinShellCoefficient eta :=
    pOneFournierGuillinShellCoefficient_pos heta_pos
  have hcount_pos : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hprefix_pos : 0 < (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      deviation * gamma / 4 := by
    exact div_pos
      (mul_pos (mul_pos (mul_pos hcount_pos hcoefficient_pos) hdeviation_pos) hgamma_pos)
      (by norm_num)
  have hpow_pos : 0 < Real.rpow 2 (alpha - 1 - eta) ^ cutoff := by
    apply pow_pos
    rw [Real.rpow_eq_pow]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hrate_pos : 0 < (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff :=
    mul_pos hprefix_pos hpow_pos
  refine ⟨cutoff, ?_⟩
  exact
    measureReal_iUnion_cutoff_add_succ_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_pOneLargeGeometricBudgetsWithEta_of_exponentialRadialMoment
      dimension law count cutoff hcount heta_pos hdeviation_pos halpha_pos.le hgamma_pos
      hmoment hbase hrate_pos le_rfl
      (fun offset hnonzero => (hcutoff offset hnonzero).1)
      (fun offset hnonzero => (hcutoff offset hnonzero).2)

/--
At one common source cutoff, the filtered large-shell tail admits both the
post-cutoff Bennett series and the sparse-occupancy series.  Retaining their
minimum is the source-faithful input for the final numerical cutoff choice.
-/
def pOneFournierGuillinLargeBennettPostCutoffBudget
    (count : ℕ) (eta deviation alpha gamma : ℝ) (cutoff : ℕ) : ℝ :=
  Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
    gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
    (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
      deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff) *
        (Real.rpow 2 (alpha - 1 - eta) - 1))))

/-- The sparse-occupancy counterpart of the post-cutoff `J_n` budget. -/
def pOneFournierGuillinLargeOccupancyPostCutoffBudget
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (alpha gamma : ℝ) (cutoff : ℕ) : ℝ :=
  (count : ℝ) *
    (∫ x : EuclideanSpace ℝ (Fin dimension),
      Real.exp (gamma * Real.rpow ‖x‖ alpha) ∂
        (law : Measure (EuclideanSpace ℝ (Fin dimension)))) *
    (Real.exp (-(gamma * Real.rpow 2 alpha ^ cutoff)) /
      (1 - Real.exp (-(gamma * Real.rpow 2 alpha ^ cutoff *
        (Real.rpow 2 alpha - 1)))))

theorem exists_pOneFournierGuillin_postCutoffLargeMinUnion
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (hdeviation_pos : 0 < deviation)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ cutoff : ℕ,
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation
            (cutoff + offset)) ≤
        min
          (pOneFournierGuillinLargeBennettPostCutoffBudget count eta deviation alpha gamma cutoff)
          (pOneFournierGuillinLargeOccupancyPostCutoffBudget
            dimension law count alpha gamma cutoff) := by
  classical
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  obtain ⟨cutoff, hbennettRaw⟩ := exists_pOneFournierGuillin_postCutoffLargeGeometricUnion
    dimension law count hcount heta_pos hdeviation_pos halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨cutoff, ?_⟩
  have hbennett :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation
            (cutoff + offset)) ≤
        pOneFournierGuillinLargeBennettPostCutoffBudget
          count eta deviation alpha gamma cutoff := by
    calc
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ offset,
            pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation
              (cutoff + offset)) ≤
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (⋃ offset,
              finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                (cutoff + offset + 1)
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
                  (cutoff + offset))) := by
            apply measureReal_mono (h₂ := by finiteness)
            exact Set.iUnion_mono fun offset =>
              pOneFournierGuillinLargeShellMassTailWithEta_subset_totalized
                dimension law count eta deviation (cutoff + offset)
      _ ≤ _ := by
        simpa [pOneFournierGuillinLargeBennettPostCutoffBudget] using hbennettRaw
  have hoccupancy :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ offset,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation
            (cutoff + offset)) ≤
        pOneFournierGuillinLargeOccupancyPostCutoffBudget
          dimension law count alpha gamma cutoff := by
    simpa [pOneFournierGuillinLargeOccupancyPostCutoffBudget] using
    measureReal_iUnion_cutoff_add_pOneFournierGuillinLargeShellMassTailWithEta_le_count_mul_exponentialRadialMoment
      dimension law count cutoff hcount (eta := eta) (deviation := deviation)
        halpha_pos hgamma_pos hmoment
  exact le_min hbennett hoccupancy

/--
The complete large-relative-deviation branch of the p-one source allocation:
a finite Bennett head plus the summable post-cutoff moment tail.  Its cutoff
is proved to exist, but this intentionally retains its finite head factor
instead of claiming the sharper displayed Fournier--Guillin rate.
-/
theorem exists_pOneFournierGuillin_largeShellMassTailUnion
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (hdeviation_pos : 0 < deviation)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ cutoff : ℕ,
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
        cutoff * Real.exp (-((count : ℝ) *
          pOneFournierGuillinShellWeight eta deviation cutoff * Real.log 9 / 2)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff) *
              (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by
  classical
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  obtain ⟨cutoff, hpost⟩ := exists_pOneFournierGuillin_postCutoffLargeGeometricUnion
    dimension law count hcount heta_pos hdeviation_pos halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨cutoff, ?_⟩
  let head := ⋃ scale ∈ Finset.range cutoff,
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale
  let post := ⋃ offset,
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (cutoff + offset + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
        (cutoff + offset))
  have hsubset :
      (⋃ scale,
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ⊆
        head ∪ post := by
    rintro sample hsample
    rcases Set.mem_iUnion.mp hsample with ⟨scale, hsample⟩
    by_cases hlt : scale < cutoff
    · apply Set.mem_union_left
      dsimp [head]
      refine Set.mem_iUnion.2 ⟨scale, ?_⟩
      exact Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hlt, hsample⟩
    · obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
      apply Set.mem_union_right
      dsimp [post]
      refine Set.mem_iUnion.2 ⟨offset, ?_⟩
      exact pOneFournierGuillinLargeShellMassTailWithEta_subset_totalized
        dimension law count eta deviation (cutoff + offset) hsample
  have hhead :=
    measureReal_biUnion_range_pOneFournierGuillinLargeShellMassTailWithEta_le
      dimension law count cutoff hcount heta_pos hdeviation_pos
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (head ∪ post) := measureReal_mono hsubset
    _ ≤ (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real head +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real post :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ cutoff * Real.exp (-((count : ℝ) *
        pOneFournierGuillinShellWeight eta deviation cutoff * Real.log 9 / 2)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff) *
              (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by
      exact add_le_add (by simpa [head] using hhead) (by simpa [post] using hpost)

/--
The full filtered large-shell `J_n` event has a common-cutoff bound throughout
the constructed small-deviation regime: a source-rate finite head plus the
explicit exponential-moment geometric post-tail.
-/
theorem exists_pOneFournierGuillin_headCutoffLargeShellMassTailUnion_smallDeviation
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta alpha gamma : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ gateScale : ℕ, ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
      deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8 →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
  classical
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  obtain ⟨gateScale, hpost⟩ :=
    exists_pOneFournierGuillin_headCutoffPostTail_smallDeviation
      dimension law count hcount heta_pos halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨gateScale, fun {deviation} hdeviation_pos hdeviation_le_one hdeviation_gate hsample => ?_⟩
  let cutoff := pOneFournierGuillinHeadCutoff eta deviation
  have hhead :=
    measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le_exp_squareRate
      dimension law count hcount heta_pos hdeviation_pos hdeviation_le_one hsample
  have hpost' := hpost hdeviation_pos hdeviation_gate
  let head := ⋃ scale ∈ Finset.range cutoff,
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale
  let post := ⋃ offset,
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (cutoff + offset + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
        (cutoff + offset))
  have hsubset :
      (⋃ scale,
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ⊆
        head ∪ post := by
    rintro sample hsample'
    rcases Set.mem_iUnion.mp hsample' with ⟨scale, hsample'⟩
    by_cases hlt : scale < cutoff
    · apply Set.mem_union_left
      dsimp [head]
      refine Set.mem_iUnion.2 ⟨scale, ?_⟩
      exact Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hlt, hsample'⟩
    · obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
      apply Set.mem_union_right
      dsimp [post]
      refine Set.mem_iUnion.2 ⟨offset, ?_⟩
      exact pOneFournierGuillinLargeShellMassTailWithEta_subset_totalized
        dimension law count eta deviation (cutoff + offset) hsample'
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (head ∪ post) := measureReal_mono hsubset
    _ ≤ (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real head +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real post :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
      exact add_le_add (by simpa [head, cutoff] using hhead) (by simpa [post, cutoff] using hpost')

/--
The filtered large-shell branch has a common finite-head gate for a uniform
bounded-exponential-moment class.  The finite Bennett head is independent of
the law; uniformity is supplied precisely by the post-tail gate above.
-/
theorem exists_pOneFournierGuillin_uniformHeadCutoffLargeShellMassTailUnion_smallDeviation
    (dimension count : ℕ) (hcount : 0 < count)
    {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
        deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8 →
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ scale,
            pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
            gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation)) /
            (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                pOneFournierGuillinHeadCutoff eta deviation) *
                  (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
  classical
  obtain ⟨gateScale, hpost⟩ :=
    exists_pOneFournierGuillin_uniformHeadCutoffPostTail_smallDeviation
      dimension count hcount heta_pos halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun law hmoment {deviation} hdeviation_pos hdeviation_le_one
      hdeviation_gate hsample => ?_⟩
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  let cutoff := pOneFournierGuillinHeadCutoff eta deviation
  have hhead :=
    measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le_exp_squareRate
      dimension law count hcount heta_pos hdeviation_pos hdeviation_le_one hsample
  have hpost' := hpost law hmoment hdeviation_pos hdeviation_gate
  let head := ⋃ scale ∈ Finset.range cutoff,
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale
  let post := ⋃ offset,
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (cutoff + offset + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
        (cutoff + offset))
  have hsubset :
      (⋃ scale,
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ⊆
        head ∪ post := by
    rintro sample hsample'
    rcases Set.mem_iUnion.mp hsample' with ⟨scale, hsample'⟩
    by_cases hlt : scale < cutoff
    · apply Set.mem_union_left
      dsimp [head]
      refine Set.mem_iUnion.2 ⟨scale, ?_⟩
      exact Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hlt, hsample'⟩
    · obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
      apply Set.mem_union_right
      dsimp [post]
      refine Set.mem_iUnion.2 ⟨offset, ?_⟩
      exact pOneFournierGuillinLargeShellMassTailWithEta_subset_totalized
        dimension law count eta deviation (cutoff + offset) hsample'
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (head ∪ post) := measureReal_mono hsubset
    _ ≤ (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real head +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real post :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
      exact add_le_add (by simpa [head, cutoff] using hhead) (by simpa [post, cutoff] using hpost')

/-- The filtered uniform large-shell bound shares one gate scale across all
positive sample counts.  It is the count-uniform form required when a later
adaptive schedule raises the count to meet independent confidence gates. -/
theorem exists_pOneFournierGuillin_uniformHeadCutoffLargeShellMassTailUnion_smallDeviation_allCounts
    (dimension : ℕ) {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ count : ℕ, 0 < count →
      ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
          deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8 →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (⋃ scale,
              pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
              gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                pOneFournierGuillinHeadCutoff eta deviation)) /
              (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
                deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                  pOneFournierGuillinHeadCutoff eta deviation) *
                    (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
  classical
  obtain ⟨gateScale, hpost⟩ :=
    exists_pOneFournierGuillin_uniformHeadCutoffPostTail_smallDeviation_allCounts
      dimension heta_pos halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun count hcount law hmoment {deviation} hdeviation_pos hdeviation_le_one
      hdeviation_gate hsample => ?_⟩
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  let cutoff := pOneFournierGuillinHeadCutoff eta deviation
  have hhead :=
    measureReal_pOneFournierGuillinLargeShellMassTailHeadCutoff_le_exp_squareRate
      dimension law count hcount heta_pos hdeviation_pos hdeviation_le_one hsample
  have hpost' := hpost count hcount law hmoment hdeviation_pos hdeviation_gate
  let head := ⋃ scale ∈ Finset.range cutoff,
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale
  let post := ⋃ offset,
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
      (cutoff + offset + 1)
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)))
        (cutoff + offset))
  have hsubset :
      (⋃ scale,
        pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ⊆
        head ∪ post := by
    rintro sample hsample'
    rcases Set.mem_iUnion.mp hsample' with ⟨scale, hsample'⟩
    by_cases hlt : scale < cutoff
    · apply Set.mem_union_left
      dsimp [head]
      refine Set.mem_iUnion.2 ⟨scale, ?_⟩
      exact Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hlt, hsample'⟩
    · obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
      apply Set.mem_union_right
      dsimp [post]
      refine Set.mem_iUnion.2 ⟨offset, ?_⟩
      exact pOneFournierGuillinLargeShellMassTailWithEta_subset_totalized
        dimension law count eta deviation (cutoff + offset) hsample'
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (head ∪ post) := measureReal_mono hsubset
    _ ≤ (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real head +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real post :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
      exact add_le_add (by simpa [head, cutoff] using hhead) (by simpa [post, cutoff] using hpost')

/-- The complete uniform noncentral-shell bound inherits the gate selected
before the count, while retaining the individual law's exact tail constant.
The all-count form is needed before replacing that constant by a common
envelope in an adaptive confidence schedule. -/
theorem exists_pOneFournierGuillin_uniformNoncentralShellMassTailUnion_smallDeviation_allCounts
    (dimension : ℕ) {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ count : ℕ, 0 < count →
      ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
          deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8 →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (⋃ scale,
              finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                (scale + 1)
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
            4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
              deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
              gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                pOneFournierGuillinHeadCutoff eta deviation)) /
              (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
                deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                  pOneFournierGuillinHeadCutoff eta deviation) *
                    (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
  classical
  obtain ⟨gateScale, hlarge⟩ :=
    exists_pOneFournierGuillin_uniformHeadCutoffLargeShellMassTailUnion_smallDeviation_allCounts
      dimension heta_pos halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun count hcount law hmoment {deviation} hdeviation_pos hdeviation_le_one
      hdeviation_gate hboundedRate hheadRate => ?_⟩
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  have halpha_one : 1 ≤ alpha := by linarith
  have hbounded :=
    measureReal_iUnion_succ_pOneFournierGuillinBoundedShellMassTailWithEta_le_boundedBudget
      dimension law count hcount heta_pos heta_le_one hdeviation_pos halpha_one hgamma_pos
      hmoment.hasExponentialRadialMoment hboundedRate
  have hlarge' := hlarge count hcount law hmoment hdeviation_pos hdeviation_le_one
    hdeviation_gate hheadRate
  let bounded := ⋃ scale,
    pOneFournierGuillinBoundedShellMassTailWithEta dimension law count eta deviation scale
  let large := ⋃ scale,
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale
  have hsubset :
      (⋃ scale,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ⊆ bounded ∪ large := by
    rintro sample hsample
    rcases Set.mem_iUnion.mp hsample with ⟨scale, hsample⟩
    rcases finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_subset_pOneFournierGuillinBounded_or_large
        dimension law count eta deviation scale hsample with hbounded | hlarge
    · apply Set.mem_union_left
      dsimp [bounded]
      exact Set.mem_iUnion.2 ⟨scale, hbounded⟩
    · apply Set.mem_union_right
      dsimp [large]
      exact Set.mem_iUnion.2 ⟨scale, hlarge⟩
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (bounded ∪ large) := measureReal_mono hsubset
    _ ≤ (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real bounded +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real large :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        (Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
            gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation)) /
            (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                pOneFournierGuillinHeadCutoff eta deviation) *
                  (Real.rpow 2 (alpha - 1 - eta) - 1))))) := by
      exact add_le_add (by simpa [bounded] using hbounded) (by simpa [large] using hlarge')
    _ = 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by ring

/--
The complete noncentral shell-mass event has a constructed small-deviation
bound: the uniformly summable bounded branch plus the common-cutoff large
branch.  All three numerical pieces remain explicit for the later compact-W₁
and sample-schedule conversion.
-/
theorem exists_pOneFournierGuillin_noncentralShellMassTailUnion_smallDeviation
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta alpha gamma : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ gateScale : ℕ, ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
      deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8 →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
  classical
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  obtain ⟨gateScale, hlarge⟩ :=
    exists_pOneFournierGuillin_headCutoffLargeShellMassTailUnion_smallDeviation
      dimension law count hcount heta_pos halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨gateScale, fun {deviation} hdeviation_pos hdeviation_le_one hdeviation_gate
    hboundedRate hheadRate => ?_⟩
  have halpha_one : 1 ≤ alpha := by linarith
  have hbounded :=
    measureReal_iUnion_succ_pOneFournierGuillinBoundedShellMassTailWithEta_le_boundedBudget
      dimension law count hcount heta_pos heta_le_one hdeviation_pos halpha_one hgamma_pos
      hmoment hboundedRate
  have hlarge' := hlarge hdeviation_pos hdeviation_le_one hdeviation_gate hheadRate
  let bounded := ⋃ scale,
    pOneFournierGuillinBoundedShellMassTailWithEta dimension law count eta deviation scale
  let large := ⋃ scale,
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale
  have hsubset :
      (⋃ scale,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ⊆ bounded ∪ large := by
    rintro sample hsample
    rcases Set.mem_iUnion.mp hsample with ⟨scale, hsample⟩
    rcases finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_subset_pOneFournierGuillinBounded_or_large
        dimension law count eta deviation scale hsample with hbounded | hlarge
    · apply Set.mem_union_left
      dsimp [bounded]
      exact Set.mem_iUnion.2 ⟨scale, hbounded⟩
    · apply Set.mem_union_right
      dsimp [large]
      exact Set.mem_iUnion.2 ⟨scale, hlarge⟩
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (bounded ∪ large) := measureReal_mono hsubset
    _ ≤ (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real bounded +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real large :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        (Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
            gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation)) /
            (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                pOneFournierGuillinHeadCutoff eta deviation) *
                  (Real.rpow 2 (alpha - 1 - eta) - 1))))) := by
      exact add_le_add (by simpa [bounded] using hbounded) (by simpa [large] using hlarge')
    _ = 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by ring

/--
The three-term noncentral shell bound has one gate scale for all laws with a
common bounded exponential moment.  The first term still records the law's
actual fifth-order tail constant, so later rate inversion can safely replace
it by its common deterministic upper bound.
-/
theorem exists_pOneFournierGuillin_uniformNoncentralShellMassTailUnion_smallDeviation
    (dimension count : ℕ) (hcount : 0 < count)
    {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
        deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8 →
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ scale,
            finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
              (scale + 1)
              (pOneFournierGuillinShellToleranceWithEta eta deviation
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
          4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
            gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation)) /
            (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                pOneFournierGuillinHeadCutoff eta deviation) *
                  (Real.rpow 2 (alpha - 1 - eta) - 1)))) := by
  classical
  obtain ⟨gateScale, hlarge⟩ :=
    exists_pOneFournierGuillin_uniformHeadCutoffLargeShellMassTailUnion_smallDeviation
      dimension count hcount heta_pos halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun law hmoment {deviation} hdeviation_pos hdeviation_le_one
      hdeviation_gate hboundedRate hheadRate => ?_⟩
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  have halpha_one : 1 ≤ alpha := by linarith
  have hbounded :=
    measureReal_iUnion_succ_pOneFournierGuillinBoundedShellMassTailWithEta_le_boundedBudget
      dimension law count hcount heta_pos heta_le_one hdeviation_pos halpha_one hgamma_pos
      hmoment.hasExponentialRadialMoment hboundedRate
  have hlarge' := hlarge law hmoment hdeviation_pos hdeviation_le_one hdeviation_gate hheadRate
  let bounded := ⋃ scale,
    pOneFournierGuillinBoundedShellMassTailWithEta dimension law count eta deviation scale
  let large := ⋃ scale,
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale
  have hsubset :
      (⋃ scale,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ⊆ bounded ∪ large := by
    rintro sample hsample
    rcases Set.mem_iUnion.mp hsample with ⟨scale, hsample⟩
    rcases finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_subset_pOneFournierGuillinBounded_or_large
        dimension law count eta deviation scale hsample with hbounded | hlarge
    · apply Set.mem_union_left
      dsimp [bounded]
      exact Set.mem_iUnion.2 ⟨scale, hbounded⟩
    · apply Set.mem_union_right
      dsimp [large]
      exact Set.mem_iUnion.2 ⟨scale, hlarge⟩
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (bounded ∪ large) := measureReal_mono hsubset
    _ ≤ (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real bounded +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real large :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        (Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
            gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation)) /
            (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
                pOneFournierGuillinHeadCutoff eta deviation) *
                  (Real.rpow 2 (alpha - 1 - eta) - 1))))) := by
      exact add_le_add (by simpa [bounded] using hbounded) (by simpa [large] using hlarge')
    _ = 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by ring

/--
The complete small-deviation shell union has a three-term quadratic-rate
bound.  The last term is the common-cutoff exponential-moment tail after its
geometric denominator has been uniformly bounded away from zero.
-/
theorem exists_pOneFournierGuillin_noncentralShellMassTailUnion_smallDeviation_squareRate
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta alpha gamma : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ gateScale : ℕ, ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
      deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8 →
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
        gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
          gamma / 4)) / (1 - Real.exp (-1)) := by
  obtain ⟨gateScale, hnoncentral⟩ :=
    exists_pOneFournierGuillin_noncentralShellMassTailUnion_smallDeviation
      dimension law count hcount heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨gateScale, fun {deviation} hdeviation_pos hdeviation_le_one hdeviation_gate
    hbounded_rate hhead_rate htail_floor => ?_⟩
  have hnoncentral' := hnoncentral hdeviation_pos hdeviation_le_one hdeviation_gate
    hbounded_rate hhead_rate
  let base : ℝ := Real.rpow 2 (alpha - 1 - eta)
  let floor : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
    gamma / 4
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
    gamma / 4 * base ^ pOneFournierGuillinHeadCutoff eta deviation
  have hbase : 1 < base := by
    dsimp [base]
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  have hfloor_le_rate : floor ≤ rate := by
    simpa [floor, rate, base] using
      pOneFournierGuillin_squareRate_le_headCutoffTailRate count heta_pos hgamma_pos.le
        halpha_gap hdeviation_pos hdeviation_le_one
  have htail_rate :
      Real.exp (-rate) / (1 - Real.exp (-(rate * (base - 1)))) ≤
        Real.exp (-floor) / (1 - Real.exp (-1)) :=
    AppliedModelingLib.Math.exp_neg_div_one_sub_exp_neg_mul_le_exp_neg_div_one_sub_exp_neg_one
      hfloor_le_rate hbase (by simpa [floor, base] using htail_floor)
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1)))) := hnoncentral'
    _ ≤ 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
          gamma / 4)) / (1 - Real.exp (-1)) := by
      exact add_le_add (add_le_add le_rfl le_rfl) (by simpa [rate, base, floor] using htail_rate)

/--
The square-rate noncentral estimate preserves the common bounded-moment gate
through its geometric-tail simplification.
-/
theorem exists_pOneFournierGuillin_uniformNoncentralShellMassTailUnion_smallDeviation_squareRate
    (dimension count : ℕ) (hcount : 0 < count)
    {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
        deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8 →
        1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
          gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ scale,
            finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
              (scale + 1)
              (pOneFournierGuillinShellToleranceWithEta eta deviation
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
          4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
            gamma / 4)) / (1 - Real.exp (-1)) := by
  obtain ⟨gateScale, hnoncentral⟩ :=
    exists_pOneFournierGuillin_uniformNoncentralShellMassTailUnion_smallDeviation
      dimension count hcount heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun law hmoment {deviation} hdeviation_pos hdeviation_le_one hdeviation_gate
      hbounded_rate hhead_rate htail_floor => ?_⟩
  have hnoncentral' := hnoncentral law hmoment hdeviation_pos hdeviation_le_one hdeviation_gate
    hbounded_rate hhead_rate
  let base : ℝ := Real.rpow 2 (alpha - 1 - eta)
  let floor : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
    gamma / 4
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
    gamma / 4 * base ^ pOneFournierGuillinHeadCutoff eta deviation
  have hbase : 1 < base := by
    dsimp [base]
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  have hfloor_le_rate : floor ≤ rate := by
    simpa [floor, rate, base] using
      pOneFournierGuillin_squareRate_le_headCutoffTailRate count heta_pos hgamma_pos.le
        halpha_gap hdeviation_pos hdeviation_le_one
  have htail_rate :
      Real.exp (-rate) / (1 - Real.exp (-(rate * (base - 1)))) ≤
        Real.exp (-floor) / (1 - Real.exp (-1)) :=
    AppliedModelingLib.Math.exp_neg_div_one_sub_exp_neg_mul_le_exp_neg_div_one_sub_exp_neg_one
      hfloor_le_rate hbase (by simpa [floor, base] using htail_floor)
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1)))) := hnoncentral'
    _ ≤ 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
          gamma / 4)) / (1 - Real.exp (-1)) := by
      exact add_le_add (add_le_add le_rfl le_rfl) (by simpa [rate, base, floor] using htail_rate)

/-- The uniform square-rate noncentral estimate keeps one deterministic
small-deviation gate for every positive sample count.  This is the form
needed when a later adaptive construction chooses its roundwise batch sizes
only after fixing the bounded-moment class. -/
theorem exists_pOneFournierGuillin_uniformNoncentralShellMassTailUnion_smallDeviation_squareRate_allCounts
    (dimension : ℕ) {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ count : ℕ, 0 < count →
      ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        ∀ {deviation : ℝ}, 0 < deviation → deviation ≤ 1 →
          deviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 8 →
          1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
            gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (⋃ scale,
              finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
                (scale + 1)
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
            4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
              deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
              gamma / 4)) / (1 - Real.exp (-1)) := by
  obtain ⟨gateScale, hnoncentral⟩ :=
    exists_pOneFournierGuillin_uniformNoncentralShellMassTailUnion_smallDeviation_allCounts
      dimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun count hcount law hmoment {deviation} hdeviation_pos hdeviation_le_one
      hdeviation_gate hbounded_rate hhead_rate htail_floor => ?_⟩
  have hnoncentral' := hnoncentral count hcount law hmoment hdeviation_pos hdeviation_le_one
    hdeviation_gate hbounded_rate hhead_rate
  let base : ℝ := Real.rpow 2 (alpha - 1 - eta)
  let floor : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
    gamma / 4
  let rate : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
    gamma / 4 * base ^ pOneFournierGuillinHeadCutoff eta deviation
  have hbase : 1 < base := by
    dsimp [base]
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  have hfloor_le_rate : floor ≤ rate := by
    simpa [floor, rate, base] using
      pOneFournierGuillin_squareRate_le_headCutoffTailRate count heta_pos hgamma_pos.le
        halpha_gap hdeviation_pos hdeviation_le_one
  have htail_rate :
      Real.exp (-rate) / (1 - Real.exp (-(rate * (base - 1)))) ≤
        Real.exp (-floor) / (1 - Real.exp (-1)) :=
    AppliedModelingLib.Math.exp_neg_div_one_sub_exp_neg_mul_le_exp_neg_div_one_sub_exp_neg_one
      hfloor_le_rate hbase (by simpa [floor, base] using htail_floor)
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
            pOneFournierGuillinHeadCutoff eta deviation)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^
              pOneFournierGuillinHeadCutoff eta deviation) *
                (Real.rpow 2 (alpha - 1 - eta) - 1)))) := hnoncentral'
    _ ≤ 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * deviation ^ 2 * Real.log 9 / 4)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation ^ 2 *
          gamma / 4)) / (1 - Real.exp (-1)) := by
      exact add_le_add (add_le_add le_rfl le_rfl) (by simpa [rate, base, floor] using htail_rate)

/--
The source's square-rate noncentral construction extends to the literal
all-shell tolerance convention after one exact geometric deviation shift and
the central absolute Hoeffding term.  All noncentral numerical gates are
retained at the shifted deviation rather than hidden in this reindexing.
-/
theorem exists_pOneFournierGuillin_allShellMassTailUnion_smallDeviation_squareRate
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta alpha gamma : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    ∃ gateScale : ℕ, ∀ {deviation scaledDeviation : ℝ},
      scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
      0 < scaledDeviation → scaledDeviation ≤ 1 →
      scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        scaledDeviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
        gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ shell,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell)) shell)) ≤
        2 * Real.exp
          (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
            (2 * (count : ℝ) * (1 / 4 : ℝ))) +
          (4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            scaledDeviation ^ 2 /
              (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 4)) +
          Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            scaledDeviation ^ 2 * gamma / 4)) / (1 - Real.exp (-1))) := by
  obtain ⟨gateScale, hnoncentral⟩ :=
    exists_pOneFournierGuillin_noncentralShellMassTailUnion_smallDeviation_squareRate
      dimension law count hcount heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨gateScale, fun {deviation scaledDeviation} hscaled hscaled_pos hscaled_le_one
    hscaled_gate hbounded_rate hhead_rate htail_floor => ?_⟩
  have hdecay_nonneg : 0 ≤ Real.rpow 2 (-(1 + eta)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hdeviation_pos : 0 < deviation := by
    apply pos_of_mul_pos_left (by simpa [hscaled] using hscaled_pos) hdecay_nonneg
  have hnoncentralBound := hnoncentral hscaled_pos hscaled_le_one hscaled_gate
    hbounded_rate hhead_rate htail_floor
  apply measureReal_iUnion_all_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_pOneWithEta_le_zero_add_scaledNoncentral
    dimension law count hcount eta deviation heta_pos hdeviation_pos.le
  rw [← hscaled]
  exact hnoncentralBound

/--
The literal all-shell mass failure bound inherits the common deterministic
gate for an adaptive bounded-exponential-moment class.
-/
theorem exists_pOneFournierGuillin_uniformAllShellMassTailUnion_smallDeviation_squareRate
    (dimension count : ℕ) (hcount : 0 < count)
    {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      ∀ {deviation scaledDeviation : ℝ},
        scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
        0 < scaledDeviation → scaledDeviation ≤ 1 →
        scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
        1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
          gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ shell,
            finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
              (pOneFournierGuillinShellToleranceWithEta eta deviation
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell)) shell)) ≤
          2 * Real.exp
            (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
              (2 * (count : ℝ) * (1 / 4 : ℝ))) +
            (4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
              scaledDeviation ^ 2 /
                (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 4)) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              scaledDeviation ^ 2 * gamma / 4)) / (1 - Real.exp (-1))) := by
  obtain ⟨gateScale, hnoncentral⟩ :=
    exists_pOneFournierGuillin_uniformNoncentralShellMassTailUnion_smallDeviation_squareRate
      dimension count hcount heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun law hmoment {deviation scaledDeviation} hscaled hscaled_pos hscaled_le_one
      hscaled_gate hbounded_rate hhead_rate htail_floor => ?_⟩
  have hdecay_nonneg : 0 ≤ Real.rpow 2 (-(1 + eta)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hdeviation_pos : 0 < deviation := by
    apply pos_of_mul_pos_left (by simpa [hscaled] using hscaled_pos) hdecay_nonneg
  have hnoncentralBound := hnoncentral law hmoment hscaled_pos hscaled_le_one hscaled_gate
    hbounded_rate hhead_rate htail_floor
  apply measureReal_iUnion_all_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_pOneWithEta_le_zero_add_scaledNoncentral
    dimension law count hcount eta deviation heta_pos hdeviation_pos.le
  rw [← hscaled]
  exact hnoncentralBound

/-- The literal all-shell mass failure bound retains one bounded-moment gate
for all positive counts.  It combines the count-uniform noncentral bound with
the central shell without changing the gate. -/
theorem exists_pOneFournierGuillin_uniformAllShellMassTailUnion_smallDeviation_squareRate_allCounts
    (dimension : ℕ) {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ count : ℕ, 0 < count →
      ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        ∀ {deviation scaledDeviation : ℝ},
          scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
          0 < scaledDeviation → scaledDeviation ≤ 1 →
          scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            scaledDeviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
          1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
            gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (⋃ shell,
              finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension shell)) shell)) ≤
            2 * Real.exp
              (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
                (2 * (count : ℝ) * (1 / 4 : ℝ))) +
              (4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
                scaledDeviation ^ 2 /
                  (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
              Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
                Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 4)) +
              Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
                scaledDeviation ^ 2 * gamma / 4)) / (1 - Real.exp (-1))) := by
  obtain ⟨gateScale, hnoncentral⟩ :=
    exists_pOneFournierGuillin_uniformNoncentralShellMassTailUnion_smallDeviation_squareRate_allCounts
      dimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun count hcount law hmoment {deviation scaledDeviation} hscaled hscaled_pos
      hscaled_le_one hscaled_gate hbounded_rate hhead_rate htail_floor => ?_⟩
  have hdecay_nonneg : 0 ≤ Real.rpow 2 (-(1 + eta)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hdeviation_pos : 0 < deviation := by
    apply pos_of_mul_pos_left (by simpa [hscaled] using hscaled_pos) hdecay_nonneg
  have hnoncentralBound := hnoncentral count hcount law hmoment hscaled_pos hscaled_le_one
    hscaled_gate hbounded_rate hhead_rate htail_floor
  apply measureReal_iUnion_all_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_pOneWithEta_le_zero_add_scaledNoncentral
    dimension law count hcount eta deviation heta_pos hdeviation_pos.le
  rw [← hscaled]
  exact hnoncentralBound

/--
The explicit all-shell mass-failure budget produced by the source-shaped
small-deviation construction.  Naming it lets empirical-W₁ and adaptive
round-allocation theorems retain the actual central and noncentral terms.
-/
def pOneFournierGuillinAllShellMassSquareRateBudget
    {dimension : ℕ}
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation scaledDeviation alpha gamma : ℝ) : ℝ :=
  2 * Real.exp
      (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
        (2 * (count : ℝ) * (1 / 4 : ℝ))) +
    (4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
      scaledDeviation ^ 2 /
        (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 4)) +
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        scaledDeviation ^ 2 * gamma / 4)) / (1 - Real.exp (-1)))

/-- A law-independent all-shell mass budget, obtained by replacing the
fifth-order radial tail constant with a common positive upper bound. -/
def pOneFournierGuillinUniformAllShellMassSquareRateBudget
    (count : ℕ) (eta deviation scaledDeviation gamma tailBound : ℝ) : ℝ :=
  2 * Real.exp
      (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
        (2 * (count : ℝ) * (1 / 4 : ℝ))) +
    (4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
      scaledDeviation ^ 2 / (18 * tailBound))) +
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 4)) +
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        scaledDeviation ^ 2 * gamma / 4)) / (1 - Real.exp (-1)))

/-- Four explicit logarithmic quarter-budget gates control the complete
law-independent all-shell mass-failure bound.  The central shell, bounded-tail
shell, selected-head shell, and geometric remainder each receive one fourth of
the specified tolerance.

The numerical exponential inversion is the reusable
`Math.mul_exp_neg_le_of_log_div_le`; its Mathlib provenance and Apache-2.0
licensing attribution are recorded with that lemma.
-/
theorem pOneFournierGuillinUniformAllShellMassSquareRateBudget_le_of_quarterGates
    {eta deviation scaledDeviation gamma tailBound tolerance : ℝ} (count : ℕ)
    (hcount : 0 < count) (htolerance : 0 < tolerance)
    (hcentral : Real.log (8 / tolerance) ≤ (count : ℝ) *
      (2 * pOneFournierGuillinShellWeight eta deviation 0 ^ 2))
    (hbounded : Real.log (16 / tolerance) ≤ (count : ℝ) *
      (pOneFournierGuillinShellCoefficient eta ^ 2 * scaledDeviation ^ 2 /
        (18 * tailBound)))
    (hhead : Real.log (4 / tolerance) ≤ (count : ℝ) *
      (pOneFournierGuillinShellCoefficient eta * Real.rpow 2 (-(1 + eta)) *
        scaledDeviation ^ 2 * Real.log 9 / 4))
    (htail : Real.log (4 / (tolerance * (1 - Real.exp (-1)))) ≤ (count : ℝ) *
      (pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 * gamma / 4)) :
    pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
      scaledDeviation gamma tailBound ≤ tolerance := by
  let weight : ℝ := pOneFournierGuillinShellWeight eta deviation 0
  let coefficient : ℝ := pOneFournierGuillinShellCoefficient eta
  let denominator : ℝ := 1 - Real.exp (-1)
  have hcount_real : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hdenominator : 0 < denominator := by
    dsimp [denominator]
    apply sub_pos.mpr
    have hexp : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    simpa using hexp
  have hcentral_exp :
      Real.exp (-((count : ℝ) * weight) ^ 2 /
        (2 * (count : ℝ) * (1 / 4 : ℝ))) =
      Real.exp (-((count : ℝ) * (2 * weight ^ 2))) := by
    congr 1
    field_simp [hcount_real.ne']
    ring
  have hcentralQuarter :
      2 * Real.exp (-((count : ℝ) * (2 * weight ^ 2))) ≤ tolerance / 4 := by
    apply AppliedModelingLib.Math.mul_exp_neg_le_of_log_div_le (by norm_num) (by positivity)
    convert hcentral using 1; field_simp [htolerance.ne']; ring
  have hboundedQuarter :
      4 * Real.exp (-((count : ℝ) * coefficient ^ 2 * scaledDeviation ^ 2 /
        (18 * tailBound))) ≤ tolerance / 4 := by
    apply AppliedModelingLib.Math.mul_exp_neg_le_of_log_div_le (by norm_num) (by positivity)
    convert hbounded using 1 <;> field_simp [htolerance.ne'] <;> ring
  have hheadQuarter :
      Real.exp (-((count : ℝ) * coefficient * Real.rpow 2 (-(1 + eta)) *
        scaledDeviation ^ 2 * Real.log 9 / 4)) ≤ tolerance / 4 := by
    have hraw := AppliedModelingLib.Math.mul_exp_neg_le_of_log_div_le
      (coefficient := (1 : ℝ)) (tolerance := tolerance / 4)
      (exponent := (count : ℝ) * (coefficient * Real.rpow 2 (-(1 + eta)) *
        scaledDeviation ^ 2 * Real.log 9 / 4))
      (by norm_num) (by positivity) (by
        convert hhead using 1; field_simp [htolerance.ne'])
    convert hraw using 1; ring
  have htailQuarter :
      Real.exp (-((count : ℝ) * coefficient * scaledDeviation ^ 2 * gamma / 4)) /
        denominator ≤ tolerance / 4 := by
    have hraw := AppliedModelingLib.Math.mul_exp_neg_le_of_log_div_le
      (coefficient := denominator⁻¹) (tolerance := tolerance / 4)
      (exponent := (count : ℝ) * (coefficient * scaledDeviation ^ 2 * gamma / 4))
      (inv_pos.mpr hdenominator) (by positivity) (by
        have hratio : denominator⁻¹ / (tolerance / 4) = 4 / (tolerance * denominator) := by
          field_simp [htolerance.ne', hdenominator.ne']
        rw [hratio]
        simpa [coefficient, denominator] using htail)
    convert hraw using 1; simp [div_eq_mul_inv]; ring
  have hcentral_exp' :
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
        (2 * (count : ℝ) * (1 / 4 : ℝ))) =
      Real.exp (-((count : ℝ) * (2 * pOneFournierGuillinShellWeight eta deviation 0 ^ 2))) := by
    simpa [weight] using hcentral_exp
  have hcentralQuarter' :
      2 * Real.exp (-((count : ℝ) * (2 * pOneFournierGuillinShellWeight eta deviation 0 ^ 2))) ≤
        tolerance / 4 := by
    simpa [weight] using hcentralQuarter
  have hboundedQuarter' :
      4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        scaledDeviation ^ 2 / (18 * tailBound))) ≤ tolerance / 4 := by
    simpa [coefficient] using hboundedQuarter
  have hheadQuarter' :
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 4)) ≤ tolerance / 4 := by
    simpa [coefficient] using hheadQuarter
  have htailQuarter' :
      Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        scaledDeviation ^ 2 * gamma / 4)) / (1 - Real.exp (-1)) ≤ tolerance / 4 := by
    simpa [coefficient, denominator] using htailQuarter
  unfold pOneFournierGuillinUniformAllShellMassSquareRateBudget
  rw [hcentral_exp']
  linarith

/-- The largest of the four explicit logarithmic count thresholds for the
law-independent all-shell mass budget.  Its four entries allocate a quarter of
the budget to the central, bounded-tail, selected-head, and geometric-tail
terms, respectively. -/
noncomputable def pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement
    (eta deviation scaledDeviation gamma tailBound tolerance : ℝ) : ℝ :=
  max
    (Real.log (8 / tolerance) /
      (2 * pOneFournierGuillinShellWeight eta deviation 0 ^ 2))
    (max
      (Real.log (16 / tolerance) /
        (pOneFournierGuillinShellCoefficient eta ^ 2 * scaledDeviation ^ 2 /
          (18 * tailBound)))
      (max
        (Real.log (4 / tolerance) /
          (pOneFournierGuillinShellCoefficient eta * Real.rpow 2 (-(1 + eta)) *
            scaledDeviation ^ 2 * Real.log 9 / 4))
        (Real.log (4 / (tolerance * (1 - Real.exp (-1)))) /
          (pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 * gamma / 4))))

/-- A concrete positive count for the complete law-independent all-shell mass
budget.  `Math.positiveNatCeil` simultaneously enforces positivity and all
four visible logarithmic gates. -/
noncomputable def pOneFournierGuillinUniformAllShellMassEffectiveCount
    (eta deviation scaledDeviation gamma tailBound tolerance : ℝ) : ℕ :=
  Math.positiveNatCeil
    (pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta deviation
      scaledDeviation gamma tailBound tolerance)

/-- The concrete all-shell effective count dominates its four-way real
requirement. -/
theorem pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement_le_count
    (eta deviation scaledDeviation gamma tailBound tolerance : ℝ) :
    pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta deviation
      scaledDeviation gamma tailBound tolerance ≤
      pOneFournierGuillinUniformAllShellMassEffectiveCount eta deviation scaledDeviation gamma
        tailBound tolerance := by
  unfold pOneFournierGuillinUniformAllShellMassEffectiveCount
  exact Math.le_positiveNatCeil _

/-- The concrete all-shell count makes the entire source-shaped uniform mass
budget no larger than the prescribed positive tolerance.  Unlike the earlier
eventual selector, this is an explicit maximum of four log/rate thresholds. -/
theorem pOneFournierGuillinUniformAllShellMassSquareRateBudget_le_of_concreteEffectiveCount
    {eta deviation scaledDeviation gamma tailBound tolerance : ℝ}
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) (htolerance : 0 < tolerance) :
    pOneFournierGuillinUniformAllShellMassSquareRateBudget
      (pOneFournierGuillinUniformAllShellMassEffectiveCount eta deviation scaledDeviation gamma
        tailBound tolerance)
      eta deviation scaledDeviation gamma tailBound ≤ tolerance := by
  let count := pOneFournierGuillinUniformAllShellMassEffectiveCount eta deviation
    scaledDeviation gamma tailBound tolerance
  let requirement := pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta
    deviation scaledDeviation gamma tailBound tolerance
  let weight : ℝ := pOneFournierGuillinShellWeight eta deviation 0
  let coefficient : ℝ := pOneFournierGuillinShellCoefficient eta
  have hcount : 0 < count := by
    exact lt_of_lt_of_le zero_lt_one (Math.one_le_positiveNatCeil _)
  have hrequirement : requirement ≤ (count : ℝ) := by
    dsimp [count, requirement]
    exact pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement_le_count
      eta deviation scaledDeviation gamma tailBound tolerance
  have hweight : 0 < weight := by
    dsimp [weight]
    exact pOneFournierGuillinShellWeight_pos 0 heta hdeviation
  have hcoefficient : 0 < coefficient := by
    dsimp [coefficient]
    exact pOneFournierGuillinShellCoefficient_pos heta
  have hcentralRate : 0 < 2 * weight ^ 2 := by positivity
  have hboundedRate : 0 < coefficient ^ 2 * scaledDeviation ^ 2 / (18 * tailBound) := by
    positivity
  have hheadRate : 0 < coefficient * Real.rpow 2 (-(1 + eta)) *
      scaledDeviation ^ 2 * Real.log 9 / 4 := by
    have hdecay : 0 < Real.rpow 2 (-(1 + eta)) := Real.rpow_pos_of_pos (by norm_num) _
    have hlogNine : 0 < Real.log 9 := Real.log_pos (by norm_num)
    positivity
  have htailRate : 0 < coefficient * scaledDeviation ^ 2 * gamma / 4 := by
    positivity
  apply pOneFournierGuillinUniformAllShellMassSquareRateBudget_le_of_quarterGates count hcount
    htolerance
  · apply (div_le_iff₀ hcentralRate).mp
    calc
      Real.log (8 / tolerance) / (2 * weight ^ 2) ≤ requirement := by
        dsimp [requirement, pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement,
          weight]
        exact le_max_left _ _
      _ ≤ count := hrequirement
  · apply (div_le_iff₀ hboundedRate).mp
    calc
      Real.log (16 / tolerance) /
          (coefficient ^ 2 * scaledDeviation ^ 2 / (18 * tailBound)) ≤ requirement := by
        dsimp [requirement, pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement,
          coefficient]
        exact (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ count := hrequirement
  · apply (div_le_iff₀ hheadRate).mp
    calc
      Real.log (4 / tolerance) /
          (coefficient * Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 4) ≤
          requirement := by
        dsimp [requirement, pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement,
          coefficient]
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      _ ≤ count := hrequirement
  · apply (div_le_iff₀ htailRate).mp
    calc
      Real.log (4 / (tolerance * (1 - Real.exp (-1)))) /
          (coefficient * scaledDeviation ^ 2 * gamma / 4) ≤ requirement := by
        dsimp [requirement, pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement,
          coefficient]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      _ ≤ count := hrequirement

/-- Any positive count dominating the four-way all-shell mass requirement
controls the complete law-independent mass budget.  This is the monotone-gate
form used to compose the mass selector with the independent compact-head and
source square-rate selectors. -/
theorem pOneFournierGuillinUniformAllShellMassSquareRateBudget_le_of_requirement_le
    {eta deviation scaledDeviation gamma tailBound tolerance : ℝ} (count : ℕ)
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) (htolerance : 0 < tolerance)
    (hcount : 0 < count)
    (hrequirement : pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta deviation
      scaledDeviation gamma tailBound tolerance ≤ (count : ℝ)) :
    pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
      scaledDeviation gamma tailBound ≤ tolerance := by
  let requirement := pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta
    deviation scaledDeviation gamma tailBound tolerance
  let weight : ℝ := pOneFournierGuillinShellWeight eta deviation 0
  let coefficient : ℝ := pOneFournierGuillinShellCoefficient eta
  have hweight : 0 < weight := by
    dsimp [weight]
    exact pOneFournierGuillinShellWeight_pos 0 heta hdeviation
  have hcoefficient : 0 < coefficient := by
    dsimp [coefficient]
    exact pOneFournierGuillinShellCoefficient_pos heta
  have hcentralRate : 0 < 2 * weight ^ 2 := by positivity
  have hboundedRate : 0 < coefficient ^ 2 * scaledDeviation ^ 2 / (18 * tailBound) := by
    positivity
  have hheadRate : 0 < coefficient * Real.rpow 2 (-(1 + eta)) *
      scaledDeviation ^ 2 * Real.log 9 / 4 := by
    have hdecay : 0 < Real.rpow 2 (-(1 + eta)) := Real.rpow_pos_of_pos (by norm_num) _
    have hlogNine : 0 < Real.log 9 := Real.log_pos (by norm_num)
    positivity
  have htailRate : 0 < coefficient * scaledDeviation ^ 2 * gamma / 4 := by
    positivity
  apply pOneFournierGuillinUniformAllShellMassSquareRateBudget_le_of_quarterGates count hcount
    htolerance
  · apply (div_le_iff₀ hcentralRate).mp
    calc
      Real.log (8 / tolerance) / (2 * weight ^ 2) ≤ requirement := by
        dsimp [requirement, pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement,
          weight]
        exact le_max_left _ _
      _ ≤ count := hrequirement
  · apply (div_le_iff₀ hboundedRate).mp
    calc
      Real.log (16 / tolerance) /
          (coefficient ^ 2 * scaledDeviation ^ 2 / (18 * tailBound)) ≤ requirement := by
        dsimp [requirement, pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement,
          coefficient]
        exact (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ count := hrequirement
  · apply (div_le_iff₀ hheadRate).mp
    calc
      Real.log (4 / tolerance) /
          (coefficient * Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 4) ≤
          requirement := by
        dsimp [requirement, pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement,
          coefficient]
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      _ ≤ count := hrequirement
  · apply (div_le_iff₀ htailRate).mp
    calc
      Real.log (4 / (tolerance * (1 - Real.exp (-1)))) /
          (coefficient * scaledDeviation ^ 2 * gamma / 4) ≤ requirement := by
        dsimp [requirement, pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement,
          coefficient]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      _ ≤ count := hrequirement

/-- For fixed positive source parameters, the law-independent all-shell mass
budget vanishes as the sample count grows.  This numerical fact is the
schedule-inversion endpoint for a bounded exponential-moment class. -/
theorem tendsto_pOneFournierGuillinUniformAllShellMassSquareRateBudget_nhds_zero
    {eta deviation scaledDeviation gamma tailBound : ℝ}
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) :
    Filter.Tendsto
      (fun count : ℕ => pOneFournierGuillinUniformAllShellMassSquareRateBudget
        count eta deviation scaledDeviation gamma tailBound)
      Filter.atTop (nhds 0) := by
  let weight : ℝ := pOneFournierGuillinShellWeight eta deviation 0
  let coefficient : ℝ := pOneFournierGuillinShellCoefficient eta
  let geometricDecay : ℝ := Real.rpow 2 (-(1 + eta))
  have hweight : 0 < weight := by
    dsimp [weight]
    exact pOneFournierGuillinShellWeight_pos 0 heta hdeviation
  have hcoefficient : 0 < coefficient := by
    dsimp [coefficient]
    exact pOneFournierGuillinShellCoefficient_pos heta
  have hgeometricDecay : 0 < geometricDecay := by
    dsimp [geometricDecay]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hlogNine : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hdenominator : 0 < 1 - Real.exp (-1) := by
    apply sub_pos.mpr
    have hexp : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    simpa using hexp
  have hcentral : Filter.Tendsto (fun count : ℕ => Real.exp
      (-((count : ℝ) * weight) ^ 2 / (2 * (count : ℝ) * (1 / 4 : ℝ))))
      Filter.atTop (nhds 0) := by
    let rate : ℝ := 2 * weight ^ 2
    have hrate : 0 < rate := by
      dsimp [rate]
      positivity
    have hlimit := AppliedModelingLib.Math.tendsto_exp_neg_nat_mul_nhds_zero hrate
    refine Filter.Tendsto.congr' ?_ hlimit
    filter_upwards [Filter.eventually_gt_atTop 0] with count hcount
    have hcount_ne : (count : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hcount
    dsimp [rate]
    congr 1
    field_simp [hcount_ne]
    ring
  have hbounded : Filter.Tendsto (fun count : ℕ => Real.exp
      (-((count : ℝ) * coefficient ^ 2 * scaledDeviation ^ 2 /
        (18 * tailBound)))) Filter.atTop (nhds 0) := by
    let rate : ℝ := coefficient ^ 2 * scaledDeviation ^ 2 / (18 * tailBound)
    have hrate : 0 < rate := by
      dsimp [rate]
      positivity
    have hlimit := AppliedModelingLib.Math.tendsto_exp_neg_nat_mul_nhds_zero hrate
    refine Filter.Tendsto.congr' ?_ hlimit
    filter_upwards with count
    dsimp [rate]
    congr 1
    field_simp [htailBound.ne']
  have hhead : Filter.Tendsto (fun count : ℕ => Real.exp
      (-((count : ℝ) * coefficient * geometricDecay * scaledDeviation ^ 2 *
        Real.log 9 / 4))) Filter.atTop (nhds 0) := by
    let rate : ℝ := coefficient * geometricDecay * scaledDeviation ^ 2 * Real.log 9 / 4
    have hrate : 0 < rate := by
      dsimp [rate]
      positivity
    have hlimit := AppliedModelingLib.Math.tendsto_exp_neg_nat_mul_nhds_zero hrate
    refine Filter.Tendsto.congr' ?_ hlimit
    filter_upwards with count
    dsimp [rate]
    congr 1
    ring
  have htail : Filter.Tendsto (fun count : ℕ => Real.exp
      (-((count : ℝ) * coefficient * scaledDeviation ^ 2 * gamma / 4)))
      Filter.atTop (nhds 0) := by
    let rate : ℝ := coefficient * scaledDeviation ^ 2 * gamma / 4
    have hrate : 0 < rate := by
      dsimp [rate]
      positivity
    have hlimit := AppliedModelingLib.Math.tendsto_exp_neg_nat_mul_nhds_zero hrate
    refine Filter.Tendsto.congr' ?_ hlimit
    filter_upwards with count
    dsimp [rate]
    congr 1
    ring
  unfold pOneFournierGuillinUniformAllShellMassSquareRateBudget
  simpa [weight, coefficient, geometricDecay] using
    (hcentral.const_mul 2).add (((hbounded.const_mul 4).add hhead).add
      (htail.div_const (1 - Real.exp (-1))))

/-- Any strictly positive mass-failure tolerance is met by a positive finite
batch count under fixed positive source parameters. -/
theorem exists_pos_pOneFournierGuillinUniformAllShellMassSquareRateBudget_lt_of_pos
    {eta deviation scaledDeviation gamma tailBound tolerance : ℝ}
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) (htolerance : 0 < tolerance) :
    ∃ count : ℕ, 0 < count ∧
      pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
        scaledDeviation gamma tailBound < tolerance := by
  have hevent : ∀ᶠ count : ℕ in Filter.atTop,
      pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
        scaledDeviation gamma tailBound < tolerance :=
    tendsto_pOneFournierGuillinUniformAllShellMassSquareRateBudget_nhds_zero
      heta hdeviation hscaledDeviation hgamma htailBound
      (isOpen_Iio.mem_nhds htolerance)
  rcases (Filter.eventually_atTop.1 hevent) with ⟨count, hcount⟩
  refine ⟨max count 1, lt_of_lt_of_le (by norm_num) (Nat.le_max_right _ _), ?_⟩
  exact hcount _ (Nat.le_max_left _ _)

/-- The three finite-count square-rate gates in the source all hold
eventually under the corrected positive uniform-moment parameters.  The first
gate is stated with a common tail envelope, so it can later be transferred to
every individual law in the class. -/
theorem eventually_pOneFournierGuillinUniformSquareRateGates_of_pos
    {eta alpha gamma tailBound scaledDeviation : ℝ}
    (heta : 0 < eta) (hgamma : 0 < gamma) (htailBound : 0 < tailBound)
    (hscaledDeviation : 0 < scaledDeviation) (halphaGap : 1 + eta < alpha) :
    ∀ᶠ count : ℕ in Filter.atTop,
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 / (18 * tailBound) ∧
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 ∧
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          scaledDeviation ^ 2 * gamma / 4) *
        (Real.rpow 2 (alpha - 1 - eta) - 1) := by
  have hcoefficient : 0 < pOneFournierGuillinShellCoefficient eta :=
    pOneFournierGuillinShellCoefficient_pos heta
  have hdecay : 0 < Real.rpow 2 (-(1 + eta)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlogNine : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hbase : 1 < Real.rpow 2 (alpha - 1 - eta) := by
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  have hboundedRate : 0 < pOneFournierGuillinShellCoefficient eta ^ 2 *
      scaledDeviation ^ 2 / (18 * tailBound) := by
    positivity
  have hheadRate : 0 < pOneFournierGuillinShellCoefficient eta *
      Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 := by
    positivity
  have htailRate : 0 < pOneFournierGuillinShellCoefficient eta *
      scaledDeviation ^ 2 * gamma / 4 * (Real.rpow 2 (alpha - 1 - eta) - 1) := by
    apply mul_pos
    · exact div_pos (mul_pos (mul_pos hcoefficient (sq_pos_of_pos hscaledDeviation)) hgamma)
        (by norm_num)
    · exact sub_pos.mpr hbase
  filter_upwards [AppliedModelingLib.Math.eventually_one_le_nat_mul_of_pos hboundedRate,
    AppliedModelingLib.Math.eventually_one_le_nat_mul_of_pos hheadRate,
    AppliedModelingLib.Math.eventually_one_le_nat_mul_of_pos htailRate] with count hbounded hhead htail
  constructor
  · convert hbounded using 1; ring
  constructor
  · convert hhead using 1; ring
  · convert htail using 1; ring

/-- One positive batch count simultaneously meets a positive uniform all-shell
mass allocation and the three source square-rate gates.  This is the
count-side of the corrected deterministic schedule; the separate compact-head
selector supplies the dimension-dependent finite-head allocation. -/
theorem exists_pos_pOneFournierGuillinUniformMassAndSquareRateGates_of_pos
    {eta alpha gamma tailBound deviation scaledDeviation tolerance : ℝ}
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) (halphaGap : 1 + eta < alpha)
    (htolerance : 0 < tolerance) :
    ∃ count : ℕ, 0 < count ∧
      pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
        scaledDeviation gamma tailBound < tolerance ∧
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 / (18 * tailBound) ∧
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 ∧
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          scaledDeviation ^ 2 * gamma / 4) *
        (Real.rpow 2 (alpha - 1 - eta) - 1) := by
  have hmass : ∀ᶠ count : ℕ in Filter.atTop,
      pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
        scaledDeviation gamma tailBound < tolerance :=
    tendsto_pOneFournierGuillinUniformAllShellMassSquareRateBudget_nhds_zero
      heta hdeviation hscaledDeviation hgamma htailBound
      (isOpen_Iio.mem_nhds htolerance)
  have hgates := eventually_pOneFournierGuillinUniformSquareRateGates_of_pos
    heta hgamma htailBound hscaledDeviation halphaGap
  rcases (Filter.eventually_atTop.1 (hmass.and hgates)) with ⟨count, hcount⟩
  refine ⟨max count 1, lt_of_lt_of_le (by norm_num) (Nat.le_max_right _ _), ?_⟩
  obtain ⟨hmassCount, hbounded, hhead, htail⟩ :=
    hcount (max count 1) (Nat.le_max_left _ _)
  exact ⟨hmassCount, hbounded, hhead, htail⟩

/-- The uniform mass allocation and all three source square-rate gates hold
eventually and simultaneously at positive counts.  Exposing the eventual
form permits intersection with independent compact-head schedules. -/
theorem eventually_pOneFournierGuillinUniformMassAndSquareRateGates_of_pos
    {eta alpha gamma tailBound deviation scaledDeviation tolerance : ℝ}
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) (halphaGap : 1 + eta < alpha)
    (htolerance : 0 < tolerance) :
    ∀ᶠ count : ℕ in Filter.atTop, 0 < count ∧
      pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
        scaledDeviation gamma tailBound < tolerance ∧
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 / (18 * tailBound) ∧
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 ∧
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          scaledDeviation ^ 2 * gamma / 4) *
        (Real.rpow 2 (alpha - 1 - eta) - 1) := by
  have hmass : ∀ᶠ count : ℕ in Filter.atTop,
      pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
        scaledDeviation gamma tailBound < tolerance :=
    tendsto_pOneFournierGuillinUniformAllShellMassSquareRateBudget_nhds_zero
      heta hdeviation hscaledDeviation hgamma htailBound
      (isOpen_Iio.mem_nhds htolerance)
  have hgates := eventually_pOneFournierGuillinUniformSquareRateGates_of_pos
    heta hgamma htailBound hscaledDeviation halphaGap
  filter_upwards [Filter.eventually_gt_atTop 0, hmass, hgates] with count hcount hmassCount
      hgatesCount
  obtain ⟨hbounded, hhead, htail⟩ := hgatesCount
  exact ⟨hcount, hmassCount, hbounded, hhead, htail⟩

/-- A vanishing compact-head schedule can be intersected with the positive
uniform all-shell mass allocation and its three source rate gates.  This
abstract numerical selector is shared by all dimension-specific head regimes. -/
theorem exists_pos_pOneFournierGuillinUniformMassSquareRateAndHead_of_pos
    {eta alpha gamma tailBound deviation scaledDeviation massTolerance headTolerance : ℝ}
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) (halphaGap : 1 + eta < alpha)
    (hmassTolerance : 0 < massTolerance) (hheadTolerance : 0 < headTolerance)
    (headSchedule : ℕ → ℝ≥0∞)
    (hheadSchedule : Filter.Tendsto headSchedule Filter.atTop (nhds 0)) :
    ∃ count : ℕ, 0 < count ∧
      pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
        scaledDeviation gamma tailBound < massTolerance ∧
      headSchedule count < ENNReal.ofReal headTolerance ∧
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 / (18 * tailBound) ∧
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 ∧
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          scaledDeviation ^ 2 * gamma / 4) *
        (Real.rpow 2 (alpha - 1 - eta) - 1) := by
  have hmassGates := eventually_pOneFournierGuillinUniformMassAndSquareRateGates_of_pos
    heta hdeviation hscaledDeviation hgamma htailBound halphaGap hmassTolerance
  have hhead : ∀ᶠ count : ℕ in Filter.atTop,
      headSchedule count < ENNReal.ofReal headTolerance :=
    hheadSchedule.eventually
      (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hheadTolerance))
  rcases Filter.eventually_atTop.mp (hmassGates.and hhead) with ⟨count, hcount⟩
  obtain ⟨⟨hpositive, hmassCount, hbounded, hheadRate, htail⟩, hheadCount⟩ :=
    hcount count le_rfl
  exact ⟨count, hpositive, hmassCount, hheadCount, hbounded, hheadRate, htail⟩

/-- Positive per-round mass and compact-head allocations admit one
deterministic positive batch-count schedule satisfying the uniform all-shell
budget, all square-rate gates, and the chosen head schedule in every round. -/
theorem exists_pOneFournierGuillinUniformCountSchedule_of_pos
    {eta alpha gamma tailBound deviation scaledDeviation : ℝ}
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) (halphaGap : 1 + eta < alpha)
    (massTolerance headTolerance : ℕ → ℝ)
    (hmassTolerance : ∀ round, 0 < massTolerance round)
    (hheadTolerance : ∀ round, 0 < headTolerance round)
    (headSchedule : ℕ → ℕ → ℝ≥0∞)
    (hheadSchedule : ∀ round,
      Filter.Tendsto (headSchedule round) Filter.atTop (nhds 0)) :
    ∃ countSchedule : ℕ → ℕ, ∀ round, 0 < countSchedule round ∧
      pOneFournierGuillinUniformAllShellMassSquareRateBudget (countSchedule round) eta deviation
        scaledDeviation gamma tailBound < massTolerance round ∧
      headSchedule round (countSchedule round) < ENNReal.ofReal (headTolerance round) ∧
      1 ≤ (countSchedule round : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 / (18 * tailBound) ∧
      1 ≤ (countSchedule round : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 ∧
      1 ≤ ((countSchedule round : ℝ) * pOneFournierGuillinShellCoefficient eta *
          scaledDeviation ^ 2 * gamma / 4) *
        (Real.rpow 2 (alpha - 1 - eta) - 1) := by
  classical
  choose countSchedule hcountSchedule using fun round =>
    exists_pos_pOneFournierGuillinUniformMassSquareRateAndHead_of_pos
      heta hdeviation hscaledDeviation hgamma htailBound halphaGap
      (hmassTolerance round) (hheadTolerance round) (headSchedule round)
      (hheadSchedule round)
  exact ⟨countSchedule, hcountSchedule⟩

/-- A bounded exponential moment replaces the law-specific all-shell mass
budget by its common tail-constant envelope. -/
theorem pOneFournierGuillinAllShellMassSquareRateBudget_le_uniform_of_tail_le
    {dimension : ℕ}
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation scaledDeviation alpha gamma tailBound : ℝ)
    (hgamma : 0 < gamma) (hmoment : HasExponentialRadialMoment law alpha gamma)
    (htailBound_pos : 0 < tailBound)
    (htail : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound) :
    pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
      scaledDeviation alpha gamma ≤
      pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
        scaledDeviation gamma tailBound := by
  let numerator : ℝ := (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
    scaledDeviation ^ 2
  have hnumerator_nonneg : 0 ≤ numerator := by
    dsimp [numerator]
    positivity
  have htail_pos : 0 < fifthOrderExponentialRadialTailConstant law alpha gamma :=
    fifthOrderExponentialRadialTailConstant_pos law hgamma hmoment
  have hdivision : numerator / (18 * tailBound) ≤
      numerator / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) := by
    apply div_le_div_of_nonneg_left hnumerator_nonneg
    · positivity
    · gcongr
  have hfirstExp : Real.exp
      (-(numerator / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) ≤
      Real.exp (-(numerator / (18 * tailBound))) := by
    exact Real.exp_le_exp.mpr (neg_le_neg hdivision)
  unfold pOneFournierGuillinAllShellMassSquareRateBudget
    pOneFournierGuillinUniformAllShellMassSquareRateBudget
  gcongr

/--
The source's complete noncentral shell-mass failure is the union of its
summable bounded branch and its finite-head-plus-tail large branch.  This
retains explicit finite constants until the source's sharper `n_1` arithmetic
is independently verified.
-/
theorem exists_pOneFournierGuillin_noncentralShellMassTailUnion
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    {eta deviation alpha gamma : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1) (hdeviation_pos : 0 < deviation)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hrate : 1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
      deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma)) :
    ∃ cutoff : ℕ,
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        cutoff * Real.exp (-((count : ℝ) *
          pOneFournierGuillinShellWeight eta deviation cutoff * Real.log 9 / 2)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff) *
              (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by
  classical
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  have halpha_one : 1 ≤ alpha := by
    linarith
  have hbounded :=
    measureReal_iUnion_succ_pOneFournierGuillinBoundedShellMassTailWithEta_le_boundedBudget
      dimension law count hcount heta_pos heta_le_one hdeviation_pos halpha_one hgamma_pos
      hmoment hrate
  obtain ⟨cutoff, hlarge⟩ := exists_pOneFournierGuillin_largeShellMassTailUnion
    dimension law count hcount heta_pos hdeviation_pos halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨cutoff, ?_⟩
  let bounded := ⋃ scale,
    pOneFournierGuillinBoundedShellMassTailWithEta dimension law count eta deviation scale
  let large := ⋃ scale,
    pOneFournierGuillinLargeShellMassTailWithEta dimension law count eta deviation scale
  have hsubset :
      (⋃ scale,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
          (scale + 1)
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ⊆ bounded ∪ large := by
    rintro sample hsample
    rcases Set.mem_iUnion.mp hsample with ⟨scale, hsample⟩
    rcases finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_subset_pOneFournierGuillinBounded_or_large
        dimension law count eta deviation scale hsample with hbounded | hlarge
    · apply Set.mem_union_left
      dsimp [bounded]
      exact Set.mem_iUnion.2 ⟨scale, hbounded⟩
    · apply Set.mem_union_right
      dsimp [large]
      exact Set.mem_iUnion.2 ⟨scale, hlarge⟩
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ scale,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count
            (scale + 1)
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) scale)) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (bounded ∪ large) := measureReal_mono hsubset
    _ ≤ (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real bounded +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real large :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        cutoff * Real.exp (-((count : ℝ) *
          pOneFournierGuillinShellWeight eta deviation cutoff * Real.log 9 / 2)) +
        Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
          gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
          (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff) *
              (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by
      calc
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real bounded +
            (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real large ≤
            4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
              deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
              (cutoff * Real.exp (-((count : ℝ) *
                pOneFournierGuillinShellWeight eta deviation cutoff * Real.log 9 / 2)) +
                Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
                  gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
                (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
                  deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff) *
                    (Real.rpow 2 (alpha - 1 - eta) - 1))) )) := by
              exact add_le_add (by simpa [bounded] using hbounded) (by simpa [large] using hlarge)
        _ = 4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            deviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
            cutoff * Real.exp (-((count : ℝ) *
              pOneFournierGuillinShellWeight eta deviation cutoff * Real.log 9 / 2)) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta * deviation *
              gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff)) /
            (1 - Real.exp (-(((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              deviation * gamma / 4 * Real.rpow 2 (alpha - 1 - eta) ^ cutoff) *
                (Real.rpow 2 (alpha - 1 - eta) - 1))) ) := by ring

/--
Countable source-shell allocation for totalized relative shell-mass failures.
The caller supplies the remaining source-specific `z_n` summability argument;
this theorem performs the literal probability union without losing null shells
to the vacuous zero-threshold relative event.
-/
theorem measureReal_iUnion_all_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_tsum_ofReal_bound
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    (z : ℕ → ℝ) (hz_nonneg : ∀ shell, 0 ≤ z shell)
    (hz_le_two : ∀ shell, z shell ≤ 2)
    (budget : ℕ → ℝ) (hbudget_nonneg : ∀ shell, 0 ≤ budget shell)
    (hbudget : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      2 * Real.exp (-((count : ℝ) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) * (z shell ^ 2 / 4))) ≤ budget shell)
    (hsum : (∑' shell, ENNReal.ofReal (budget shell)) ≠ ⊤) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell (z shell)) ≤
      (∑' shell, ENNReal.ofReal (budget shell)).toReal := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun shell =>
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
      dimension law count shell (z shell)
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  apply measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget hbudget_nonneg
  · intro shell
    dsimp [sampleLaw, tail]
    by_cases hzero : law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension shell) = 0
    · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
        dimension law count shell (z shell) hzero]
      exact hbudget_nonneg shell
    · rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hzero]
      exact (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_exp_quadratic
        dimension law count shell hcount (z shell) (hz_nonneg shell) (hz_le_two shell)).trans
          (hbudget shell hzero)
  · exact hsum

/--
The source Lemma 12(a)--(b) two-regime countable shell allocation.  Shells with
`z_n ≤ 2` use the quadratic MGF rate, while shells with `z_n > 2` retain the
minimum of the Bennett and sparse-cell bounds.  The numerical series estimates
remain visible hypotheses for the Fournier--Guillin schedule proof.
-/
theorem measureReal_iUnion_all_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_tsum_ofReal_twoRegime_bound
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    (z : ℕ → ℝ) (hz_nonneg : ∀ shell, 0 ≤ z shell)
    (budget : ℕ → ℝ) (hbudget_nonneg : ∀ shell, 0 ≤ budget shell)
    (hquadraticBudget : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 → z shell ≤ 2 →
      2 * Real.exp (-((count : ℝ) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) * (z shell ^ 2 / 4))) ≤
        budget shell)
    (hlargeBudget : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 → 2 < z shell →
      min
        (Real.exp (-((count : ℝ) *
          (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell) *
          ((1 + z shell) * Real.log (1 + z shell) - z shell))))
        (count * (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell)) ≤ budget shell)
    (hsum : (∑' shell, ENNReal.ofReal (budget shell)) ≠ ⊤) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell,
        finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell (z shell)) ≤
      (∑' shell, ENNReal.ofReal (budget shell)).toReal := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun shell =>
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
      dimension law count shell (z shell)
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  apply measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget hbudget_nonneg
  · intro shell
    dsimp [sampleLaw, tail]
    by_cases hzero : law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension shell) = 0
    · rw [measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_eq_zero
        dimension law count shell (z shell) hzero]
      exact hbudget_nonneg shell
    · by_cases hsmall : z shell ≤ 2
      · rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hzero]
        exact (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTail_le_exp_quadratic
          dimension law count shell hcount (z shell) (hz_nonneg shell) hsmall).trans
            (hquadraticBudget shell hzero hsmall)
      · have hlarge : 2 < z shell := lt_of_not_ge hsmall
        exact (measureReal_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_min_bennett_count
          dimension law count shell hcount (z shell) (by linarith) hzero).trans
            (hlargeBudget shell hzero hlarge)
  · exact hsum

/--
Outside the literal shell-relative-tail event, the extended-nonnegative shell
mass discrepancy of the ambient empirical law is bounded by the corresponding
real source mass budget.  This is the count-to-transport interface for the
`Z_N` portion of the source decomposition.
-/
theorem euclideanDyadicCubeShellMassDiscrepancy_empirical_le_of_not_relativeTail
    {count : ℕ} [Nonempty (Fin count)]
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    (shell : ℕ) (z : ℝ)
    (hgood : ¬ finiteIIDEuclideanDyadicCubeShellMassRelativeTail
      dimension law count shell z sample) :
    euclideanDyadicCubeShellMassDiscrepancy dimension law
      (empiricalSampleProbabilityMeasure sample) shell ≤
      ENNReal.ofReal ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell) * z) := by
  let shellSet := euclideanDyadicCubeShell dimension shell
  let sourceMass := euclideanDyadicCubeShellMass dimension law shell
  let empirical := empiricalSampleProbabilityMeasure sample
  let empiricalMass := euclideanDyadicCubeShellMass dimension empirical shell
  let sourceReal : ℝ := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real shellSet
  let empiricalReal : ℝ := finiteIIDCellFrequency count shellSet sample
  have hcount : 0 < count := Fin.pos_iff_nonempty.mpr inferInstance
  have hsource_ne_top : sourceMass ≠ ∞ := by
    dsimp [sourceMass, euclideanDyadicCubeShellMass]
    exact measure_ne_top _ _
  have hempirical_ne_top : empiricalMass ≠ ∞ := by
    dsimp [empiricalMass, empirical, euclideanDyadicCubeShellMass]
    exact measure_ne_top _ _
  have hsource_real : sourceMass.toReal = sourceReal := by
    rfl
  have hempirical_real : empiricalMass.toReal = empiricalReal := by
    change (empiricalSampleProbabilityMeasure sample :
      Measure (EuclideanSpace ℝ (Fin dimension))).real shellSet = empiricalReal
    rw [← empiricalSampleProbabilityMeasureOfPos_eq_empiricalSampleProbabilityMeasure
      hcount sample]
    exact empiricalSampleProbabilityMeasureOfPos_real_cell_eq_finiteIIDCellFrequency
      hcount sample shellSet (measurableSet_euclideanDyadicCubeShell dimension shell)
  have hnot : ¬ sourceReal * z ≤ |empiricalReal - sourceReal| := by
    simpa only [finiteIIDEuclideanDyadicCubeShellMassRelativeTail, shellSet,
      sourceReal, empiricalReal] using hgood
  have habs : |empiricalReal - sourceReal| ≤ sourceReal * z := le_of_not_ge hnot
  have hbudget_nonneg : 0 ≤ sourceReal * z := (abs_nonneg _).trans habs
  change max sourceMass empiricalMass - min sourceMass empiricalMass ≤
    ENNReal.ofReal (sourceReal * z)
  apply (ENNReal.toReal_le_toReal ?_ ENNReal.ofReal_ne_top).mp
  · rw [ENNReal_toReal_max_sub_min_eq_abs_sub sourceMass empiricalMass
      hsource_ne_top hempirical_ne_top, hsource_real, hempirical_real]
    simpa [ENNReal.toReal_ofReal hbudget_nonneg, abs_sub_comm] using habs
  · exact ENNReal.sub_ne_top (max_ne_top hsource_ne_top hempirical_ne_top)

/--
Outside a totalized shell-mass failure event, the shell discrepancy bound holds
uniformly for both positive and null source shells.
-/
theorem euclideanDyadicCubeShellMassDiscrepancy_empirical_le_of_not_relativeTailTotalized
    {count : ℕ} [Nonempty (Fin count)]
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    (shell : ℕ) (z : ℝ)
    (hgood : ¬ finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
      dimension law count shell z sample) :
    euclideanDyadicCubeShellMassDiscrepancy dimension law
      (empiricalSampleProbabilityMeasure sample) shell ≤
      ENNReal.ofReal ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell) * z) := by
  let shellSet := euclideanDyadicCubeShell dimension shell
  by_cases hzero : law.toFiniteMeasure.restrict shellSet = 0
  · rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_pos hzero] at hgood
    have hsource_zero : euclideanDyadicCubeShellMass dimension law shell = 0 := by
      unfold euclideanDyadicCubeShellMass
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      apply ENNReal.coe_eq_zero.mpr
      exact (FiniteMeasure.restrict_eq_zero_iff _ _).mp hzero
    have hnotmem : ∀ index, sample index ∉ shellSet := by
      intro index hmem
      exact hgood ⟨index, hmem⟩
    have hempirical_zero : euclideanDyadicCubeShellMass dimension
        (empiricalSampleProbabilityMeasure sample) shell = 0 := by
      unfold euclideanDyadicCubeShellMass
      exact empiricalSampleProbabilityMeasure_apply_eq_zero_of_forall_not_mem sample shellSet
        (measurableSet_euclideanDyadicCubeShell dimension shell) hnotmem
    simp [euclideanDyadicCubeShellMassDiscrepancy, hsource_zero, hempirical_zero]
  · rw [finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized, if_neg hzero] at hgood
    exact euclideanDyadicCubeShellMassDiscrepancy_empirical_le_of_not_relativeTail
      dimension law sample shell z hgood

/--
The explicit failure bound obtained from the selected-shell count lower tail
and the compact dyadic-partition tail.  A shellwise allocation may dominate
this quantity by any summable confidence budget.
-/
def finiteIIDCompactShellDyadicPartitionFailureBound
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count shell level : ℕ) (error : ℝ) : ℝ :=
  Real.exp (-((1 / 2 - Real.exp (-1)) * (count : ℝ) *
    ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell)))) +
  (2 ^ (2 ^ (dimension * level)) : ℕ) *
    Real.exp (-((count : ℝ) *
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) * error ^ 2) / 4)

/--
Under any positive fixed source cube-shell membership pattern with a nonempty
selected set, the compact dyadic-partition discrepancy of the selected sample
has the ordinary fixed-length compact iid tail.

The event is stated as a preimage on the original ambient sample space.  This
form is what can subsequently be combined with membership-pattern events;
the equality of its conditional probability with the compact iid probability
is supplied by the exact compact-shell resampling law.
-/
theorem measureReal_cond_compactShellDyadicPartitionTail_le
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (inside : Finset (Fin count)) (hinside : inside.Nonempty)
    (hpattern : ∀ index : Fin count,
      (law : Measure (EuclideanSpace ℝ (Fin dimension)))
        (if index ∈ inside then euclideanDyadicCubeShell dimension shell
          else (euclideanDyadicCubeShell dimension shell)ᶜ) ≠ 0)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error) :
    (ProbabilityTheory.cond
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count)
      (finiteIIDMembershipPattern count inside
        (euclideanDyadicCubeShell dimension shell))).real
      ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
        finiteIIDSampleOnFinsetToFin inside) ⁻¹'
        {selectedSample |
          error ≤ dyadicPartitionL1Deviation dimension
            (euclideanDyadicCubeShellCompactLaw dimension shell law)
            inside.card level selectedSample}) ≤
      (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-((inside.card : ℝ) * error ^ 2) / 2) := by
  let compactLaw := euclideanDyadicCubeShellCompactLaw dimension shell law
  let selectedMap := finiteIIDSampleMap
    (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
      finiteIIDSampleOnFinsetToFin inside
  let compactEvent : Set (Fin inside.card → HalfOpenUnitCube dimension) :=
    {selectedSample | error ≤ dyadicPartitionL1Deviation dimension compactLaw
      inside.card level selectedSample}
  have hselectedMap : Measurable selectedMap := by
    exact (measurable_finiteIIDSampleMap
      (euclideanDyadicCubeShellScaleExtension dimension shell)
      (measurable_euclideanDyadicCubeShellScaleExtension dimension shell)).comp
        (measurable_finiteIIDSampleOnFinsetToFin inside)
  have hcompactEvent : MeasurableSet compactEvent := by
    exact measurableSet_dyadicPartitionL1Deviation_le dimension compactLaw
      inside.card level error
  have hmap := map_finiteIIDCompactShellSample_conditioned
    dimension shell law count inside hpattern hnonzero
  have hprob := measureReal_preimage_eq_of_map_eq
    (ProbabilityTheory.cond
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count)
      (finiteIIDMembershipPattern count inside
        (euclideanDyadicCubeShell dimension shell)))
    selectedMap hselectedMap
    (finiteIIDSampleLaw (compactLaw : Measure (HalfOpenUnitCube dimension)) inside.card)
    (by simpa [selectedMap, compactLaw] using hmap) compactEvent hcompactEvent
  change _ ≤ _
  rw [show ((finiteIIDSampleMap
      (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
        finiteIIDSampleOnFinsetToFin inside) ⁻¹'
        {selectedSample | error ≤ dyadicPartitionL1Deviation dimension
          (euclideanDyadicCubeShellCompactLaw dimension shell law)
          inside.card level selectedSample}) = selectedMap ⁻¹' compactEvent by rfl]
  rw [hprob]
  exact measure_dyadicPartitionL1Deviation_le_twoPow_mul_exp dimension compactLaw
    inside.card (Finset.card_pos.mpr hinside) level error herror

/-- The ambient selected-shell compact partition-tail event is measurable. -/
theorem measurableSet_finiteIIDCompactShellDyadicPartitionTail
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (inside : Finset (Fin count)) (level : ℕ) (error : ℝ) :
    MeasurableSet
      ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
        finiteIIDSampleOnFinsetToFin inside) ⁻¹'
        {selectedSample |
          error ≤ dyadicPartitionL1Deviation dimension
            (euclideanDyadicCubeShellCompactLaw dimension shell law)
            inside.card level selectedSample}) := by
  exact (measurableSet_dyadicPartitionL1Deviation_le dimension
    (euclideanDyadicCubeShellCompactLaw dimension shell law) inside.card level error).preimage
      ((measurable_finiteIIDSampleMap
        (euclideanDyadicCubeShellScaleExtension dimension shell)
        (measurable_euclideanDyadicCubeShellScaleExtension dimension shell)).comp
          (measurable_finiteIIDSampleOnFinsetToFin inside))

/--
The conditional compact-shell tail, multiplied by the probability of its
fixed membership pattern, bounds the ambient probability of the corresponding
pattern-and-tail event. This is the law-of-total-probability step that lets a
later finite pattern sum retain the pattern probabilities rather than paying
for the number of patterns.

Library provenance: this uses Mathlib's `ProbabilityTheory.cond_mul_eq_inter`
from
[`Probability/ConditionalProbability.lean`](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/Probability/ConditionalProbability.lean),
at the pinned Apache-2.0 Mathlib commit. No source text is copied or ported.
-/
theorem measureReal_finiteIIDMembershipPattern_inter_compactShellDyadicPartitionTail_le
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (inside : Finset (Fin count)) (hinside : inside.Nonempty)
    (hpattern : ∀ index : Fin count,
      (law : Measure (EuclideanSpace ℝ (Fin dimension)))
        (if index ∈ inside then euclideanDyadicCubeShell dimension shell
          else (euclideanDyadicCubeShell dimension shell)ᶜ) ≠ 0)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDMembershipPattern count inside
        (euclideanDyadicCubeShell dimension shell) ∩
        ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
          finiteIIDSampleOnFinsetToFin inside) ⁻¹'
          {selectedSample |
            error ≤ dyadicPartitionL1Deviation dimension
              (euclideanDyadicCubeShellCompactLaw dimension shell law)
              inside.card level selectedSample})) ≤
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDMembershipPattern count inside
          (euclideanDyadicCubeShell dimension shell)) *
        ((2 ^ (2 ^ (dimension * level)) : ℕ) *
          Real.exp (-((inside.card : ℝ) * error ^ 2) / 2)) := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let pattern := finiteIIDMembershipPattern count inside
    (euclideanDyadicCubeShell dimension shell)
  let tailEvent : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
    ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
      finiteIIDSampleOnFinsetToFin inside) ⁻¹'
      {selectedSample |
        error ≤ dyadicPartitionL1Deviation dimension
          (euclideanDyadicCubeShellCompactLaw dimension shell law)
          inside.card level selectedSample})
  letI : IsFiniteMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hpattern_meas : MeasurableSet pattern := by
    dsimp [pattern]
    exact measurableSet_finiteIIDMembershipPattern count inside
      (euclideanDyadicCubeShell dimension shell)
      (measurableSet_euclideanDyadicCubeShell dimension shell)
  have htail : (ProbabilityTheory.cond sampleLaw pattern).real tailEvent ≤
      (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-((inside.card : ℝ) * error ^ 2) / 2) := by
    dsimp [sampleLaw, pattern, tailEvent]
    exact measureReal_cond_compactShellDyadicPartitionTail_le
      dimension shell law count inside hinside hpattern hnonzero level error herror
  have hcond_mul : (ProbabilityTheory.cond sampleLaw pattern).real tailEvent *
      sampleLaw.real pattern = sampleLaw.real (pattern ∩ tailEvent) := by
    simpa only [Measure.real, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal
        (ProbabilityTheory.cond_mul_eq_inter hpattern_meas tailEvent sampleLaw)
  change sampleLaw.real (pattern ∩ tailEvent) ≤ sampleLaw.real pattern * _
  calc
    sampleLaw.real (pattern ∩ tailEvent) =
        (ProbabilityTheory.cond sampleLaw pattern).real tailEvent *
          sampleLaw.real pattern := hcond_mul.symm
    _ ≤ ((2 ^ (2 ^ (dimension * level)) : ℕ) *
          Real.exp (-((inside.card : ℝ) * error ^ 2) / 2)) *
          sampleLaw.real pattern :=
      mul_le_mul_of_nonneg_right htail measureReal_nonneg
    _ = sampleLaw.real pattern * ((2 ^ (2 ^ (dimension * level)) : ℕ) *
          Real.exp (-((inside.card : ℝ) * error ^ 2) / 2)) := by
      ring

/--
For a positive source cube shell, the union of all realized selected-sample
compact partition tails is controlled by the one shell-count lower tail plus
one uniform compact tail. The membership-pattern probabilities are averaged,
not union-bounded, so no factor exponential in the ambient sample count is
introduced.
-/
theorem measureReal_iUnion_finiteIIDMembershipPattern_inter_compactShellDyadicPartitionTail_le
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ inside : Finset (Fin count),
        finiteIIDMembershipPattern count inside
          (euclideanDyadicCubeShell dimension shell) ∩
        ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
          finiteIIDSampleOnFinsetToFin inside) ⁻¹'
          {selectedSample |
            error ≤ dyadicPartitionL1Deviation dimension
              (euclideanDyadicCubeShellCompactLaw dimension shell law)
              inside.card level selectedSample})) ≤
      Real.exp (-((1 / 2 - Real.exp (-1)) * (count : ℝ) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell)))) +
      (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) * error ^ 2) / 4) := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let shellSet := euclideanDyadicCubeShell dimension shell
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real shellSet
  let tail : Finset (Fin count) → Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
    fun inside =>
      ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
        finiteIIDSampleOnFinsetToFin inside) ⁻¹'
        {selectedSample |
          error ≤ dyadicPartitionL1Deviation dimension
            (euclideanDyadicCubeShellCompactLaw dimension shell law)
            inside.card level selectedSample})
  let low : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
    {sample | ((empiricalSampleIndicesInSet sample shellSet).card : ℝ) / count ≤
      shellMass / 2}
  let good : Finset (Fin count) → Prop :=
    fun inside => shellMass / 2 < (inside.card : ℝ) / count
  let tailBound : ℝ := (2 ^ (2 ^ (dimension * level)) : ℕ) *
    Real.exp (-((count : ℝ) * shellMass * error ^ 2) / 4)
  have hcount_real_pos : 0 < (count : ℝ) := by
    exact_mod_cast hcount
  have hmass_ne_zero : (law : Measure (EuclideanSpace ℝ (Fin dimension))) shellSet ≠ 0 := by
    intro hzero
    apply hnonzero
    rw [FiniteMeasure.restrict_eq_zero_iff]
    apply ENNReal.coe_eq_zero.mp
    simpa using hzero
  have hmass_pos : 0 < shellMass := by
    dsimp [shellMass]
    exact ENNReal.toReal_pos hmass_ne_zero (measure_ne_top _ _)
  have htail_measurable : ∀ inside, MeasurableSet (tail inside) := by
    intro inside
    dsimp [tail]
    exact measurableSet_finiteIIDCompactShellDyadicPartitionTail
      dimension shell law count inside level error
  have htailBound_nonneg : 0 ≤ tailBound := by
    dsimp [tailBound]
    positivity
  have hbad : ∀ inside, ¬ good inside →
      finiteIIDMembershipPattern count inside shellSet ∩ tail inside ⊆ low := by
    intro inside hnot sample hsample
    have hpattern : sample ∈ finiteIIDMembershipPattern count inside shellSet := hsample.1
    have hindices : empiricalSampleIndicesInSet sample shellSet = inside :=
      (mem_finiteIIDMembershipPattern_iff_empiricalSampleIndicesInSet_eq
        sample inside shellSet).mp hpattern
    change ((empiricalSampleIndicesInSet sample shellSet).card : ℝ) / count ≤ shellMass / 2
    rw [hindices]
    exact le_of_not_gt hnot
  have hgood_tail : ∀ inside, good inside →
      sampleLaw.real (finiteIIDMembershipPattern count inside shellSet ∩ tail inside) ≤
        tailBound * sampleLaw.real (finiteIIDMembershipPattern count inside shellSet) := by
    intro inside hgood
    by_cases hpattern_zero : sampleLaw
        (finiteIIDMembershipPattern count inside shellSet) = 0
    · have hinter_zero : sampleLaw
        (finiteIIDMembershipPattern count inside shellSet ∩ tail inside) = 0 :=
        measure_mono_null Set.inter_subset_left hpattern_zero
      have hinter_real : sampleLaw.real
          (finiteIIDMembershipPattern count inside shellSet ∩ tail inside) = 0 := by
        simp [Measure.real, hinter_zero]
      have hpattern_real : sampleLaw.real
          (finiteIIDMembershipPattern count inside shellSet) = 0 := by
        simp [Measure.real, hpattern_zero]
      rw [hinter_real, hpattern_real, mul_zero]
    · have hcoordinate_pos : ∀ index : Fin count,
        (law : Measure (EuclideanSpace ℝ (Fin dimension)))
          (if index ∈ inside then shellSet else shellSetᶜ) ≠ 0 := by
        apply (finiteIIDMembershipPattern_measure_ne_zero_iff
          (law : Measure (EuclideanSpace ℝ (Fin dimension))) count inside shellSet).mp
        simpa [sampleLaw] using hpattern_zero
      have hhalf_pos : 0 < shellMass / 2 := by linarith
      have hratio_pos : 0 < (inside.card : ℝ) / count :=
        lt_trans hhalf_pos hgood
      have hcard_pos : 0 < (inside.card : ℝ) := by
        rcases (div_pos_iff.mp hratio_pos) with hpositive | hnegative
        · exact hpositive.1
        · linarith [hnegative.2, hcount_real_pos]
      have hinside : inside.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard_pos)
      have hfixed : sampleLaw.real
          (finiteIIDMembershipPattern count inside shellSet ∩ tail inside) ≤
          sampleLaw.real (finiteIIDMembershipPattern count inside shellSet) *
            ((2 ^ (2 ^ (dimension * level)) : ℕ) *
              Real.exp (-((inside.card : ℝ) * error ^ 2) / 2)) := by
        dsimp [sampleLaw, tail]
        exact measureReal_finiteIIDMembershipPattern_inter_compactShellDyadicPartitionTail_le
          dimension shell law count inside hinside hcoordinate_pos hnonzero level error herror
      have hselected_count : (count : ℝ) * shellMass / 2 ≤ (inside.card : ℝ) := by
        have hselected_count' := (lt_div_iff₀ hcount_real_pos).mp hgood
        nlinarith
      have hscaled := mul_le_mul_of_nonneg_right hselected_count (sq_nonneg error)
      have hexponent : -((inside.card : ℝ) * error ^ 2) / 2 ≤
          -((count : ℝ) * shellMass * error ^ 2) / 4 := by
        nlinarith
      have hlocal_tail :
          ((2 ^ (2 ^ (dimension * level)) : ℕ) *
            Real.exp (-((inside.card : ℝ) * error ^ 2) / 2)) ≤ tailBound := by
        dsimp [tailBound]
        apply mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hexponent)
        positivity
      calc
        sampleLaw.real (finiteIIDMembershipPattern count inside shellSet ∩ tail inside) ≤
            sampleLaw.real (finiteIIDMembershipPattern count inside shellSet) *
              ((2 ^ (2 ^ (dimension * level)) : ℕ) *
                Real.exp (-((inside.card : ℝ) * error ^ 2) / 2)) := hfixed
        _ ≤ sampleLaw.real (finiteIIDMembershipPattern count inside shellSet) * tailBound :=
          mul_le_mul_of_nonneg_left hlocal_tail measureReal_nonneg
        _ = tailBound * sampleLaw.real
            (finiteIIDMembershipPattern count inside shellSet) := by ring
  have haggregate : sampleLaw.real
      (⋃ inside : Finset (Fin count),
        finiteIIDMembershipPattern count inside shellSet ∩ tail inside) ≤
      sampleLaw.real low + tailBound := by
    dsimp [sampleLaw]
    exact measureReal_iUnion_finiteIIDMembershipPattern_inter_le_add_of_uniform_tail
      (law : Measure (EuclideanSpace ℝ (Fin dimension))) count shellSet
      (measurableSet_euclideanDyadicCubeShell dimension shell) tail htail_measurable low good
      hbad tailBound htailBound_nonneg hgood_tail
  have hlow : sampleLaw.real low ≤
      Real.exp (-((1 / 2 - Real.exp (-1)) * (count : ℝ) * shellMass)) := by
    dsimp [sampleLaw, low]
    exact measure_finiteIIDSelectedIndexRatio_lowerTail_half_le_exp_linear law count hcount shellSet
      (measurableSet_euclideanDyadicCubeShell dimension shell)
  change sampleLaw.real
      (⋃ inside : Finset (Fin count),
        finiteIIDMembershipPattern count inside shellSet ∩ tail inside) ≤
      Real.exp (-((1 / 2 - Real.exp (-1)) * (count : ℝ) * shellMass)) + tailBound
  calc
    _ ≤ sampleLaw.real low + tailBound := haggregate
    _ ≤ Real.exp (-((1 / 2 - Real.exp (-1)) * (count : ℝ) * shellMass)) + tailBound :=
      by linarith

/--
The source-style alternative to a selected-count cutoff: average the compact
conditional tail over every nonempty membership pattern through the exact
binomial MGF.  This gives the exponential-moment form of Fournier--Guillin
Lemma 12(c) without a `2^count` pattern factor.
-/
theorem measureReal_iUnion_finiteIIDNonemptyMembershipPattern_inter_compactShellDyadicPartitionTail_le_mgf
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ inside : Finset (Fin count),
        finiteIIDMembershipPattern count inside
          (euclideanDyadicCubeShell dimension shell) ∩
        (if inside.Nonempty then
          ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
            finiteIIDSampleOnFinsetToFin inside) ⁻¹'
            {selectedSample |
              error ≤ dyadicPartitionL1Deviation dimension
                (euclideanDyadicCubeShellCompactLaw dimension shell law)
                inside.card level selectedSample})
        else ∅)) ≤
      (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) *
          (1 - Real.exp (-(error ^ 2 / 2))))) := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let shellSet := euclideanDyadicCubeShell dimension shell
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real shellSet
  let rawTail : Finset (Fin count) → Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
    fun inside =>
      ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
        finiteIIDSampleOnFinsetToFin inside) ⁻¹'
        {selectedSample |
          error ≤ dyadicPartitionL1Deviation dimension
            (euclideanDyadicCubeShellCompactLaw dimension shell law)
            inside.card level selectedSample})
  let tail : Finset (Fin count) → Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
    fun inside => if inside.Nonempty then rawTail inside else ∅
  let localRate : ℝ := error ^ 2 / 2
  let coefficient : ℝ := (2 ^ (2 ^ (dimension * level)) : ℕ)
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have htail_measurable : ∀ inside, MeasurableSet (tail inside) := by
    intro inside
    change MeasurableSet (if inside.Nonempty then rawTail inside else ∅)
    by_cases hinside : inside.Nonempty
    · rw [if_pos hinside]
      dsimp [rawTail]
      exact measurableSet_finiteIIDCompactShellDyadicPartitionTail
        dimension shell law count inside level error
    · rw [if_neg hinside]
      exact MeasurableSet.empty
  have hlocalRate_nonneg : 0 ≤ localRate := by
    dsimp [localRate]
    positivity
  have hbound : ∀ inside,
      sampleLaw.real (finiteIIDMembershipPattern count inside shellSet ∩ tail inside) ≤
        coefficient * Real.exp (-localRate * (inside.card : ℝ)) *
          sampleLaw.real (finiteIIDMembershipPattern count inside shellSet) := by
    intro inside
    change sampleLaw.real
        (finiteIIDMembershipPattern count inside shellSet ∩
          (if inside.Nonempty then rawTail inside else ∅)) ≤
        coefficient * Real.exp (-localRate * (inside.card : ℝ)) *
          sampleLaw.real (finiteIIDMembershipPattern count inside shellSet)
    by_cases hinside : inside.Nonempty
    · rw [if_pos hinside]
      by_cases hpattern_zero : sampleLaw
          (finiteIIDMembershipPattern count inside shellSet) = 0
      · have hinter_zero : sampleLaw
          (finiteIIDMembershipPattern count inside shellSet ∩ rawTail inside) = 0 :=
          measure_mono_null Set.inter_subset_left hpattern_zero
        have hinter_real : sampleLaw.real
            (finiteIIDMembershipPattern count inside shellSet ∩ rawTail inside) = 0 := by
          simp [Measure.real, hinter_zero]
        have hpattern_real : sampleLaw.real
            (finiteIIDMembershipPattern count inside shellSet) = 0 := by
          simp [Measure.real, hpattern_zero]
        rw [hinter_real, hpattern_real, mul_zero]
      · have hcoordinate_pos : ∀ index : Fin count,
          (law : Measure (EuclideanSpace ℝ (Fin dimension)))
            (if index ∈ inside then shellSet else shellSetᶜ) ≠ 0 := by
          apply (finiteIIDMembershipPattern_measure_ne_zero_iff
            (law : Measure (EuclideanSpace ℝ (Fin dimension))) count inside shellSet).mp
          simpa [sampleLaw] using hpattern_zero
        have hfixed : sampleLaw.real
            (finiteIIDMembershipPattern count inside shellSet ∩ rawTail inside) ≤
            sampleLaw.real (finiteIIDMembershipPattern count inside shellSet) *
              ((2 ^ (2 ^ (dimension * level)) : ℕ) *
                Real.exp (-((inside.card : ℝ) * error ^ 2) / 2)) := by
          dsimp [sampleLaw, rawTail]
          exact measureReal_finiteIIDMembershipPattern_inter_compactShellDyadicPartitionTail_le
            dimension shell law count inside hinside hcoordinate_pos hnonzero level error herror
        calc
          sampleLaw.real (finiteIIDMembershipPattern count inside shellSet ∩ rawTail inside) ≤
              sampleLaw.real (finiteIIDMembershipPattern count inside shellSet) *
                ((2 ^ (2 ^ (dimension * level)) : ℕ) *
                  Real.exp (-((inside.card : ℝ) * error ^ 2) / 2)) := hfixed
          _ = coefficient * Real.exp (-localRate * (inside.card : ℝ)) *
              sampleLaw.real (finiteIIDMembershipPattern count inside shellSet) := by
            dsimp [coefficient, localRate]
            ring
    · rw [if_neg hinside]
      simp
      positivity
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ inside : Finset (Fin count),
          finiteIIDMembershipPattern count inside
            (euclideanDyadicCubeShell dimension shell) ∩
          (if inside.Nonempty then
            ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
              finiteIIDSampleOnFinsetToFin inside) ⁻¹'
              {selectedSample |
                error ≤ dyadicPartitionL1Deviation dimension
                  (euclideanDyadicCubeShellCompactLaw dimension shell law)
                  inside.card level selectedSample})
          else ∅)) =
        sampleLaw.real (⋃ inside : Finset (Fin count),
          finiteIIDMembershipPattern count inside shellSet ∩ tail inside) := by
      rfl
    _ ≤ coefficient * ProbabilityTheory.mgf
        (fun sample : Fin count → EuclideanSpace ℝ (Fin dimension) =>
          ∑ index, shellSet.indicator (fun _ => (1 : ℝ)) (sample index))
        sampleLaw (-localRate) := by
      exact measureReal_iUnion_finiteIIDMembershipPattern_inter_le_mul_mgf
        (law : Measure (EuclideanSpace ℝ (Fin dimension))) count shellSet
        (measurableSet_euclideanDyadicCubeShell dimension shell) tail htail_measurable
        coefficient localRate hlocalRate_nonneg hbound
    _ ≤ coefficient * Real.exp (-((count : ℝ) * shellMass *
        (1 - Real.exp (-localRate)))) := by
      exact mul_le_mul_of_nonneg_left
        (mgf_finiteIIDIndicatorSum_neg_le_exp_neg_mul
          (law : Measure (EuclideanSpace ℝ (Fin dimension))) count shellSet
          (measurableSet_euclideanDyadicCubeShell dimension shell)
          localRate hlocalRate_nonneg)
        (by dsimp [coefficient]; positivity)
    _ = (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) *
          (1 - Real.exp (-(error ^ 2 / 2))))) := by
      dsimp [coefficient, localRate, shellMass]

/--
The compact dyadic-partition tail of the actually selected nonempty shell
sample. The selected index set and its `Fin k` enumeration are formed from the
realized ambient iid sample itself.
-/
def finiteIIDRealizedCompactShellDyadicPartitionTail
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count level : ℕ) (error : ℝ) :
    Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
  {sample | ∃ _hselected : (empiricalSampleIndicesInSet sample
      (euclideanDyadicCubeShell dimension shell)).Nonempty,
    error ≤ dyadicPartitionL1Deviation dimension
      (euclideanDyadicCubeShellCompactLaw dimension shell law)
      (empiricalSampleIndicesInSet sample
        (euclideanDyadicCubeShell dimension shell)).card level
      (finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell)
        (finiteIIDSampleOnFinsetToFin
          (empiricalSampleIndicesInSet sample
            (euclideanDyadicCubeShell dimension shell)) sample))}

/--
The realized selected-shell partition tail is exactly the finite union over
fixed membership patterns.  This exposes a measurable certificate for the
otherwise data-dependent selected index set.
-/
theorem finiteIIDRealizedCompactShellDyadicPartitionTail_eq_iUnion_membershipPattern
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count level : ℕ) (error : ℝ) :
    finiteIIDRealizedCompactShellDyadicPartitionTail dimension shell law count level error =
      ⋃ inside : Finset (Fin count),
        finiteIIDMembershipPattern count inside (euclideanDyadicCubeShell dimension shell) ∩
          (if inside.Nonempty then
            ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
              finiteIIDSampleOnFinsetToFin inside) ⁻¹'
              {selectedSample |
                error ≤ dyadicPartitionL1Deviation dimension
                  (euclideanDyadicCubeShellCompactLaw dimension shell law)
                  inside.card level selectedSample})
          else ∅) := by
  classical
  ext sample
  constructor
  · intro htail
    rcases htail with ⟨hselected, hlarge⟩
    let inside := empiricalSampleIndicesInSet sample
      (euclideanDyadicCubeShell dimension shell)
    have hinsidenonempty : inside.Nonempty := by
      simpa [inside] using hselected
    refine Set.mem_iUnion.mpr ⟨inside, ?_⟩
    constructor
    · exact (mem_finiteIIDMembershipPattern_iff_empiricalSampleIndicesInSet_eq
        sample inside (euclideanDyadicCubeShell dimension shell)).mpr rfl
    · rw [if_pos hinsidenonempty]
      simpa [inside] using hlarge
  · intro htail
    rcases Set.mem_iUnion.mp htail with ⟨inside, hpattern, htail⟩
    have hindices : empiricalSampleIndicesInSet sample
        (euclideanDyadicCubeShell dimension shell) = inside :=
      (mem_finiteIIDMembershipPattern_iff_empiricalSampleIndicesInSet_eq
        sample inside (euclideanDyadicCubeShell dimension shell)).mp hpattern
    have hinsidenonempty : inside.Nonempty := by
      by_contra hinsideempty
      rw [if_neg hinsideempty] at htail
      simpa using htail
    subst inside
    refine ⟨hinsidenonempty, ?_⟩
    rwa [if_pos hinsidenonempty] at htail

/-- A realized selected-shell compact partition-tail event is measurable. -/
theorem measurableSet_finiteIIDRealizedCompactShellDyadicPartitionTail
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count level : ℕ) (error : ℝ) :
    MeasurableSet (finiteIIDRealizedCompactShellDyadicPartitionTail
      dimension shell law count level error) := by
  classical
  rw [finiteIIDRealizedCompactShellDyadicPartitionTail_eq_iUnion_membershipPattern]
  apply MeasurableSet.iUnion
  intro inside
  apply (measurableSet_finiteIIDMembershipPattern count inside
    (euclideanDyadicCubeShell dimension shell)
    (measurableSet_euclideanDyadicCubeShell dimension shell)).inter
  by_cases hinsidenonempty : inside.Nonempty
  · rw [if_pos hinsidenonempty]
    exact (measurableSet_dyadicPartitionL1Deviation_le dimension
      (euclideanDyadicCubeShellCompactLaw dimension shell law)
      inside.card level error).preimage
        ((measurable_finiteIIDSampleMap
          (euclideanDyadicCubeShellScaleExtension dimension shell)
          (measurable_euclideanDyadicCubeShellScaleExtension dimension shell)).comp
            (measurable_finiteIIDSampleOnFinsetToFin inside))
  · rw [if_neg hinsidenonempty]
    exact MeasurableSet.empty

/--
The realized selected-shell compact event inherits the MGF-weighted conditional
bound.  Unlike the older half-mass version, this is the direct source form for
an eventual shell-dependent threshold schedule.
-/
theorem measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_mgf
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDRealizedCompactShellDyadicPartitionTail
        dimension shell law count level error) ≤
      (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) *
          (1 - Real.exp (-(error ^ 2 / 2))))) := by
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  let shellSet := euclideanDyadicCubeShell dimension shell
  let tailUnion : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
    ⋃ inside : Finset (Fin count),
      finiteIIDMembershipPattern count inside shellSet ∩
        (if inside.Nonempty then
          ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
            finiteIIDSampleOnFinsetToFin inside) ⁻¹'
            {selectedSample |
              error ≤ dyadicPartitionL1Deviation dimension
                (euclideanDyadicCubeShellCompactLaw dimension shell law)
                inside.card level selectedSample})
        else ∅)
  have hsubset : finiteIIDRealizedCompactShellDyadicPartitionTail
      dimension shell law count level error ⊆ tailUnion := by
    intro sample hsample
    rcases hsample with ⟨hselected, htail⟩
    let inside := empiricalSampleIndicesInSet sample shellSet
    have hinside : inside.Nonempty := by
      rcases hselected with ⟨index, hindex⟩
      exact ⟨index, hindex⟩
    refine Set.mem_iUnion.2 ⟨inside, ?_⟩
    constructor
    · exact (mem_finiteIIDMembershipPattern_iff_empiricalSampleIndicesInSet_eq
        sample inside shellSet).mpr rfl
    · rw [if_pos hinside]
      simpa [inside, shellSet] using htail
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count level error) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          tailUnion := measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ _ := by
      dsimp [tailUnion, shellSet]
      exact measureReal_iUnion_finiteIIDNonemptyMembershipPattern_inter_compactShellDyadicPartitionTail_le_mgf
        dimension shell law count hnonzero level error herror

/--
Within the source gate `0 ≤ z ≤ 1`, the MGF exponent has the familiar
quadratic lower bound.  This is the explicit `z² / 4` form used in the
small-deviation part of Fournier--Guillin's shell schedule.
-/
theorem measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_mgf_quadratic
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error) (herror_le_one : error ≤ 1) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDRealizedCompactShellDyadicPartitionTail
        dimension shell law count level error) ≤
      (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) * error ^ 2) / 4) := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension shell)
  have hquadratic := sq_div_four_le_one_sub_exp_neg_sq_div_two
    error herror herror_le_one
  have hscale_nonneg : 0 ≤ (count : ℝ) * shellMass := by
    exact mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hscaled := mul_le_mul_of_nonneg_left hquadratic hscale_nonneg
  have hexponent : -((count : ℝ) * shellMass *
      (1 - Real.exp (-(error ^ 2 / 2)))) ≤
      -((count : ℝ) * shellMass * error ^ 2) / 4 := by
    nlinarith
  have htail :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (finiteIIDRealizedCompactShellDyadicPartitionTail
            dimension shell law count level error) ≤
        (2 ^ (2 ^ (dimension * level)) : ℕ) *
          Real.exp (-((count : ℝ) * shellMass * error ^ 2) / 4) := by
    calc
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (finiteIIDRealizedCompactShellDyadicPartitionTail
            dimension shell law count level error) ≤
          (2 ^ (2 ^ (dimension * level)) : ℕ) *
            Real.exp (-((count : ℝ) * shellMass *
              (1 - Real.exp (-(error ^ 2 / 2))))) := by
        dsimp [shellMass]
        exact measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_mgf
          dimension shell law count hnonzero level error herror
      _ ≤ (2 ^ (2 ^ (dimension * level)) : ℕ) *
            Real.exp (-((count : ℝ) * shellMass * error ^ 2) / 4) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)
  exact htail

/-- A dyadic cell-count prefactor is dominated by its exponential envelope. -/
theorem two_pow_nat_cast_le_exp_nat (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) ≤ Real.exp (n : ℝ) := by
  rw [Nat.cast_pow]
  calc
    (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt Real.exp_one_gt_two) n
    _ = Real.exp ((n : ℝ) * 1) := by rw [Real.exp_nat_mul]
    _ = Real.exp (n : ℝ) := by ring

/-- The geometric confidence allocation has enough dyadic cells at each level. -/
theorem level_succ_le_dyadic_cell_count
    (dimension level : ℕ) (hdimension : 0 < dimension) :
    level + 1 ≤ 2 ^ (dimension * level) := by
  have hbase : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [Nat.pow_succ]
        calc
          n + 1 + 1 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ n * 2 := by ring
  calc
    level + 1 ≤ 2 ^ level := hbase level
    _ ≤ 2 ^ (dimension * level) := by
      apply Nat.pow_le_pow_right (by omega : 0 < 2)
      exact Nat.le_mul_of_pos_left level hdimension

/-- An integer exponential tail is dominated by the matching half-power. -/
theorem exp_neg_nat_le_half_pow_nat (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  rw [Real.exp_neg]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  rw [inv_pow]
  apply (inv_le_inv₀ (a := Real.exp (n : ℝ)) (b := (2 : ℝ) ^ n)
    (Real.exp_pos _) (by positivity)).mpr
  simpa [Nat.cast_pow] using two_pow_nat_cast_le_exp_nat n

/--
The dyadic-cell prefactor is summable under the explicit conditional
quadratic scale allocation.  This is the levelwise confidence calculation
needed for the selected compact-shell law.
-/
theorem dyadic_cell_count_quadratic_tail_le_geometric
    (dimension level : ℕ) (hdimension : 0 < dimension) (confidence : ℝ) :
    (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-(2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence)) ≤
      Real.exp (-confidence) * (1 / 2 : ℝ) ^ (level + 1) := by
  have hpow := two_pow_nat_cast_le_exp_nat (2 ^ (dimension * level))
  calc
    (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-(2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence)) ≤
        Real.exp ((2 ^ (dimension * level) : ℕ) : ℝ) *
          Real.exp (-(2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence)) := by
      gcongr
    _ = Real.exp (-confidence - ((2 ^ (dimension * level) : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ = Real.exp (-confidence) *
        Real.exp (-((2 ^ (dimension * level) : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
    _ ≤ Real.exp (-confidence) * (1 / 2 : ℝ) ^ (2 ^ (dimension * level)) := by
      gcongr
      exact exp_neg_nat_le_half_pow_nat (2 ^ (dimension * level))
    _ ≤ Real.exp (-confidence) * (1 / 2 : ℝ) ^ (level + 1) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      exact level_succ_le_dyadic_cell_count dimension level hdimension

/--
For one positive source shell, any level error that realizes the explicit
conditional quadratic scale has geometric-confidence failure probability.
The small-error premise is the source gate needed to use the quadratic MGF
lower bound.
-/
theorem measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_geometricBudget
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (level : ℕ) (error confidence : ℝ)
    (hdimension : 0 < dimension) (herror : 0 ≤ error) (herror_le_one : error ≤ 1)
    (hscale : (count : ℝ) *
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) * error ^ 2 =
        4 * (2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence)) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDRealizedCompactShellDyadicPartitionTail
        dimension shell law count level error) ≤
      Real.exp (-confidence) * (1 / 2 : ℝ) ^ (level + 1) := by
  have htail := measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_mgf_quadratic
    dimension shell law count hnonzero level error herror herror_le_one
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count level error) ≤
        (2 ^ (2 ^ (dimension * level)) : ℕ) *
          Real.exp (-((count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) * error ^ 2) / 4) := htail
    _ = (2 ^ (2 ^ (dimension * level)) : ℕ) *
          Real.exp (-(2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence)) := by
      congr 1
      rw [hscale]
      ring
    _ ≤ Real.exp (-confidence) * (1 / 2 : ℝ) ^ (level + 1) :=
      dyadic_cell_count_quadratic_tail_le_geometric dimension level hdimension confidence

/--
The concrete selected-shell compact threshold at one dyadic level.  Its
effective sample size is the expected selected count `N * mu(B_n)`, as in the
conditional compact part of the source argument.
-/
def selectedShellDyadicGeometricConfidenceThreshold
    (dimension count level : ℕ) (shellMass confidence : ℝ) : ℝ :=
  Real.sqrt (4 * (2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence) /
    ((count : ℝ) * shellMass))

/--
The selected-shell threshold is exactly the real-effective-count compact
threshold at `N * μ(B)`.  This equality is the deterministic bridge between
the conditional MGF proof and the reusable compact multiscale estimates.
-/
theorem selectedShellDyadicGeometricConfidenceThreshold_eq_realEffectiveCount
    (dimension count level : ℕ) (shellMass confidence : ℝ) :
    selectedShellDyadicGeometricConfidenceThreshold dimension count level shellMass confidence =
      dyadicGeometricConfidenceThresholdReal dimension level
        ((count : ℝ) * shellMass) confidence := rfl

theorem selectedShellDyadicGeometricConfidenceThreshold_nonneg
    (dimension count level : ℕ) (shellMass confidence : ℝ) :
    0 ≤ selectedShellDyadicGeometricConfidenceThreshold
      dimension count level shellMass confidence :=
  Real.sqrt_nonneg _

/--
The selected-shell threshold inherits the compact cell-count/confidence
decomposition at its real expected selected count.
-/
theorem selectedShellDyadicGeometricConfidenceThreshold_le_twoTerm
    (dimension count level : ℕ) {shellMass confidence : ℝ}
    (hcount : 0 < count) (hshellMass : 0 < shellMass) (hconfidence : 0 ≤ confidence) :
    selectedShellDyadicGeometricConfidenceThreshold
      dimension count level shellMass confidence ≤
      2 * (Real.sqrt (2 * ((2 ^ (dimension * level) : ℕ) : ℝ)) +
        Real.sqrt confidence) / Real.sqrt ((count : ℝ) * shellMass) := by
  rw [selectedShellDyadicGeometricConfidenceThreshold_eq_realEffectiveCount]
  apply dyadicGeometricConfidenceThresholdReal_le_twoTerm
  · exact mul_pos (by exact_mod_cast hcount) hshellMass
  · exact hconfidence

/--
The finite-depth selected-shell compact budget has the same deterministic
multiscale bound at expected selected count `N μ(B)`.  Its probability bound
is supplied separately by the MGF averaging theorem and therefore remains
valid without conditioning on a fixed realized selected count.
-/
theorem dyadicMultiscaleSelectedShellGeometricConfidenceBound_le_twoTerm
    (dimension count depth : ℕ) {shellMass confidence : ℝ}
    (hcount : 0 < count) (hshellMass : 0 < shellMass) (hconfidence : 0 ≤ confidence) :
    dyadicMultiscaleThresholdBound dimension depth
      (fun level => selectedShellDyadicGeometricConfidenceThreshold
        dimension count level shellMass confidence) ≤
      2 * dyadicCubeRadius dimension depth +
        ∑ level ∈ Finset.range depth,
          dyadicCubeStepRadius dimension level *
            (2 * (Real.sqrt (2 * ((2 ^ (dimension * (level + 1)) : ℕ) : ℝ)) +
              Real.sqrt confidence) / Real.sqrt ((count : ℝ) * shellMass)) := by
  rw [show (fun level => selectedShellDyadicGeometricConfidenceThreshold
      dimension count level shellMass confidence) =
      (fun level => dyadicGeometricConfidenceThresholdReal dimension level
        ((count : ℝ) * shellMass) confidence) by
      funext level
      exact selectedShellDyadicGeometricConfidenceThreshold_eq_realEffectiveCount
        dimension count level shellMass confidence]
  apply dyadicMultiscaleGeometricConfidenceBoundReal_le_twoTerm
  · exact mul_pos (by exact_mod_cast hcount) hshellMass
  · exact hconfidence

/--
The selected-shell geometric threshold realizes its displayed conditional
quadratic scale whenever the shell has positive mass.
-/
theorem count_mul_shellMass_sq_selectedShellDyadicGeometricConfidenceThreshold
    (dimension count level : ℕ) {shellMass confidence : ℝ}
    (hcount : 0 < count) (hshellMass : 0 < shellMass) (hconfidence : 0 ≤ confidence) :
    (count : ℝ) * shellMass *
        selectedShellDyadicGeometricConfidenceThreshold
          dimension count level shellMass confidence ^ 2 =
      4 * (2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence) := by
  unfold selectedShellDyadicGeometricConfidenceThreshold
  have hden_pos : 0 < (count : ℝ) * shellMass := by
    exact mul_pos (by exact_mod_cast hcount) hshellMass
  have hinside_nonneg : 0 ≤
      4 * (2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence) /
        ((count : ℝ) * shellMass) := by
    positivity
  rw [Real.sq_sqrt hinside_nonneg]
  field_simp [hden_pos.ne']

/--
The source small-error gate for the concrete selected-shell threshold follows
from an explicit lower bound on its effective sample size.
-/
theorem selectedShellDyadicGeometricConfidenceThreshold_le_one
    (dimension count level : ℕ) {shellMass confidence : ℝ}
    (hcount : 0 < count) (hshellMass : 0 < shellMass) (hconfidence : 0 ≤ confidence)
    (hgate : 4 * (2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence) ≤
      (count : ℝ) * shellMass) :
    selectedShellDyadicGeometricConfidenceThreshold
      dimension count level shellMass confidence ≤ 1 := by
  unfold selectedShellDyadicGeometricConfidenceThreshold
  have hden_pos : 0 < (count : ℝ) * shellMass := by
    exact mul_pos (by exact_mod_cast hcount) hshellMass
  have hinside_nonneg : 0 ≤
      4 * (2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence) /
        ((count : ℝ) * shellMass) := by
    positivity
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
  rw [Real.sq_sqrt hinside_nonneg]
  apply (div_le_iff₀ hden_pos).2
  simpa using hgate

/--
The concrete selected-shell threshold gives the geometric level budget under
the displayed effective-count gate, without an auxiliary concentration
certificate.
-/
theorem measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_selectedShellDyadicGeometricBudget
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count level : ℕ) (confidence : ℝ)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (hdimension : 0 < dimension) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell))
    (hgate : 4 * (2 * ((2 ^ (dimension * level) : ℕ) : ℝ) + confidence) ≤
      (count : ℝ) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell))) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDRealizedCompactShellDyadicPartitionTail
        dimension shell law count level
          (selectedShellDyadicGeometricConfidenceThreshold dimension count level
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) confidence)) ≤
      Real.exp (-confidence) * (1 / 2 : ℝ) ^ (level + 1) := by
  apply measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_geometricBudget
    dimension shell law count hnonzero level
      (selectedShellDyadicGeometricConfidenceThreshold dimension count level
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell)) confidence)
      confidence hdimension
  · exact selectedShellDyadicGeometricConfidenceThreshold_nonneg _ _ _ _ _
  · exact selectedShellDyadicGeometricConfidenceThreshold_le_one
      dimension count level hcount hshellMass hconfidence hgate
  · exact count_mul_shellMass_sq_selectedShellDyadicGeometricConfidenceThreshold
      dimension count level hcount hshellMass hconfidence

/-- The finite geometric level allocation has total mass at most one. -/
theorem sum_range_half_pow_succ_le_one (depth : ℕ) :
    (∑ level ∈ Finset.range depth, (1 / 2 : ℝ) ^ (level + 1)) ≤ 1 := by
  have hformula : ∀ n : ℕ,
      (∑ level ∈ Finset.range n, (1 / 2 : ℝ) ^ (level + 1)) =
        1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [hformula]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) depth]

/-- The outer shell confidence allocation is geometric in the source shell index. -/
def selectedShellGeometricConfidence (confidence : ℝ) (shell : ℕ) : ℝ :=
  confidence + (shell + 1 : ℝ) * Real.log 2

/--
On a finite noncentral shell head, the geometric confidence allocation is
bounded by its terminal allocation.  The source shells are indexed as
`scale + 1`, so a `range cutoff` head reaches source shell `cutoff`.
-/
theorem selectedShellGeometricConfidence_succ_le_headConfidence
    (confidence : ℝ) (cutoff scale : ℕ) (hscale : scale ∈ Finset.range cutoff) :
    selectedShellGeometricConfidence confidence (scale + 1) ≤
      confidence + (cutoff + 1 : ℝ) * Real.log 2 := by
  have hindex : scale + 1 ≤ cutoff := by
    rw [Finset.mem_range] at hscale
    omega
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold selectedShellGeometricConfidence
  gcongr

/--
If the real-effective-count gate is inactive on a noncentral member of a
finite source-shell head, that shell has uniformly small source mass.  The
threshold uses the head's terminal geometric confidence allocation.
-/
theorem measureReal_euclideanDyadicCubeShell_succ_lt_inactiveHeadThreshold
    (dimension count cutoff scale : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hscale : scale ∈ Finset.range cutoff)
    (hinactive : ¬
      (16 * ((2 ^ dimension : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) ∧
        8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))))) :
    (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)) <
      (16 * ((2 ^ dimension : ℕ) : ℝ) +
        8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ) := by
  let shellMass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension (scale + 1))
  have hconfidenceAt : 0 ≤ selectedShellGeometricConfidence confidence (scale + 1) := by
    unfold selectedShellGeometricConfidence
    exact add_nonneg hconfidence
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  have hinactiveBound :=
    Math.effectiveCount_lt_cellBudget_add_confidenceBudget_of_not_geometricEffectiveDepth_gate
      dimension hconfidenceAt hinactive
  have hconfidenceHead :=
    selectedShellGeometricConfidence_succ_le_headConfidence confidence cutoff scale hscale
  have hcountReal : 0 < (count : ℝ) := by exact_mod_cast hcount
  change shellMass < _
  apply (lt_div_iff₀ hcountReal).2
  dsimp [shellMass] at hinactiveBound ⊢
  nlinarith

/--
The retained compact depth at a source shell.  It uses its real expected
selected count `N μ(B)` and becomes zero automatically when that count cannot
support the selected-shell small-error gate.
-/
def selectedShellGeometricEffectiveDepth
    (dimension count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (shell : ℕ) : ℕ :=
  Math.dyadicGeometricEffectiveDepth dimension
    ((count : ℝ) *
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)))
    (selectedShellGeometricConfidence confidence shell)

/--
Each shellwise selected depth is bounded by the depth available from the full
sample count.  This deliberately drops only the shell mass (which is at most
one), so it is valid uniformly over active and inactive shells and can supply
the single logarithmic coefficient in a finite head bound.
-/
theorem selectedShellGeometricEffectiveDepth_le_globalCountDepth
    (dimension count shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hdimension : 0 < dimension) :
    selectedShellGeometricEffectiveDepth dimension count law confidence shell ≤
      Math.dyadicEffectiveCountDepth dimension ((count : ℝ) / 16) := by
  unfold selectedShellGeometricEffectiveDepth Math.dyadicGeometricEffectiveDepth
  by_cases hactive : 16 * ((2 ^ dimension : ℕ) : ℝ) ≤
      (count : ℝ) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell)) ∧
        8 * selectedShellGeometricConfidence confidence shell ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell))
  · rw [if_pos hactive]
    apply Math.dyadicEffectiveCountDepth_mono dimension hdimension
    · have hpositive : 0 < (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) := by
        have hbase : 0 < 16 * ((2 ^ dimension : ℕ) : ℝ) := by positivity
        exact lt_of_lt_of_le hbase hactive.1
      positivity
    · have hmass_le_one :
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) ≤ 1 := by
          exact measureReal_le_one
      calc
        (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) / 16 ≤
            (count : ℝ) * 1 / 16 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmass_le_one (by positivity)) (by norm_num)
        _ = (count : ℝ) / 16 := by ring
  · rw [if_neg hactive]
    simp

/-- A failed effective-count gate selects the deterministic zero-depth branch. -/
theorem selectedShellGeometricEffectiveDepth_eq_zero_of_inactive
    (dimension count shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ)
    (hinactive : ¬
      (16 * ((2 ^ dimension : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) ∧
        8 * selectedShellGeometricConfidence confidence shell ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)))) :
    selectedShellGeometricEffectiveDepth dimension count law confidence shell = 0 := by
  unfold selectedShellGeometricEffectiveDepth
  change (if 16 * ((2 ^ dimension : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) ∧
        8 * selectedShellGeometricConfidence confidence shell ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) then
      Math.dyadicEffectiveCountDepth dimension
        (((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell))) / 16)
    else 0) = 0
  rw [if_neg hinactive]

/--
Every level retained by `selectedShellGeometricEffectiveDepth` satisfies the
literal effective-count gate needed by the MGF selected-shell confidence
union.  This holds uniformly over source-null shells as well, although their
events are subsequently discharged as null.
-/
theorem selectedShellGeometricEffectiveDepth_gate
    (dimension count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hdimension : 0 < dimension) (hconfidence : 0 ≤ confidence) :
    ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      ∀ level, level ∈ Finset.range
        (selectedShellGeometricEffectiveDepth dimension count law confidence shell) →
        4 * (2 * ((2 ^ (dimension * (level + 1)) : ℕ) : ℝ) +
          selectedShellGeometricConfidence confidence shell) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) := by
  intro shell _ level hlevel
  have hconfidenceAt : 0 ≤ selectedShellGeometricConfidence confidence shell := by
    unfold selectedShellGeometricConfidence
    exact add_nonneg hconfidence
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  exact Math.dyadicGeometricEffectiveDepth_gate dimension hdimension
    hconfidenceAt hlevel

/--
The source-shell schedule retaining the effective-count depth only through a
chosen finite head; all later shells use the deterministic zero-depth tail.
-/
def selectedShellGeometricEffectiveHeadDepth
    (dimension cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (shell : ℕ) : ℕ :=
  if shell ≤ cutoff then
    selectedShellGeometricEffectiveDepth dimension count law confidence shell
  else 0

/-- The noncentral `range cutoff` offsets lie in the retained finite head. -/
theorem selectedShellGeometricEffectiveHeadDepth_succ_eq
    (dimension cutoff count scale : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hscale : scale ∈ Finset.range cutoff) :
    selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence (scale + 1) =
      selectedShellGeometricEffectiveDepth dimension count law confidence (scale + 1) := by
  have hshell : scale + 1 ≤ cutoff := by
    rw [Finset.mem_range] at hscale
    omega
  simp [selectedShellGeometricEffectiveHeadDepth, hshell]

/--
The finite-head effective-depth schedule has the selected-shell gate at every
retained level and is identically zero in the deterministic tail.
-/
theorem selectedShellGeometricEffectiveHeadDepth_gate
    (dimension cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hdimension : 0 < dimension) (hconfidence : 0 ≤ confidence) :
    (∀ shell, cutoff < shell →
      selectedShellGeometricEffectiveHeadDepth
        dimension cutoff count law confidence shell = 0) ∧
    (∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      ∀ level, level ∈ Finset.range
        (selectedShellGeometricEffectiveHeadDepth
          dimension cutoff count law confidence shell) →
        4 * (2 * ((2 ^ (dimension * (level + 1)) : ℕ) : ℝ) +
          selectedShellGeometricConfidence confidence shell) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell))) := by
  constructor
  · intro shell hshell
    simp [selectedShellGeometricEffectiveHeadDepth, Nat.not_le.mpr hshell]
  · intro shell hnonzero level hlevel
    by_cases hhead : shell ≤ cutoff
    · simpa [selectedShellGeometricEffectiveHeadDepth, hhead] using
        (selectedShellGeometricEffectiveDepth_gate
          dimension count law confidence hdimension hconfidence shell hnonzero level
          (by simpa [selectedShellGeometricEffectiveHeadDepth, hhead] using hlevel))
    · simp [selectedShellGeometricEffectiveHeadDepth, hhead] at hlevel

theorem exp_neg_selectedShellGeometricConfidence
    (confidence : ℝ) (shell : ℕ) :
    Real.exp (-(selectedShellGeometricConfidence confidence shell)) =
      Real.exp (-confidence) * (1 / 2 : ℝ) ^ (shell + 1) := by
  have hhalf : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  unfold selectedShellGeometricConfidence
  calc
    Real.exp (-(confidence + (shell + 1 : ℝ) * Real.log 2)) =
        Real.exp (-confidence) * Real.exp (-((shell + 1 : ℝ) * Real.log 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ = Real.exp (-confidence) * (Real.exp (-Real.log 2) ^ (shell + 1)) := by
      congr 1
      rw [show -((shell + 1 : ℝ) * Real.log 2) =
          ((shell + 1 : ℕ) : ℝ) * (-Real.log 2) by push_cast; ring]
      rw [Real.exp_nat_mul]
    _ = Real.exp (-confidence) * (1 / 2 : ℝ) ^ (shell + 1) := by rw [hhalf]

/--
The finite-depth compact empirical-W₁ bad event for the actual nonempty
selected source-shell sample.  Its threshold is the deterministic dyadic
multiscale budget, so its complement is witnessed by the corresponding finite
family of partition-discrepancy inequalities.
-/
def finiteIIDRealizedCompactShellDyadicWassersteinTail
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count depth : ℕ) (threshold : ℕ → ℝ) :
    Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
  {sample | ∃ hselected : (empiricalSampleIndicesInSet sample
      (euclideanDyadicCubeShell dimension shell)).Nonempty,
    ENNReal.ofReal (dyadicMultiscaleThresholdBound dimension depth threshold) <
      empiricalWassersteinOne (euclideanDyadicCubeShellCompactLaw dimension shell law)
        (Finset.card_pos.mpr hselected)
        (finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell)
          (finiteIIDSampleOnFinsetToFin
            (empiricalSampleIndicesInSet sample
              (euclideanDyadicCubeShell dimension shell)) sample))}

/--
If the realized compact shell sample exceeds a finite-depth W₁ budget, one of
the finite dyadic partition discrepancies used in that budget exceeds its
level threshold.  This is the deterministic compact Proposition 10 bridge in
the source shell coordinates.
-/
theorem finiteIIDRealizedCompactShellDyadicWassersteinTail_subset_biUnion_partitionTail
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count depth : ℕ) (threshold : ℕ → ℝ) :
    finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count depth threshold ⊆
      ⋃ level ∈ Finset.range depth,
        finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count (level + 1) (threshold (level + 1)) := by
  intro sample htail
  rcases htail with ⟨hselected, hbad⟩
  let inside := empiricalSampleIndicesInSet sample
    (euclideanDyadicCubeShell dimension shell)
  have hinside : inside.Nonempty := by simpa [inside] using hselected
  by_contra hno
  have hgood : ∀ level, level ∈ Finset.range depth →
      dyadicPartitionL1Deviation dimension
        (euclideanDyadicCubeShellCompactLaw dimension shell law)
        inside.card (level + 1)
        (finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell)
          (finiteIIDSampleOnFinsetToFin inside sample)) ≤ threshold (level + 1) := by
    intro level hlevel
    apply le_of_not_ge
    intro hlarge
    have htailLevel : finiteIIDRealizedCompactShellDyadicPartitionTail
        dimension shell law count (level + 1) (threshold (level + 1)) sample := by
      refine ⟨hinside, ?_⟩
      exact hlarge
    apply hno
    apply Set.mem_iUnion.2
    refine ⟨level, ?_⟩
    apply Set.mem_iUnion.2
    exact ⟨hlevel, htailLevel⟩
  have hbound := empiricalWassersteinOne_le_dyadicMultiscaleThresholdBound_of_forall
    dimension (euclideanDyadicCubeShellCompactLaw dimension shell law) inside.card
    (Finset.card_pos.mpr hinside)
    (finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell)
      (finiteIIDSampleOnFinsetToFin inside sample)) depth threshold hgood
  exact (not_lt_of_ge hbound) (by simpa [finiteIIDRealizedCompactShellDyadicWassersteinTail,
    inside] using hbad)

/--
With no retained dyadic levels, the compact multiscale terminal-radius bound
holds deterministically.  Thus the corresponding realized compact-shell tail
is empty, a fact used for source shells handled by a coarse tail transport
bound rather than by conditional concentration.
-/
theorem finiteIIDRealizedCompactShellDyadicWassersteinTail_eq_empty_zeroDepth
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (threshold : ℕ → ℝ) :
    finiteIIDRealizedCompactShellDyadicWassersteinTail
      dimension shell law count 0 threshold = ∅ := by
  ext sample
  simp only [Set.mem_empty_iff_false, iff_false]
  intro htail
  rcases htail with ⟨hselected, hbad⟩
  let inside := empiricalSampleIndicesInSet sample
    (euclideanDyadicCubeShell dimension shell)
  have hinside : inside.Nonempty := by simpa [inside] using hselected
  have hgood : ∀ level, level ∈ Finset.range 0 →
      dyadicPartitionL1Deviation dimension
        (euclideanDyadicCubeShellCompactLaw dimension shell law) inside.card (level + 1)
        (finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell)
          (finiteIIDSampleOnFinsetToFin inside sample)) ≤ threshold (level + 1) := by
    intro level hlevel
    simp at hlevel
  have hbound := empiricalWassersteinOne_le_dyadicMultiscaleThresholdBound_of_forall
    dimension (euclideanDyadicCubeShellCompactLaw dimension shell law) inside.card
    (Finset.card_pos.mpr hinside)
    (finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell)
      (finiteIIDSampleOnFinsetToFin inside sample)) 0 threshold hgood
  exact (not_lt_of_ge hbound) (by simpa [finiteIIDRealizedCompactShellDyadicWassersteinTail,
    inside] using hbad)

/--
The fifth-order consequence of the source radial exponential moment makes the
unresolved source-shell transport tail summable.  The index starts at
`cutoff + 1`, matching the noncentral shell indexing in the Fournier--Guillin
allocation; the factor `2 ^ shell` is the scale-back cost of that compact
shell.  This is deterministic source-mass bookkeeping, independent of the
conditional compact concentration schedule.
-/
theorem measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_fifthOrderExponentialRadialTail
    (dimension cutoff offset : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) *
        euclideanDyadicCubeRadius (cutoff + offset + 1) ≤
      2 * fifthOrderExponentialRadialTailConstant law alpha gamma /
        (16 : ℝ) ^ (cutoff + offset) := by
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  let scale := cutoff + offset
  have hmass :=
    measureReal_euclideanDyadicCubeShell_succ_le_fifthOrderExponentialRadialTailConstant
      dimension scale law halpha hgamma hmoment
  have hradius_nonneg : 0 ≤ euclideanDyadicCubeRadius (scale + 1) :=
    (euclideanDyadicCubeRadius_pos _).le
  have hscaleDenom : (2 : ℝ) ^ (5 * scale) =
      (16 : ℝ) ^ scale * (2 : ℝ) ^ scale := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hscaleRadius : euclideanDyadicCubeRadius (scale + 1) =
      (2 : ℝ) ^ scale * 2 := by
    unfold euclideanDyadicCubeRadius
    rw [Nat.cast_pow, pow_succ]
    ring
  have hscaleBudget :
      (tailConstant / (2 : ℝ) ^ (5 * scale)) *
        euclideanDyadicCubeRadius (scale + 1) =
        2 * tailConstant / (16 : ℝ) ^ scale := by
    rw [hscaleDenom, hscaleRadius]
    field_simp
  change _ ≤ 2 * tailConstant / (16 : ℝ) ^ scale
  calc
    (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)) *
        euclideanDyadicCubeRadius (scale + 1) ≤
        (tailConstant / (2 : ℝ) ^ (5 * scale)) *
          euclideanDyadicCubeRadius (scale + 1) :=
      mul_le_mul_of_nonneg_right hmass hradius_nonneg
    _ = 2 * tailConstant / (16 : ℝ) ^ scale := hscaleBudget

/--
The fifth-order radial shell envelope also controls the radius times square
root of the source-shell mass.  This is the summable factor that occurs after
the critical and subcritical compact terms cancel one square root of the real
selected count.
-/
theorem measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
    (dimension scale : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    euclideanDyadicCubeRadius (scale + 1) *
        Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) ≤
      2 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) *
        (1 / 2 : ℝ) ^ scale := by
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension (scale + 1))
  have htailConstant_nonneg : 0 ≤ tailConstant :=
    (fifthOrderExponentialRadialTailConstant_pos law hgamma hmoment).le
  have hmass : shellMass ≤ tailConstant / (2 : ℝ) ^ (5 * scale) := by
    dsimp [shellMass, tailConstant]
    exact measureReal_euclideanDyadicCubeShell_succ_le_fifthOrderExponentialRadialTailConstant
      dimension scale law halpha hgamma hmoment
  have hdenom : (16 : ℝ) ^ scale ≤ (2 : ℝ) ^ (5 * scale) := by
    calc
      (16 : ℝ) ^ scale = (2 : ℝ) ^ (4 * scale) := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
      _ ≤ (2 : ℝ) ^ (5 * scale) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
  have hmass16 : shellMass ≤ tailConstant / (16 : ℝ) ^ scale :=
    hmass.trans (div_le_div_of_nonneg_left htailConstant_nonneg (by positivity) hdenom)
  have hsqrtMass : Real.sqrt shellMass ≤ Real.sqrt tailConstant / (4 : ℝ) ^ scale := by
    calc
      Real.sqrt shellMass ≤ Real.sqrt (tailConstant / (16 : ℝ) ^ scale) :=
        Real.sqrt_le_sqrt hmass16
      _ = Real.sqrt tailConstant / (4 : ℝ) ^ scale := by
        rw [Real.sqrt_div htailConstant_nonneg]
        have hfourSq : (16 : ℝ) ^ scale = ((4 : ℝ) ^ scale) ^ 2 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul,
            Nat.mul_comm 2 scale, pow_mul]
        rw [hfourSq, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hradius : euclideanDyadicCubeRadius (scale + 1) =
      2 * (2 : ℝ) ^ scale := by
    unfold euclideanDyadicCubeRadius
    rw [Nat.cast_pow, pow_succ]
    ring
  calc
    euclideanDyadicCubeRadius (scale + 1) * Real.sqrt shellMass ≤
        euclideanDyadicCubeRadius (scale + 1) *
          (Real.sqrt tailConstant / (4 : ℝ) ^ scale) :=
      mul_le_mul_of_nonneg_left hsqrtMass (euclideanDyadicCubeRadius_pos _).le
    _ = 2 * Real.sqrt tailConstant * (1 / 2 : ℝ) ^ scale := by
      rw [hradius]
      have hfour : (4 : ℝ) ^ scale = ((2 : ℝ) ^ scale) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          Nat.mul_comm 2 scale, pow_mul]
      rw [hfour, one_div_pow]
      field_simp
    _ = 2 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) *
        (1 / 2 : ℝ) ^ scale := by rfl

/--
The fractional source-mass power in every dimension at least two is no larger
than the square-root mass factor.  Consequently the same fifth-order radial
envelope controls the supercritical source-shell scale.
-/
theorem measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_rpow_one_sub_inv_le_fifthOrderExponentialRadialTail
    (dimension scale : ℕ) (hdimension : 2 ≤ dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    euclideanDyadicCubeRadius (scale + 1) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) ^
            (1 - (dimension : ℝ)⁻¹) ≤
      2 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) *
        (1 / 2 : ℝ) ^ scale := by
  let shellMass := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension (scale + 1))
  have hshellMass_nonneg : 0 ≤ shellMass := MeasureTheory.measureReal_nonneg
  have hshellMass_le_one : shellMass ≤ 1 := by
    dsimp [shellMass]
    exact measureReal_le_one
  calc
    euclideanDyadicCubeRadius (scale + 1) *
        shellMass ^ (1 - (dimension : ℝ)⁻¹) ≤
        euclideanDyadicCubeRadius (scale + 1) * Real.sqrt shellMass :=
      mul_le_mul_of_nonneg_left
        (Math.rpow_one_sub_inv_nat_le_sqrt dimension hdimension
          hshellMass_nonneg hshellMass_le_one)
        (euclideanDyadicCubeRadius_pos _).le
    _ ≤ 2 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) *
        (1 / 2 : ℝ) ^ scale := by
      dsimp [shellMass]
      exact measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
        dimension scale law halpha hgamma hmoment

/--
The radius--square-root-mass source-shell factors are summable with an
explicit radial-moment constant.  This is the finite-energy shell estimate
used by the `N^(-1/2)` compact contributions.
-/
theorem tsum_measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑' scale : ℕ,
      euclideanDyadicCubeRadius (scale + 1) *
        Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) ) ≤
      4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  let sourceTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)))
  let geometricTerm : ℕ → ℝ := fun scale =>
    2 * Real.sqrt tailConstant * (1 / 2 : ℝ) ^ scale
  have hsource_nonneg : ∀ scale, 0 ≤ sourceTerm scale := by
    intro scale
    dsimp [sourceTerm]
    exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le (Real.sqrt_nonneg _)
  have hsource_le : ∀ scale, sourceTerm scale ≤ geometricTerm scale := by
    intro scale
    dsimp [sourceTerm, geometricTerm, tailConstant]
    exact measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
      dimension scale law halpha hgamma hmoment
  have hgeometric_summable : Summable geometricTerm := by
    dsimp [geometricTerm]
    exact summable_geometric_two.mul_left _
  have hsource_summable : Summable sourceTerm :=
    Summable.of_nonneg_of_le hsource_nonneg hsource_le hgeometric_summable
  have hsum := Summable.tsum_le_tsum hsource_le hsource_summable hgeometric_summable
  have hgeometric_tsum : (∑' scale : ℕ, geometricTerm scale) =
      4 * Real.sqrt tailConstant := by
    dsimp [geometricTerm]
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  change (∑' scale : ℕ, sourceTerm scale) ≤ 4 * Real.sqrt tailConstant
  exact hsum.trans_eq hgeometric_tsum

/--
Every finite noncentral head has the same square-root radial bound as the
full shell sequence.  This finite form is used directly by source-head
transport estimates without first extending the head to an `ENNReal` sum.
-/
theorem sum_range_measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ Finset.range cutoff,
      euclideanDyadicCubeRadius (scale + 1) *
        Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) ) ≤
      4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  calc
    (∑ scale ∈ Finset.range cutoff,
      euclideanDyadicCubeRadius (scale + 1) *
        Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1)))) ≤
        ∑ scale ∈ Finset.range cutoff,
          2 * Real.sqrt tailConstant * (1 / 2 : ℝ) ^ scale := by
          apply Finset.sum_le_sum
          intro scale hscale
          dsimp [tailConstant]
          exact measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
            dimension scale law halpha hgamma hmoment
    _ = (2 * Real.sqrt tailConstant) *
        ∑ scale ∈ Finset.range cutoff, (1 / 2 : ℝ) ^ scale := by
          rw [Finset.mul_sum]
    _ ≤ (2 * Real.sqrt tailConstant) * 2 := by
          apply mul_le_mul_of_nonneg_left (sum_geometric_two_le cutoff)
          positivity
    _ = 4 * Real.sqrt tailConstant := by ring
    _ = 4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) := by rfl

/--
The finite noncentral dyadic radii have their exact geometric sum.  This
separately controls the inverse-count terminal contribution of an active
one-dimensional shell head.
-/
theorem sum_range_euclideanDyadicCubeRadius_succ
    (cutoff : ℕ) :
    (∑ scale ∈ Finset.range cutoff, euclideanDyadicCubeRadius (scale + 1)) =
      2 * ((2 : ℝ) ^ cutoff - 1) := by
  induction cutoff with
  | zero => norm_num
  | succ cutoff ih =>
      rw [Finset.sum_range_succ, ih]
      have hlast : euclideanDyadicCubeRadius (cutoff + 1) =
          2 * (2 : ℝ) ^ cutoff := by
        unfold euclideanDyadicCubeRadius
        rw [Nat.cast_pow, pow_succ]
        ring
      rw [hlast, pow_succ]
      ring

/--
The finite noncentral sum of the active one-dimensional local-rate envelope.
The terminal inverse-count part uses the exact dyadic-radius sum, while the
fluctuation part uses the radial square-root source-mass estimate.
-/
theorem sum_subset_dimensionOne_activeRate_le_fifthOrderExponentialRadialTail
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    (offsets : Finset ℕ) (hoffsets : offsets ⊆ Finset.range cutoff)
    {alpha gamma confidence : ℝ} (hcount : 0 < count)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ offsets,
      euclideanDyadicCubeRadius (scale + 1) *
        (128 / (count : ℝ) +
          (2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
            Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 (scale + 1))) / Real.sqrt count)) ≤
      (128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
        ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by
  let terminal : ℝ := 128 / (count : ℝ)
  let coefficient : ℝ :=
    2 * (1 / (1 - 1 / Real.sqrt 2)) +
      2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)
  let radiusTerm : ℕ → ℝ := fun scale => euclideanDyadicCubeRadius (scale + 1)
  let rootTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
        (euclideanDyadicCubeShell 1 (scale + 1)))
  have hterminal_nonneg : 0 ≤ terminal := by
    dsimp [terminal]
    positivity
  have hsqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
    apply (div_lt_iff₀ hsqrt_two_pos).2
    simpa using Real.one_lt_sqrt_two
  have hden_pos : 0 < 1 - 1 / Real.sqrt 2 := by linarith
  have hcoefficient_nonneg : 0 ≤ coefficient := by
    dsimp [coefficient]
    exact add_nonneg
      (mul_nonneg (by norm_num) (one_div_nonneg.mpr hden_pos.le))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hsqrt_count_pos : 0 < Real.sqrt (count : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hcount)
  have hcoefficient_div_nonneg : 0 ≤ coefficient / Real.sqrt count :=
    div_nonneg hcoefficient_nonneg hsqrt_count_pos.le
  have hradius_nonneg : ∀ scale, 0 ≤ radiusTerm scale := by
    intro scale
    dsimp [radiusTerm]
    exact (euclideanDyadicCubeRadius_pos _).le
  have hroot_nonneg : ∀ scale, 0 ≤ rootTerm scale := by
    intro scale
    dsimp [rootTerm]
    exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le (Real.sqrt_nonneg _)
  have hradius_subset : (∑ scale ∈ offsets, radiusTerm scale) ≤
      ∑ scale ∈ Finset.range cutoff, radiusTerm scale := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hoffsets
    intro scale _ _
    exact hradius_nonneg scale
  have hroot_subset : (∑ scale ∈ offsets, rootTerm scale) ≤
      ∑ scale ∈ Finset.range cutoff, rootTerm scale := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hoffsets
    intro scale _ _
    exact hroot_nonneg scale
  have hradius_sum : (∑ scale ∈ Finset.range cutoff, radiusTerm scale) =
      2 * ((2 : ℝ) ^ cutoff - 1) := by
    dsimp [radiusTerm]
    exact sum_range_euclideanDyadicCubeRadius_succ cutoff
  have hroot_sum : (∑ scale ∈ Finset.range cutoff, rootTerm scale) ≤
      4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
    dsimp [rootTerm]
    exact sum_range_measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
      1 cutoff law halpha hgamma hmoment
  change (∑ scale ∈ offsets,
      radiusTerm scale *
        (terminal + coefficient *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
            (euclideanDyadicCubeShell 1 (scale + 1))) / Real.sqrt count)) ≤ _
  calc
    (∑ scale ∈ offsets,
      radiusTerm scale *
        (terminal + coefficient *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
            (euclideanDyadicCubeShell 1 (scale + 1))) / Real.sqrt count)) =
        ∑ scale ∈ offsets,
          (terminal * radiusTerm scale +
            (coefficient / Real.sqrt count) * rootTerm scale) := by
      apply Finset.sum_congr rfl
      intro scale hscale
      dsimp [rootTerm]
      ring
    _ = (∑ scale ∈ offsets, terminal * radiusTerm scale) +
          ∑ scale ∈ offsets, (coefficient / Real.sqrt count) * rootTerm scale := by
      rw [Finset.sum_add_distrib]
    _ =
        terminal * (∑ scale ∈ offsets, radiusTerm scale) +
          (coefficient / Real.sqrt count) * (∑ scale ∈ offsets, rootTerm scale) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ terminal * (2 * ((2 : ℝ) ^ cutoff - 1)) +
          (coefficient / Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left hradius_subset hterminal_nonneg).trans_eq
          (by rw [hradius_sum])
      · exact (mul_le_mul_of_nonneg_left hroot_subset hcoefficient_div_nonneg).trans
          (mul_le_mul_of_nonneg_left hroot_sum hcoefficient_div_nonneg)
    _ = (128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
        ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by rfl

/--
A finite noncentral head whose source-shell masses are all below one common
threshold has a small-mass transport cost proportional to the threshold's
square root.  This is the inactive-cell branch of the effective-depth
schedule.
-/
theorem sum_range_measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_sqrt_threshold_mul_fifthOrderExponentialRadialTail
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma threshold : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hmass : ∀ scale, scale ∈ Finset.range cutoff →
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)) ≤ threshold) :
    (∑ scale ∈ Finset.range cutoff,
      euclideanDyadicCubeRadius (scale + 1) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) ≤
      Real.sqrt threshold *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by
  let sourceTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))
  let sqrtTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)))
  have hterm : ∀ scale, scale ∈ Finset.range cutoff →
      sourceTerm scale ≤ Real.sqrt threshold * sqrtTerm scale := by
    intro scale hscale
    have hmass_nonneg : 0 ≤ (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)) := MeasureTheory.measureReal_nonneg
    have hsmall := Math.le_sqrt_mul_sqrt_of_nonneg_of_le hmass_nonneg (hmass scale hscale)
    dsimp [sourceTerm, sqrtTerm]
    calc
      euclideanDyadicCubeRadius (scale + 1) *
          (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1)) ≤
          euclideanDyadicCubeRadius (scale + 1) *
            (Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) * Real.sqrt threshold) :=
        mul_le_mul_of_nonneg_left hsmall (euclideanDyadicCubeRadius_pos _).le
      _ = Real.sqrt threshold *
          (euclideanDyadicCubeRadius (scale + 1) *
            Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1)))) := by ring
  change (∑ scale ∈ Finset.range cutoff, sourceTerm scale) ≤ _
  calc
    (∑ scale ∈ Finset.range cutoff, sourceTerm scale) ≤
        ∑ scale ∈ Finset.range cutoff, Real.sqrt threshold * sqrtTerm scale := by
          apply Finset.sum_le_sum
          intro scale hscale
          exact hterm scale hscale
    _ = Real.sqrt threshold *
        ∑ scale ∈ Finset.range cutoff, sqrtTerm scale := by
          rw [Finset.mul_sum]
    _ ≤ Real.sqrt threshold *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by
          apply mul_le_mul_of_nonneg_left
            (sum_range_measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
              dimension cutoff law halpha hgamma hmoment)
          exact Real.sqrt_nonneg _

/--
A selected subset of a finite noncentral head obeys the same small-mass
radial estimate.  Unlike the full-head version, only the selected offsets
need satisfy the common mass threshold; this is the form used after splitting
the effective-depth schedule into active and inactive source shells.
-/
theorem sum_subset_measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_sqrt_threshold_mul_fifthOrderExponentialRadialTail
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (offsets : Finset ℕ) (hoffsets : offsets ⊆ Finset.range cutoff)
    {alpha gamma threshold : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hmass : ∀ scale, scale ∈ offsets →
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)) ≤ threshold) :
    (∑ scale ∈ offsets,
      euclideanDyadicCubeRadius (scale + 1) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) ≤
      Real.sqrt threshold *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by
  let sourceTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))
  let sqrtTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)))
  have hterm : ∀ scale, scale ∈ offsets →
      sourceTerm scale ≤ Real.sqrt threshold * sqrtTerm scale := by
    intro scale hscale
    have hmass_nonneg : 0 ≤ (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)) := MeasureTheory.measureReal_nonneg
    have hsmall := Math.le_sqrt_mul_sqrt_of_nonneg_of_le hmass_nonneg (hmass scale hscale)
    dsimp [sourceTerm, sqrtTerm]
    calc
      euclideanDyadicCubeRadius (scale + 1) *
          (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1)) ≤
          euclideanDyadicCubeRadius (scale + 1) *
            (Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) * Real.sqrt threshold) :=
        mul_le_mul_of_nonneg_left hsmall (euclideanDyadicCubeRadius_pos _).le
      _ = Real.sqrt threshold *
          (euclideanDyadicCubeRadius (scale + 1) *
            Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1)))) := by ring
  change (∑ scale ∈ offsets, sourceTerm scale) ≤ _
  calc
    (∑ scale ∈ offsets, sourceTerm scale) ≤
        ∑ scale ∈ offsets, Real.sqrt threshold * sqrtTerm scale := by
          apply Finset.sum_le_sum
          intro scale hscale
          exact hterm scale hscale
    _ = Real.sqrt threshold * ∑ scale ∈ offsets, sqrtTerm scale := by
          rw [Finset.mul_sum]
    _ ≤ Real.sqrt threshold * ∑ scale ∈ Finset.range cutoff, sqrtTerm scale := by
          apply mul_le_mul_of_nonneg_left
          · apply Finset.sum_le_sum_of_subset_of_nonneg hoffsets
            intro scale _ _
            dsimp [sqrtTerm]
            exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le (Real.sqrt_nonneg _)
          · exact Real.sqrt_nonneg _
    _ ≤ Real.sqrt threshold *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by
          apply mul_le_mul_of_nonneg_left
            (sum_range_measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
              dimension cutoff law halpha hgamma hmoment)
          exact Real.sqrt_nonneg _

/--
The finite noncentral supercritical source head is controlled by the same
square-root radial constant; its fractional mass factor is absorbed locally.
-/
theorem sum_range_measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_rpow_one_sub_inv_le_fifthOrderExponentialRadialTail
    (dimension cutoff : ℕ) (hdimension : 2 ≤ dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ Finset.range cutoff,
      euclideanDyadicCubeRadius (scale + 1) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) ^
            (1 - (dimension : ℝ)⁻¹)) ≤
      4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  calc
    (∑ scale ∈ Finset.range cutoff,
      euclideanDyadicCubeRadius (scale + 1) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) ^
            (1 - (dimension : ℝ)⁻¹)) ≤
        ∑ scale ∈ Finset.range cutoff,
          2 * Real.sqrt tailConstant * (1 / 2 : ℝ) ^ scale := by
          apply Finset.sum_le_sum
          intro scale hscale
          dsimp [tailConstant]
          exact measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_rpow_one_sub_inv_le_fifthOrderExponentialRadialTail
            dimension scale hdimension law halpha hgamma hmoment
    _ = (2 * Real.sqrt tailConstant) *
        ∑ scale ∈ Finset.range cutoff, (1 / 2 : ℝ) ^ scale := by
          rw [Finset.mul_sum]
    _ ≤ (2 * Real.sqrt tailConstant) * 2 := by
          apply mul_le_mul_of_nonneg_left (sum_geometric_two_le cutoff)
          positivity
    _ = 4 * Real.sqrt tailConstant := by ring
    _ = 4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) := by rfl

/--
The finite active supercritical source-head rate is summable at its exact
fractional-power and confidence scales.  Both radial factors are bounded by
the same fifth-order exponential-moment envelope.
-/
theorem sum_subset_dimensionGreaterTwo_activeRate_le_fifthOrderExponentialRadialTail
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (offsets : Finset ℕ) (hoffsets : offsets ⊆ Finset.range cutoff)
    {alpha gamma confidence : ℝ} (hcount : 0 < count)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ offsets,
      euclideanDyadicCubeRadius (scale + 1) *
        ((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1)) ^ (1 - (dimension : ℝ)⁻¹) /
              (count : ℝ) ^ ((dimension : ℝ)⁻¹))) +
          (2 * Real.sqrt dimension *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
            Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) / Real.sqrt count)) ≤
      (((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
          (2 * Real.sqrt dimension *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  let mainCoefficient : ℝ :=
    (2 * Real.sqrt dimension + Real.sqrt dimension * Real.sqrt 2 /
      (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
      (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
      (count : ℝ) ^ ((dimension : ℝ)⁻¹)
  let confidenceCoefficient : ℝ :=
    (2 * Real.sqrt dimension *
      Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count
  let fractionalTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))) ^ (1 - (dimension : ℝ)⁻¹)
  let rootTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)))
  have hratio : 1 < Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simp only [one_mul]
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr
    have hpow : 2 ^ 2 < 2 ^ dimension :=
      Nat.pow_lt_pow_right (by norm_num) hdimension
    norm_num at hpow ⊢
    exact_mod_cast hpow
  have hmain_nonneg : 0 ≤ mainCoefficient := by
    dsimp [mainCoefficient]
    have hden : 0 ≤ Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1 := by linarith
    positivity
  have hconfidence_nonneg : 0 ≤ confidenceCoefficient := by
    dsimp [confidenceCoefficient]
    positivity
  have hfractional_nonneg : ∀ scale, 0 ≤ fractionalTerm scale := by
    intro scale
    dsimp [fractionalTerm]
    exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le (Real.rpow_nonneg
      MeasureTheory.measureReal_nonneg _)
  have hroot_nonneg : ∀ scale, 0 ≤ rootTerm scale := by
    intro scale
    dsimp [rootTerm]
    exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le (Real.sqrt_nonneg _)
  have hfractional_subset : (∑ scale ∈ offsets, fractionalTerm scale) ≤
      ∑ scale ∈ Finset.range cutoff, fractionalTerm scale := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hoffsets
    intro scale _ _
    exact hfractional_nonneg scale
  have hroot_subset : (∑ scale ∈ offsets, rootTerm scale) ≤
      ∑ scale ∈ Finset.range cutoff, rootTerm scale := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hoffsets
    intro scale _ _
    exact hroot_nonneg scale
  have hfractional_sum : (∑ scale ∈ Finset.range cutoff, fractionalTerm scale) ≤
      4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
    dsimp [fractionalTerm]
    exact sum_range_measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_rpow_one_sub_inv_le_fifthOrderExponentialRadialTail
      dimension cutoff (by omega) law halpha hgamma hmoment
  have hroot_sum : (∑ scale ∈ Finset.range cutoff, rootTerm scale) ≤
      4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
    dsimp [rootTerm]
    exact sum_range_measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
      dimension cutoff law halpha hgamma hmoment
  suffices htarget : (∑ scale ∈ offsets,
      (mainCoefficient * fractionalTerm scale + confidenceCoefficient * rootTerm scale)) ≤
      (mainCoefficient + confidenceCoefficient) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) by
    convert htarget using 1
    · apply Finset.sum_congr rfl
      intro scale _
      dsimp [mainCoefficient, confidenceCoefficient, fractionalTerm, rootTerm]
      ring
  calc
    (∑ scale ∈ offsets,
        (mainCoefficient * fractionalTerm scale + confidenceCoefficient * rootTerm scale)) =
        mainCoefficient * (∑ scale ∈ offsets, fractionalTerm scale) +
          confidenceCoefficient * (∑ scale ∈ offsets, rootTerm scale) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ mainCoefficient *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) +
        confidenceCoefficient *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left hfractional_subset hmain_nonneg).trans
          (mul_le_mul_of_nonneg_left hfractional_sum hmain_nonneg)
      · exact (mul_le_mul_of_nonneg_left hroot_subset hconfidence_nonneg).trans
          (mul_le_mul_of_nonneg_left hroot_sum hconfidence_nonneg)
    _ = (mainCoefficient + confidenceCoefficient) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by ring

/--
The source-mass times scale-back-radius tail is summable under the fifth-order
radial-moment envelope.  This is the analytic fact needed before moving the
tail budget into `ENNReal` transport bookkeeping.
-/
theorem summable_measureReal_euclideanDyadicCubeShell_succ_mul_radius
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    Summable (fun offset : ℕ =>
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) *
        euclideanDyadicCubeRadius (cutoff + offset + 1)) := by
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  let sourceTerm : ℕ → ℝ := fun offset =>
    (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) *
      euclideanDyadicCubeRadius (cutoff + offset + 1)
  let geometricTerm : ℕ → ℝ := fun offset =>
    (2 * tailConstant / (16 : ℝ) ^ cutoff) * (1 / 16 : ℝ) ^ offset
  have hgeometric_summable : Summable geometricTerm := by
    dsimp [geometricTerm]
    exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 16 : ℝ)‖ < 1)).mul_left _
  have hsource_nonneg : ∀ offset, 0 ≤ sourceTerm offset := by
    intro offset
    dsimp [sourceTerm]
    exact mul_nonneg MeasureTheory.measureReal_nonneg (euclideanDyadicCubeRadius_pos _).le
  apply Summable.of_nonneg_of_le hsource_nonneg _ hgeometric_summable
  intro offset
  let scale := cutoff + offset
  have hshiftBudget : 2 * tailConstant / (16 : ℝ) ^ scale =
      (2 * tailConstant / (16 : ℝ) ^ cutoff) * (1 / 16 : ℝ) ^ offset := by
    dsimp [scale]
    rw [pow_add, div_pow]
    simp only [one_pow]
    field_simp
  change sourceTerm offset ≤ geometricTerm offset
  calc
    sourceTerm offset ≤ 2 * tailConstant / (16 : ℝ) ^ scale := by
      dsimp [sourceTerm, scale]
      exact measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_fifthOrderExponentialRadialTail
        dimension cutoff offset law halpha hgamma hmoment
    _ = geometricTerm offset := hshiftBudget

/--
The fifth-order consequence of the source radial exponential moment makes the
unresolved source-shell transport tail summable.  The index starts at
`cutoff + 1`, matching the noncentral shell indexing in the Fournier--Guillin
allocation; the factor `2 ^ shell` is the scale-back cost of that compact
shell.  This is deterministic source-mass bookkeeping, independent of the
conditional compact concentration schedule.
-/
theorem tsum_measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_fifthOrderExponentialRadialTail
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑' offset : ℕ,
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) *
        euclideanDyadicCubeRadius (cutoff + offset + 1)) ≤
      (32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
        (16 : ℝ) ^ cutoff := by
  let tailConstant := fifthOrderExponentialRadialTailConstant law alpha gamma
  let sourceTerm : ℕ → ℝ := fun offset =>
    (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) *
      euclideanDyadicCubeRadius (cutoff + offset + 1)
  let geometricTerm : ℕ → ℝ := fun offset =>
    (2 * tailConstant / (16 : ℝ) ^ cutoff) * (1 / 16 : ℝ) ^ offset
  have htailConstant_nonneg : 0 ≤ tailConstant :=
    (fifthOrderExponentialRadialTailConstant_pos law hgamma hmoment).le
  have hgeometric_nonneg : ∀ offset, 0 ≤ geometricTerm offset := by
    intro offset
    dsimp [geometricTerm]
    positivity
  have hgeometric_summable : Summable geometricTerm := by
    dsimp [geometricTerm]
    exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 16 : ℝ)‖ < 1)).mul_left _
  have hsource_le : ∀ offset, sourceTerm offset ≤ geometricTerm offset := by
    intro offset
    let scale := cutoff + offset
    have hshiftBudget : 2 * tailConstant / (16 : ℝ) ^ scale =
        (2 * tailConstant / (16 : ℝ) ^ cutoff) * (1 / 16 : ℝ) ^ offset := by
      dsimp [scale]
      rw [pow_add, div_pow]
      simp only [one_pow]
      field_simp
    change sourceTerm offset ≤ geometricTerm offset
    calc
      sourceTerm offset ≤ 2 * tailConstant / (16 : ℝ) ^ scale := by
        dsimp [sourceTerm, scale]
        exact measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_fifthOrderExponentialRadialTail
          dimension cutoff offset law halpha hgamma hmoment
      _ = geometricTerm offset := hshiftBudget
  have hsource_nonneg : ∀ offset, 0 ≤ sourceTerm offset := by
    intro offset
    dsimp [sourceTerm]
    exact mul_nonneg MeasureTheory.measureReal_nonneg (euclideanDyadicCubeRadius_pos _).le
  have hsource_summable : Summable sourceTerm :=
    Summable.of_nonneg_of_le hsource_nonneg hsource_le hgeometric_summable
  have htsum_le : (∑' offset, sourceTerm offset) ≤ ∑' offset, geometricTerm offset :=
    Summable.tsum_le_tsum hsource_le hsource_summable hgeometric_summable
  have htsum_geometric : (∑' offset, geometricTerm offset) =
      (32 / 15 : ℝ) * tailConstant / (16 : ℝ) ^ cutoff := by
    dsimp [geometricTerm]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one]
    · field_simp
      ring
    · norm_num
  change (∑' offset, sourceTerm offset) ≤
    (32 / 15 : ℝ) * tailConstant / (16 : ℝ) ^ cutoff
  exact htsum_le.trans_eq htsum_geometric

/-- For a fixed tail envelope, the deterministic radial contribution to the
empirical-`W₁` shell bound vanishes as the common radial cutoff grows. -/
theorem tendsto_pOneFournierGuillinRadialTailBudget_nhds_zero
    (dimension : ℕ) (tailConstant : ℝ) :
    Filter.Tendsto
      (fun cutoff : ℕ =>
        (2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * tailConstant / (16 : ℝ) ^ cutoff))
      Filter.atTop (nhds 0) := by
  have htail := AppliedModelingLib.Math.tendsto_const_div_pow_nat_nhds_zero
    (constant := (32 / 15 : ℝ) * tailConstant) (base := 16) (by norm_num : (1 : ℝ) < 16)
  convert htail.const_mul (2 * Real.sqrt dimension) using 1; ring

/-- A positive deterministic W₁ tolerance admits a radial cutoff whose
tail-budget contribution is strictly below it. -/
theorem exists_pOneFournierGuillinRadialTailBudget_lt_of_pos
    (dimension : ℕ) (tailConstant : ℝ) {tolerance : ℝ} (htolerance : 0 < tolerance) :
    ∃ cutoff : ℕ,
      (2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * tailConstant / (16 : ℝ) ^ cutoff) < tolerance := by
  have hsmall : ∀ᶠ cutoff : ℕ in Filter.atTop,
      (2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * tailConstant / (16 : ℝ) ^ cutoff) < tolerance :=
    (tendsto_pOneFournierGuillinRadialTailBudget_nhds_zero dimension tailConstant).eventually
      (eventually_lt_nhds htolerance)
  exact hsmall.exists

/--
`ENNReal` form of the deterministic source-shell transport tail.  It is the
form consumed by the shell coupling bound, whose compact contributions are
extended nonnegative reals.
-/
theorem tsum_ofReal_measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_fifthOrderExponentialRadialTail
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑' offset : ℕ,
      ENNReal.ofReal
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) *
          euclideanDyadicCubeRadius (cutoff + offset + 1))) ≤
      ENNReal.ofReal
        ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
          (16 : ℝ) ^ cutoff) := by
  let sourceTerm : ℕ → ℝ := fun offset =>
    (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) *
      euclideanDyadicCubeRadius (cutoff + offset + 1)
  have hsource_nonneg : ∀ offset, 0 ≤ sourceTerm offset := by
    intro offset
    dsimp [sourceTerm]
    exact mul_nonneg MeasureTheory.measureReal_nonneg (euclideanDyadicCubeRadius_pos _).le
  have hsource_summable : Summable sourceTerm := by
    dsimp [sourceTerm]
    exact summable_measureReal_euclideanDyadicCubeShell_succ_mul_radius
      dimension cutoff law halpha hgamma hmoment
  calc
    (∑' offset : ℕ, ENNReal.ofReal (sourceTerm offset)) =
        ENNReal.ofReal (∑' offset : ℕ, sourceTerm offset) := by
      symm
      exact ENNReal.ofReal_tsum_of_nonneg hsource_nonneg hsource_summable
    _ ≤ ENNReal.ofReal
        ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
          (16 : ℝ) ^ cutoff) :=
      ENNReal.ofReal_le_ofReal
        (tsum_measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_fifthOrderExponentialRadialTail
          dimension cutoff law halpha hgamma hmoment)

/--
The exact MGF-weighted compact W₁ tail for one realized source shell.  It is a
finite sum over the compact dyadic levels, while retaining the source's
random-selected-count MGF factor at every level.
-/
theorem measureReal_finiteIIDRealizedCompactShellDyadicWassersteinTail_le_mgf
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count depth : ℕ)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (threshold : ℕ → ℝ) (hthreshold : ∀ level, 0 ≤ threshold level) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count depth threshold) ≤
      ∑ level ∈ Finset.range depth,
        (2 ^ (2 ^ (dimension * (level + 1))) : ℕ) *
          Real.exp (-((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) *
            (1 - Real.exp (-(threshold (level + 1) ^ 2 / 2))))) := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun level : ℕ =>
    finiteIIDRealizedCompactShellDyadicPartitionTail
      dimension shell law count (level + 1) (threshold (level + 1))
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  calc
    sampleLaw.real (finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count depth threshold) ≤
        sampleLaw.real (⋃ level ∈ Finset.range depth, tail level) :=
      measureReal_mono
        (finiteIIDRealizedCompactShellDyadicWassersteinTail_subset_biUnion_partitionTail
          dimension shell law count depth threshold)
        (measure_ne_top _ _)
    _ ≤ ∑ level ∈ Finset.range depth, sampleLaw.real (tail level) :=
      measureReal_biUnion_finset_le (μ := sampleLaw) (Finset.range depth) tail
    _ ≤ ∑ level ∈ Finset.range depth,
        (2 ^ (2 ^ (dimension * (level + 1))) : ℕ) *
          Real.exp (-((count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) *
            (1 - Real.exp (-(threshold (level + 1) ^ 2 / 2))))) := by
      apply Finset.sum_le_sum
      intro level hlevel
      dsimp [sampleLaw, tail]
      exact measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_mgf
        dimension shell law count hnonzero (level + 1) (threshold (level + 1))
        (hthreshold (level + 1))

/--
At a positive source shell, the concrete selected-shell geometric threshold
has total finite-depth compact-W₁ failure probability at most
`exp (-confidence)`, provided its effective-count small-error gate holds at
every retained dyadic level.
-/
theorem measureReal_finiteIIDRealizedCompactShellDyadicWassersteinTail_le_selectedShellDyadicGeometricBudget
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count depth : ℕ) (confidence : ℝ)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (hdimension : 0 < dimension) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell))
    (hgate : ∀ level, level ∈ Finset.range depth →
      4 * (2 * ((2 ^ (dimension * (level + 1)) : ℕ) : ℝ) + confidence) ≤
        (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell))) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count depth
          (fun level => selectedShellDyadicGeometricConfidenceThreshold
            dimension count level
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell)) confidence)) ≤
      Real.exp (-confidence) := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let threshold := fun level : ℕ => selectedShellDyadicGeometricConfidenceThreshold
    dimension count level
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) confidence
  let tail := fun level : ℕ => finiteIIDRealizedCompactShellDyadicPartitionTail
    dimension shell law count (level + 1) (threshold (level + 1))
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  calc
    sampleLaw.real (finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count depth threshold) ≤
        sampleLaw.real (⋃ level ∈ Finset.range depth, tail level) :=
      measureReal_mono
        (finiteIIDRealizedCompactShellDyadicWassersteinTail_subset_biUnion_partitionTail
          dimension shell law count depth threshold)
        (measure_ne_top _ _)
    _ ≤ ∑ level ∈ Finset.range depth, sampleLaw.real (tail level) :=
      measureReal_biUnion_finset_le (μ := sampleLaw) (Finset.range depth) tail
    _ ≤ ∑ level ∈ Finset.range depth,
        Real.exp (-confidence) * (1 / 2 : ℝ) ^ (level + 1) := by
      apply Finset.sum_le_sum
      intro level hlevel
      dsimp [sampleLaw, tail, threshold]
      refine
        (measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_selectedShellDyadicGeometricBudget
          dimension shell law count (level + 1) confidence hnonzero hdimension hcount hconfidence
          hshellMass (hgate level hlevel)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    _ = Real.exp (-confidence) *
        (∑ level ∈ Finset.range depth, (1 / 2 : ℝ) ^ (level + 1)) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (-confidence) * 1 :=
      mul_le_mul_of_nonneg_left (sum_range_half_pow_succ_le_one depth) (Real.exp_pos _).le
    _ = Real.exp (-confidence) := by ring

/--
At a positive source shell, the finite union of the measurable partition
failures obeys the same selected-shell geometric confidence allocation as the
derived compact-`W₁` failure event.
-/
theorem measureReal_biUnion_finiteIIDRealizedCompactShellDyadicPartitionTail_le_selectedShellDyadicGeometricBudget
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count depth : ℕ) (confidence : ℝ)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (hdimension : 0 < dimension) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell))
    (hgate : ∀ level, level ∈ Finset.range depth →
      4 * (2 * ((2 ^ (dimension * (level + 1)) : ℕ) : ℝ) + confidence) ≤
        (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell))) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ level ∈ Finset.range depth,
        finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count (level + 1)
            (selectedShellDyadicGeometricConfidenceThreshold dimension count (level + 1)
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell)) confidence)) ≤
      Real.exp (-confidence) := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let threshold := fun level : ℕ => selectedShellDyadicGeometricConfidenceThreshold
    dimension count level
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) confidence
  let tail := fun level : ℕ => finiteIIDRealizedCompactShellDyadicPartitionTail
    dimension shell law count (level + 1) (threshold (level + 1))
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  calc
    sampleLaw.real (⋃ level ∈ Finset.range depth, tail level) ≤
        ∑ level ∈ Finset.range depth, sampleLaw.real (tail level) :=
      measureReal_biUnion_finset_le (μ := sampleLaw) (Finset.range depth) tail
    _ ≤ ∑ level ∈ Finset.range depth,
        Real.exp (-confidence) * (1 / 2 : ℝ) ^ (level + 1) := by
      apply Finset.sum_le_sum
      intro level hlevel
      dsimp [sampleLaw, tail, threshold]
      refine
        (measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_selectedShellDyadicGeometricBudget
          dimension shell law count (level + 1) confidence hnonzero hdimension hcount hconfidence
          hshellMass (hgate level hlevel)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    _ = Real.exp (-confidence) *
        (∑ level ∈ Finset.range depth, (1 / 2 : ℝ) ^ (level + 1)) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (-confidence) * 1 :=
      mul_le_mul_of_nonneg_left (sum_range_half_pow_succ_le_one depth) (Real.exp_pos _).le
    _ = Real.exp (-confidence) := by ring

/--
On a sample outside every realized compact shell-W₁ tail, the global source
shell coupling bound can replace each occupied shell's local W₁ cost by its
scaled finite-depth compact budget.  The shell-mass discrepancy remains
explicit; it is the separate `Z_N` term in Fournier--Guillin Section 6.
-/
def finiteIIDCompactShellDyadicWassersteinBudget
    (dimension : ℕ) (depth : ℕ → ℕ) (threshold : ℕ → ℕ → ℝ) (shell : ℕ) : ℝ≥0∞ :=
  ((NNReal.mk (euclideanDyadicCubeRadius shell)
    (euclideanDyadicCubeRadius_pos shell).le : NNReal) : ℝ≥0∞) *
    ENNReal.ofReal (dyadicMultiscaleThresholdBound dimension
      (depth shell) (threshold shell))

/--
The explicit real-effective-count upper budget for one source shell under the
selected geometric confidence allocation.
-/
def selectedShellGeometricCompactTwoTermBudget
    (dimension count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (depth : ℕ → ℕ) (confidence : ℝ) (shell : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
    ENNReal.ofReal
      (2 * dyadicCubeRadius dimension (depth shell) +
        ∑ level ∈ Finset.range (depth shell),
          dyadicCubeStepRadius dimension level *
            (2 * (Real.sqrt
                (2 * ((2 ^ (dimension * (level + 1)) : ℕ) : ℝ)) +
              Real.sqrt (selectedShellGeometricConfidence confidence shell)) /
              Real.sqrt ((count : ℝ) *
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell)))))

/--
The exact finite-depth compact budget under the selected geometric shell
threshold.  Unlike the two-term envelope, this preserves the threshold in
the reusable multiscale expression so that dimension-specific compact-rate
theorems can be applied without discarding a factor before the source-shell
sum is estimated.
-/
def selectedShellGeometricCompactBudget
    (dimension count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (depth : ℕ → ℕ) (confidence : ℝ) (shell : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
    ENNReal.ofReal (dyadicMultiscaleThresholdBound dimension (depth shell)
      (fun level => selectedShellDyadicGeometricConfidenceThreshold
        dimension count level
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell))
          (selectedShellGeometricConfidence confidence shell)))

/--
The realized finite-depth compact transport budget is definitionally the
exact selected-shell multiscale budget.  The equality keeps the later
dimension-specific rate calculation at the sharp deterministic surface.
-/
theorem finiteIIDCompactShellDyadicWassersteinBudget_eq_selectedShellGeometricCompactBudget
    (dimension shell count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (depth : ℕ → ℕ) (confidence : ℝ) :
    finiteIIDCompactShellDyadicWassersteinBudget dimension depth
      (fun sourceShell level => selectedShellDyadicGeometricConfidenceThreshold
        dimension count level
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension sourceShell))
          (selectedShellGeometricConfidence confidence sourceShell)) shell =
      selectedShellGeometricCompactBudget dimension count law depth confidence shell := by
  unfold finiteIIDCompactShellDyadicWassersteinBudget
    selectedShellGeometricCompactBudget
  rw [ENNReal.coe_nnreal_eq]
  simp

/--
The exact selected-shell compact budget in dimension one inherits the
subcritical real-effective-count dyadic bound.  It is stated before summing
source shells so the later radial-moment calculation can retain its natural
shell mass factors.
-/
theorem selectedShellGeometricCompactBudget_dimensionOne_le
    (shell count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    (depth : ℕ → ℕ) (confidence : ℝ)
    (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin 1))).real
      (euclideanDyadicCubeShell 1 shell)) :
    selectedShellGeometricCompactBudget 1 count law depth confidence shell ≤
      ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal
        (2 / ((2 ^ (depth shell) : ℕ) : ℝ) +
          (2 / Real.sqrt ((count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 shell)))) *
              (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (selectedShellGeometricConfidence confidence shell) /
            Real.sqrt ((count : ℝ) *
              ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
                (euclideanDyadicCubeShell 1 shell)))) := by
  have hconfidenceAt : 0 ≤ selectedShellGeometricConfidence confidence shell := by
    unfold selectedShellGeometricConfidence
    exact add_nonneg hconfidence
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  unfold selectedShellGeometricCompactBudget
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  rw [show (fun level => selectedShellDyadicGeometricConfidenceThreshold
      1 count level
        ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
          (euclideanDyadicCubeShell 1 shell))
        (selectedShellGeometricConfidence confidence shell)) =
      (fun level => dyadicGeometricConfidenceThresholdReal 1 level
        ((count : ℝ) * ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
          (euclideanDyadicCubeShell 1 shell)) )
        (selectedShellGeometricConfidence confidence shell)) by
      funext level
      exact selectedShellDyadicGeometricConfidenceThreshold_eq_realEffectiveCount
        1 count level _ _]
  exact dyadicDimensionOneGeometricConfidenceBoundReal_le (depth shell)
    (mul_pos (by exact_mod_cast hcount) hshellMass) hconfidenceAt

/--
On an active positive-mass one-dimensional source shell, the exact selected
compact budget has an inverse-count terminal contribution and a square-root
source-mass contribution.  This is the local rate form used before summing a
finite noncentral head.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionOne_active_le
    (shell count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin 1))).real
      (euclideanDyadicCubeShell 1 shell))
    (hactive : 16 * ((2 ^ 1 : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 shell)) ∧
        8 * selectedShellGeometricConfidence confidence shell ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 shell))) :
    euclideanDyadicCubeShellMass 1 law shell *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence shell ≤
      ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal
        (128 / (count : ℝ) +
          (2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (selectedShellGeometricConfidence confidence shell)) *
            Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 shell)) / Real.sqrt count) := by
  let mass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin 1))).real
    (euclideanDyadicCubeShell 1 shell)
  let depth := selectedShellGeometricEffectiveDepth 1 count law confidence
  let envelope : ℝ :=
    2 / ((2 ^ (depth shell) : ℕ) : ℝ) +
      (2 / Real.sqrt ((count : ℝ) * mass)) * (1 / (1 - 1 / Real.sqrt 2)) +
      2 * Real.sqrt (selectedShellGeometricConfidence confidence shell) /
        Real.sqrt ((count : ℝ) * mass)
  let rate : ℝ := 128 / (count : ℝ) +
    (2 * (1 / (1 - 1 / Real.sqrt 2)) +
      2 * Real.sqrt (selectedShellGeometricConfidence confidence shell)) *
        Real.sqrt mass / Real.sqrt count
  have hconfidenceAt : 0 ≤ selectedShellGeometricConfidence confidence shell := by
    unfold selectedShellGeometricConfidence
    exact add_nonneg hconfidence
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  have hlocal :
      selectedShellGeometricCompactBudget 1 count law depth confidence shell ≤
        ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal envelope := by
    dsimp [depth, envelope]
    exact selectedShellGeometricCompactBudget_dimensionOne_le shell count law
      (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence
      hcount hconfidence hshellMass
  have hactive' : 16 * ((2 ^ 1 : ℕ) : ℝ) ≤ (count : ℝ) * mass ∧
      8 * selectedShellGeometricConfidence confidence shell ≤ (count : ℝ) * mass := by
    simpa [mass] using hactive
  have hrate : mass * envelope < rate := by
    dsimp [mass, depth, envelope, rate]
    simpa [selectedShellGeometricEffectiveDepth] using
      (Math.mass_mul_dyadicDimensionOne_activeEnvelope_lt
        (count := (count : ℝ)) (mass :=
          (law : Measure (EuclideanSpace ℝ (Fin 1))).real
            (euclideanDyadicCubeShell 1 shell))
        (confidence := selectedShellGeometricConfidence confidence shell)
        (by exact_mod_cast hcount) hshellMass hactive')
  have hmassENN : euclideanDyadicCubeShellMass 1 law shell = ENNReal.ofReal mass := by
    dsimp [mass, euclideanDyadicCubeShellMass]
    symm
    exact MeasureTheory.ofReal_measureReal (by finiteness)
  have hmass_nonneg : 0 ≤ mass := by
    dsimp [mass]
    exact MeasureTheory.measureReal_nonneg
  change euclideanDyadicCubeShellMass 1 law shell *
      selectedShellGeometricCompactBudget 1 count law depth confidence shell ≤
    ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal rate
  calc
    euclideanDyadicCubeShellMass 1 law shell *
        selectedShellGeometricCompactBudget 1 count law depth confidence shell ≤
        euclideanDyadicCubeShellMass 1 law shell *
          (ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal envelope) :=
      mul_le_mul_right hlocal _
    _ = ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
        (ENNReal.ofReal mass * ENNReal.ofReal envelope) := by
      rw [hmassENN]
      ac_rfl
    _ = ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
        ENNReal.ofReal (mass * envelope) := by
      rw [← ENNReal.ofReal_mul hmass_nonneg]
    _ ≤ ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal rate :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hrate.le) _

/--
The active one-dimensional local budget is uniform over a finite noncentral
head after replacing its geometric confidence allocation by the head-terminal
allocation.  This makes its square-root source-mass term summable.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionOne_active_succ_le_headConfidence
    (cutoff scale count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hscale : scale ∈ Finset.range cutoff)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin 1))).real
      (euclideanDyadicCubeShell 1 (scale + 1)))
    (hactive : 16 * ((2 ^ 1 : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 (scale + 1))) ∧
        8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 (scale + 1)))) :
    euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1) ≤
      ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal
        (128 / (count : ℝ) +
          (2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
            Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 (scale + 1))) / Real.sqrt count) := by
  have hlocal :=
    euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionOne_active_le
      (scale + 1) count law confidence hcount hconfidence hshellMass hactive
  have hconfidenceHead :=
    selectedShellGeometricConfidence_succ_le_headConfidence confidence cutoff scale hscale
  have hsqrtConfidence :
      Real.sqrt (selectedShellGeometricConfidence confidence (scale + 1)) ≤
        Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) :=
    Real.sqrt_le_sqrt hconfidenceHead
  have hcoefficient :
      2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (selectedShellGeometricConfidence confidence (scale + 1)) ≤
        2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) := by
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left hsqrtConfidence (by norm_num)
  have hproduct :
      (2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (selectedShellGeometricConfidence confidence (scale + 1))) *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
            (euclideanDyadicCubeShell 1 (scale + 1))) / Real.sqrt count ≤
        (2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
            (euclideanDyadicCubeShell 1 (scale + 1))) / Real.sqrt count := by
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hcoefficient (Real.sqrt_nonneg _)
    · exact Real.sqrt_nonneg _
  refine hlocal.trans ?_
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add_right
  exact hproduct

/--
The exact active one-dimensional compact budgets of any finite noncentral
subhead are summable at an explicit source-dependent rate.  The input subset
may later be instantiated by the active side of the effective-depth gate
split; no assertion about the central shell is folded into this result.
-/
theorem sum_subset_euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionOne_active_succ_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    (offsets : Finset ℕ) (hoffsets : offsets ⊆ Finset.range cutoff)
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hshellMass : ∀ scale, scale ∈ offsets →
      0 < (law : Measure (EuclideanSpace ℝ (Fin 1))).real
        (euclideanDyadicCubeShell 1 (scale + 1)))
    (hactive : ∀ scale, scale ∈ offsets →
      16 * ((2 ^ 1 : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 (scale + 1))) ∧
        8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 (scale + 1)))) :
    (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        ((128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
          ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  let terminal : ℝ := 128 / (count : ℝ)
  let coefficient : ℝ :=
    2 * (1 / (1 - 1 / Real.sqrt 2)) +
      2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)
  let rate : ℕ → ℝ := fun scale =>
    terminal + coefficient *
      Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
        (euclideanDyadicCubeShell 1 (scale + 1))) / Real.sqrt count
  have hlocal : ∀ scale, scale ∈ offsets →
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1) ≤
        ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal (rate scale) := by
    intro scale hscale
    have hscaleRange : scale ∈ Finset.range cutoff := hoffsets hscale
    dsimp [rate, terminal, coefficient]
    exact euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionOne_active_succ_le_headConfidence
      cutoff scale count law confidence hcount hconfidence hscaleRange
      (hshellMass scale hscale) (hactive scale hscale)
  have hsqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
    apply (div_lt_iff₀ hsqrt_two_pos).2
    simpa using Real.one_lt_sqrt_two
  have hden_pos : 0 < 1 - 1 / Real.sqrt 2 := by linarith
  have hcoefficient_nonneg : 0 ≤ coefficient := by
    dsimp [coefficient]
    exact add_nonneg
      (mul_nonneg (by norm_num) (one_div_nonneg.mpr hden_pos.le))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hterminal_nonneg : 0 ≤ terminal := by
    dsimp [terminal]
    positivity
  have hsqrt_count_nonneg : 0 ≤ Real.sqrt (count : ℝ) := Real.sqrt_nonneg _
  have hrate_nonneg : ∀ scale, 0 ≤ rate scale := by
    intro scale
    dsimp [rate]
    apply add_nonneg hterminal_nonneg
    exact div_nonneg
      (mul_nonneg hcoefficient_nonneg (Real.sqrt_nonneg _))
      hsqrt_count_nonneg
  have hterm_nonneg : ∀ scale, scale ∈ offsets →
      0 ≤ euclideanDyadicCubeRadius (scale + 1) * rate scale := by
    intro scale _
    exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le (hrate_nonneg scale)
  have hrate_sum := sum_subset_dimensionOne_activeRate_le_fifthOrderExponentialRadialTail
    cutoff count law offsets hoffsets (confidence := confidence) hcount halpha hgamma hmoment
  change (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1)) ≤
    ENNReal.ofReal
      (terminal * (2 * ((2 : ℝ) ^ cutoff - 1)) +
        (coefficient / Real.sqrt count) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))
  calc
    (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1)) ≤
        ∑ scale ∈ offsets,
          ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal (rate scale) := by
      apply Finset.sum_le_sum
      intro scale hscale
      exact hlocal scale hscale
    _ = ∑ scale ∈ offsets,
        ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1) * rate scale) := by
      apply Finset.sum_congr rfl
      intro scale hscale
      symm
      exact ENNReal.ofReal_mul (euclideanDyadicCubeRadius_pos _).le
    _ = ENNReal.ofReal (∑ scale ∈ offsets,
        euclideanDyadicCubeRadius (scale + 1) * rate scale) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg hterm_nonneg
    _ ≤ ENNReal.ofReal
        (terminal * (2 * ((2 : ℝ) ^ cutoff - 1)) +
          (coefficient / Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      apply ENNReal.ofReal_le_ofReal
      simpa [rate, terminal, coefficient] using hrate_sum

/--
The noncentral offsets in a finite source head at which the selected-shell
effective-count gate is active.  Its complement is precisely the zero-depth
branch controlled by the common inactive mass threshold.
-/
def selectedShellGeometricActiveOffsets
    (dimension cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) : Finset ℕ :=
  (Finset.range cutoff).filter fun scale =>
    16 * ((2 ^ dimension : ℕ) : ℝ) ≤
        (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) ∧
      8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
        (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1)))

/-- Membership in the active noncentral head is its literal count gate. -/
theorem mem_selectedShellGeometricActiveOffsets_iff
    (dimension cutoff count scale : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) :
    scale ∈ selectedShellGeometricActiveOffsets dimension cutoff count law confidence ↔
      scale ∈ Finset.range cutoff ∧
        16 * ((2 ^ dimension : ℕ) : ℝ) ≤
            (count : ℝ) *
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) ∧
          8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
            (count : ℝ) *
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension (scale + 1))) := by
  exact Finset.mem_filter

/-- The finite noncentral head offsets at which the effective-count gate fails. -/
def selectedShellGeometricInactiveOffsets
    (dimension cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) : Finset ℕ :=
  (Finset.range cutoff).filter fun scale =>
    scale ∉ selectedShellGeometricActiveOffsets dimension cutoff count law confidence

/-- Membership in the inactive finite head is exactly failure of its displayed gate. -/
theorem mem_selectedShellGeometricInactiveOffsets_iff
    (dimension cutoff count scale : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) :
    scale ∈ selectedShellGeometricInactiveOffsets dimension cutoff count law confidence ↔
      scale ∈ Finset.range cutoff ∧
        ¬ (16 * ((2 ^ dimension : ℕ) : ℝ) ≤
              (count : ℝ) *
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension (scale + 1))) ∧
            8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
              (count : ℝ) *
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension (scale + 1)))) := by
  constructor
  · intro hinactive
    have hfilter := Finset.mem_filter.mp hinactive
    refine ⟨hfilter.1, ?_⟩
    intro hgate
    apply hfilter.2
    exact (mem_selectedShellGeometricActiveOffsets_iff
      dimension cutoff count scale law confidence).mpr ⟨hfilter.1, hgate⟩
  · rintro ⟨hrange, hgate⟩
    apply Finset.mem_filter.mpr
    refine ⟨hrange, ?_⟩
    intro hactive
    apply hgate
    exact (mem_selectedShellGeometricActiveOffsets_iff
      dimension cutoff count scale law confidence).mp hactive |>.2

/-- The active and inactive filtered offsets partition the finite noncentral head. -/
theorem sum_range_eq_sum_selectedShellGeometricActiveOffsets_add_inactiveOffsets
    {β : Type*} [AddCommMonoid β]
    (dimension cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (f : ℕ → β) :
    (∑ scale ∈ Finset.range cutoff, f scale) =
      (∑ scale ∈ selectedShellGeometricActiveOffsets dimension cutoff count law confidence,
        f scale) +
      ∑ scale ∈ selectedShellGeometricInactiveOffsets dimension cutoff count law confidence,
        f scale := by
  let active := selectedShellGeometricActiveOffsets dimension cutoff count law confidence
  have hactive_subset : active ⊆ Finset.range cutoff := by
    intro scale hscale
    exact (mem_selectedShellGeometricActiveOffsets_iff
      dimension cutoff count scale law confidence).mp hscale |>.1
  have hactive_filter : (Finset.range cutoff).filter (fun scale => scale ∈ active) = active := by
    apply Finset.Subset.antisymm
    · intro scale hscale
      exact (Finset.mem_filter.mp hscale).2
    · intro scale hscale
      exact Finset.mem_filter.mpr ⟨hactive_subset hscale, hscale⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range cutoff)
    (fun scale => scale ∈ active)]
  simp only [hactive_filter, selectedShellGeometricInactiveOffsets, active]

/-- An active noncentral selected-shell gate forces strictly positive source mass. -/
theorem measureReal_euclideanDyadicCubeShell_succ_pos_of_mem_selectedShellGeometricActiveOffsets
    (dimension cutoff count scale : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hcount : 0 < count)
    (hactive : scale ∈ selectedShellGeometricActiveOffsets dimension cutoff count law confidence) :
    0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension (scale + 1)) := by
  have hgate := (mem_selectedShellGeometricActiveOffsets_iff
    dimension cutoff count scale law confidence).mp hactive
  have hcountReal : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hbase : 0 < 16 * ((2 ^ dimension : ℕ) : ℝ) := by positivity
  nlinarith [hgate.2.1]

/--
The actual active side of the one-dimensional finite head has the explicit
compact source bound.  This is the active component of the deterministic
head decomposition; the filtered complement remains the inactive zero-depth
component.
-/
theorem sum_selectedShellGeometricActiveOffsets_dimensionOne_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ selectedShellGeometricActiveOffsets 1 cutoff count law confidence,
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        ((128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
          ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  apply sum_subset_euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionOne_active_succ_le
    cutoff count law (selectedShellGeometricActiveOffsets 1 cutoff count law confidence)
    (by
      intro scale hscale
      exact (Finset.mem_filter.mp hscale).1)
    hcount hconfidence halpha hgamma hmoment
  · intro scale hscale
    exact measureReal_euclideanDyadicCubeShell_succ_pos_of_mem_selectedShellGeometricActiveOffsets
      1 cutoff count scale law confidence hcount hscale
  · intro scale hscale
    exact (mem_selectedShellGeometricActiveOffsets_iff
      1 cutoff count scale law confidence).mp hscale |>.2

/--
The exact selected-shell compact budget in the critical two-dimensional case
inherits the real-effective-count logarithmic dyadic bound.
-/
theorem selectedShellGeometricCompactBudget_dimensionTwo_le
    (shell count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (depth : ℕ → ℕ) (confidence : ℝ)
    (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin 2))).real
      (euclideanDyadicCubeShell 2 shell)) :
    selectedShellGeometricCompactBudget 2 count law depth confidence shell ≤
      ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal
        (2 * Real.sqrt 2 / ((2 ^ (depth shell) : ℕ) : ℝ) +
          4 * (depth shell) / Real.sqrt ((count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 shell))) +
          2 * Real.sqrt 2 * Real.sqrt
            (selectedShellGeometricConfidence confidence shell) /
              Real.sqrt ((count : ℝ) *
                ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
                  (euclideanDyadicCubeShell 2 shell)))) := by
  have hconfidenceAt : 0 ≤ selectedShellGeometricConfidence confidence shell := by
    unfold selectedShellGeometricConfidence
    exact add_nonneg hconfidence
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  unfold selectedShellGeometricCompactBudget
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  rw [show (fun level => selectedShellDyadicGeometricConfidenceThreshold
      2 count level
        ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
          (euclideanDyadicCubeShell 2 shell))
        (selectedShellGeometricConfidence confidence shell)) =
      (fun level => dyadicGeometricConfidenceThresholdReal 2 level
        ((count : ℝ) * ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
          (euclideanDyadicCubeShell 2 shell)) )
        (selectedShellGeometricConfidence confidence shell)) by
      funext level
      exact selectedShellDyadicGeometricConfidenceThreshold_eq_realEffectiveCount
        2 count level _ _]
  exact dyadicDimensionTwoGeometricConfidenceBoundReal_le (depth shell)
    (mul_pos (by exact_mod_cast hcount) hshellMass) hconfidenceAt

/--
On an active positive-mass critical-dimensional source shell, the exact
selected compact budget has the expected square-root source-mass scale.  The
effective depth is deliberately retained: a later finite-head selector must
make the logarithmic factor uniform rather than discard it locally.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionTwo_active_le
    (shell count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin 2))).real
      (euclideanDyadicCubeShell 2 shell))
    (hactive : 16 * ((2 ^ 2 : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 shell)) ∧
        8 * selectedShellGeometricConfidence confidence shell ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 shell))) :
    euclideanDyadicCubeShellMass 2 law shell *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence shell ≤
      ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal
        ((32 * Real.sqrt 2 +
            4 * (selectedShellGeometricEffectiveDepth 2 count law confidence shell) +
            2 * Real.sqrt 2 *
              Real.sqrt (selectedShellGeometricConfidence confidence shell)) *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
            (euclideanDyadicCubeShell 2 shell)) / Real.sqrt count) := by
  let mass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin 2))).real
    (euclideanDyadicCubeShell 2 shell)
  let depth := selectedShellGeometricEffectiveDepth 2 count law confidence
  let envelope : ℝ :=
    2 * Real.sqrt 2 / ((2 ^ (depth shell) : ℕ) : ℝ) +
      4 * (depth shell) / Real.sqrt ((count : ℝ) * mass) +
      2 * Real.sqrt 2 * Real.sqrt (selectedShellGeometricConfidence confidence shell) /
        Real.sqrt ((count : ℝ) * mass)
  let rate : ℝ :=
    (32 * Real.sqrt 2 + 4 * (depth shell) +
        2 * Real.sqrt 2 * Real.sqrt (selectedShellGeometricConfidence confidence shell)) *
      Real.sqrt mass / Real.sqrt count
  have hlocal :
      selectedShellGeometricCompactBudget 2 count law depth confidence shell ≤
        ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal envelope := by
    dsimp [depth, envelope]
    exact selectedShellGeometricCompactBudget_dimensionTwo_le shell count law
      (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence
      hcount hconfidence hshellMass
  have hactive' : 16 * ((2 ^ 2 : ℕ) : ℝ) ≤ (count : ℝ) * mass ∧
      8 * selectedShellGeometricConfidence confidence shell ≤ (count : ℝ) * mass := by
    simpa [mass] using hactive
  have hrate : mass * envelope < rate := by
    dsimp [mass, depth, envelope, rate]
    simpa [selectedShellGeometricEffectiveDepth] using
      (Math.mass_mul_dyadicDimensionTwo_activeEnvelope_lt
        (count := (count : ℝ)) (mass :=
          (law : Measure (EuclideanSpace ℝ (Fin 2))).real
            (euclideanDyadicCubeShell 2 shell))
        (confidence := selectedShellGeometricConfidence confidence shell)
        (by exact_mod_cast hcount) hshellMass hactive')
  have hmassENN : euclideanDyadicCubeShellMass 2 law shell = ENNReal.ofReal mass := by
    dsimp [mass, euclideanDyadicCubeShellMass]
    symm
    exact MeasureTheory.ofReal_measureReal (by finiteness)
  have hmass_nonneg : 0 ≤ mass := by
    dsimp [mass]
    exact MeasureTheory.measureReal_nonneg
  change euclideanDyadicCubeShellMass 2 law shell *
      selectedShellGeometricCompactBudget 2 count law depth confidence shell ≤
    ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal rate
  calc
    euclideanDyadicCubeShellMass 2 law shell *
        selectedShellGeometricCompactBudget 2 count law depth confidence shell ≤
        euclideanDyadicCubeShellMass 2 law shell *
          (ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal envelope) :=
      mul_le_mul_right hlocal _
    _ = ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
        (ENNReal.ofReal mass * ENNReal.ofReal envelope) := by
      rw [hmassENN]
      ac_rfl
    _ = ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
        ENNReal.ofReal (mass * envelope) := by
      rw [← ENNReal.ofReal_mul hmass_nonneg]
    _ ≤ ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal rate :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hrate.le) _

/--
The active critical-dimensional local budget is uniform over a finite
noncentral head after using the global-count upper bound on its retained
depth and the terminal head confidence allocation.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionTwo_active_succ_le_headConfidence
    (cutoff scale count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hscale : scale ∈ Finset.range cutoff)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin 2))).real
      (euclideanDyadicCubeShell 2 (scale + 1)))
    (hactive : 16 * ((2 ^ 2 : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 (scale + 1)) ) ∧
        8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 (scale + 1))) ) :
    euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1) ≤
      ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal
        ((32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
            (euclideanDyadicCubeShell 2 (scale + 1))) / Real.sqrt count) := by
  have hlocal :=
    euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionTwo_active_le
      (scale + 1) count law confidence hcount hconfidence hshellMass hactive
  have hconfidenceHead :=
    selectedShellGeometricConfidence_succ_le_headConfidence confidence cutoff scale hscale
  have hsqrtConfidence :
      Real.sqrt (selectedShellGeometricConfidence confidence (scale + 1)) ≤
        Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) :=
    Real.sqrt_le_sqrt hconfidenceHead
  have hdepth := selectedShellGeometricEffectiveDepth_le_globalCountDepth
    2 count (scale + 1) law confidence (by omega)
  have hdepthReal :
      (selectedShellGeometricEffectiveDepth 2 count law confidence (scale + 1) : ℝ) ≤
        (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) := by
    exact_mod_cast hdepth
  have hcoefficient :
      32 * Real.sqrt 2 +
          4 * (selectedShellGeometricEffectiveDepth 2 count law confidence (scale + 1)) +
          2 * Real.sqrt 2 *
            Real.sqrt (selectedShellGeometricConfidence confidence (scale + 1)) ≤
        32 * Real.sqrt 2 +
          4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
          2 * Real.sqrt 2 *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) := by
    have hsqrtTwo_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith
  have hproduct :
      (32 * Real.sqrt 2 +
          4 * (selectedShellGeometricEffectiveDepth 2 count law confidence (scale + 1)) +
          2 * Real.sqrt 2 *
            Real.sqrt (selectedShellGeometricConfidence confidence (scale + 1))) *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
            (euclideanDyadicCubeShell 2 (scale + 1))) / Real.sqrt count ≤
        (32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
            (euclideanDyadicCubeShell 2 (scale + 1))) / Real.sqrt count := by
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hcoefficient (Real.sqrt_nonneg _)
    · exact Real.sqrt_nonneg _
  refine hlocal.trans ?_
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  exact hproduct

/--
The exact active critical-dimensional compact budgets of any finite
noncentral subhead are summable at the logarithmic square-root rate.  The
global-count depth is an explicit, reusable selector rather than an
unstated asymptotic logarithm.
-/
theorem sum_subset_euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionTwo_active_succ_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (offsets : Finset ℕ) (hoffsets : offsets ⊆ Finset.range cutoff)
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hshellMass : ∀ scale, scale ∈ offsets →
      0 < (law : Measure (EuclideanSpace ℝ (Fin 2))).real
        (euclideanDyadicCubeShell 2 (scale + 1)))
    (hactive : ∀ scale, scale ∈ offsets →
      16 * ((2 ^ 2 : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 (scale + 1))) ∧
        8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 (scale + 1)))) :
    (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        (((32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  let coefficient : ℝ :=
    32 * Real.sqrt 2 + 4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
      2 * Real.sqrt 2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)
  let rate : ℕ → ℝ := fun scale =>
    coefficient *
      Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
        (euclideanDyadicCubeShell 2 (scale + 1))) / Real.sqrt count
  let rootTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
        (euclideanDyadicCubeShell 2 (scale + 1)))
  have hlocal : ∀ scale, scale ∈ offsets →
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1) ≤
        ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal (rate scale) := by
    intro scale hscale
    have hscaleRange : scale ∈ Finset.range cutoff := hoffsets hscale
    dsimp [rate, coefficient]
    exact euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionTwo_active_succ_le_headConfidence
      cutoff scale count law confidence hcount hconfidence hscaleRange
      (hshellMass scale hscale) (hactive scale hscale)
  have hcoefficient_nonneg : 0 ≤ coefficient := by
    dsimp [coefficient]
    positivity
  have hsqrt_count_pos : 0 < Real.sqrt (count : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hcount)
  have hrate_nonneg : ∀ scale, 0 ≤ rate scale := by
    intro scale
    dsimp [rate]
    exact div_nonneg
      (mul_nonneg hcoefficient_nonneg (Real.sqrt_nonneg _)) hsqrt_count_pos.le
  have hterm_nonneg : ∀ scale, scale ∈ offsets →
      0 ≤ euclideanDyadicCubeRadius (scale + 1) * rate scale := by
    intro scale _
    exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le (hrate_nonneg scale)
  have hroot_subset : (∑ scale ∈ offsets, rootTerm scale) ≤
      ∑ scale ∈ Finset.range cutoff, rootTerm scale := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hoffsets
    intro scale _ _
    dsimp [rootTerm]
    exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le (Real.sqrt_nonneg _)
  have hroot_sum : (∑ scale ∈ Finset.range cutoff, rootTerm scale) ≤
      4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
    dsimp [rootTerm]
    exact sum_range_measureReal_euclideanDyadicCubeShell_succ_mul_radius_mul_sqrt_le_fifthOrderExponentialRadialTail
      2 cutoff law halpha hgamma hmoment
  have hcoefficient_div_nonneg : 0 ≤ coefficient / Real.sqrt count :=
    div_nonneg hcoefficient_nonneg hsqrt_count_pos.le
  have hrate_sum : (∑ scale ∈ offsets,
      euclideanDyadicCubeRadius (scale + 1) * rate scale) ≤
      (coefficient / Real.sqrt count) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) := by
    calc
      (∑ scale ∈ offsets,
          euclideanDyadicCubeRadius (scale + 1) * rate scale) =
          (coefficient / Real.sqrt count) * (∑ scale ∈ offsets, rootTerm scale) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro scale hscale
        dsimp [rate, rootTerm]
        ring
      _ ≤ (coefficient / Real.sqrt count) *
          (∑ scale ∈ Finset.range cutoff, rootTerm scale) :=
        mul_le_mul_of_nonneg_left hroot_subset hcoefficient_div_nonneg
      _ ≤ (coefficient / Real.sqrt count) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)) :=
        mul_le_mul_of_nonneg_left hroot_sum hcoefficient_div_nonneg
  change (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1)) ≤
    ENNReal.ofReal
      ((coefficient / Real.sqrt count) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))
  calc
    (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1)) ≤
        ∑ scale ∈ offsets,
          ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal (rate scale) := by
      apply Finset.sum_le_sum
      intro scale hscale
      exact hlocal scale hscale
    _ = ∑ scale ∈ offsets,
        ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1) * rate scale) := by
      apply Finset.sum_congr rfl
      intro scale hscale
      symm
      exact ENNReal.ofReal_mul (euclideanDyadicCubeRadius_pos _).le
    _ = ENNReal.ofReal (∑ scale ∈ offsets,
        euclideanDyadicCubeRadius (scale + 1) * rate scale) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg hterm_nonneg
    _ ≤ ENNReal.ofReal
        ((coefficient / Real.sqrt count) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      exact ENNReal.ofReal_le_ofReal hrate_sum

/--
The active side of the two-dimensional finite head has the explicit
logarithmic square-root compact source bound.  Its finite depth is uniformly
controlled by the global sample count, while the radial moment sums the
remaining shell masses.
-/
theorem sum_selectedShellGeometricActiveOffsets_dimensionTwo_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ selectedShellGeometricActiveOffsets 2 cutoff count law confidence,
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        (((32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  apply sum_subset_euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionTwo_active_succ_le
    cutoff count law (selectedShellGeometricActiveOffsets 2 cutoff count law confidence)
    (by
      intro scale hscale
      exact (Finset.mem_filter.mp hscale).1)
    hcount hconfidence halpha hgamma hmoment
  · intro scale hscale
    exact measureReal_euclideanDyadicCubeShell_succ_pos_of_mem_selectedShellGeometricActiveOffsets
      2 cutoff count scale law confidence hcount hscale
  · intro scale hscale
    exact (mem_selectedShellGeometricActiveOffsets_iff
      2 cutoff count scale law confidence).mp hscale |>.2

/--
The exact selected-shell compact budget in a supercritical Euclidean
dimension inherits the finite-geometric real-effective-count bound.
-/
theorem selectedShellGeometricCompactBudget_dimensionGreaterTwo_le
    (dimension shell count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (depth : ℕ → ℕ) (confidence : ℝ)
    (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell)) :
    selectedShellGeometricCompactBudget dimension count law depth confidence shell ≤
      ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal
        (2 * Real.sqrt dimension / ((2 ^ (depth shell) : ℕ) : ℝ) +
          (2 * Real.sqrt dimension * Real.sqrt 2 /
            Real.sqrt ((count : ℝ) *
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell)))) *
            (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2) ^ (depth shell + 1) /
              (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1) +
          2 * Real.sqrt dimension * Real.sqrt
            (selectedShellGeometricConfidence confidence shell) /
              Real.sqrt ((count : ℝ) *
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell)))) := by
  have hconfidenceAt : 0 ≤ selectedShellGeometricConfidence confidence shell := by
    unfold selectedShellGeometricConfidence
    exact add_nonneg hconfidence
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  unfold selectedShellGeometricCompactBudget
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  rw [show (fun level => selectedShellDyadicGeometricConfidenceThreshold
      dimension count level
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell))
        (selectedShellGeometricConfidence confidence shell)) =
      (fun level => dyadicGeometricConfidenceThresholdReal dimension level
        ((count : ℝ) * ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell)) )
        (selectedShellGeometricConfidence confidence shell)) by
      funext level
      exact selectedShellDyadicGeometricConfidenceThreshold_eq_realEffectiveCount
        dimension count level _ _]
  exact dyadicDimensionGreaterTwoGeometricConfidenceBoundReal_le dimension (depth shell)
    hdimension (mul_pos (by exact_mod_cast hcount) hshellMass) hconfidenceAt

/--
On an active positive-mass supercritical source shell, the exact selected
compact budget has the explicit `N^(-1/d) * mu^(1-1/d)` scale, plus its
lower-order confidence contribution.  The finite geometric term is reduced
through the actual safe depth rather than an asymptotic replacement.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionGreaterTwo_active_le
    (dimension shell count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell))
    (hactive : 16 * ((2 ^ dimension : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) ∧
        8 * selectedShellGeometricConfidence confidence shell ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell))) :
    euclideanDyadicCubeShellMass dimension law shell *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence shell ≤
      ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal
        ((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) ^ (1 - (dimension : ℝ)⁻¹) /
              (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
          (2 * Real.sqrt dimension *
            Real.sqrt (selectedShellGeometricConfidence confidence shell)) *
            Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) / Real.sqrt count) := by
  let mass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension shell)
  let depth := selectedShellGeometricEffectiveDepth dimension count law confidence
  let envelope : ℝ :=
    2 * Real.sqrt dimension / ((2 ^ (depth shell) : ℕ) : ℝ) +
      (2 * Real.sqrt dimension * Real.sqrt 2 / Real.sqrt ((count : ℝ) * mass)) *
        (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2) ^ (depth shell + 1) /
          (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1) +
      2 * Real.sqrt dimension * Real.sqrt (selectedShellGeometricConfidence confidence shell) /
        Real.sqrt ((count : ℝ) * mass)
  let coefficient : ℝ :=
    2 * Real.sqrt dimension + Real.sqrt dimension * Real.sqrt 2 /
      (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))
  let rate : ℝ :=
    coefficient *
      ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) *
        mass ^ (1 - (dimension : ℝ)⁻¹) / (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
      (2 * Real.sqrt dimension *
        Real.sqrt (selectedShellGeometricConfidence confidence shell)) *
        Real.sqrt mass / Real.sqrt count
  have hlocal :
      selectedShellGeometricCompactBudget dimension count law depth confidence shell ≤
        ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal envelope := by
    dsimp [depth, envelope]
    exact selectedShellGeometricCompactBudget_dimensionGreaterTwo_le
      dimension shell count hdimension law
      (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence
      hcount hconfidence hshellMass
  have hactive' : 16 * ((2 ^ dimension : ℕ) : ℝ) ≤ (count : ℝ) * mass ∧
      8 * selectedShellGeometricConfidence confidence shell ≤ (count : ℝ) * mass := by
    simpa [mass] using hactive
  have hraw := Math.mass_mul_dyadicDimensionGreaterTwo_activeEnvelope_lt
    dimension hdimension (count := (count : ℝ)) (mass := mass)
      (confidence := selectedShellGeometricConfidence confidence shell)
      (by exact_mod_cast hcount) hshellMass hactive'
  have hscale : mass *
      (((count : ℝ) * mass /
        (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2)) ^ (-(dimension : ℝ)⁻¹)) =
      (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) *
        mass ^ (1 - (dimension : ℝ)⁻¹) / (count : ℝ) ^ ((dimension : ℝ)⁻¹) := by
    exact Math.mass_mul_div_rpow_neg_inv_nat_eq dimension (by omega)
      (by exact_mod_cast hcount) hshellMass (by positivity)
  have hrate : mass * envelope < rate := by
    dsimp [envelope, coefficient, rate, depth]
    rw [hscale] at hraw
    simpa [selectedShellGeometricEffectiveDepth] using hraw
  have hmassENN : euclideanDyadicCubeShellMass dimension law shell = ENNReal.ofReal mass := by
    dsimp [mass, euclideanDyadicCubeShellMass]
    symm
    exact MeasureTheory.ofReal_measureReal (by finiteness)
  have hmass_nonneg : 0 ≤ mass := by
    dsimp [mass]
    exact MeasureTheory.measureReal_nonneg
  change euclideanDyadicCubeShellMass dimension law shell *
      selectedShellGeometricCompactBudget dimension count law depth confidence shell ≤
    ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal rate
  calc
    euclideanDyadicCubeShellMass dimension law shell *
        selectedShellGeometricCompactBudget dimension count law depth confidence shell ≤
        euclideanDyadicCubeShellMass dimension law shell *
          (ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal envelope) :=
      mul_le_mul_right hlocal _
    _ = ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
        (ENNReal.ofReal mass * ENNReal.ofReal envelope) := by
      rw [hmassENN]
      ac_rfl
    _ = ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
        ENNReal.ofReal (mass * envelope) := by
      rw [← ENNReal.ofReal_mul hmass_nonneg]
    _ ≤ ENNReal.ofReal (euclideanDyadicCubeRadius shell) * ENNReal.ofReal rate :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hrate.le) _

/--
The active supercritical local budget is uniform over a finite noncentral
head after replacing its shell confidence allocation by the head-terminal
allocation.  The fractional source-mass term is already independent of that
allocation, so only the square-root confidence term changes.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionGreaterTwo_active_succ_le_headConfidence
    (dimension cutoff scale count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hscale : scale ∈ Finset.range cutoff)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension (scale + 1)))
    (hactive : 16 * ((2 ^ dimension : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) ∧
        8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) ) :
    euclideanDyadicCubeShellMass dimension law (scale + 1) *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1) ≤
      ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal
        ((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1)) ^ (1 - (dimension : ℝ)⁻¹) /
              (count : ℝ) ^ ((dimension : ℝ)⁻¹))) +
          (2 * Real.sqrt dimension *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
            Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) / Real.sqrt count) := by
  have hlocal :=
    euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionGreaterTwo_active_le
      dimension (scale + 1) count hdimension law confidence hcount hconfidence hshellMass hactive
  have hconfidenceHead :=
    selectedShellGeometricConfidence_succ_le_headConfidence confidence cutoff scale hscale
  have hsqrtConfidence :
      Real.sqrt (selectedShellGeometricConfidence confidence (scale + 1)) ≤
        Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) :=
    Real.sqrt_le_sqrt hconfidenceHead
  have hconfidenceCoefficient_nonneg : 0 ≤ 2 * Real.sqrt dimension := by positivity
  have hconfidenceCoefficient :
      2 * Real.sqrt dimension *
          Real.sqrt (selectedShellGeometricConfidence confidence (scale + 1)) ≤
        2 * Real.sqrt dimension *
          Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hsqrtConfidence hconfidenceCoefficient_nonneg
  have hproduct :
      (2 * Real.sqrt dimension *
          Real.sqrt (selectedShellGeometricConfidence confidence (scale + 1))) *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) / Real.sqrt count ≤
        (2 * Real.sqrt dimension *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
          Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) / Real.sqrt count := by
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hconfidenceCoefficient (Real.sqrt_nonneg _)
    · exact Real.sqrt_nonneg _
  refine hlocal.trans ?_
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  convert add_le_add_right hproduct _ using 1; ring

/--
The active supercritical-dimensional part of a finite noncentral head is
summable at the exact fractional-power rate, with a separate square-root
confidence contribution.  The finite geometric-depth correction has already
been absorbed in the pointwise active envelope.
-/
theorem sum_subset_euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionGreaterTwo_active_succ_le
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (offsets : Finset ℕ) (hoffsets : offsets ⊆ Finset.range cutoff)
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (hshellMass : ∀ scale, scale ∈ offsets →
      0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)))
    (hactive : ∀ scale, scale ∈ offsets →
      16 * ((2 ^ dimension : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) ∧
        8 * selectedShellGeometricConfidence confidence (scale + 1) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1)))) :
    (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass dimension law (scale + 1) *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        (((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
          (2 * Real.sqrt dimension *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  let rate : ℕ → ℝ := fun scale =>
    (2 * Real.sqrt dimension +
        Real.sqrt dimension * Real.sqrt 2 /
          (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
      ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1)) ^ (1 - (dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹))) +
      (2 * Real.sqrt dimension *
        Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
        Real.sqrt ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) / Real.sqrt count
  have hlocal : ∀ scale, scale ∈ offsets →
      euclideanDyadicCubeShellMass dimension law (scale + 1) *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1) ≤
        ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal (rate scale) := by
    intro scale hscale
    have hscaleRange : scale ∈ Finset.range cutoff := hoffsets hscale
    dsimp [rate]
    exact euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionGreaterTwo_active_succ_le_headConfidence
      dimension cutoff scale count hdimension law confidence hcount hconfidence hscaleRange
      (hshellMass scale hscale) (hactive scale hscale)
  have hratio : 1 < Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simp only [one_mul]
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr
    have hpow : 2 ^ 2 < 2 ^ dimension :=
      Nat.pow_lt_pow_right (by norm_num) hdimension
    norm_num at hpow ⊢
    exact_mod_cast hpow
  have hheadConfidence : 0 ≤ confidence + (cutoff + 1 : ℝ) * Real.log 2 := by
    apply add_nonneg hconfidence
    exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hrate_nonneg : ∀ scale, 0 ≤ rate scale := by
    intro scale
    dsimp [rate]
    have hden : 0 ≤ Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1 := by linarith
    have hcountReal : 0 < (count : ℝ) := by exact_mod_cast hcount
    have hcoefficient : 0 ≤
        2 * Real.sqrt dimension +
          Real.sqrt dimension * Real.sqrt 2 /
            (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1)) := by
      positivity
    have hscaleFactor : 0 ≤
        (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) := by
      positivity
    have hmass : 0 ≤
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) ^ (1 - (dimension : ℝ)⁻¹) :=
      Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
    exact add_nonneg
      (mul_nonneg hcoefficient
        (mul_nonneg hscaleFactor
          (div_nonneg hmass (Real.rpow_nonneg (le_of_lt hcountReal) _))))
      (div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  have hterm_nonneg : ∀ scale, scale ∈ offsets →
      0 ≤ euclideanDyadicCubeRadius (scale + 1) * rate scale := by
    intro scale _
    exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le (hrate_nonneg scale)
  have hratesum : (∑ scale ∈ offsets,
      euclideanDyadicCubeRadius (scale + 1) * rate scale) ≤
      (((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
          (2 * Real.sqrt dimension *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
    dsimp [rate]
    exact sum_subset_dimensionGreaterTwo_activeRate_le_fifthOrderExponentialRadialTail
      dimension cutoff count hdimension law offsets hoffsets hcount halpha hgamma hmoment
  change (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass dimension law (scale + 1) *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1)) ≤ _
  calc
    (∑ scale ∈ offsets,
        euclideanDyadicCubeShellMass dimension law (scale + 1) *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1)) ≤
        ∑ scale ∈ offsets,
          ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal (rate scale) := by
      apply Finset.sum_le_sum
      intro scale hscale
      exact hlocal scale hscale
    _ = ∑ scale ∈ offsets,
        ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1) * rate scale) := by
      apply Finset.sum_congr rfl
      intro scale _
      symm
      exact ENNReal.ofReal_mul (euclideanDyadicCubeRadius_pos _).le
    _ = ENNReal.ofReal (∑ scale ∈ offsets,
        euclideanDyadicCubeRadius (scale + 1) * rate scale) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg hterm_nonneg
    _ ≤ ENNReal.ofReal
        (((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
          (2 * Real.sqrt dimension *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      exact ENNReal.ofReal_le_ofReal hratesum

/--
The active side of a supercritical-dimensional finite head has the explicit
fractional-power compact source bound.  Active shells supply both the
positive-mass condition and the two finite-depth gates.
-/
theorem sum_selectedShellGeometricActiveOffsets_dimensionGreaterTwo_le
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ selectedShellGeometricActiveOffsets dimension cutoff count law confidence,
      euclideanDyadicCubeShellMass dimension law (scale + 1) *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        (((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
          (2 * Real.sqrt dimension *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  apply sum_subset_euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionGreaterTwo_active_succ_le
    dimension cutoff count hdimension law
    (selectedShellGeometricActiveOffsets dimension cutoff count law confidence)
    (by
      intro scale hscale
      exact (Finset.mem_filter.mp hscale).1)
    hcount hconfidence halpha hgamma hmoment
  · intro scale hscale
    exact measureReal_euclideanDyadicCubeShell_succ_pos_of_mem_selectedShellGeometricActiveOffsets
      dimension cutoff count scale law confidence hcount hscale
  · intro scale hscale
    exact (mem_selectedShellGeometricActiveOffsets_iff
      dimension cutoff count scale law confidence).mp hscale |>.2

/--
The deterministic finite-head compact budget obtained by replacing every
common empirical/source shell mass by its source mass.
-/
def selectedShellGeometricCompactHeadBudget
    (dimension cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (depth : ℕ → ℕ) (confidence : ℝ) : ℝ≥0∞ :=
  ∑ shell ∈ Finset.range (cutoff + 1),
    euclideanDyadicCubeShellMass dimension law shell *
      selectedShellGeometricCompactBudget
        dimension count law depth confidence shell

/--
The scaled compact contribution of one positive source shell is controlled by
the real-effective-count multiscale expression at `N μ(B)`.  This is a
deterministic transport-budget statement; its matching selected-shell bad
event has the MGF-derived confidence bound elsewhere in this module.
-/
theorem finiteIIDCompactShellDyadicWassersteinBudget_selectedShellGeometric_le_twoTerm
    (dimension shell count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (depth : ℕ → ℕ) (confidence : ℝ)
    (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension shell)) :
    finiteIIDCompactShellDyadicWassersteinBudget dimension depth
      (fun sourceShell level => selectedShellDyadicGeometricConfidenceThreshold
        dimension count level
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension sourceShell))
          (selectedShellGeometricConfidence confidence sourceShell)) shell ≤
      selectedShellGeometricCompactTwoTermBudget
        dimension count law depth confidence shell := by
  have hconfidenceAt : 0 ≤ selectedShellGeometricConfidence confidence shell := by
    unfold selectedShellGeometricConfidence
    exact add_nonneg hconfidence
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  unfold finiteIIDCompactShellDyadicWassersteinBudget
    selectedShellGeometricCompactTwoTermBudget
  rw [ENNReal.coe_nnreal_eq]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  exact dyadicMultiscaleSelectedShellGeometricConfidenceBound_le_twoTerm
    dimension count (depth shell) hcount hshellMass hconfidenceAt

/--
At depth zero, the compact multiscale budget is exactly its deterministic
terminal-radius term.  This is the coarse compact cost assigned to source
shells whose effective sample size is too small to support retained dyadic
levels.
-/
theorem finiteIIDCompactShellDyadicWassersteinBudget_zeroDepth
    (dimension shell : ℕ) (threshold : ℕ → ℕ → ℝ) :
    finiteIIDCompactShellDyadicWassersteinBudget dimension (fun _ => 0) threshold shell =
      ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
        ENNReal.ofReal (2 * Real.sqrt dimension) := by
  unfold finiteIIDCompactShellDyadicWassersteinBudget
  rw [ENNReal.coe_nnreal_eq]
  simp [dyadicMultiscaleThresholdBound, dyadicCubeRadius]

/--
The exact selected-shell budget agrees with the deterministic terminal-radius
cost whenever the effective-depth schedule takes its inactive value.  This
keeps the inactive finite-head split on the same sharp budget used by the
global transport theorem.
-/
theorem selectedShellGeometricCompactBudget_zeroDepth
    (dimension shell count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) :
    selectedShellGeometricCompactBudget dimension count law (fun _ => 0) confidence shell =
      ENNReal.ofReal (euclideanDyadicCubeRadius shell) *
        ENNReal.ofReal (2 * Real.sqrt dimension) := by
  rw [← finiteIIDCompactShellDyadicWassersteinBudget_eq_selectedShellGeometricCompactBudget]
  exact finiteIIDCompactShellDyadicWassersteinBudget_zeroDepth dimension shell _

/--
When the central source shell fails its real-effective-count gate, its retained
compact budget is exactly the zero-depth terminal cost and is controlled by
the literal failed-gate mass threshold.  Unlike the noncentral version, this
uses the central confidence allocation `confidence + log 2` directly.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_of_inactive_le
    (dimension cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hinactive : ¬
      (16 * ((2 ^ dimension : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension 0)) ∧
        8 * selectedShellGeometricConfidence confidence 0 ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension 0))) ) :
    euclideanDyadicCubeShellMass dimension law 0 *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 ≤
      ENNReal.ofReal
        (2 * Real.sqrt dimension *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) +
            8 * (confidence + Real.log 2)) / (count : ℝ))) := by
  let mass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension 0)
  let threshold : ℝ :=
    (16 * ((2 ^ dimension : ℕ) : ℝ) +
      8 * (confidence + Real.log 2)) / (count : ℝ)
  let terminal : ℝ := 2 * Real.sqrt dimension
  have hconfidenceAt : 0 ≤ selectedShellGeometricConfidence confidence 0 := by
    unfold selectedShellGeometricConfidence
    norm_num
    exact add_nonneg hconfidence (Real.log_nonneg (by norm_num))
  have hinactiveBound :=
    Math.effectiveCount_lt_cellBudget_add_confidenceBudget_of_not_geometricEffectiveDepth_gate
      dimension hconfidenceAt hinactive
  have hcountReal : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hmass : mass ≤ threshold := by
    apply le_of_lt
    apply (lt_div_iff₀ hcountReal).2
    dsimp [mass, threshold] at hinactiveBound ⊢
    simpa [selectedShellGeometricConfidence, mul_comm] using hinactiveBound
  have hheadDepth : selectedShellGeometricEffectiveHeadDepth
      dimension cutoff count law confidence 0 =
      selectedShellGeometricEffectiveDepth dimension count law confidence 0 := by
    simp [selectedShellGeometricEffectiveHeadDepth]
  have hdepth : selectedShellGeometricEffectiveDepth dimension count law confidence 0 = 0 :=
    selectedShellGeometricEffectiveDepth_eq_zero_of_inactive
      dimension count 0 law confidence hinactive
  have hbudget :
      selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 =
        selectedShellGeometricCompactBudget dimension count law (fun _ => 0) confidence 0 := by
    unfold selectedShellGeometricCompactBudget
    rw [hheadDepth, hdepth]
  have hmassENN : euclideanDyadicCubeShellMass dimension law 0 = ENNReal.ofReal mass := by
    dsimp [mass, euclideanDyadicCubeShellMass]
    symm
    exact MeasureTheory.ofReal_measureReal (by finiteness)
  have hterminal_nonneg : 0 ≤ terminal := by
    dsimp [terminal]
    positivity
  have hmass_nonneg : 0 ≤ mass := by
    dsimp [mass]
    exact MeasureTheory.measureReal_nonneg
  calc
    euclideanDyadicCubeShellMass dimension law 0 *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 =
        ENNReal.ofReal mass *
          (ENNReal.ofReal (euclideanDyadicCubeRadius 0) * ENNReal.ofReal terminal) := by
          rw [hbudget, selectedShellGeometricCompactBudget_zeroDepth, hmassENN]
    _ = ENNReal.ofReal (euclideanDyadicCubeRadius 0) *
          ENNReal.ofReal (terminal * mass) := by
          calc
            ENNReal.ofReal mass *
                (ENNReal.ofReal (euclideanDyadicCubeRadius 0) * ENNReal.ofReal terminal) =
              ENNReal.ofReal (euclideanDyadicCubeRadius 0) *
                (ENNReal.ofReal terminal * ENNReal.ofReal mass) := by
                ac_rfl
            _ = ENNReal.ofReal (euclideanDyadicCubeRadius 0) *
                ENNReal.ofReal (terminal * mass) := by
                rw [← ENNReal.ofReal_mul hterminal_nonneg]
    _ = ENNReal.ofReal (terminal * mass) := by
          simp [euclideanDyadicCubeRadius]
    _ ≤ ENNReal.ofReal (terminal * threshold) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left hmass hterminal_nonneg
    _ = ENNReal.ofReal
        (2 * Real.sqrt dimension *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) +
            8 * (confidence + Real.log 2)) / (count : ℝ))) := by
          rfl

/--
On an active central shell in a supercritical dimension, the retained compact
cost has the same (N^{-1/d}) and confidence scales as an active noncentral
shell.  Here the source mass is bounded only by one, rather than being summed
against a radial envelope.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionGreaterTwo_active_le
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension 0))
    (hactive : 16 * ((2 ^ dimension : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension 0)) ∧
        8 * selectedShellGeometricConfidence confidence 0 ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension 0))) :
    euclideanDyadicCubeShellMass dimension law 0 *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 ≤
      ENNReal.ofReal
        ((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
            (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
          (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
            Real.sqrt count) := by
  let mass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
    (euclideanDyadicCubeShell dimension 0)
  let localRate : ℝ :=
    (2 * Real.sqrt dimension +
        Real.sqrt dimension * Real.sqrt 2 /
          (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
      ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) *
        mass ^ (1 - (dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
      (2 * Real.sqrt dimension *
        Real.sqrt (confidence + Real.log 2)) * Real.sqrt mass / Real.sqrt count
  let centralRate : ℝ :=
    (2 * Real.sqrt dimension +
        Real.sqrt dimension * Real.sqrt 2 /
          (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
      ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
        (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
      (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
        Real.sqrt count
  have hheadDepth : selectedShellGeometricEffectiveHeadDepth
      dimension cutoff count law confidence 0 =
      selectedShellGeometricEffectiveDepth dimension count law confidence 0 := by
    simp [selectedShellGeometricEffectiveHeadDepth]
  have hbudget :
      selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 =
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence 0 := by
    unfold selectedShellGeometricCompactBudget
    rw [hheadDepth]
  have hratio : 1 < Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simp only [one_mul]
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr
    have hpow : 2 ^ 2 < 2 ^ dimension :=
      Nat.pow_lt_pow_right (by norm_num) hdimension
    norm_num at hpow ⊢
    exact_mod_cast hpow
  have hden : 0 ≤ Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1 := by linarith
  have hmass_nonneg : 0 ≤ mass := by
    dsimp [mass]
    exact MeasureTheory.measureReal_nonneg
  have hmass_le_one : mass ≤ 1 := by
    dsimp [mass]
    exact measureReal_le_one
  have hdimensionTwo : 2 ≤ dimension := by omega
  have hmassPower_le_one : mass ^ (1 - (dimension : ℝ)⁻¹) ≤ 1 :=
    (Math.rpow_one_sub_inv_nat_le_sqrt dimension hdimensionTwo hmass_nonneg hmass_le_one).trans
      (Real.sqrt_le_one.mpr hmass_le_one)
  have hsqrtMass_le_one : Real.sqrt mass ≤ 1 := Real.sqrt_le_one.mpr hmass_le_one
  have hconfidenceCoefficient_nonneg :
      0 ≤ 2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2) := by
    have hconfidenceAt : 0 ≤ confidence + Real.log 2 :=
      add_nonneg hconfidence (Real.log_nonneg (by norm_num))
    positivity
  have hrate : localRate ≤ centralRate := by
    calc
      localRate =
          (2 * Real.sqrt dimension +
              Real.sqrt dimension * Real.sqrt 2 /
                (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
            ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) *
              mass ^ (1 - (dimension : ℝ)⁻¹) /
              (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
            (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) *
              Real.sqrt mass / Real.sqrt count := by
          rfl
      _ ≤
          (2 * Real.sqrt dimension +
              Real.sqrt dimension * Real.sqrt 2 /
                (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
            ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) *
              1 / (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
            (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) *
              (1 / Real.sqrt count) := by
          apply add_le_add
          · gcongr
          · calc
              (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) *
                  Real.sqrt mass / Real.sqrt count ≤
                  (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
                    Real.sqrt count := by
                    apply div_le_div_of_nonneg_right
                    · simpa using
                        (mul_le_mul_of_nonneg_left hsqrtMass_le_one hconfidenceCoefficient_nonneg)
                    · exact Real.sqrt_nonneg _
              _ = (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) *
                  (1 / Real.sqrt count) := by ring
      _ = centralRate := by
          dsimp [centralRate]
          ring
  calc
    euclideanDyadicCubeShellMass dimension law 0 *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 =
        euclideanDyadicCubeShellMass dimension law 0 *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence 0 := by
          rw [hbudget]
    _ ≤ ENNReal.ofReal (euclideanDyadicCubeRadius 0) * ENNReal.ofReal localRate := by
      dsimp [mass, localRate]
      simpa [selectedShellGeometricConfidence] using
        (euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionGreaterTwo_active_le
          dimension 0 count hdimension law confidence hcount hconfidence hshellMass hactive)
    _ = ENNReal.ofReal localRate := by
      simp [euclideanDyadicCubeRadius]
    _ ≤ ENNReal.ofReal centralRate := ENNReal.ofReal_le_ofReal hrate
    _ = ENNReal.ofReal
        ((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
            (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
          (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
            Real.sqrt count) := by
          rfl

/--
The central compact term in every supercritical dimension has an unconditional
two-branch source schedule: active effective count gives the fractional-power
rate, and a failed gate gives the exact zero-depth threshold rate.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionGreaterTwo_le
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence) :
    euclideanDyadicCubeShellMass dimension law 0 *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 ≤
      ENNReal.ofReal
        ((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
            (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
          (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
            Real.sqrt count) +
      ENNReal.ofReal
        (2 * Real.sqrt dimension *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) +
            8 * (confidence + Real.log 2)) / (count : ℝ))) := by
  by_cases hactive : 16 * ((2 ^ dimension : ℕ) : ℝ) ≤
      (count : ℝ) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension 0)) ∧
      8 * selectedShellGeometricConfidence confidence 0 ≤
        (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension 0))
  · have hshellMass : 0 <
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension 0) := by
      have hbase : 0 < 16 * ((2 ^ dimension : ℕ) : ℝ) := by positivity
      have hproduct : 0 < (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension 0)) :=
        lt_of_lt_of_le hbase hactive.1
      rcases (mul_pos_iff.mp hproduct) with hpositive | hnegative
      · exact hpositive.2
      · exact False.elim ((not_lt_of_ge (by positivity : (0 : ℝ) ≤ count)) hnegative.1)
    calc
      euclideanDyadicCubeShellMass dimension law 0 *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 ≤
          ENNReal.ofReal
            ((2 * Real.sqrt dimension +
                Real.sqrt dimension * Real.sqrt 2 /
                  (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
                (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
              (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
                Real.sqrt count) :=
        euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionGreaterTwo_active_le
          dimension cutoff count hdimension law confidence hcount hconfidence hshellMass hactive
      _ ≤ ENNReal.ofReal
            ((2 * Real.sqrt dimension +
                Real.sqrt dimension * Real.sqrt 2 /
                  (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
                (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
              (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
                Real.sqrt count) +
          ENNReal.ofReal
            (2 * Real.sqrt dimension *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + Real.log 2)) / (count : ℝ))) := le_self_add
  · calc
      euclideanDyadicCubeShellMass dimension law 0 *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 ≤
          ENNReal.ofReal
            (2 * Real.sqrt dimension *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + Real.log 2)) / (count : ℝ))) :=
        euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_of_inactive_le
          dimension cutoff count law confidence hcount hconfidence hactive
      _ ≤ ENNReal.ofReal
            ((2 * Real.sqrt dimension +
                Real.sqrt dimension * Real.sqrt 2 /
                  (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
                (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
              (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
                Real.sqrt count) +
          ENNReal.ofReal
            (2 * Real.sqrt dimension *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + Real.log 2)) / (count : ℝ))) := by
          simpa [add_comm] using
            (le_self_add (ENNReal.ofReal
              (2 * Real.sqrt dimension *
                ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                  8 * (confidence + Real.log 2)) / (count : ℝ)))))

/--
The inactive part of a finite one-dimensional noncentral head uses only its
zero-depth terminal-radius budget.  The displayed rate is obtained from the
literal complement of the selected-shell effective-count gate, rather than
from an auxiliary small-mass subset.
-/
theorem sum_selectedShellGeometricInactiveOffsets_dimensionOne_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ selectedShellGeometricInactiveOffsets 1 cutoff count law confidence,
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        (2 * Real.sqrt
          ((16 * ((2 ^ 1 : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  let offsets := selectedShellGeometricInactiveOffsets 1 cutoff count law confidence
  let threshold : ℝ :=
    (16 * ((2 ^ 1 : ℕ) : ℝ) +
      8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)
  let sourceTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      (law : Measure (EuclideanSpace ℝ (Fin 1))).real
        (euclideanDyadicCubeShell 1 (scale + 1))
  have hoffsets : offsets ⊆ Finset.range cutoff := by
    intro scale hscale
    exact (mem_selectedShellGeometricInactiveOffsets_iff
      1 cutoff count scale law confidence).mp hscale |>.1
  have hmass : ∀ scale, scale ∈ offsets →
      (law : Measure (EuclideanSpace ℝ (Fin 1))).real
        (euclideanDyadicCubeShell 1 (scale + 1)) ≤ threshold := by
    intro scale hscale
    have hinactive := (mem_selectedShellGeometricInactiveOffsets_iff
      1 cutoff count scale law confidence).mp hscale |>.2
    exact (measureReal_euclideanDyadicCubeShell_succ_lt_inactiveHeadThreshold
      1 count cutoff scale law confidence hcount hconfidence
      (hoffsets hscale) hinactive).le
  have hsourceSum :=
    sum_subset_measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_sqrt_threshold_mul_fifthOrderExponentialRadialTail
      1 cutoff law offsets hoffsets halpha hgamma hmoment hmass
  have hterm : ∀ scale, scale ∈ offsets →
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
          selectedShellGeometricCompactBudget 1 count law
            (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1) =
        ENNReal.ofReal (2 * sourceTerm scale) := by
    intro scale hscale
    have hinactive := (mem_selectedShellGeometricInactiveOffsets_iff
      1 cutoff count scale law confidence).mp hscale |>.2
    have hdepth : selectedShellGeometricEffectiveDepth 1 count law confidence (scale + 1) = 0 :=
      selectedShellGeometricEffectiveDepth_eq_zero_of_inactive
        1 count (scale + 1) law confidence hinactive
    have hbudget :
        selectedShellGeometricCompactBudget 1 count law
            (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1) =
          selectedShellGeometricCompactBudget 1 count law (fun _ => 0) confidence (scale + 1) := by
      unfold selectedShellGeometricCompactBudget
      rw [hdepth]
    have hmassENN : euclideanDyadicCubeShellMass 1 law (scale + 1) =
        ENNReal.ofReal
          ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
            (euclideanDyadicCubeShell 1 (scale + 1))) := by
      unfold euclideanDyadicCubeShellMass
      symm
      exact MeasureTheory.ofReal_measureReal (by finiteness)
    have hsource_nonneg : 0 ≤ sourceTerm scale := by
      dsimp [sourceTerm]
      exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le
        MeasureTheory.measureReal_nonneg
    rw [hbudget, selectedShellGeometricCompactBudget_zeroDepth, hmassENN]
    simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    calc
      ENNReal.ofReal
          ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
            (euclideanDyadicCubeShell 1 (scale + 1))) *
          (ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal 2) =
        ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) *
          (ENNReal.ofReal 2 * ENNReal.ofReal
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 (scale + 1))) ) := by
            ac_rfl
      _ =
          (ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 (scale + 1)))) * ENNReal.ofReal 2 := by
            ac_rfl
      _ = ENNReal.ofReal
          (euclideanDyadicCubeRadius (scale + 1) *
            (law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 (scale + 1))) * ENNReal.ofReal 2 := by
            rw [← ENNReal.ofReal_mul (euclideanDyadicCubeRadius_pos _).le]
      _ = ENNReal.ofReal (sourceTerm scale) * ENNReal.ofReal 2 := by
            rfl
      _ = ENNReal.ofReal (sourceTerm scale * 2) := by
            rw [← ENNReal.ofReal_mul hsource_nonneg]
      _ = ENNReal.ofReal (2 * sourceTerm scale) := by
            congr 1
            ring
  change (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1)) ≤ _
  calc
    (∑ scale ∈ offsets,
        euclideanDyadicCubeShellMass 1 law (scale + 1) *
          selectedShellGeometricCompactBudget 1 count law
            (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1)) =
        ∑ scale ∈ offsets, ENNReal.ofReal (2 * sourceTerm scale) := by
          apply Finset.sum_congr rfl
          intro scale hscale
          exact hterm scale hscale
    _ = ENNReal.ofReal 2 * (∑ scale ∈ offsets, ENNReal.ofReal (sourceTerm scale)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro scale _
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (∑ scale ∈ offsets, sourceTerm scale) := by
      congr 1
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro scale _
      dsimp [sourceTerm]
      exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le
        MeasureTheory.measureReal_nonneg
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal
        (Real.sqrt threshold *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      simpa [sourceTerm] using hsourceSum
    _ = ENNReal.ofReal
        (2 *
          (Real.sqrt threshold *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = ENNReal.ofReal
        (2 * Real.sqrt
          ((16 * ((2 ^ 1 : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      congr 1
      dsimp [threshold]
      ring

/--
The inactive part of a finite two-dimensional noncentral head uses the same
literal failed-gate threshold and its exact zero-depth terminal-radius cost.
Only the dimension-dependent terminal constant changes from the subcritical
case.
-/
theorem sum_selectedShellGeometricInactiveOffsets_dimensionTwo_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ selectedShellGeometricInactiveOffsets 2 cutoff count law confidence,
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        (2 * Real.sqrt 2 * Real.sqrt
          ((16 * ((2 ^ 2 : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  let offsets := selectedShellGeometricInactiveOffsets 2 cutoff count law confidence
  let threshold : ℝ :=
    (16 * ((2 ^ 2 : ℕ) : ℝ) +
      8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)
  let terminal : ℝ := 2 * Real.sqrt 2
  let sourceTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      (law : Measure (EuclideanSpace ℝ (Fin 2))).real
        (euclideanDyadicCubeShell 2 (scale + 1))
  have hoffsets : offsets ⊆ Finset.range cutoff := by
    intro scale hscale
    exact (mem_selectedShellGeometricInactiveOffsets_iff
      2 cutoff count scale law confidence).mp hscale |>.1
  have hmass : ∀ scale, scale ∈ offsets →
      (law : Measure (EuclideanSpace ℝ (Fin 2))).real
        (euclideanDyadicCubeShell 2 (scale + 1)) ≤ threshold := by
    intro scale hscale
    have hinactive := (mem_selectedShellGeometricInactiveOffsets_iff
      2 cutoff count scale law confidence).mp hscale |>.2
    exact (measureReal_euclideanDyadicCubeShell_succ_lt_inactiveHeadThreshold
      2 count cutoff scale law confidence hcount hconfidence
      (hoffsets hscale) hinactive).le
  have hsourceSum :=
    sum_subset_measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_sqrt_threshold_mul_fifthOrderExponentialRadialTail
      2 cutoff law offsets hoffsets halpha hgamma hmoment hmass
  have hterminal_nonneg : 0 ≤ terminal := by
    dsimp [terminal]
    positivity
  have hterm : ∀ scale, scale ∈ offsets →
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
          selectedShellGeometricCompactBudget 2 count law
            (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1) =
        ENNReal.ofReal (terminal * sourceTerm scale) := by
    intro scale hscale
    have hinactive := (mem_selectedShellGeometricInactiveOffsets_iff
      2 cutoff count scale law confidence).mp hscale |>.2
    have hdepth : selectedShellGeometricEffectiveDepth 2 count law confidence (scale + 1) = 0 :=
      selectedShellGeometricEffectiveDepth_eq_zero_of_inactive
        2 count (scale + 1) law confidence hinactive
    have hbudget :
        selectedShellGeometricCompactBudget 2 count law
            (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1) =
          selectedShellGeometricCompactBudget 2 count law (fun _ => 0) confidence (scale + 1) := by
      unfold selectedShellGeometricCompactBudget
      rw [hdepth]
    have hmassENN : euclideanDyadicCubeShellMass 2 law (scale + 1) =
        ENNReal.ofReal
          ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
            (euclideanDyadicCubeShell 2 (scale + 1))) := by
      unfold euclideanDyadicCubeShellMass
      symm
      exact MeasureTheory.ofReal_measureReal (by finiteness)
    have hsource_nonneg : 0 ≤ sourceTerm scale := by
      dsimp [sourceTerm]
      exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le
        MeasureTheory.measureReal_nonneg
    rw [hbudget, selectedShellGeometricCompactBudget_zeroDepth, hmassENN]
    change ENNReal.ofReal
        ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
          (euclideanDyadicCubeShell 2 (scale + 1))) *
        (ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal terminal) = _
    calc
      ENNReal.ofReal
          ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
            (euclideanDyadicCubeShell 2 (scale + 1))) *
          (ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal terminal) =
        ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) *
          (ENNReal.ofReal terminal * ENNReal.ofReal
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 (scale + 1))) ) := by
            ac_rfl
      _ =
          (ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 (scale + 1)))) * ENNReal.ofReal terminal := by
            ac_rfl
      _ = ENNReal.ofReal
          (euclideanDyadicCubeRadius (scale + 1) *
            (law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 (scale + 1))) * ENNReal.ofReal terminal := by
            rw [← ENNReal.ofReal_mul (euclideanDyadicCubeRadius_pos _).le]
      _ = ENNReal.ofReal (sourceTerm scale) * ENNReal.ofReal terminal := by
            rfl
      _ = ENNReal.ofReal (sourceTerm scale * terminal) := by
            rw [← ENNReal.ofReal_mul hsource_nonneg]
      _ = ENNReal.ofReal (terminal * sourceTerm scale) := by
            congr 1
            ring
  change (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1)) ≤ _
  calc
    (∑ scale ∈ offsets,
        euclideanDyadicCubeShellMass 2 law (scale + 1) *
          selectedShellGeometricCompactBudget 2 count law
            (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1)) =
        ∑ scale ∈ offsets, ENNReal.ofReal (terminal * sourceTerm scale) := by
          apply Finset.sum_congr rfl
          intro scale hscale
          exact hterm scale hscale
    _ = ENNReal.ofReal terminal * (∑ scale ∈ offsets, ENNReal.ofReal (sourceTerm scale)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro scale _
      rw [ENNReal.ofReal_mul hterminal_nonneg]
    _ = ENNReal.ofReal terminal * ENNReal.ofReal (∑ scale ∈ offsets, sourceTerm scale) := by
      congr 1
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro scale _
      dsimp [sourceTerm]
      exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le
        MeasureTheory.measureReal_nonneg
    _ ≤ ENNReal.ofReal terminal * ENNReal.ofReal
        (Real.sqrt threshold *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      simpa [sourceTerm] using hsourceSum
    _ = ENNReal.ofReal
        (terminal *
          (Real.sqrt threshold *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
      rw [← ENNReal.ofReal_mul hterminal_nonneg]
    _ = ENNReal.ofReal
        (2 * Real.sqrt 2 * Real.sqrt
          ((16 * ((2 ^ 2 : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      congr 1
      dsimp [terminal, threshold]
      ring

/--
The inactive part of a supercritical-dimensional finite head uses the literal
failed-gate threshold and the exact zero-depth terminal-radius budget.  It is
dimension-uniform apart from that terminal constant and threshold.
-/
theorem sum_selectedShellGeometricInactiveOffsets_dimensionGreaterTwo_le
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ selectedShellGeometricInactiveOffsets dimension cutoff count law confidence,
      euclideanDyadicCubeShellMass dimension law (scale + 1) *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        (2 * Real.sqrt dimension * Real.sqrt
          ((16 * ((2 ^ dimension : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  let offsets := selectedShellGeometricInactiveOffsets dimension cutoff count law confidence
  let threshold : ℝ :=
    (16 * ((2 ^ dimension : ℕ) : ℝ) +
      8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)
  let terminal : ℝ := 2 * Real.sqrt dimension
  let sourceTerm : ℕ → ℝ := fun scale =>
    euclideanDyadicCubeRadius (scale + 1) *
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1))
  have hoffsets : offsets ⊆ Finset.range cutoff := by
    intro scale hscale
    exact (mem_selectedShellGeometricInactiveOffsets_iff
      dimension cutoff count scale law confidence).mp hscale |>.1
  have hmass : ∀ scale, scale ∈ offsets →
      (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension (scale + 1)) ≤ threshold := by
    intro scale hscale
    have hinactive := (mem_selectedShellGeometricInactiveOffsets_iff
      dimension cutoff count scale law confidence).mp hscale |>.2
    exact (measureReal_euclideanDyadicCubeShell_succ_lt_inactiveHeadThreshold
      dimension count cutoff scale law confidence hcount hconfidence
      (hoffsets hscale) hinactive).le
  have hsourceSum :=
    sum_subset_measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_sqrt_threshold_mul_fifthOrderExponentialRadialTail
      dimension cutoff law offsets hoffsets halpha hgamma hmoment hmass
  have hterminal_nonneg : 0 ≤ terminal := by
    dsimp [terminal]
    positivity
  have hterm : ∀ scale, scale ∈ offsets →
      euclideanDyadicCubeShellMass dimension law (scale + 1) *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1) =
        ENNReal.ofReal (terminal * sourceTerm scale) := by
    intro scale hscale
    have hinactive := (mem_selectedShellGeometricInactiveOffsets_iff
      dimension cutoff count scale law confidence).mp hscale |>.2
    have hdepth : selectedShellGeometricEffectiveDepth dimension count law confidence (scale + 1) = 0 :=
      selectedShellGeometricEffectiveDepth_eq_zero_of_inactive
        dimension count (scale + 1) law confidence hinactive
    have hbudget :
        selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1) =
          selectedShellGeometricCompactBudget dimension count law (fun _ => 0) confidence (scale + 1) := by
      unfold selectedShellGeometricCompactBudget
      rw [hdepth]
    have hmassENN : euclideanDyadicCubeShellMass dimension law (scale + 1) =
        ENNReal.ofReal
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) := by
      unfold euclideanDyadicCubeShellMass
      symm
      exact MeasureTheory.ofReal_measureReal (by finiteness)
    have hsource_nonneg : 0 ≤ sourceTerm scale := by
      dsimp [sourceTerm]
      exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le
        MeasureTheory.measureReal_nonneg
    rw [hbudget, selectedShellGeometricCompactBudget_zeroDepth, hmassENN]
    change ENNReal.ofReal
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (scale + 1))) *
        (ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal terminal) = _
    calc
      ENNReal.ofReal
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (scale + 1))) *
          (ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal terminal) =
        ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) *
          (ENNReal.ofReal terminal * ENNReal.ofReal
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) ) := by
            ac_rfl
      _ =
          (ENNReal.ofReal (euclideanDyadicCubeRadius (scale + 1)) * ENNReal.ofReal
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1)))) * ENNReal.ofReal terminal := by
            ac_rfl
      _ = ENNReal.ofReal
          (euclideanDyadicCubeRadius (scale + 1) *
            (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension (scale + 1))) * ENNReal.ofReal terminal := by
            rw [← ENNReal.ofReal_mul (euclideanDyadicCubeRadius_pos _).le]
      _ = ENNReal.ofReal (sourceTerm scale) * ENNReal.ofReal terminal := by
            rfl
      _ = ENNReal.ofReal (sourceTerm scale * terminal) := by
            rw [← ENNReal.ofReal_mul hsource_nonneg]
      _ = ENNReal.ofReal (terminal * sourceTerm scale) := by
            congr 1
            ring
  change (∑ scale ∈ offsets,
      euclideanDyadicCubeShellMass dimension law (scale + 1) *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1)) ≤ _
  calc
    (∑ scale ∈ offsets,
        euclideanDyadicCubeShellMass dimension law (scale + 1) *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1)) =
        ∑ scale ∈ offsets, ENNReal.ofReal (terminal * sourceTerm scale) := by
          apply Finset.sum_congr rfl
          intro scale hscale
          exact hterm scale hscale
    _ = ENNReal.ofReal terminal * (∑ scale ∈ offsets, ENNReal.ofReal (sourceTerm scale)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro scale _
      rw [ENNReal.ofReal_mul hterminal_nonneg]
    _ = ENNReal.ofReal terminal * ENNReal.ofReal (∑ scale ∈ offsets, sourceTerm scale) := by
      congr 1
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro scale _
      dsimp [sourceTerm]
      exact mul_nonneg (euclideanDyadicCubeRadius_pos _).le
        MeasureTheory.measureReal_nonneg
    _ ≤ ENNReal.ofReal terminal * ENNReal.ofReal
        (Real.sqrt threshold *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      simpa [sourceTerm] using hsourceSum
    _ = ENNReal.ofReal
        (terminal *
          (Real.sqrt threshold *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
      rw [← ENNReal.ofReal_mul hterminal_nonneg]
    _ = ENNReal.ofReal
        (2 * Real.sqrt dimension * Real.sqrt
          ((16 * ((2 ^ dimension : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
      congr 1
      dsimp [terminal, threshold]
      ring

/--
The finite noncentral critical-dimensional source head is the literal
active/inactive selected-shell partition.  The active term retains the global
logarithmic depth selector, and the inactive term is controlled by the
failed-gate mass threshold.
-/
theorem sum_range_selectedShellGeometricCompactBudget_dimensionTwo_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ Finset.range cutoff,
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        (((32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
      ENNReal.ofReal
        (2 * Real.sqrt 2 * Real.sqrt
          ((16 * ((2 ^ 2 : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  rw [sum_range_eq_sum_selectedShellGeometricActiveOffsets_add_inactiveOffsets
    2 cutoff count law confidence
    (fun scale =>
      euclideanDyadicCubeShellMass 2 law (scale + 1) *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence (scale + 1))]
  apply add_le_add
  · exact sum_selectedShellGeometricActiveOffsets_dimensionTwo_le
      cutoff count law hcount hconfidence halpha hgamma hmoment
  · exact sum_selectedShellGeometricInactiveOffsets_dimensionTwo_le
      cutoff count law hcount hconfidence halpha hgamma hmoment

/--
The finite noncentral supercritical-dimensional source head is its literal
active/inactive selected-shell partition.  The active part retains the
fractional (N^{-1/d}) scale, while the inactive part is governed by the
failed-gate square-root threshold.
-/
theorem sum_range_selectedShellGeometricCompactBudget_dimensionGreaterTwo_le
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ Finset.range cutoff,
      euclideanDyadicCubeShellMass dimension law (scale + 1) *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        (((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
          (2 * Real.sqrt dimension *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
        (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
      ENNReal.ofReal
        (2 * Real.sqrt dimension * Real.sqrt
          ((16 * ((2 ^ dimension : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  rw [sum_range_eq_sum_selectedShellGeometricActiveOffsets_add_inactiveOffsets
    dimension cutoff count law confidence
    (fun scale =>
      euclideanDyadicCubeShellMass dimension law (scale + 1) *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveDepth dimension count law confidence) confidence (scale + 1))]
  apply add_le_add
  · exact sum_selectedShellGeometricActiveOffsets_dimensionGreaterTwo_le
      dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment
  · exact sum_selectedShellGeometricInactiveOffsets_dimensionGreaterTwo_le
      dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment

/--
The finite noncentral one-dimensional source head is the sum of its literal
active and inactive gate components.  Its two displayed bounds are kept
separate because the active term has the sharp inverse-count contribution
whereas the inactive term is controlled by the failed-gate mass threshold.
-/
theorem sum_range_selectedShellGeometricCompactBudget_dimensionOne_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ scale ∈ Finset.range cutoff,
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1)) ≤
      ENNReal.ofReal
        ((128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
          ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
      ENNReal.ofReal
        (2 * Real.sqrt
          ((16 * ((2 ^ 1 : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) := by
  rw [sum_range_eq_sum_selectedShellGeometricActiveOffsets_add_inactiveOffsets
    1 cutoff count law confidence
    (fun scale =>
      euclideanDyadicCubeShellMass 1 law (scale + 1) *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence (scale + 1))]
  apply add_le_add
  · exact sum_selectedShellGeometricActiveOffsets_dimensionOne_le
      cutoff count law hcount hconfidence halpha hgamma hmoment
  · exact sum_selectedShellGeometricInactiveOffsets_dimensionOne_le
      cutoff count law hcount hconfidence halpha hgamma hmoment

/--
The exact one-dimensional retained head is its central-shell compact term plus
the compiled active/inactive noncentral bound.  The central term remains
explicit: its mass-concentration allocation is a separate source issue and
must not be absorbed into the successor-shell argument.
-/
theorem selectedShellGeometricCompactHeadBudget_dimensionOne_le_central_add_noncentral
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    selectedShellGeometricCompactHeadBudget 1 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence ≤
      euclideanDyadicCubeShellMass 1 law 0 *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 +
        (ENNReal.ofReal
          ((128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
            ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
              2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
              Real.sqrt count) *
              (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        ENNReal.ofReal
          (2 * Real.sqrt
            ((16 * ((2 ^ 1 : ℕ) : ℝ) +
              8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
  unfold selectedShellGeometricCompactHeadBudget
  calc
    (∑ shell ∈ Finset.range (cutoff + 1),
        euclideanDyadicCubeShellMass 1 law shell *
          selectedShellGeometricCompactBudget 1 count law
            (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence)
              confidence shell) =
        (∑ scale ∈ Finset.range cutoff,
          euclideanDyadicCubeShellMass 1 law (scale + 1) *
            selectedShellGeometricCompactBudget 1 count law
              (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence)
                confidence (scale + 1)) +
          euclideanDyadicCubeShellMass 1 law 0 *
            selectedShellGeometricCompactBudget 1 count law
              (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 := by
          rw [Finset.sum_range_succ']
    _ = euclideanDyadicCubeShellMass 1 law 0 *
          selectedShellGeometricCompactBudget 1 count law
            (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 +
        (∑ scale ∈ Finset.range cutoff,
          euclideanDyadicCubeShellMass 1 law (scale + 1) *
            selectedShellGeometricCompactBudget 1 count law
              (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence)
                confidence (scale + 1)) := by
          ac_rfl
    _ = euclideanDyadicCubeShellMass 1 law 0 *
          selectedShellGeometricCompactBudget 1 count law
            (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 +
        (∑ scale ∈ Finset.range cutoff,
          euclideanDyadicCubeShellMass 1 law (scale + 1) *
            selectedShellGeometricCompactBudget 1 count law
              (selectedShellGeometricEffectiveDepth 1 count law confidence)
                confidence (scale + 1)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro scale hscale
          simp only [selectedShellGeometricCompactBudget]
          rw [selectedShellGeometricEffectiveHeadDepth_succ_eq
            1 cutoff count scale law confidence hscale]
    _ ≤ euclideanDyadicCubeShellMass 1 law 0 *
          selectedShellGeometricCompactBudget 1 count law
            (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 +
        (ENNReal.ofReal
          ((128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
            ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
              2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
              Real.sqrt count) *
              (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        ENNReal.ofReal
          (2 * Real.sqrt
            ((16 * ((2 ^ 1 : ℕ) : ℝ) +
              8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
          apply add_le_add_right
          exact sum_range_selectedShellGeometricCompactBudget_dimensionOne_le
            cutoff count law hcount hconfidence halpha hgamma hmoment

/--
The exact two-dimensional retained head is its central-shell compact term
plus the compiled active/inactive noncentral bound.  As in dimension one, the
central term is kept explicit until its own source schedule is chosen.
-/
theorem selectedShellGeometricCompactHeadBudget_dimensionTwo_le_central_add_noncentral
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    selectedShellGeometricCompactHeadBudget 2 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence ≤
      euclideanDyadicCubeShellMass 2 law 0 *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 +
        (ENNReal.ofReal
          (((32 * Real.sqrt 2 +
              4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
              2 * Real.sqrt 2 *
                Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        ENNReal.ofReal
          (2 * Real.sqrt 2 * Real.sqrt
            ((16 * ((2 ^ 2 : ℕ) : ℝ) +
              8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
  unfold selectedShellGeometricCompactHeadBudget
  calc
    (∑ shell ∈ Finset.range (cutoff + 1),
        euclideanDyadicCubeShellMass 2 law shell *
          selectedShellGeometricCompactBudget 2 count law
            (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence)
              confidence shell) =
        (∑ scale ∈ Finset.range cutoff,
          euclideanDyadicCubeShellMass 2 law (scale + 1) *
            selectedShellGeometricCompactBudget 2 count law
              (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence)
                confidence (scale + 1)) +
          euclideanDyadicCubeShellMass 2 law 0 *
            selectedShellGeometricCompactBudget 2 count law
              (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 := by
          rw [Finset.sum_range_succ']
    _ = euclideanDyadicCubeShellMass 2 law 0 *
          selectedShellGeometricCompactBudget 2 count law
            (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 +
        (∑ scale ∈ Finset.range cutoff,
          euclideanDyadicCubeShellMass 2 law (scale + 1) *
            selectedShellGeometricCompactBudget 2 count law
              (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence)
                confidence (scale + 1)) := by
          ac_rfl
    _ = euclideanDyadicCubeShellMass 2 law 0 *
          selectedShellGeometricCompactBudget 2 count law
            (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 +
        (∑ scale ∈ Finset.range cutoff,
          euclideanDyadicCubeShellMass 2 law (scale + 1) *
            selectedShellGeometricCompactBudget 2 count law
              (selectedShellGeometricEffectiveDepth 2 count law confidence)
                confidence (scale + 1)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro scale hscale
          simp only [selectedShellGeometricCompactBudget]
          rw [selectedShellGeometricEffectiveHeadDepth_succ_eq
            2 cutoff count scale law confidence hscale]
    _ ≤ euclideanDyadicCubeShellMass 2 law 0 *
          selectedShellGeometricCompactBudget 2 count law
            (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 +
        (ENNReal.ofReal
          (((32 * Real.sqrt 2 +
              4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
              2 * Real.sqrt 2 *
                Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        ENNReal.ofReal
          (2 * Real.sqrt 2 * Real.sqrt
            ((16 * ((2 ^ 2 : ℕ) : ℝ) +
              8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
          apply add_le_add_right
          exact sum_range_selectedShellGeometricCompactBudget_dimensionTwo_le
            cutoff count law hcount hconfidence halpha hgamma hmoment

/--
The exact supercritical-dimensional retained head is its central-shell compact
term plus the compiled active/inactive noncentral bound.  The central term is
deliberately kept explicit until a source-faithful central allocation is
selected by the full concentration schedule.
-/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_central_add_noncentral
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      euclideanDyadicCubeShellMass dimension law 0 *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 +
        (ENNReal.ofReal
          (((2 * Real.sqrt dimension +
              Real.sqrt dimension * Real.sqrt 2 /
                (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
            (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
            (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
            (2 * Real.sqrt dimension *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        ENNReal.ofReal
          (2 * Real.sqrt dimension * Real.sqrt
            ((16 * ((2 ^ dimension : ℕ) : ℝ) +
              8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
  unfold selectedShellGeometricCompactHeadBudget
  calc
    (∑ shell ∈ Finset.range (cutoff + 1),
        euclideanDyadicCubeShellMass dimension law shell *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
              confidence shell) =
        (∑ scale ∈ Finset.range cutoff,
          euclideanDyadicCubeShellMass dimension law (scale + 1) *
            selectedShellGeometricCompactBudget dimension count law
              (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
                confidence (scale + 1)) +
          euclideanDyadicCubeShellMass dimension law 0 *
            selectedShellGeometricCompactBudget dimension count law
              (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 := by
          rw [Finset.sum_range_succ']
    _ = euclideanDyadicCubeShellMass dimension law 0 *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 +
        (∑ scale ∈ Finset.range cutoff,
          euclideanDyadicCubeShellMass dimension law (scale + 1) *
            selectedShellGeometricCompactBudget dimension count law
              (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
                confidence (scale + 1)) := by
          ac_rfl
    _ = euclideanDyadicCubeShellMass dimension law 0 *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 +
        (∑ scale ∈ Finset.range cutoff,
          euclideanDyadicCubeShellMass dimension law (scale + 1) *
            selectedShellGeometricCompactBudget dimension count law
              (selectedShellGeometricEffectiveDepth dimension count law confidence)
                confidence (scale + 1)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro scale hscale
          simp only [selectedShellGeometricCompactBudget]
          rw [selectedShellGeometricEffectiveHeadDepth_succ_eq
            dimension cutoff count scale law confidence hscale]
    _ ≤ euclideanDyadicCubeShellMass dimension law 0 *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 +
        (ENNReal.ofReal
          (((2 * Real.sqrt dimension +
              Real.sqrt dimension * Real.sqrt 2 /
                (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
            (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
            (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
            (2 * Real.sqrt dimension *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        ENNReal.ofReal
          (2 * Real.sqrt dimension * Real.sqrt
            ((16 * ((2 ^ dimension : ℕ) : ℝ) +
              8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
          apply add_le_add_right
          exact sum_range_selectedShellGeometricCompactBudget_dimensionGreaterTwo_le
            dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment

/--
The complete supercritical finite head has an explicit deterministic schedule:
the central active/inactive alternatives and the already summed noncentral
active/inactive contributions are all visible.  This is the source-head bound
fed into the all-shell concentration event.
-/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_scheduled
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      (ENNReal.ofReal
          ((2 * Real.sqrt dimension +
              Real.sqrt dimension * Real.sqrt 2 /
                (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
            ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
              (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
            (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
              Real.sqrt count) +
        ENNReal.ofReal
          (2 * Real.sqrt dimension *
            ((16 * ((2 ^ dimension : ℕ) : ℝ) +
              8 * (confidence + Real.log 2)) / (count : ℝ)))) +
      (ENNReal.ofReal
          (((2 * Real.sqrt dimension +
              Real.sqrt dimension * Real.sqrt 2 /
                (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
            (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
            (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
            (2 * Real.sqrt dimension *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        ENNReal.ofReal
          (2 * Real.sqrt dimension * Real.sqrt
            ((16 * ((2 ^ dimension : ℕ) : ℝ) +
              8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
  calc
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
        euclideanDyadicCubeShellMass dimension law 0 *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 +
          (ENNReal.ofReal
            (((2 * Real.sqrt dimension +
                Real.sqrt dimension * Real.sqrt 2 /
                  (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
              (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
              (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
              (2 * Real.sqrt dimension *
                Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
              (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
          ENNReal.ofReal
            (2 * Real.sqrt dimension * Real.sqrt
              ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
              (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) :=
      selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_central_add_noncentral
        dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment
    _ ≤
        (ENNReal.ofReal
            ((2 * Real.sqrt dimension +
                Real.sqrt dimension * Real.sqrt 2 /
                  (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
                (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
              (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
                Real.sqrt count) +
          ENNReal.ofReal
            (2 * Real.sqrt dimension *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + Real.log 2)) / (count : ℝ)))) +
        (ENNReal.ofReal
            (((2 * Real.sqrt dimension +
                Real.sqrt dimension * Real.sqrt 2 /
                  (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
              (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
              (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
              (2 * Real.sqrt dimension *
                Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count) *
              (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
          ENNReal.ofReal
            (2 * Real.sqrt dimension * Real.sqrt
              ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
              (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
          apply add_le_add_left
          exact euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionGreaterTwo_le
            dimension cutoff count hdimension law confidence hcount hconfidence

/--
An active central one-dimensional shell has the same inverse-count plus
square-root-confidence rate as the noncentral active calculation; its source
mass is bounded by one instead of being summed radially.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionOne_active_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin 1))).real
      (euclideanDyadicCubeShell 1 0))
    (hactive : 16 * ((2 ^ 1 : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 0)) ∧
        8 * selectedShellGeometricConfidence confidence 0 ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
              (euclideanDyadicCubeShell 1 0))) :
    euclideanDyadicCubeShellMass 1 law 0 *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 ≤
      ENNReal.ofReal
        (128 / (count : ℝ) +
          (2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count) := by
  let mass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin 1))).real
    (euclideanDyadicCubeShell 1 0)
  let localRate : ℝ := 128 / (count : ℝ) +
    (2 * (1 / (1 - 1 / Real.sqrt 2)) +
      2 * Real.sqrt (confidence + Real.log 2)) * Real.sqrt mass / Real.sqrt count
  let centralRate : ℝ := 128 / (count : ℝ) +
    (2 * (1 / (1 - 1 / Real.sqrt 2)) +
      2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count
  have hheadDepth : selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence 0 =
      selectedShellGeometricEffectiveDepth 1 count law confidence 0 := by
    simp [selectedShellGeometricEffectiveHeadDepth]
  have hbudget :
      selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 =
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence 0 := by
    unfold selectedShellGeometricCompactBudget
    rw [hheadDepth]
  have hmass_le_one : mass ≤ 1 := by
    dsimp [mass]
    exact measureReal_le_one
  have hsqrtMass_le_one : Real.sqrt mass ≤ 1 := Real.sqrt_le_one.mpr hmass_le_one
  have hcoefficient_nonneg : 0 ≤
      2 * (1 / (1 - 1 / Real.sqrt 2)) +
        2 * Real.sqrt (confidence + Real.log 2) := by
    have hsqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hinv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
      apply (div_lt_iff₀ hsqrt_two_pos).2
      simpa using Real.one_lt_sqrt_two
    have hden : 0 < 1 - 1 / Real.sqrt 2 := by linarith
    have hconfidenceAt : 0 ≤ confidence + Real.log 2 :=
      add_nonneg hconfidence (Real.log_nonneg (by norm_num))
    positivity
  have hfluctuation :
      (2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + Real.log 2)) * Real.sqrt mass / Real.sqrt count ≤
        (2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count := by
    apply div_le_div_of_nonneg_right
    · simpa using mul_le_mul_of_nonneg_left hsqrtMass_le_one hcoefficient_nonneg
    · exact Real.sqrt_nonneg _
  have hrate : localRate ≤ centralRate := by
    dsimp [localRate, centralRate]
    exact add_le_add (le_refl _) hfluctuation
  calc
    euclideanDyadicCubeShellMass 1 law 0 *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 =
        euclideanDyadicCubeShellMass 1 law 0 *
          selectedShellGeometricCompactBudget 1 count law
            (selectedShellGeometricEffectiveDepth 1 count law confidence) confidence 0 := by
          rw [hbudget]
    _ ≤ ENNReal.ofReal (euclideanDyadicCubeRadius 0) * ENNReal.ofReal localRate := by
      dsimp [mass, localRate]
      simpa [selectedShellGeometricConfidence] using
        (euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionOne_active_le
          0 count law confidence hcount hconfidence hshellMass hactive)
    _ = ENNReal.ofReal localRate := by
      simp [euclideanDyadicCubeRadius]
    _ ≤ ENNReal.ofReal centralRate := ENNReal.ofReal_le_ofReal hrate
    _ = ENNReal.ofReal
        (128 / (count : ℝ) +
          (2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count) := by rfl

/--
Any central-shell active estimate combines with the literal inactive branch
through one reusable gate split.  This keeps the source mass condition and
the zero-depth fallback synchronized across all dimension regimes.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_le_of_active_or_inactive
    (dimension cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (activeBudget : ℝ≥0∞)
    (hactive :
      (16 * ((2 ^ dimension : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension 0)) ∧
        8 * selectedShellGeometricConfidence confidence 0 ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension 0))) →
      euclideanDyadicCubeShellMass dimension law 0 *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 ≤
        activeBudget) :
    euclideanDyadicCubeShellMass dimension law 0 *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 ≤
      activeBudget +
        ENNReal.ofReal
          (2 * Real.sqrt dimension *
            ((16 * ((2 ^ dimension : ℕ) : ℝ) +
              8 * (confidence + Real.log 2)) / (count : ℝ))) := by
  by_cases hgate : 16 * ((2 ^ dimension : ℕ) : ℝ) ≤
      (count : ℝ) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension 0)) ∧
      8 * selectedShellGeometricConfidence confidence 0 ≤
        (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension 0))
  · exact (hactive hgate).trans le_self_add
  · calc
      euclideanDyadicCubeShellMass dimension law 0 *
          selectedShellGeometricCompactBudget dimension count law
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 ≤
          ENNReal.ofReal
            (2 * Real.sqrt dimension *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + Real.log 2)) / (count : ℝ))) :=
        euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_of_inactive_le
          dimension cutoff count law confidence hcount hconfidence hgate
      _ ≤ activeBudget +
          ENNReal.ofReal
            (2 * Real.sqrt dimension *
              ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + Real.log 2)) / (count : ℝ))) := by
          simpa [add_comm] using
            (le_self_add (ENNReal.ofReal
              (2 * Real.sqrt dimension *
                ((16 * ((2 ^ dimension : ℕ) : ℝ) +
                  8 * (confidence + Real.log 2)) / (count : ℝ)))))

/--
The central one-dimensional shell has a fully explicit active/inactive
schedule, ready to be combined with the already compiled noncentral head.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionOne_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence) :
    euclideanDyadicCubeShellMass 1 law 0 *
        selectedShellGeometricCompactBudget 1 count law
          (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 ≤
      ENNReal.ofReal
        (128 / (count : ℝ) +
          (2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count) +
      ENNReal.ofReal
        (2 * Real.sqrt 1 *
          ((16 * ((2 ^ 1 : ℕ) : ℝ) +
            8 * (confidence + Real.log 2)) / (count : ℝ))) := by
  have hschedule :
      euclideanDyadicCubeShellMass 1 law 0 *
          selectedShellGeometricCompactBudget 1 count law
            (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence 0 ≤
        ENNReal.ofReal
          (128 / (count : ℝ) +
            (2 * (1 / (1 - 1 / Real.sqrt 2)) +
              2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count) +
        ENNReal.ofReal
          (2 * Real.sqrt ((1 : ℕ) : ℝ) *
            ((16 * ((2 ^ 1 : ℕ) : ℝ) +
              8 * (confidence + Real.log 2)) / (count : ℝ))) := by
    apply euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_le_of_active_or_inactive
      1 cutoff count law confidence hcount hconfidence
      (ENNReal.ofReal
        (128 / (count : ℝ) +
          (2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count))
    intro hactive
    have hshellMass : 0 <
        (law : Measure (EuclideanSpace ℝ (Fin 1))).real
          (euclideanDyadicCubeShell 1 0) := by
      have hbase : 0 < 16 * ((2 ^ 1 : ℕ) : ℝ) := by positivity
      have hproduct : 0 < (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin 1))).real
            (euclideanDyadicCubeShell 1 0)) := lt_of_lt_of_le hbase hactive.1
      rcases (mul_pos_iff.mp hproduct) with hpositive | hnegative
      · exact hpositive.2
      · exact False.elim ((not_lt_of_ge (by positivity : (0 : ℝ) ≤ count)) hnegative.1)
    exact euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionOne_active_le
      cutoff count law confidence hcount hconfidence hshellMass hactive
  simpa using hschedule

/--
An active central critical-dimensional shell is controlled by the full-count
floor-log depth.  Its local square-root source mass is at most one, so the
same explicit logarithmic rate used for the noncentral head applies.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionTwo_active_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hshellMass : 0 < (law : Measure (EuclideanSpace ℝ (Fin 2))).real
      (euclideanDyadicCubeShell 2 0))
    (hactive : 16 * ((2 ^ 2 : ℕ) : ℝ) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 0)) ∧
        8 * selectedShellGeometricConfidence confidence 0 ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
              (euclideanDyadicCubeShell 2 0))) :
    euclideanDyadicCubeShellMass 2 law 0 *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 ≤
      ENNReal.ofReal
        ((32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)) /
          Real.sqrt count) := by
  let mass : ℝ := (law : Measure (EuclideanSpace ℝ (Fin 2))).real
    (euclideanDyadicCubeShell 2 0)
  let localDepth := selectedShellGeometricEffectiveDepth 2 count law confidence 0
  let globalDepth := Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)
  let localCoefficient : ℝ :=
    32 * Real.sqrt 2 + 4 * localDepth +
      2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)
  let globalCoefficient : ℝ :=
    32 * Real.sqrt 2 + 4 * globalDepth +
      2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)
  let localRate : ℝ := localCoefficient * Real.sqrt mass / Real.sqrt count
  let centralRate : ℝ := globalCoefficient / Real.sqrt count
  have hheadDepth : selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence 0 =
      selectedShellGeometricEffectiveDepth 2 count law confidence 0 := by
    simp [selectedShellGeometricEffectiveHeadDepth]
  have hbudget :
      selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 =
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence 0 := by
    unfold selectedShellGeometricCompactBudget
    rw [hheadDepth]
  have hdepth : localDepth ≤ globalDepth := by
    dsimp [localDepth, globalDepth]
    exact selectedShellGeometricEffectiveDepth_le_globalCountDepth
      2 count 0 law confidence (by omega)
  have hmass_le_one : mass ≤ 1 := by
    dsimp [mass]
    exact measureReal_le_one
  have hsqrtMass_le_one : Real.sqrt mass ≤ 1 := Real.sqrt_le_one.mpr hmass_le_one
  have hglobalCoefficient_nonneg : 0 ≤ globalCoefficient := by
    dsimp [globalCoefficient]
    have hconfidenceAt : 0 ≤ confidence + Real.log 2 :=
      add_nonneg hconfidence (Real.log_nonneg (by norm_num))
    positivity
  have hcoefficient : localCoefficient ≤ globalCoefficient := by
    dsimp [localCoefficient, globalCoefficient]
    gcongr
  have hproduct : localCoefficient * Real.sqrt mass ≤ globalCoefficient := by
    calc
      localCoefficient * Real.sqrt mass ≤ globalCoefficient * Real.sqrt mass :=
        mul_le_mul_of_nonneg_right hcoefficient (Real.sqrt_nonneg _)
      _ ≤ globalCoefficient * 1 :=
        mul_le_mul_of_nonneg_left hsqrtMass_le_one hglobalCoefficient_nonneg
      _ = globalCoefficient := by ring
  have hrate : localRate ≤ centralRate := by
    dsimp [localRate, centralRate]
    exact div_le_div_of_nonneg_right hproduct (Real.sqrt_nonneg _)
  calc
    euclideanDyadicCubeShellMass 2 law 0 *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 =
        euclideanDyadicCubeShellMass 2 law 0 *
          selectedShellGeometricCompactBudget 2 count law
            (selectedShellGeometricEffectiveDepth 2 count law confidence) confidence 0 := by
          rw [hbudget]
    _ ≤ ENNReal.ofReal (euclideanDyadicCubeRadius 0) * ENNReal.ofReal localRate := by
      dsimp [mass, localDepth, localCoefficient, localRate]
      simpa [selectedShellGeometricConfidence] using
        (euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactBudget_dimensionTwo_active_le
          0 count law confidence hcount hconfidence hshellMass hactive)
    _ = ENNReal.ofReal localRate := by
      simp [euclideanDyadicCubeRadius]
    _ ≤ ENNReal.ofReal centralRate := ENNReal.ofReal_le_ofReal hrate
    _ = ENNReal.ofReal
        ((32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)) /
          Real.sqrt count) := by rfl

/--
The central critical-dimensional shell has the same explicit active/inactive
schedule as the noncentral head, with the central confidence allocation.
-/
theorem euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionTwo_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence) :
    euclideanDyadicCubeShellMass 2 law 0 *
        selectedShellGeometricCompactBudget 2 count law
          (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 ≤
      ENNReal.ofReal
        ((32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)) /
          Real.sqrt count) +
      ENNReal.ofReal
        (2 * Real.sqrt 2 *
          ((16 * ((2 ^ 2 : ℕ) : ℝ) +
            8 * (confidence + Real.log 2)) / (count : ℝ))) := by
  have hschedule :
      euclideanDyadicCubeShellMass 2 law 0 *
          selectedShellGeometricCompactBudget 2 count law
            (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence 0 ≤
        ENNReal.ofReal
          ((32 * Real.sqrt 2 +
              4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
              2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)) /
            Real.sqrt count) +
        ENNReal.ofReal
          (2 * Real.sqrt ((2 : ℕ) : ℝ) *
            ((16 * ((2 ^ 2 : ℕ) : ℝ) +
              8 * (confidence + Real.log 2)) / (count : ℝ))) := by
    apply euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_le_of_active_or_inactive
      2 cutoff count law confidence hcount hconfidence
      (ENNReal.ofReal
        ((32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)) /
          Real.sqrt count))
    intro hactive
    have hshellMass : 0 <
        (law : Measure (EuclideanSpace ℝ (Fin 2))).real
          (euclideanDyadicCubeShell 2 0) := by
      have hbase : 0 < 16 * ((2 ^ 2 : ℕ) : ℝ) := by positivity
      have hproduct : 0 < (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin 2))).real
            (euclideanDyadicCubeShell 2 0)) := lt_of_lt_of_le hbase hactive.1
      rcases (mul_pos_iff.mp hproduct) with hpositive | hnegative
      · exact hpositive.2
      · exact False.elim ((not_lt_of_ge (by positivity : (0 : ℝ) ≤ count)) hnegative.1)
    exact euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionTwo_active_le
      cutoff count law confidence hcount hconfidence hshellMass hactive
  simpa using hschedule

/--
Reusable composition of a central compact schedule with a separately verified
noncentral finite-head bound.  It preserves both displayed budgets rather than
folding one into an opaque constant before the global probability step.
-/
theorem selectedShellGeometricCompactHeadBudget_le_of_central_add_noncentral
    (dimension cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (confidence : ℝ) (centralBudget noncentralBudget : ℝ≥0∞)
    (hcentral : euclideanDyadicCubeShellMass dimension law 0 *
      selectedShellGeometricCompactBudget dimension count law
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 ≤
      centralBudget)
    (hhead : selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      euclideanDyadicCubeShellMass dimension law 0 *
        selectedShellGeometricCompactBudget dimension count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence 0 +
        noncentralBudget) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      centralBudget + noncentralBudget := by
  exact hhead.trans (add_le_add_left hcentral noncentralBudget)

/--
The explicit central compact schedule in dimension one.  This is kept as a
named deterministic budget so a global concentration theorem can use the
same schedule without reopening the central active/inactive split.
-/
def selectedShellGeometricCentralSchedule_dimensionOne
    (count : ℕ) (confidence : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
      (128 / (count : ℝ) +
        (2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count) +
    ENNReal.ofReal
      (2 * Real.sqrt 1 *
        ((16 * ((2 ^ 1 : ℕ) : ℝ) +
          8 * (confidence + Real.log 2)) / (count : ℝ)))

/--
The explicit central compact schedule in the critical dimension two.
-/
def selectedShellGeometricCentralSchedule_dimensionTwo
    (count : ℕ) (confidence : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
      ((32 * Real.sqrt 2 +
          4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
          2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)) /
        Real.sqrt count) +
    ENNReal.ofReal
      (2 * Real.sqrt 2 *
        ((16 * ((2 ^ 2 : ℕ) : ℝ) +
          8 * (confidence + Real.log 2)) / (count : ℝ)))

/-- The full one-dimensional finite-head schedule, parameterized by an upper
bound on the radial fifth-order tail constant.  Separating that constant lets
one common exponential-moment bound serve a whole adaptive family of laws. -/
def selectedShellGeometricHeadSchedule_dimensionOne
    (cutoff count : ℕ) (confidence tailConstant : ℝ) : ℝ≥0∞ :=
  selectedShellGeometricCentralSchedule_dimensionOne count confidence +
    (ENNReal.ofReal
      ((128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
        ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) * (4 * Real.sqrt tailConstant)) +
    ENNReal.ofReal
      (2 * Real.sqrt
        ((16 * ((2 ^ 1 : ℕ) : ℝ) +
          8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
        (4 * Real.sqrt tailConstant)))

/-- The critical-dimensional finite-head schedule, parameterized by an upper
bound on the radial fifth-order tail constant. -/
def selectedShellGeometricHeadSchedule_dimensionTwo
    (cutoff count : ℕ) (confidence tailConstant : ℝ) : ℝ≥0∞ :=
  selectedShellGeometricCentralSchedule_dimensionTwo count confidence +
    (ENNReal.ofReal
      (((32 * Real.sqrt 2 +
          4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
          2 * Real.sqrt 2 *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
        Real.sqrt count) * (4 * Real.sqrt tailConstant)) +
    ENNReal.ofReal
      (2 * Real.sqrt 2 * Real.sqrt
        ((16 * ((2 ^ 2 : ℕ) : ℝ) +
          8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
        (4 * Real.sqrt tailConstant)))

/-- The leading `N^(-1/d)` coefficient in the supercritical selected-shell
head schedule.  Naming it separately exposes the polynomial count gate needed
to convert the qualitative head selector into a dimension-aware rate. -/
noncomputable def selectedShellGeometricSupercriticalRateCoefficient
    (dimension : ℕ) : ℝ :=
  (2 * Real.sqrt dimension +
      Real.sqrt dimension * Real.sqrt 2 /
        (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
    (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹)

/-- The supercritical selected-shell leading coefficient is strictly positive
in every source-relevant dimension. -/
theorem selectedShellGeometricSupercriticalRateCoefficient_pos
    (dimension : ℕ) (hdimension : 2 < dimension) :
    0 < selectedShellGeometricSupercriticalRateCoefficient dimension := by
  unfold selectedShellGeometricSupercriticalRateCoefficient
  have hratio : 1 < Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simp only [one_mul]
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr
    have hpow : 2 ^ 2 < 2 ^ dimension :=
      Nat.pow_lt_pow_right (by norm_num) hdimension
    norm_num at hpow ⊢
    exact_mod_cast hpow
  have hden_pos : 0 < Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1 :=
    sub_pos.mpr hratio
  positivity

/-- The supercritical-dimensional finite-head schedule, parameterized by an
upper bound on the radial fifth-order tail constant. -/
def selectedShellGeometricHeadSchedule_dimensionGreaterTwo
    (dimension cutoff count : ℕ) (confidence tailConstant : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal
      ((2 * Real.sqrt dimension +
          Real.sqrt dimension * Real.sqrt 2 /
            (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
        ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
        (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
          Real.sqrt count)) +
    ENNReal.ofReal
      (2 * Real.sqrt dimension *
        ((16 * ((2 ^ dimension : ℕ) : ℝ) +
          8 * (confidence + Real.log 2)) / (count : ℝ))) +
  (ENNReal.ofReal
      (((2 * Real.sqrt dimension +
          Real.sqrt dimension * Real.sqrt 2 /
            (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
        (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
        (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
        (2 * Real.sqrt dimension *
          Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) * (4 * Real.sqrt tailConstant)) +
    ENNReal.ofReal
      (2 * Real.sqrt dimension * Real.sqrt
        ((16 * ((2 ^ dimension : ℕ) : ℝ) +
          8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
        (4 * Real.sqrt tailConstant)))

/-- The leading `N^(-1/d)` real component of the supercritical selected-shell
compact-head schedule. -/
noncomputable def selectedShellGeometricSupercriticalLeadingTerm
    (dimension : ℕ) (count : ℝ) : ℝ :=
  (2 * Real.sqrt dimension +
      Real.sqrt dimension * Real.sqrt 2 /
        (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
    ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
      count ^ ((dimension : ℝ)⁻¹))

/-- The central inverse-square-root real component of the supercritical
selected-shell compact-head schedule. -/
noncomputable def selectedShellGeometricCentralRootTerm
    (dimension : ℕ) (count confidence : ℝ) : ℝ :=
  (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
    Real.sqrt count

/-- The central inverse-count real component of the supercritical selected-
shell compact-head schedule. -/
noncomputable def selectedShellGeometricCentralCountTerm
    (dimension : ℕ) (count confidence : ℝ) : ℝ :=
  2 * Real.sqrt dimension *
    ((16 * ((2 ^ dimension : ℕ) : ℝ) + 8 * (confidence + Real.log 2)) / count)

/-- The successor inverse-square-root real component of the supercritical
selected-shell compact-head schedule, before radial-tail multiplication. -/
noncomputable def selectedShellGeometricSuccessorRootTerm
    (dimension cutoff : ℕ) (count confidence : ℝ) : ℝ :=
  (2 * Real.sqrt dimension *
    Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / Real.sqrt count

/-- The successor inverse-count real component of the supercritical
selected-shell compact-head schedule, before radial-tail multiplication. -/
noncomputable def selectedShellGeometricSuccessorCountTerm
    (dimension cutoff : ℕ) (count confidence : ℝ) : ℝ :=
  2 * Real.sqrt dimension * Real.sqrt
    ((16 * ((2 ^ dimension : ℕ) : ℝ) +
      8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / count)

/-- The radial fifth-order tail multiplier used by the selected-shell
compact-head schedule. -/
noncomputable def selectedShellGeometricTailMultiplier (tailConstant : ℝ) : ℝ :=
  4 * Real.sqrt tailConstant

/-!
## Explicit one-dimensional compact-head count

The one-dimensional selected-shell head contains three inverse-count and
three inverse-square-root components.  Naming their coefficients makes the
finite sample-size inversion visible and reusable; no eventual or existential
count selector is hidden in the definitions below.
-/

/-- Coefficient of the central inverse-square-root term in dimension one. -/
noncomputable def selectedShellGeometricDimensionOneCentralRootCoefficient
    (confidence : ℝ) : ℝ :=
  2 * (1 / (1 - 1 / Real.sqrt 2)) +
    2 * Real.sqrt (confidence + Real.log 2)

/-- Coefficient of the central inverse-count term in dimension one. -/
noncomputable def selectedShellGeometricDimensionOneCentralCountCoefficient
    (confidence : ℝ) : ℝ :=
  2 * Real.sqrt 1 *
    (16 * ((2 ^ 1 : ℕ) : ℝ) + 8 * (confidence + Real.log 2))

/-- Coefficient of the successor-shell inverse-count term in dimension one. -/
noncomputable def selectedShellGeometricDimensionOneSuccessorCountCoefficient
    (cutoff : ℕ) : ℝ :=
  128 * (2 * ((2 : ℝ) ^ cutoff - 1))

/-- Coefficient of the successor-shell inverse-square-root term in dimension one. -/
noncomputable def selectedShellGeometricDimensionOneSuccessorRootCoefficient
    (cutoff : ℕ) (confidence tailConstant : ℝ) : ℝ :=
  (2 * (1 / (1 - 1 / Real.sqrt 2)) +
      2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
    selectedShellGeometricTailMultiplier tailConstant

/-- Coefficient of the successor selected-count square-root term in dimension one. -/
noncomputable def selectedShellGeometricDimensionOneSuccessorSqrtCoefficient
    (cutoff : ℕ) (confidence tailConstant : ℝ) : ℝ :=
  2 * Real.sqrt
      (16 * ((2 ^ 1 : ℕ) : ℝ) +
        8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
    selectedShellGeometricTailMultiplier tailConstant

/-- The dimension-one central root coefficient is nonnegative for every
confidence input. -/
theorem selectedShellGeometricDimensionOneCentralRootCoefficient_nonneg
    (confidence : ℝ) :
    0 ≤ selectedShellGeometricDimensionOneCentralRootCoefficient confidence := by
  have hsqrtTwo : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hinvSqrtTwo : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
    exact hsqrtTwo
  have hden : 0 ≤ 1 - 1 / Real.sqrt 2 := (sub_pos.mpr hinvSqrtTwo).le
  unfold selectedShellGeometricDimensionOneCentralRootCoefficient
  exact add_nonneg
    (mul_nonneg (by norm_num) (one_div_nonneg.mpr hden))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- The dimension-one successor root coefficient is nonnegative. -/
theorem selectedShellGeometricDimensionOneSuccessorRootCoefficient_nonneg
    (cutoff : ℕ) (confidence tailConstant : ℝ) :
    0 ≤ selectedShellGeometricDimensionOneSuccessorRootCoefficient cutoff confidence
      tailConstant := by
  have hsqrtTwo : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hinvSqrtTwo : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
    exact hsqrtTwo
  have hden : 0 ≤ 1 - 1 / Real.sqrt 2 := (sub_pos.mpr hinvSqrtTwo).le
  unfold selectedShellGeometricDimensionOneSuccessorRootCoefficient
    selectedShellGeometricTailMultiplier
  exact mul_nonneg
    (add_nonneg
      (mul_nonneg (by norm_num) (one_div_nonneg.mpr hden))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- The dimension-one selected-count square-root coefficient is nonnegative. -/
theorem selectedShellGeometricDimensionOneSuccessorSqrtCoefficient_nonneg
    (cutoff : ℕ) (confidence tailConstant : ℝ) :
    0 ≤ selectedShellGeometricDimensionOneSuccessorSqrtCoefficient cutoff confidence
      tailConstant := by
  unfold selectedShellGeometricDimensionOneSuccessorSqrtCoefficient
    selectedShellGeometricTailMultiplier
  positivity

/-- Six real component bounds control the full one-dimensional selected-shell
head schedule.  This is the low-dimensional analogue of the visible
supercritical six-component boundary below. -/
theorem selectedShellGeometricHeadSchedule_dimensionOne_le_of_sixth_component_bounds
    (cutoff count : ℕ) (confidence tailConstant radius : ℝ)
    (hradius : 0 ≤ radius)
    (hcentralCount : 128 / (count : ℝ) ≤ radius / 6)
    (hcentralRoot :
      selectedShellGeometricDimensionOneCentralRootCoefficient confidence /
          Real.sqrt count ≤ radius / 6)
    (hcentralInactive :
      selectedShellGeometricDimensionOneCentralCountCoefficient confidence /
          (count : ℝ) ≤ radius / 6)
    (hsuccessorCount :
      selectedShellGeometricDimensionOneSuccessorCountCoefficient cutoff /
          (count : ℝ) ≤ radius / 6)
    (hsuccessorRoot :
      selectedShellGeometricDimensionOneSuccessorRootCoefficient cutoff confidence tailConstant /
          Real.sqrt count ≤ radius / 6)
    (hsuccessorSqrt :
      selectedShellGeometricDimensionOneSuccessorSqrtCoefficient cutoff confidence tailConstant /
          Real.sqrt count ≤ radius / 6) :
    selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  have hbudget := AppliedModelingLib.Math.ennreal_ofReal_paired_sum_three_le_ofReal_of_each_le_sixth
    (a := 128 / (count : ℝ))
    (b := selectedShellGeometricDimensionOneCentralRootCoefficient confidence /
      Real.sqrt count)
    (c := selectedShellGeometricDimensionOneCentralCountCoefficient confidence / (count : ℝ))
    (d := selectedShellGeometricDimensionOneSuccessorCountCoefficient cutoff / (count : ℝ))
    (e := selectedShellGeometricDimensionOneSuccessorRootCoefficient cutoff confidence
      tailConstant / Real.sqrt count)
    (f := selectedShellGeometricDimensionOneSuccessorSqrtCoefficient cutoff confidence
      tailConstant / Real.sqrt count)
    hradius hcentralCount hcentralRoot hcentralInactive hsuccessorCount hsuccessorRoot
      hsuccessorSqrt
  unfold selectedShellGeometricHeadSchedule_dimensionOne
    selectedShellGeometricCentralSchedule_dimensionOne
  rw [Real.sqrt_div' _ (Nat.cast_nonneg count)]
  convert hbudget using 1
  simp only [selectedShellGeometricDimensionOneCentralRootCoefficient,
    selectedShellGeometricDimensionOneCentralCountCoefficient,
    selectedShellGeometricDimensionOneSuccessorCountCoefficient,
    selectedShellGeometricDimensionOneSuccessorRootCoefficient,
    selectedShellGeometricDimensionOneSuccessorSqrtCoefficient,
    selectedShellGeometricTailMultiplier]
  ring

/-- Explicit linear and quadratic count gates bound the one-dimensional
selected-shell head by a prescribed positive radius. -/
theorem selectedShellGeometricHeadSchedule_dimensionOne_le_of_effectiveCountGates
    (cutoff count : ℕ) (confidence tailConstant radius : ℝ)
    (hcount : 0 < count) (hradius : 0 < radius)
    (hcentralCountGate : 6 * 128 ≤ (count : ℝ) * radius)
    (hcentralRootGate :
      6 ^ 2 * selectedShellGeometricDimensionOneCentralRootCoefficient confidence ^ 2 ≤
        (count : ℝ) * radius ^ 2)
    (hcentralInactiveGate :
      6 * selectedShellGeometricDimensionOneCentralCountCoefficient confidence ≤
        (count : ℝ) * radius)
    (hsuccessorCountGate :
      6 * selectedShellGeometricDimensionOneSuccessorCountCoefficient cutoff ≤
        (count : ℝ) * radius)
    (hsuccessorRootGate :
      6 ^ 2 * selectedShellGeometricDimensionOneSuccessorRootCoefficient cutoff confidence
          tailConstant ^ 2 ≤ (count : ℝ) * radius ^ 2)
    (hsuccessorSqrtGate :
      6 ^ 2 * selectedShellGeometricDimensionOneSuccessorSqrtCoefficient cutoff confidence
          tailConstant ^ 2 ≤ (count : ℝ) * radius ^ 2) :
    selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  apply selectedShellGeometricHeadSchedule_dimensionOne_le_of_sixth_component_bounds
    cutoff count confidence tailConstant radius hradius.le
  · exact AppliedModelingLib.Math.div_nat_le_div_of_mul_le count hcount (by norm_num)
      hcentralCountGate
  · exact AppliedModelingLib.Math.div_sqrt_nat_le_div_of_sq_mul_le count hcount
      (selectedShellGeometricDimensionOneCentralRootCoefficient_nonneg confidence)
      hradius.le (by norm_num) hcentralRootGate
  · exact AppliedModelingLib.Math.div_nat_le_div_of_mul_le count hcount (by norm_num)
      hcentralInactiveGate
  · exact AppliedModelingLib.Math.div_nat_le_div_of_mul_le count hcount (by norm_num)
      hsuccessorCountGate
  · exact AppliedModelingLib.Math.div_sqrt_nat_le_div_of_sq_mul_le count hcount
      (selectedShellGeometricDimensionOneSuccessorRootCoefficient_nonneg cutoff confidence
        tailConstant)
      hradius.le (by norm_num) hsuccessorRootGate
  · exact AppliedModelingLib.Math.div_sqrt_nat_le_div_of_sq_mul_le count hcount
      (selectedShellGeometricDimensionOneSuccessorSqrtCoefficient_nonneg cutoff confidence
        tailConstant)
      hradius.le (by norm_num) hsuccessorSqrtGate

/-- The maximum of the six explicit one-dimensional effective-count
thresholds.  Its inverse-square-root terms have the expected quadratic
dependence on the target radius. -/
noncomputable def selectedShellGeometricDimensionOneEffectiveCountRequirement
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) : ℝ :=
  max
    (6 * 128 / radius)
    (max
      (6 ^ 2 * selectedShellGeometricDimensionOneCentralRootCoefficient confidence ^ 2 /
        radius ^ 2)
      (max
        (6 * selectedShellGeometricDimensionOneCentralCountCoefficient confidence / radius)
        (max
          (6 * selectedShellGeometricDimensionOneSuccessorCountCoefficient cutoff / radius)
          (max
            (6 ^ 2 * selectedShellGeometricDimensionOneSuccessorRootCoefficient cutoff confidence
                tailConstant ^ 2 / radius ^ 2)
            (6 ^ 2 * selectedShellGeometricDimensionOneSuccessorSqrtCoefficient cutoff confidence
                tailConstant ^ 2 / radius ^ 2)))))

/-- A concrete positive one-dimensional batch count for the complete compact
head schedule. -/
noncomputable def selectedShellGeometricDimensionOneEffectiveCount
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) : ℕ :=
  Math.positiveNatCeil
    (selectedShellGeometricDimensionOneEffectiveCountRequirement cutoff confidence tailConstant
      radius)

/-- The concrete one-dimensional count is positive. -/
theorem one_le_selectedShellGeometricDimensionOneEffectiveCount
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) :
    1 ≤ selectedShellGeometricDimensionOneEffectiveCount cutoff confidence tailConstant radius := by
  unfold selectedShellGeometricDimensionOneEffectiveCount
  exact Math.one_le_positiveNatCeil _

/-- The concrete one-dimensional count dominates its six-way requirement. -/
theorem selectedShellGeometricDimensionOneEffectiveCountRequirement_le_count
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) :
    selectedShellGeometricDimensionOneEffectiveCountRequirement cutoff confidence tailConstant
        radius ≤
      selectedShellGeometricDimensionOneEffectiveCount cutoff confidence tailConstant radius := by
  unfold selectedShellGeometricDimensionOneEffectiveCount
  exact Math.le_positiveNatCeil _

/-- The concrete one-dimensional ceiling selector bounds the compact-head
schedule at the requested positive radius. -/
theorem selectedShellGeometricHeadSchedule_dimensionOne_le_of_concreteEffectiveCount
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) (hradius : 0 < radius) :
    selectedShellGeometricHeadSchedule_dimensionOne cutoff
        (selectedShellGeometricDimensionOneEffectiveCount cutoff confidence tailConstant radius)
        confidence tailConstant ≤ ENNReal.ofReal radius := by
  let count := selectedShellGeometricDimensionOneEffectiveCount cutoff confidence tailConstant
    radius
  let requirement := selectedShellGeometricDimensionOneEffectiveCountRequirement cutoff confidence
    tailConstant radius
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_selectedShellGeometricDimensionOneEffectiveCount cutoff confidence tailConstant radius)
  have hrequirement : requirement ≤ (count : ℝ) := by
    dsimp [count, requirement]
    exact selectedShellGeometricDimensionOneEffectiveCountRequirement_le_count cutoff confidence
      tailConstant radius
  have hthresholdOne : 6 * 128 / radius ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact le_max_left _ _
  have hthresholdTwo :
      6 ^ 2 * selectedShellGeometricDimensionOneCentralRootCoefficient confidence ^ 2 /
          radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hthresholdThree :
      6 * selectedShellGeometricDimensionOneCentralCountCoefficient confidence / radius ≤
        requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdFour :
      6 * selectedShellGeometricDimensionOneSuccessorCountCoefficient cutoff / radius ≤
        requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdFive :
      6 ^ 2 * selectedShellGeometricDimensionOneSuccessorRootCoefficient cutoff confidence
          tailConstant ^ 2 / radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdSix :
      6 ^ 2 * selectedShellGeometricDimensionOneSuccessorSqrtCoefficient cutoff confidence
          tailConstant ^ 2 / radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  apply selectedShellGeometricHeadSchedule_dimensionOne_le_of_effectiveCountGates
    cutoff count confidence tailConstant radius hcount hradius
  · apply (div_le_iff₀ hradius).mp
    exact hthresholdOne.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdTwo.trans hrequirement
  · apply (div_le_iff₀ hradius).mp
    exact hthresholdThree.trans hrequirement
  · apply (div_le_iff₀ hradius).mp
    exact hthresholdFour.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdFive.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdSix.trans hrequirement

/-- Any positive count dominating the six one-dimensional requirements
controls the finite compact-head schedule.  This monotone-gate form allows the
head selector to be joined with independent all-shell mass and source-rate
requirements. -/
theorem selectedShellGeometricHeadSchedule_dimensionOne_le_of_effectiveCountRequirement_le
    (cutoff count : ℕ) (confidence tailConstant radius : ℝ)
    (hcount : 0 < count) (hradius : 0 < radius)
    (hrequirement :
      selectedShellGeometricDimensionOneEffectiveCountRequirement cutoff confidence tailConstant
        radius ≤ (count : ℝ)) :
    selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  let requirement := selectedShellGeometricDimensionOneEffectiveCountRequirement cutoff confidence
    tailConstant radius
  have hthresholdOne : 6 * 128 / radius ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact le_max_left _ _
  have hthresholdTwo :
      6 ^ 2 * selectedShellGeometricDimensionOneCentralRootCoefficient confidence ^ 2 /
          radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hthresholdThree :
      6 * selectedShellGeometricDimensionOneCentralCountCoefficient confidence / radius ≤
        requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdFour :
      6 * selectedShellGeometricDimensionOneSuccessorCountCoefficient cutoff / radius ≤
        requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdFive :
      6 ^ 2 * selectedShellGeometricDimensionOneSuccessorRootCoefficient cutoff confidence
          tailConstant ^ 2 / radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdSix :
      6 ^ 2 * selectedShellGeometricDimensionOneSuccessorSqrtCoefficient cutoff confidence
          tailConstant ^ 2 / radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionOneEffectiveCountRequirement]
    exact ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  apply selectedShellGeometricHeadSchedule_dimensionOne_le_of_effectiveCountGates
    cutoff count confidence tailConstant radius hcount hradius
  · apply (div_le_iff₀ hradius).mp
    exact hthresholdOne.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdTwo.trans hrequirement
  · apply (div_le_iff₀ hradius).mp
    exact hthresholdThree.trans hrequirement
  · apply (div_le_iff₀ hradius).mp
    exact hthresholdFour.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdFive.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdSix.trans hrequirement

/-!
## Explicit critical-dimensional compact-head count

The dimension-two head has four inverse-square-root or inverse-count terms
and two logarithmic-depth terms.  The latter are conservatively bounded at
quarter-power rate, producing a completely explicit fourth-power count gate.
This is a finite valid selector, not a claim of the sharp critical logarithmic
rate in Fournier--Guillin.
-/

/-- In the critical dimension, the logarithmic dyadic depth is bounded by a
conservative quarter-power rate once `count ≥ 64`.  This explicit estimate is
what permits a visible fourth-power count gate for the dimension-two head.

Library provenance: the logarithm-to-power step directly uses Mathlib's
`Real.log_natCast_le_rpow_div` from
[`Analysis/SpecialFunctions/Pow/Real.lean`](https://github.com/leanprover-community/mathlib4/blob/5450b53e5ddc75d46418fabb605edbf36bd0beb6/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L896),
at the pinned Apache-2.0 Mathlib commit.  The remaining dyadic-depth and
real-power algebra is proved locally; no external source is copied or ported.
-/
theorem dyadicEffectiveCountDepth_two_div_sqrt_nat_le_quarterRate
    (count : ℕ) (hcount : 64 ≤ count) :
    (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
        Real.sqrt (count : ℝ) ≤
      (4 / Real.log 4) / (count : ℝ) ^ ((4 : ℝ)⁻¹) := by
  have hlogFour_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hcount_real : (64 : ℝ) ≤ count := by exact_mod_cast hcount
  have hcount_pos : 0 < (count : ℝ) := lt_of_lt_of_le (by norm_num) hcount_real
  have hratio_one : 1 ≤ (count : ℝ) / 64 := by
    apply (one_le_div (by norm_num : (0 : ℝ) < 64)).mpr
    simpa using hcount_real
  have hratio_pos : 0 < (count : ℝ) / 64 := lt_of_lt_of_le zero_lt_one hratio_one
  have hlog_nonneg : 0 ≤ Real.logb 4 ((count : ℝ) / 64) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg hratio_one) hlogFour_pos.le
  have hratio_le : (count : ℝ) / 64 ≤ count := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
    nlinarith
  have hdepth_le_log : (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) ≤
      Real.log (count : ℝ) / Real.log 4 := by
    have hfloor : (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) ≤
        Real.logb 4 ((count : ℝ) / 64) := by
      change (Nat.floor (Real.logb 4 (((count : ℝ) / 16) / 4)) : ℝ) ≤ _
      convert Nat.floor_le hlog_nonneg using 1; ring
    calc
      (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) ≤
          Real.logb 4 ((count : ℝ) / 64) := hfloor
      _ ≤ Real.logb 4 (count : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hratio_pos hratio_le
      _ = Real.log (count : ℝ) / Real.log 4 := by rw [Real.logb]
  have hlog_le : Real.log (count : ℝ) ≤
      (count : ℝ) ^ ((4 : ℝ)⁻¹) / ((4 : ℝ)⁻¹) := by
    simpa using
      Real.log_natCast_le_rpow_div count (show (0 : ℝ) < (4 : ℝ)⁻¹ by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (count : ℝ) := Real.sqrt_pos.2 hcount_pos
  have hroot_pos : 0 < (count : ℝ) ^ ((4 : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos hcount_pos _
  have hsqrt_eq : Real.sqrt (count : ℝ) =
      (count : ℝ) ^ ((4 : ℝ)⁻¹) * (count : ℝ) ^ ((4 : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    convert Real.rpow_add' hcount_pos.le
      (by norm_num : (4 : ℝ)⁻¹ + (4 : ℝ)⁻¹ ≠ 0) using 1; norm_num
  calc
    (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
        Real.sqrt (count : ℝ) ≤
        (Real.log (count : ℝ) / Real.log 4) / Real.sqrt (count : ℝ) :=
      div_le_div_of_nonneg_right hdepth_le_log hsqrt_pos.le
    _ ≤ (((count : ℝ) ^ ((4 : ℝ)⁻¹) / ((4 : ℝ)⁻¹)) / Real.log 4) /
        Real.sqrt (count : ℝ) := by
      gcongr
    _ = (4 / Real.log 4) / (count : ℝ) ^ ((4 : ℝ)⁻¹) := by
      rw [hsqrt_eq]
      field_simp [hlogFour_pos.ne', hroot_pos.ne']

/-- Fixed inverse-square-root coefficient in the central dimension-two head. -/
noncomputable def selectedShellGeometricDimensionTwoCentralRootCoefficient
    (confidence : ℝ) : ℝ :=
  32 * Real.sqrt 2 + 2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)

/-- Quarter-power coefficient controlling the central logarithmic-depth term. -/
noncomputable def selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient : ℝ :=
  16 / Real.log 4

/-- Inverse-count coefficient in the central dimension-two head. -/
noncomputable def selectedShellGeometricDimensionTwoCentralCountCoefficient
    (confidence : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (16 * ((2 ^ 2 : ℕ) : ℝ) + 8 * (confidence + Real.log 2))

/-- Fixed inverse-square-root coefficient in the successor dimension-two head. -/
noncomputable def selectedShellGeometricDimensionTwoSuccessorRootCoefficient
    (cutoff : ℕ) (confidence tailConstant : ℝ) : ℝ :=
  (32 * Real.sqrt 2 +
      2 * Real.sqrt 2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
    selectedShellGeometricTailMultiplier tailConstant

/-- Quarter-power coefficient controlling the successor logarithmic-depth term. -/
noncomputable def selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient
    (tailConstant : ℝ) : ℝ :=
  (16 / Real.log 4) * selectedShellGeometricTailMultiplier tailConstant

/-- Inverse-square-root coefficient of the successor selected-count term. -/
noncomputable def selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient
    (cutoff : ℕ) (confidence tailConstant : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.sqrt
      (16 * ((2 ^ 2 : ℕ) : ℝ) +
        8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
    selectedShellGeometricTailMultiplier tailConstant

theorem selectedShellGeometricDimensionTwoCentralRootCoefficient_nonneg
    (confidence : ℝ) :
    0 ≤ selectedShellGeometricDimensionTwoCentralRootCoefficient confidence := by
  unfold selectedShellGeometricDimensionTwoCentralRootCoefficient
  positivity

theorem selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient_nonneg :
    0 ≤ selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient := by
  unfold selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient
  exact div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))

theorem selectedShellGeometricDimensionTwoSuccessorRootCoefficient_nonneg
    (cutoff : ℕ) (confidence tailConstant : ℝ) :
    0 ≤ selectedShellGeometricDimensionTwoSuccessorRootCoefficient cutoff confidence
      tailConstant := by
  unfold selectedShellGeometricDimensionTwoSuccessorRootCoefficient
    selectedShellGeometricTailMultiplier
  positivity

theorem selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient_nonneg
    (tailConstant : ℝ) :
    0 ≤ selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient tailConstant := by
  unfold selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient
    selectedShellGeometricTailMultiplier
  exact mul_nonneg (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (by positivity)

theorem selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient_nonneg
    (cutoff : ℕ) (confidence tailConstant : ℝ) :
    0 ≤ selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient cutoff confidence
      tailConstant := by
  unfold selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient
    selectedShellGeometricTailMultiplier
  positivity

/-- Six componentwise real bounds control the complete critical-dimensional
selected-shell head. -/
theorem selectedShellGeometricHeadSchedule_dimensionTwo_le_of_sixth_component_bounds
    (cutoff count : ℕ) (confidence tailConstant radius : ℝ)
    (hradius : 0 ≤ radius)
    (hcentralRoot :
      selectedShellGeometricDimensionTwoCentralRootCoefficient confidence /
          Real.sqrt count ≤ radius / 6)
    (hcentralDepth :
      4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
          Real.sqrt count ≤ radius / 6)
    (hcentralCount :
      selectedShellGeometricDimensionTwoCentralCountCoefficient confidence /
          (count : ℝ) ≤ radius / 6)
    (hsuccessorRoot :
      selectedShellGeometricDimensionTwoSuccessorRootCoefficient cutoff confidence tailConstant /
          Real.sqrt count ≤ radius / 6)
    (hsuccessorDepth :
      (4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
          Real.sqrt count) * selectedShellGeometricTailMultiplier tailConstant ≤ radius / 6)
    (hsuccessorSqrt :
      selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient cutoff confidence tailConstant /
          Real.sqrt count ≤ radius / 6) :
    selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  have hbudget := AppliedModelingLib.Math.ennreal_ofReal_paired_sum_three_le_ofReal_of_each_le_sixth
    (a := selectedShellGeometricDimensionTwoCentralRootCoefficient confidence /
      Real.sqrt count)
    (b := 4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
      Real.sqrt count)
    (c := selectedShellGeometricDimensionTwoCentralCountCoefficient confidence / (count : ℝ))
    (d := selectedShellGeometricDimensionTwoSuccessorRootCoefficient cutoff confidence
      tailConstant / Real.sqrt count)
    (e := (4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
      Real.sqrt count) * selectedShellGeometricTailMultiplier tailConstant)
    (f := selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient cutoff confidence
      tailConstant / Real.sqrt count)
    hradius hcentralRoot hcentralDepth hcentralCount hsuccessorRoot hsuccessorDepth hsuccessorSqrt
  unfold selectedShellGeometricHeadSchedule_dimensionTwo
    selectedShellGeometricCentralSchedule_dimensionTwo
  rw [Real.sqrt_div' _ (Nat.cast_nonneg count)]
  convert hbudget using 1
  simp only [selectedShellGeometricDimensionTwoCentralRootCoefficient,
    selectedShellGeometricDimensionTwoCentralCountCoefficient,
    selectedShellGeometricDimensionTwoSuccessorRootCoefficient,
    selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient,
    selectedShellGeometricTailMultiplier]
  ring

/-- Linear, quadratic, and fourth-power gates bound the complete critical
selected-shell head.  The fourth-power gates are conservative inversions of
the logarithmic depth contribution. -/
theorem selectedShellGeometricHeadSchedule_dimensionTwo_le_of_effectiveCountGates
    (cutoff count : ℕ) (confidence tailConstant radius : ℝ)
    (hcount : 0 < count) (hcount64 : 64 ≤ count) (hradius : 0 < radius)
    (hcentralRootGate :
      6 ^ 2 * selectedShellGeometricDimensionTwoCentralRootCoefficient confidence ^ 2 ≤
        (count : ℝ) * radius ^ 2)
    (hcentralDepthGate :
      6 ^ 4 * selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient ^ 4 ≤
        (count : ℝ) * radius ^ 4)
    (hcentralCountGate :
      6 * selectedShellGeometricDimensionTwoCentralCountCoefficient confidence ≤
        (count : ℝ) * radius)
    (hsuccessorRootGate :
      6 ^ 2 * selectedShellGeometricDimensionTwoSuccessorRootCoefficient cutoff confidence
          tailConstant ^ 2 ≤ (count : ℝ) * radius ^ 2)
    (hsuccessorDepthGate :
      6 ^ 4 * selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient tailConstant ^ 4 ≤
        (count : ℝ) * radius ^ 4)
    (hsuccessorSqrtGate :
      6 ^ 2 * selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient cutoff confidence
          tailConstant ^ 2 ≤ (count : ℝ) * radius ^ 2) :
    selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  have hcountReal : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hcentralDepthQuarter :
      selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient /
          (count : ℝ) ^ ((4 : ℝ)⁻¹) ≤ radius / 6 := by
    apply Math.div_rpow_nat_inv_le_of_pow_le 4 (by norm_num)
      selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient_nonneg hcountReal
      (div_pos hradius (by norm_num))
    calc
      selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient ^ 4 =
          (6 ^ 4 * selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient ^ 4) /
            6 ^ 4 := by norm_num
      _ ≤ ((count : ℝ) * radius ^ 4) / 6 ^ 4 :=
        div_le_div_of_nonneg_right hcentralDepthGate (by norm_num)
      _ = (count : ℝ) * (radius / 6) ^ 4 := by norm_num; ring
  have hsuccessorDepthQuarter :
      selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient tailConstant /
          (count : ℝ) ^ ((4 : ℝ)⁻¹) ≤ radius / 6 := by
    apply Math.div_rpow_nat_inv_le_of_pow_le 4 (by norm_num)
      (selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient_nonneg tailConstant)
      hcountReal (div_pos hradius (by norm_num))
    calc
      selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient tailConstant ^ 4 =
          (6 ^ 4 *
            selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient tailConstant ^ 4) /
              6 ^ 4 := by norm_num
      _ ≤ ((count : ℝ) * radius ^ 4) / 6 ^ 4 :=
        div_le_div_of_nonneg_right hsuccessorDepthGate (by norm_num)
      _ = (count : ℝ) * (radius / 6) ^ 4 := by norm_num; ring
  apply selectedShellGeometricHeadSchedule_dimensionTwo_le_of_sixth_component_bounds
    cutoff count confidence tailConstant radius hradius.le
  · exact AppliedModelingLib.Math.div_sqrt_nat_le_div_of_sq_mul_le count hcount
      (selectedShellGeometricDimensionTwoCentralRootCoefficient_nonneg confidence)
      hradius.le (by norm_num) hcentralRootGate
  · calc
      4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
          Real.sqrt count = 4 *
            ((Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
              Real.sqrt count) := by ring
      _ ≤ 4 * ((4 / Real.log 4) / (count : ℝ) ^ ((4 : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left
          (dyadicEffectiveCountDepth_two_div_sqrt_nat_le_quarterRate count hcount64)
          (by norm_num)
      _ = selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient /
          (count : ℝ) ^ ((4 : ℝ)⁻¹) := by
        unfold selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient
        ring
      _ ≤ radius / 6 := hcentralDepthQuarter
  · exact AppliedModelingLib.Math.div_nat_le_div_of_mul_le count hcount (by norm_num)
      hcentralCountGate
  · exact AppliedModelingLib.Math.div_sqrt_nat_le_div_of_sq_mul_le count hcount
      (selectedShellGeometricDimensionTwoSuccessorRootCoefficient_nonneg cutoff confidence
        tailConstant)
      hradius.le (by norm_num) hsuccessorRootGate
  · calc
      (4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
          Real.sqrt count) * selectedShellGeometricTailMultiplier tailConstant =
          4 * ((Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
            Real.sqrt count) * selectedShellGeometricTailMultiplier tailConstant := by ring
      _ ≤ 4 * ((4 / Real.log 4) / (count : ℝ) ^ ((4 : ℝ)⁻¹)) *
          selectedShellGeometricTailMultiplier tailConstant := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left
            (dyadicEffectiveCountDepth_two_div_sqrt_nat_le_quarterRate count hcount64)
            (by norm_num)
        · unfold selectedShellGeometricTailMultiplier
          positivity
      _ = selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient tailConstant /
          (count : ℝ) ^ ((4 : ℝ)⁻¹) := by
        unfold selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient
        ring
      _ ≤ radius / 6 := hsuccessorDepthQuarter
  · exact AppliedModelingLib.Math.div_sqrt_nat_le_div_of_sq_mul_le count hcount
      (selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient_nonneg cutoff confidence
        tailConstant)
      hradius.le (by norm_num) hsuccessorSqrtGate

/-- The maximum of the base count and six explicit critical-dimensional
thresholds.  The two logarithmic-depth thresholds scale conservatively as
`radius⁻⁴`; the other terms retain their quadratic or linear dependence. -/
noncomputable def selectedShellGeometricDimensionTwoEffectiveCountRequirement
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) : ℝ :=
  max 64
    (max
      (6 ^ 2 * selectedShellGeometricDimensionTwoCentralRootCoefficient confidence ^ 2 /
        radius ^ 2)
      (max
        (6 ^ 4 * selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient ^ 4 /
          radius ^ 4)
        (max
          (6 * selectedShellGeometricDimensionTwoCentralCountCoefficient confidence / radius)
          (max
            (6 ^ 2 * selectedShellGeometricDimensionTwoSuccessorRootCoefficient cutoff confidence
                tailConstant ^ 2 / radius ^ 2)
            (max
              (6 ^ 4 *
                selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient tailConstant ^ 4 /
                  radius ^ 4)
              (6 ^ 2 * selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient cutoff confidence
                tailConstant ^ 2 / radius ^ 2))))))

/-- A positive natural ceiling of the complete critical-dimensional head
requirement. -/
noncomputable def selectedShellGeometricDimensionTwoEffectiveCount
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) : ℕ :=
  Math.positiveNatCeil
    (selectedShellGeometricDimensionTwoEffectiveCountRequirement cutoff confidence tailConstant
      radius)

theorem one_le_selectedShellGeometricDimensionTwoEffectiveCount
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) :
    1 ≤ selectedShellGeometricDimensionTwoEffectiveCount cutoff confidence tailConstant
      radius := by
  unfold selectedShellGeometricDimensionTwoEffectiveCount
  exact Math.one_le_positiveNatCeil _

theorem selectedShellGeometricDimensionTwoEffectiveCountRequirement_le_count
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) :
    selectedShellGeometricDimensionTwoEffectiveCountRequirement cutoff confidence tailConstant
        radius ≤
      selectedShellGeometricDimensionTwoEffectiveCount cutoff confidence tailConstant radius := by
  unfold selectedShellGeometricDimensionTwoEffectiveCount
  exact Math.le_positiveNatCeil _

/-- The concrete critical-dimensional ceiling selector bounds the complete
head at a requested positive radius. -/
theorem selectedShellGeometricHeadSchedule_dimensionTwo_le_of_concreteEffectiveCount
    (cutoff : ℕ) (confidence tailConstant radius : ℝ) (hradius : 0 < radius) :
    selectedShellGeometricHeadSchedule_dimensionTwo cutoff
        (selectedShellGeometricDimensionTwoEffectiveCount cutoff confidence tailConstant radius)
        confidence tailConstant ≤ ENNReal.ofReal radius := by
  let count := selectedShellGeometricDimensionTwoEffectiveCount cutoff confidence tailConstant
    radius
  let requirement := selectedShellGeometricDimensionTwoEffectiveCountRequirement cutoff confidence
    tailConstant radius
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_selectedShellGeometricDimensionTwoEffectiveCount cutoff confidence tailConstant radius)
  have hrequirement : requirement ≤ (count : ℝ) := by
    dsimp [count, requirement]
    exact selectedShellGeometricDimensionTwoEffectiveCountRequirement_le_count cutoff confidence
      tailConstant radius
  have hthresholdZero : (64 : ℝ) ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact le_max_left _ _
  have hcount64 : 64 ≤ count := by
    have hreal : (64 : ℝ) ≤ count := hthresholdZero.trans hrequirement
    exact_mod_cast hreal
  have hthresholdOne :
      6 ^ 2 * selectedShellGeometricDimensionTwoCentralRootCoefficient confidence ^ 2 /
          radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hthresholdTwo :
      6 ^ 4 * selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient ^ 4 /
          radius ^ 4 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdThree :
      6 * selectedShellGeometricDimensionTwoCentralCountCoefficient confidence / radius ≤
        requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdFour :
      6 ^ 2 * selectedShellGeometricDimensionTwoSuccessorRootCoefficient cutoff confidence
          tailConstant ^ 2 / radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdFive :
      6 ^ 4 * selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient tailConstant ^ 4 /
          radius ^ 4 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact (((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdSix :
      6 ^ 2 * selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient cutoff confidence
          tailConstant ^ 2 / radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact (((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  apply selectedShellGeometricHeadSchedule_dimensionTwo_le_of_effectiveCountGates
    cutoff count confidence tailConstant radius hcount hcount64 hradius
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdOne.trans hrequirement
  · apply (div_le_iff₀ (pow_pos hradius 4)).mp
    exact hthresholdTwo.trans hrequirement
  · apply (div_le_iff₀ hradius).mp
    exact hthresholdThree.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdFour.trans hrequirement
  · apply (div_le_iff₀ (pow_pos hradius 4)).mp
    exact hthresholdFive.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdSix.trans hrequirement

/-- Any positive count dominating the seven critical-dimensional requirements
controls the finite compact-head schedule.  The base requirement `64` enables
the conservative logarithmic-depth estimate used by the two fourth-power
gates. -/
theorem selectedShellGeometricHeadSchedule_dimensionTwo_le_of_effectiveCountRequirement_le
    (cutoff count : ℕ) (confidence tailConstant radius : ℝ)
    (hcount : 0 < count) (hradius : 0 < radius)
    (hrequirement :
      selectedShellGeometricDimensionTwoEffectiveCountRequirement cutoff confidence tailConstant
        radius ≤ (count : ℝ)) :
    selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  let requirement := selectedShellGeometricDimensionTwoEffectiveCountRequirement cutoff confidence
    tailConstant radius
  have hthresholdZero : (64 : ℝ) ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact le_max_left _ _
  have hcount64 : 64 ≤ count := by
    have hreal : (64 : ℝ) ≤ count := hthresholdZero.trans hrequirement
    exact_mod_cast hreal
  have hthresholdOne :
      6 ^ 2 * selectedShellGeometricDimensionTwoCentralRootCoefficient confidence ^ 2 /
          radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hthresholdTwo :
      6 ^ 4 * selectedShellGeometricDimensionTwoCentralDepthQuarterCoefficient ^ 4 /
          radius ^ 4 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdThree :
      6 * selectedShellGeometricDimensionTwoCentralCountCoefficient confidence / radius ≤
        requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdFour :
      6 ^ 2 * selectedShellGeometricDimensionTwoSuccessorRootCoefficient cutoff confidence
          tailConstant ^ 2 / radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdFive :
      6 ^ 4 * selectedShellGeometricDimensionTwoSuccessorDepthQuarterCoefficient tailConstant ^ 4 /
          radius ^ 4 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact (((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hthresholdSix :
      6 ^ 2 * selectedShellGeometricDimensionTwoSuccessorSqrtCoefficient cutoff confidence
          tailConstant ^ 2 / radius ^ 2 ≤ requirement := by
    dsimp [requirement, selectedShellGeometricDimensionTwoEffectiveCountRequirement]
    exact (((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  apply selectedShellGeometricHeadSchedule_dimensionTwo_le_of_effectiveCountGates
    cutoff count confidence tailConstant radius hcount hcount64 hradius
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdOne.trans hrequirement
  · apply (div_le_iff₀ (pow_pos hradius 4)).mp
    exact hthresholdTwo.trans hrequirement
  · apply (div_le_iff₀ hradius).mp
    exact hthresholdThree.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdFour.trans hrequirement
  · apply (div_le_iff₀ (pow_pos hradius 4)).mp
    exact hthresholdFive.trans hrequirement
  · apply (div_le_iff₀ (sq_pos_of_pos hradius)).mp
    exact hthresholdSix.trans hrequirement

/-- The largest of the six explicit effective-count thresholds needed for the
supercritical selected-shell head at a positive target radius. -/
noncomputable def selectedShellGeometricSupercriticalEffectiveCountRequirement
    (dimension cutoff : ℕ) (confidence tailConstant radius : ℝ) : ℝ :=
  max
    (selectedShellGeometricSupercriticalRateCoefficient dimension ^ dimension /
      (radius / 6) ^ dimension)
    (max
      ((6 : ℝ) ^ 2 *
        (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) ^ 2 / radius ^ 2)
      (max
        (6 * (2 * Real.sqrt dimension *
          (16 * ((2 ^ dimension : ℕ) : ℝ) + 8 * (confidence + Real.log 2))) / radius)
        (max
          ((selectedShellGeometricSupercriticalRateCoefficient dimension *
            selectedShellGeometricTailMultiplier tailConstant) ^ dimension /
            (radius / 6) ^ dimension)
          (max
            ((6 : ℝ) ^ 2 *
              (2 * Real.sqrt dimension *
                Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) *
                (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2)
            ((6 : ℝ) ^ 2 *
              (2 * Real.sqrt dimension * Real.sqrt
                (16 * ((2 ^ dimension : ℕ) : ℝ) +
                  8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
                (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2)))))

/-- A concrete positive batch count for the six supercritical selected-shell
effective-count gates. -/
noncomputable def selectedShellGeometricSupercriticalEffectiveCount
    (dimension cutoff : ℕ) (confidence tailConstant radius : ℝ) : ℕ :=
  Math.positiveNatCeil
    (selectedShellGeometricSupercriticalEffectiveCountRequirement dimension cutoff confidence
      tailConstant radius)

/-- The concrete supercritical effective count is positive. -/
theorem one_le_selectedShellGeometricSupercriticalEffectiveCount
    (dimension cutoff : ℕ) (confidence tailConstant radius : ℝ) :
    1 ≤ selectedShellGeometricSupercriticalEffectiveCount dimension cutoff confidence
      tailConstant radius := by
  unfold selectedShellGeometricSupercriticalEffectiveCount
  exact Math.one_le_positiveNatCeil _

/-- The concrete supercritical effective count dominates its six-way real
requirement. -/
theorem selectedShellGeometricSupercriticalEffectiveCountRequirement_le_count
    (dimension cutoff : ℕ) (confidence tailConstant radius : ℝ) :
    selectedShellGeometricSupercriticalEffectiveCountRequirement dimension cutoff confidence
      tailConstant radius ≤
        selectedShellGeometricSupercriticalEffectiveCount dimension cutoff confidence
          tailConstant radius := by
  unfold selectedShellGeometricSupercriticalEffectiveCount
  exact Math.le_positiveNatCeil _

/-- Six visible real component bounds control the supercritical selected-shell
compact-head schedule.  The components are retained separately so that a
source-rate proof can discharge each by its corresponding effective-count
gate, rather than hiding the rate in an existential schedule selector. -/
theorem selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_sixth_component_bounds
    (dimension cutoff count : ℕ) (confidence tailConstant radius : ℝ)
    (hradius : 0 ≤ radius)
    (hcentralLeading :
      selectedShellGeometricSupercriticalLeadingTerm dimension count ≤ radius / 6)
    (hcentralRoot :
      selectedShellGeometricCentralRootTerm dimension count confidence ≤ radius / 6)
    (hcentralCount :
      selectedShellGeometricCentralCountTerm dimension count confidence ≤ radius / 6)
    (hsuccessorLeading : selectedShellGeometricSupercriticalLeadingTerm dimension count *
      selectedShellGeometricTailMultiplier tailConstant ≤ radius / 6)
    (hsuccessorRoot : selectedShellGeometricSuccessorRootTerm dimension cutoff count confidence *
      selectedShellGeometricTailMultiplier tailConstant ≤ radius / 6)
    (hsuccessorCount : selectedShellGeometricSuccessorCountTerm dimension cutoff count confidence *
      selectedShellGeometricTailMultiplier tailConstant ≤ radius / 6) :
    selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  unfold selectedShellGeometricHeadSchedule_dimensionGreaterTwo
  have hbudget := AppliedModelingLib.Math.ennreal_ofReal_paired_sum_three_le_ofReal_of_each_le_sixth
    (a := selectedShellGeometricSupercriticalLeadingTerm dimension count)
    (b := selectedShellGeometricCentralRootTerm dimension count confidence)
    (c := selectedShellGeometricCentralCountTerm dimension count confidence)
    (d := selectedShellGeometricSupercriticalLeadingTerm dimension count *
      selectedShellGeometricTailMultiplier tailConstant)
    (e := selectedShellGeometricSuccessorRootTerm dimension cutoff count confidence *
      selectedShellGeometricTailMultiplier tailConstant)
    (f := selectedShellGeometricSuccessorCountTerm dimension cutoff count confidence *
      selectedShellGeometricTailMultiplier tailConstant)
    hradius hcentralLeading hcentralRoot hcentralCount hsuccessorLeading hsuccessorRoot
      hsuccessorCount
  convert hbudget using 1
  simp only [selectedShellGeometricSupercriticalLeadingTerm,
    selectedShellGeometricCentralRootTerm, selectedShellGeometricCentralCountTerm,
    selectedShellGeometricSuccessorRootTerm, selectedShellGeometricSuccessorCountTerm,
    selectedShellGeometricTailMultiplier]
  ring

/-- The named leading component is the supercritical rate coefficient divided
by `N^(1/d)`. -/
theorem selectedShellGeometricSupercriticalLeadingTerm_eq_rateCoefficient_div_named
    (dimension : ℕ) (count : ℝ) :
    selectedShellGeometricSupercriticalLeadingTerm dimension count =
      selectedShellGeometricSupercriticalRateCoefficient dimension /
        count ^ ((dimension : ℝ)⁻¹) := by
  unfold selectedShellGeometricSupercriticalLeadingTerm
    selectedShellGeometricSupercriticalRateCoefficient
  ring

/-- Explicit polynomial, quadratic, and linear effective-count gates yield a
finite supercritical-dimensional selected-shell head bound.  The six gates
are left visible because the outer exponential-moment shell lift must choose
them jointly with its cutoff and confidence allocation. -/
theorem selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_effectiveCountGates
    (dimension cutoff count : ℕ) (confidence tailConstant radius : ℝ)
    (hdimension : 2 < dimension) (hcount : 0 < count) (hradius : 0 < radius)
    (hcentralLeadingGate : selectedShellGeometricSupercriticalRateCoefficient dimension ^ dimension ≤
      (count : ℝ) * (radius / 6) ^ dimension)
    (hcentralRootGate : 6 ^ 2 *
      (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) ^ 2 ≤
        (count : ℝ) * radius ^ 2)
    (hcentralCountGate : 6 *
      (2 * Real.sqrt dimension *
        (16 * ((2 ^ dimension : ℕ) : ℝ) + 8 * (confidence + Real.log 2))) ≤
        (count : ℝ) * radius)
    (hsuccessorLeadingGate : (selectedShellGeometricSupercriticalRateCoefficient dimension *
      selectedShellGeometricTailMultiplier tailConstant) ^ dimension ≤
        (count : ℝ) * (radius / 6) ^ dimension)
    (hsuccessorRootGate : 6 ^ 2 *
      (2 * Real.sqrt dimension *
        Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) *
        (4 * Real.sqrt tailConstant)) ^ 2 ≤
        (count : ℝ) * radius ^ 2)
    (hsuccessorCountGate : 6 ^ 2 *
      (2 * Real.sqrt dimension * Real.sqrt
        (16 * ((2 ^ dimension : ℕ) : ℝ) +
          8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
        (4 * Real.sqrt tailConstant)) ^ 2 ≤
        (count : ℝ) * radius ^ 2) :
    selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  apply selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_sixth_component_bounds
    dimension cutoff count confidence tailConstant radius hradius.le
  · rw [selectedShellGeometricSupercriticalLeadingTerm_eq_rateCoefficient_div_named]
    exact AppliedModelingLib.Math.div_rpow_nat_inv_le_of_pow_le dimension (by omega)
      (selectedShellGeometricSupercriticalRateCoefficient_pos dimension hdimension).le
      (by exact_mod_cast hcount) (by positivity) hcentralLeadingGate
  · unfold selectedShellGeometricCentralRootTerm
    exact AppliedModelingLib.Math.div_sqrt_nat_le_div_of_sq_mul_le count hcount (by positivity)
      hradius.le (by norm_num) hcentralRootGate
  · unfold selectedShellGeometricCentralCountTerm
    convert AppliedModelingLib.Math.div_nat_le_div_of_mul_le count hcount (by norm_num)
      hcentralCountGate using 1; ring
  · rw [selectedShellGeometricSupercriticalLeadingTerm_eq_rateCoefficient_div_named]
    have hcoefficient : 0 ≤ selectedShellGeometricSupercriticalRateCoefficient dimension *
        selectedShellGeometricTailMultiplier tailConstant := by
      apply mul_nonneg
      · exact (selectedShellGeometricSupercriticalRateCoefficient_pos dimension hdimension).le
      · unfold selectedShellGeometricTailMultiplier
        positivity
    have hbound := AppliedModelingLib.Math.div_rpow_nat_inv_le_of_pow_le dimension (by omega)
      hcoefficient (by exact_mod_cast hcount) (by positivity) hsuccessorLeadingGate
    convert hbound using 1; ring
  · unfold selectedShellGeometricSuccessorRootTerm selectedShellGeometricTailMultiplier
    convert AppliedModelingLib.Math.div_sqrt_nat_le_div_of_sq_mul_le count hcount
      (by positivity : 0 ≤ 2 * Real.sqrt dimension *
        Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) *
        (4 * Real.sqrt tailConstant)) hradius.le (by norm_num) hsuccessorRootGate using 1; ring
  · unfold selectedShellGeometricSuccessorCountTerm selectedShellGeometricTailMultiplier
    rw [Real.sqrt_div' _ (Nat.cast_nonneg count)]
    convert AppliedModelingLib.Math.div_sqrt_nat_le_div_of_sq_mul_le count hcount
      (by positivity : 0 ≤ 2 * Real.sqrt dimension * Real.sqrt
        (16 * ((2 ^ dimension : ℕ) : ℝ) +
          8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
        (4 * Real.sqrt tailConstant)) hradius.le (by norm_num) hsuccessorCountGate using 1; ring

/-- The concrete six-way ceiling selector satisfies every finite-head
effective-count gate in a supercritical dimension. -/
theorem selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_concreteEffectiveCount
    (dimension cutoff : ℕ) (confidence tailConstant radius : ℝ)
    (hdimension : 2 < dimension) (hradius : 0 < radius) :
    selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff
      (selectedShellGeometricSupercriticalEffectiveCount dimension cutoff confidence tailConstant radius)
      confidence tailConstant ≤ ENNReal.ofReal radius := by
  let count := selectedShellGeometricSupercriticalEffectiveCount dimension cutoff confidence
    tailConstant radius
  let requirement := selectedShellGeometricSupercriticalEffectiveCountRequirement
    dimension cutoff confidence tailConstant radius
  have hcount : 0 < count :=
    lt_of_lt_of_le zero_lt_one
      (one_le_selectedShellGeometricSupercriticalEffectiveCount dimension cutoff confidence
        tailConstant radius)
  have hrequirement : requirement ≤ (count : ℝ) := by
    dsimp [count, requirement]
    exact selectedShellGeometricSupercriticalEffectiveCountRequirement_le_count
      dimension cutoff confidence tailConstant radius
  apply selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_effectiveCountGates
    dimension cutoff count confidence tailConstant radius hdimension hcount hradius
  · have hquot : selectedShellGeometricSupercriticalRateCoefficient dimension ^ dimension /
        (radius / 6) ^ dimension ≤ (count : ℝ) := by
      calc
        selectedShellGeometricSupercriticalRateCoefficient dimension ^ dimension /
            (radius / 6) ^ dimension ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact le_max_left _ _
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos (by positivity) _)).mp hquot
  · have hquot : (6 : ℝ) ^ 2 *
        (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) ^ 2 /
          radius ^ 2 ≤ (count : ℝ) := by
      calc
        (6 : ℝ) ^ 2 *
            (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) ^ 2 /
            radius ^ 2 ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact (le_max_left _ _).trans (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos hradius _)).mp hquot
  · have hquot : 6 *
        (2 * Real.sqrt dimension *
          (16 * ((2 ^ dimension : ℕ) : ℝ) + 8 * (confidence + Real.log 2))) /
          radius ≤ (count : ℝ) := by
      calc
        6 *
            (2 * Real.sqrt dimension *
              (16 * ((2 ^ dimension : ℕ) : ℝ) + 8 * (confidence + Real.log 2))) /
            radius ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ hradius).mp hquot
  · have hquot : (selectedShellGeometricSupercriticalRateCoefficient dimension *
        selectedShellGeometricTailMultiplier tailConstant) ^ dimension /
          (radius / 6) ^ dimension ≤ (count : ℝ) := by
      calc
        (selectedShellGeometricSupercriticalRateCoefficient dimension *
            selectedShellGeometricTailMultiplier tailConstant) ^ dimension /
            (radius / 6) ^ dimension ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos (by positivity) _)).mp hquot
  · have hquot : (6 : ℝ) ^ 2 *
        (2 * Real.sqrt dimension *
          Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) *
          (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2 ≤ (count : ℝ) := by
      calc
        (6 : ℝ) ^ 2 *
            (2 * Real.sqrt dimension *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) *
              (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2 ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos hradius _)).mp hquot
  · have hquot : (6 : ℝ) ^ 2 *
        (2 * Real.sqrt dimension * Real.sqrt
          (16 * ((2 ^ dimension : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
          (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2 ≤ (count : ℝ) := by
      calc
        (6 : ℝ) ^ 2 *
            (2 * Real.sqrt dimension * Real.sqrt
              (16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
              (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2 ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos hradius _)).mp hquot

/-- Any positive count dominating the six-way effective-count requirement
controls the supercritical finite compact head.  This monotone-gate form is
what permits the compact selector to be joined with independent all-shell
mass and source-rate selectors by taking a maximum. -/
theorem selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_effectiveCountRequirement_le
    (dimension cutoff count : ℕ) (confidence tailConstant radius : ℝ)
    (hdimension : 2 < dimension) (hcount : 0 < count) (hradius : 0 < radius)
    (hrequirement :
      selectedShellGeometricSupercriticalEffectiveCountRequirement dimension cutoff confidence
        tailConstant radius ≤ (count : ℝ)) :
    selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  let requirement := selectedShellGeometricSupercriticalEffectiveCountRequirement
    dimension cutoff confidence tailConstant radius
  apply selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_effectiveCountGates
    dimension cutoff count confidence tailConstant radius hdimension hcount hradius
  · have hquot : selectedShellGeometricSupercriticalRateCoefficient dimension ^ dimension /
        (radius / 6) ^ dimension ≤ (count : ℝ) := by
      calc
        selectedShellGeometricSupercriticalRateCoefficient dimension ^ dimension /
            (radius / 6) ^ dimension ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact le_max_left _ _
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos (by positivity) _)).mp hquot
  · have hquot : (6 : ℝ) ^ 2 *
        (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) ^ 2 /
          radius ^ 2 ≤ (count : ℝ) := by
      calc
        (6 : ℝ) ^ 2 *
            (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) ^ 2 /
            radius ^ 2 ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact (le_max_left _ _).trans (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos hradius _)).mp hquot
  · have hquot : 6 *
        (2 * Real.sqrt dimension *
          (16 * ((2 ^ dimension : ℕ) : ℝ) + 8 * (confidence + Real.log 2))) /
          radius ≤ (count : ℝ) := by
      calc
        6 *
            (2 * Real.sqrt dimension *
              (16 * ((2 ^ dimension : ℕ) : ℝ) + 8 * (confidence + Real.log 2))) /
            radius ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ hradius).mp hquot
  · have hquot : (selectedShellGeometricSupercriticalRateCoefficient dimension *
        selectedShellGeometricTailMultiplier tailConstant) ^ dimension /
          (radius / 6) ^ dimension ≤ (count : ℝ) := by
      calc
        (selectedShellGeometricSupercriticalRateCoefficient dimension *
            selectedShellGeometricTailMultiplier tailConstant) ^ dimension /
            (radius / 6) ^ dimension ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos (by positivity) _)).mp hquot
  · have hquot : (6 : ℝ) ^ 2 *
        (2 * Real.sqrt dimension *
          Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) *
          (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2 ≤ (count : ℝ) := by
      calc
        (6 : ℝ) ^ 2 *
            (2 * Real.sqrt dimension *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) *
              (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2 ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos hradius _)).mp hquot
  · have hquot : (6 : ℝ) ^ 2 *
        (2 * Real.sqrt dimension * Real.sqrt
          (16 * ((2 ^ dimension : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
          (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2 ≤ (count : ℝ) := by
      calc
        (6 : ℝ) ^ 2 *
            (2 * Real.sqrt dimension * Real.sqrt
              (16 * ((2 ^ dimension : ℕ) : ℝ) +
                8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
              (4 * Real.sqrt tailConstant)) ^ 2 / radius ^ 2 ≤ requirement := by
          dsimp [requirement, selectedShellGeometricSupercriticalEffectiveCountRequirement]
          exact ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)
        _ ≤ count := hrequirement
    exact (div_le_iff₀ (pow_pos hradius _)).mp hquot

/-- The pointwise concrete effective-count selector as an adaptive batch
schedule for a prescribed confidence allocation. -/
noncomputable def selectedShellGeometricSupercriticalConcreteCountSchedule
    (dimension cutoff : ℕ) (confidence : ℕ → ℝ) (tailConstant radius : ℝ) : ℕ → ℕ :=
  fun iteration => selectedShellGeometricSupercriticalEffectiveCount dimension cutoff
    (confidence iteration) tailConstant radius

/-- Every batch in the concrete supercritical schedule is nonempty. -/
theorem pos_selectedShellGeometricSupercriticalConcreteCountSchedule
    (dimension cutoff : ℕ) (confidence : ℕ → ℝ) (tailConstant radius : ℝ)
    (iteration : ℕ) :
    0 < selectedShellGeometricSupercriticalConcreteCountSchedule dimension cutoff confidence
      tailConstant radius iteration := by
  unfold selectedShellGeometricSupercriticalConcreteCountSchedule
  exact lt_of_lt_of_le zero_lt_one
    (one_le_selectedShellGeometricSupercriticalEffectiveCount dimension cutoff
      (confidence iteration) tailConstant radius)

/-- The concrete supercritical schedule bounds the selected-shell head at
every round by its prescribed positive radius. -/
theorem selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_concreteCountSchedule
    (dimension cutoff : ℕ) (confidence : ℕ → ℝ) (tailConstant radius : ℝ)
    (hdimension : 2 < dimension) (hradius : 0 < radius) (iteration : ℕ) :
    selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff
      (selectedShellGeometricSupercriticalConcreteCountSchedule dimension cutoff confidence
        tailConstant radius iteration)
      (confidence iteration) tailConstant ≤ ENNReal.ofReal radius := by
  exact selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_concreteEffectiveCount
    dimension cutoff (confidence iteration) tailConstant radius hdimension hradius

/-- A polynomial `N * r^d` gate controls the leading supercritical
selected-shell compact-head term.  The generic numerical inversion is
`Math.div_rpow_nat_inv_le_of_pow_le`; its exact Mathlib provenance is recorded
there rather than duplicated here. -/
theorem selectedShellGeometricSupercriticalRateCoefficient_div_rpow_count_le_of_pow_gate
    (dimension : ℕ) (hdimension : 2 < dimension)
    (count : ℝ) (hcount : 0 < count)
    {radius : ℝ} (hradius : 0 < radius)
    (hgate : selectedShellGeometricSupercriticalRateCoefficient dimension ^ dimension ≤
      count * radius ^ dimension) :
    selectedShellGeometricSupercriticalRateCoefficient dimension /
      count ^ ((dimension : ℝ)⁻¹) ≤ radius := by
  apply Math.div_rpow_nat_inv_le_of_pow_le dimension (by omega) ?_ hcount hradius hgate
  unfold selectedShellGeometricSupercriticalRateCoefficient
  have hratio : 1 < Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simp only [one_mul]
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr
    have hpow : 2 ^ 2 < 2 ^ dimension :=
      Nat.pow_lt_pow_right (by norm_num) hdimension
    norm_num at hpow ⊢
    exact_mod_cast hpow
  have hden_pos : 0 < Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1 :=
    sub_pos.mpr hratio
  positivity

/-- The leading term as it appears in the retained selected-shell schedule is
the named supercritical rate coefficient divided by `N^(1/d)`.  Keeping this
rewrite separate preserves the stable schedule syntax used by the older shell
budget proofs. -/
theorem selectedShellGeometricSupercriticalLeadingTerm_eq_rateCoefficient_div
    (dimension : ℕ) (count : ℝ) :
    (2 * Real.sqrt dimension +
        Real.sqrt dimension * Real.sqrt 2 /
          (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
      ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
        count ^ ((dimension : ℝ)⁻¹)) =
      selectedShellGeometricSupercriticalRateCoefficient dimension /
        count ^ ((dimension : ℝ)⁻¹) := by
  unfold selectedShellGeometricSupercriticalRateCoefficient
  ring

/-- The original leading term of the supercritical selected-shell schedule is
at most `radius` under its explicit polynomial effective-count gate. -/
theorem selectedShellGeometricSupercriticalLeadingTerm_le_of_pow_gate
    (dimension : ℕ) (hdimension : 2 < dimension)
    (count : ℝ) (hcount : 0 < count)
    {radius : ℝ} (hradius : 0 < radius)
    (hgate : selectedShellGeometricSupercriticalRateCoefficient dimension ^ dimension ≤
      count * radius ^ dimension) :
    (2 * Real.sqrt dimension +
        Real.sqrt dimension * Real.sqrt 2 /
          (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
      ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
        count ^ ((dimension : ℝ)⁻¹)) ≤ radius := by
  rw [selectedShellGeometricSupercriticalLeadingTerm_eq_rateCoefficient_div]
  exact selectedShellGeometricSupercriticalRateCoefficient_div_rpow_count_le_of_pow_gate
    dimension hdimension count hcount hradius hgate

/-- A positive real-power inverse-count term plus an inverse-square-root term
vanishes along natural batch counts. -/
theorem tendsto_div_rpow_add_div_sqrt_nat_nhds_zero
    {power : ℝ} (hpower : 0 < power) (first second : ℝ) :
    Filter.Tendsto (fun count : ℕ =>
      first / (count : ℝ) ^ power + second / Real.sqrt (count : ℝ))
      Filter.atTop (nhds 0) := by
  have hcount : Filter.Tendsto (fun count : ℕ => (count : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hpow : Filter.Tendsto (fun count : ℕ => (count : ℝ) ^ power)
      Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hpower |>.comp hcount
  have hfirst : Filter.Tendsto (fun count : ℕ => first / (count : ℝ) ^ power)
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop hpow first
  have hsqrt : Filter.Tendsto (fun count : ℕ => Real.sqrt (count : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hcount
  have hsecond : Filter.Tendsto (fun count : ℕ => second / Real.sqrt (count : ℝ))
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop hsqrt second
  simpa using hfirst.add hsecond

/-- The square root of a fixed inverse-count term vanishes along natural
batch counts. -/
theorem tendsto_sqrt_div_nat_nhds_zero (constant : ℝ) :
    Filter.Tendsto (fun count : ℕ => Real.sqrt (constant / (count : ℝ)))
      Filter.atTop (nhds 0) := by
  have hcount : Filter.Tendsto (fun count : ℕ => (count : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hdiv : Filter.Tendsto (fun count : ℕ => constant / (count : ℝ))
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop hcount constant
  simpa only [Function.comp_apply, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hdiv

/-- The critical two-dimensional effective dyadic depth grows only
logarithmically, so its contribution divided by `sqrt N` vanishes. -/
theorem tendsto_dyadicEffectiveCountDepth_two_div_sqrt_nat_nhds_zero :
    Filter.Tendsto (fun count : ℕ =>
      (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
        Real.sqrt (count : ℝ)) Filter.atTop (nhds 0) := by
  have hlogFour_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hright : Filter.Tendsto (fun count : ℕ =>
      (1 / Real.log 4) * (Real.log (count : ℝ) / Real.sqrt (count : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul Math.tendsto_log_div_sqrt_nat_nhds_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 64] with count hcount
    exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 64] with count hcount
    have hcount_real : (64 : ℝ) ≤ count := by exact_mod_cast hcount
    have hcount_pos : 0 < (count : ℝ) := lt_of_lt_of_le (by norm_num) hcount_real
    have hratio_one : 1 ≤ (count : ℝ) / 64 := by
      apply (one_le_div (by norm_num : (0 : ℝ) < 64)).mpr
      simpa using hcount_real
    have hratio_pos : 0 < (count : ℝ) / 64 := lt_of_lt_of_le zero_lt_one hratio_one
    have hlog_nonneg : 0 ≤ Real.logb 4 ((count : ℝ) / 64) := by
      unfold Real.logb
      exact div_nonneg (Real.log_nonneg hratio_one) hlogFour_pos.le
    have hratio_le : (count : ℝ) / 64 ≤ count := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
      nlinarith
    have hdepth_le_log : (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) ≤
        Real.log (count : ℝ) / Real.log 4 := by
      have hfloor : (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) ≤
          Real.logb 4 ((count : ℝ) / 64) := by
        change (Nat.floor (Real.logb 4 (((count : ℝ) / 16) / 4)) : ℝ) ≤ _
        convert Nat.floor_le hlog_nonneg using 1; ring
      calc
        (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) ≤
            Real.logb 4 ((count : ℝ) / 64) := hfloor
        _ ≤ Real.logb 4 (count : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) hratio_pos hratio_le
        _ = Real.log (count : ℝ) / Real.log 4 := by
          rw [Real.logb]
    have hsqrt_pos : 0 < Real.sqrt (count : ℝ) := Real.sqrt_pos.2 hcount_pos
    calc
      (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
          Real.sqrt (count : ℝ) ≤
          (Real.log (count : ℝ) / Real.log 4) / Real.sqrt (count : ℝ) :=
        div_le_div_of_nonneg_right hdepth_le_log hsqrt_pos.le
      _ = (1 / Real.log 4) *
          (Real.log (count : ℝ) / Real.sqrt (count : ℝ)) := by
        field_simp [hlogFour_pos.ne']

/--
For a fixed finite cutoff and confidence allocation, the one-dimensional
finite compact-head budget vanishes as the batch count grows.  This is a
numerical schedule fact only; no source rate inversion is concealed here.
-/
theorem tendsto_selectedShellGeometricHeadSchedule_dimensionOne_nhds_zero
    (cutoff : ℕ) (confidence tailConstant : ℝ) :
    Filter.Tendsto
      (fun count : ℕ =>
        selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailConstant)
      Filter.atTop (nhds 0) := by
  have hcount : Filter.Tendsto (fun count : ℕ => (count : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hsqrtCount : Filter.Tendsto (fun count : ℕ => Real.sqrt (count : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hcount
  have hdiv : ∀ constant : ℝ,
      Filter.Tendsto (fun count : ℕ => constant / (count : ℝ)) Filter.atTop (nhds 0) := by
    intro constant
    exact Filter.Tendsto.const_div_atTop hcount constant
  have hdivSqrt : ∀ constant : ℝ,
      Filter.Tendsto (fun count : ℕ => constant / Real.sqrt (count : ℝ))
        Filter.atTop (nhds 0) := by
    intro constant
    exact Filter.Tendsto.const_div_atTop hsqrtCount constant
  have hsqrtDiv : ∀ constant : ℝ,
      Filter.Tendsto (fun count : ℕ => Real.sqrt (constant / (count : ℝ)))
        Filter.atTop (nhds 0) := by
    intro constant
    simpa only [Function.comp_apply, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp (hdiv constant))
  unfold selectedShellGeometricHeadSchedule_dimensionOne
  have hcentralFirst : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      (128 / (count : ℝ) +
        (2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count))
      Filter.atTop (nhds 0) := by
    have hreal := (hdiv 128).add
      (hdivSqrt (2 * (1 / (1 - 1 / Real.sqrt 2)) +
        2 * Real.sqrt (confidence + Real.log 2)))
    have hrealzero : Filter.Tendsto (fun count : ℕ =>
        128 / (count : ℝ) +
          (2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count)
        Filter.atTop (nhds 0) := by
      simpa using hreal
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hrealzero
  have hcentralSecond : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      (2 * Real.sqrt 1 *
        ((16 * ((2 ^ 1 : ℕ) : ℝ) + 8 * (confidence + Real.log 2)) / (count : ℝ))))
      Filter.atTop (nhds 0) := by
    have hreal := (hdiv (16 * ((2 ^ 1 : ℕ) : ℝ) +
      8 * (confidence + Real.log 2))).const_mul (2 * Real.sqrt 1)
    have hrealzero : Filter.Tendsto (fun count : ℕ => 2 * Real.sqrt 1 *
        ((16 * ((2 ^ 1 : ℕ) : ℝ) + 8 * (confidence + Real.log 2)) / (count : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hreal
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, mul_assoc] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hrealzero
  have hcentral : Filter.Tendsto (fun count : ℕ =>
      ENNReal.ofReal (128 / (count : ℝ) +
        (2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt count) +
      ENNReal.ofReal (2 * Real.sqrt 1 *
        ((16 * ((2 ^ 1 : ℕ) : ℝ) + 8 * (confidence + Real.log 2)) / (count : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa using hcentralFirst.add hcentralSecond
  have hsuccessorFirst : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      ((128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
        ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
          2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) * (4 * Real.sqrt tailConstant)))
      Filter.atTop (nhds 0) := by
    have hreal := ((hdiv 128).mul_const (2 * ((2 : ℝ) ^ cutoff - 1))).add
      ((hdivSqrt (2 * (1 / (1 - 1 / Real.sqrt 2)) +
        2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2))).mul_const
        (4 * Real.sqrt tailConstant))
    have hrealzero : Filter.Tendsto (fun count : ℕ =>
        (128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
          ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count) * (4 * Real.sqrt tailConstant))
        Filter.atTop (nhds 0) := by
      simpa using hreal
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, mul_assoc] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hrealzero
  have hsuccessorSecond : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      (2 * Real.sqrt
        ((16 * ((2 ^ 1 : ℕ) : ℝ) +
          8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
        (4 * Real.sqrt tailConstant)))
      Filter.atTop (nhds 0) := by
    let root : ℝ := 16 * ((2 ^ 1 : ℕ) : ℝ) +
      8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)
    let multiplier : ℝ := 2 * Real.sqrt 1
    let tail : ℝ := 4 * Real.sqrt tailConstant
    let transform : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (multiplier * x * tail)
    have hroot := hsqrtDiv root
    have hscalar : Continuous (fun x : ℝ => multiplier * x * tail) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have htransform : Continuous transform :=
      ENNReal.continuous_ofReal.comp hscalar
    have hlimit := htransform.continuousAt.tendsto.comp hroot
    have htransform_zero : transform 0 = 0 := by
      simp [transform]
    rw [htransform_zero] at hlimit
    refine Filter.Tendsto.congr' ?_ hlimit
    filter_upwards with count
    dsimp [root, multiplier, tail, transform, Function.comp_apply]
    rw [Real.sqrt_div' _ (Nat.cast_nonneg count)]
    norm_num
  simpa only [add_zero] using hcentral.add (hsuccessorFirst.add hsuccessorSecond)

/-- A fixed one-dimensional source head can be made smaller than any positive
deterministic tolerance by choosing a positive finite batch count. -/
theorem exists_pos_selectedShellGeometricHeadSchedule_dimensionOne_lt_of_pos
    (cutoff : ℕ) (confidence tailConstant : ℝ) {tolerance : ℝ}
    (htolerance : 0 < tolerance) :
    ∃ count : ℕ, 0 < count ∧
      selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailConstant <
        ENNReal.ofReal tolerance := by
  have htarget : 0 < ENNReal.ofReal tolerance := ENNReal.ofReal_pos.mpr htolerance
  have hevent : ∀ᶠ count : ℕ in Filter.atTop,
      selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailConstant <
        ENNReal.ofReal tolerance :=
    tendsto_selectedShellGeometricHeadSchedule_dimensionOne_nhds_zero
      cutoff confidence tailConstant (isOpen_Iio.mem_nhds htarget)
  rcases (Filter.eventually_atTop.1 hevent) with ⟨count, hcount⟩
  refine ⟨max count 1, lt_of_lt_of_le (by norm_num) (Nat.le_max_right _ _), ?_⟩
  exact hcount _ (Nat.le_max_left _ _)

/-- For a fixed cutoff and confidence allocation, the critical-dimensional
compact head schedule vanishes with the batch count. -/
theorem tendsto_selectedShellGeometricHeadSchedule_dimensionTwo_nhds_zero
    (cutoff : ℕ) (confidence tailConstant : ℝ) :
    Filter.Tendsto
      (fun count : ℕ => selectedShellGeometricHeadSchedule_dimensionTwo
        cutoff count confidence tailConstant)
      Filter.atTop (nhds 0) := by
  let centralConstant : ℝ := 32 * Real.sqrt 2 +
    2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)
  let successorConstant : ℝ := 32 * Real.sqrt 2 +
    2 * Real.sqrt 2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)
  let centralCount : ℝ := 2 * Real.sqrt 2 *
    (16 * ((2 ^ 2 : ℕ) : ℝ) + 8 * (confidence + Real.log 2))
  let successorCount : ℝ := 16 * ((2 ^ 2 : ℕ) : ℝ) +
    8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)
  let tail : ℝ := 4 * Real.sqrt tailConstant
  have hcount : Filter.Tendsto (fun count : ℕ => (count : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hsqrtCount : Filter.Tendsto (fun count : ℕ => Real.sqrt (count : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hcount
  have hdiv : ∀ constant : ℝ,
      Filter.Tendsto (fun count : ℕ => constant / (count : ℝ)) Filter.atTop (nhds 0) := by
    intro constant
    exact Filter.Tendsto.const_div_atTop hcount constant
  have hdivSqrt : ∀ constant : ℝ,
      Filter.Tendsto (fun count : ℕ => constant / Real.sqrt (count : ℝ))
        Filter.atTop (nhds 0) := by
    intro constant
    exact Filter.Tendsto.const_div_atTop hsqrtCount constant
  have hdepth := tendsto_dyadicEffectiveCountDepth_two_div_sqrt_nat_nhds_zero
  have hcentralSum : Filter.Tendsto (fun count : ℕ =>
      centralConstant / Real.sqrt (count : ℝ) +
        4 * ((Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
          Real.sqrt (count : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (hdivSqrt centralConstant).add (hdepth.const_mul 4)
  have hsuccessorSum : Filter.Tendsto (fun count : ℕ =>
      successorConstant / Real.sqrt (count : ℝ) +
        4 * ((Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16) : ℝ) /
          Real.sqrt (count : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (hdivSqrt successorConstant).add (hdepth.const_mul 4)
  have hcentralFirstReal : Filter.Tendsto (fun count : ℕ =>
      (32 * Real.sqrt 2 +
        4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
        2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt (count : ℝ))
      Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ hcentralSum
    filter_upwards with count
    dsimp [centralConstant]
    ring
  have hcentralFirst : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      ((32 * Real.sqrt 2 +
        4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
        2 * Real.sqrt 2 * Real.sqrt (confidence + Real.log 2)) / Real.sqrt (count : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hcentralFirstReal
  have hcentralSecondReal : Filter.Tendsto (fun count : ℕ => centralCount / (count : ℝ))
      Filter.atTop (nhds 0) := hdiv centralCount
  have hcentralSecond : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      (2 * Real.sqrt 2 *
        ((16 * ((2 ^ 2 : ℕ) : ℝ) + 8 * (confidence + Real.log 2)) / (count : ℝ))))
      Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun count : ℕ => 2 * Real.sqrt 2 *
        ((16 * ((2 ^ 2 : ℕ) : ℝ) + 8 * (confidence + Real.log 2)) / (count : ℝ)))
        Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.congr' ?_ hcentralSecondReal
      filter_upwards with count
      dsimp [centralCount]
      ring
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  have hsuccessorFirstReal : Filter.Tendsto (fun count : ℕ =>
      ((32 * Real.sqrt 2 +
        4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
        2 * Real.sqrt 2 *
          Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt (count : ℝ)) * tail) Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun count : ℕ =>
        (32 * Real.sqrt 2 +
          4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
          2 * Real.sqrt 2 *
            Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt (count : ℝ)) Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.congr' ?_ hsuccessorSum
      filter_upwards with count
      dsimp [successorConstant]
      ring
    simpa using hbase.mul_const tail
  have hsuccessorFirst : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      (((32 * Real.sqrt 2 +
        4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
        2 * Real.sqrt 2 *
          Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt (count : ℝ)) * tail)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hsuccessorFirstReal
  have hroot := tendsto_sqrt_div_nat_nhds_zero successorCount
  let multiplier : ℝ := 2 * Real.sqrt 2
  let transform : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (multiplier * x * tail)
  have hscalar : Continuous (fun x : ℝ => multiplier * x * tail) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have htransform : Continuous transform := ENNReal.continuous_ofReal.comp hscalar
  have hlimit := htransform.continuousAt.tendsto.comp hroot
  have htransform_zero : transform 0 = 0 := by simp [transform]
  rw [htransform_zero] at hlimit
  have hsuccessorSecond : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      (2 * Real.sqrt 2 * Real.sqrt
        ((16 * ((2 ^ 2 : ℕ) : ℝ) +
          8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) * tail))
      Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ hlimit
    filter_upwards with count
    dsimp [successorCount, multiplier, transform, Function.comp_apply]
  unfold selectedShellGeometricHeadSchedule_dimensionTwo
  simpa only [tail, add_zero] using
    (hcentralFirst.add hcentralSecond).add (hsuccessorFirst.add hsuccessorSecond)

/-- A fixed critical-dimensional source head can be made smaller than any
positive deterministic tolerance by a positive finite batch count. -/
theorem exists_pos_selectedShellGeometricHeadSchedule_dimensionTwo_lt_of_pos
    (cutoff : ℕ) (confidence tailConstant : ℝ) {tolerance : ℝ}
    (htolerance : 0 < tolerance) :
    ∃ count : ℕ, 0 < count ∧
      selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence tailConstant <
        ENNReal.ofReal tolerance := by
  have htarget : 0 < ENNReal.ofReal tolerance := ENNReal.ofReal_pos.mpr htolerance
  have hevent : ∀ᶠ count : ℕ in Filter.atTop,
      selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence tailConstant <
        ENNReal.ofReal tolerance :=
    tendsto_selectedShellGeometricHeadSchedule_dimensionTwo_nhds_zero
      cutoff confidence tailConstant (isOpen_Iio.mem_nhds htarget)
  rcases (Filter.eventually_atTop.1 hevent) with ⟨count, hcount⟩
  refine ⟨max count 1, lt_of_lt_of_le (by norm_num) (Nat.le_max_right _ _), ?_⟩
  exact hcount _ (Nat.le_max_left _ _)

/-- For a fixed cutoff and confidence allocation, the supercritical compact
head schedule vanishes with the batch count. -/
theorem tendsto_selectedShellGeometricHeadSchedule_dimensionGreaterTwo_nhds_zero
    (dimension cutoff : ℕ) (hdimension : 2 < dimension)
    (confidence tailConstant : ℝ) :
    Filter.Tendsto
      (fun count : ℕ => selectedShellGeometricHeadSchedule_dimensionGreaterTwo
        dimension cutoff count confidence tailConstant)
      Filter.atTop (nhds 0) := by
  let power : ℝ := (dimension : ℝ)⁻¹
  let common : ℝ := 2 * Real.sqrt dimension +
    Real.sqrt dimension * Real.sqrt 2 /
      (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))
  let scale : ℝ := (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ power
  let centralRoot : ℝ := 2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)
  let successorRoot : ℝ := 2 * Real.sqrt dimension *
    Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)
  let centralCount : ℝ := 2 * Real.sqrt dimension *
    (16 * ((2 ^ dimension : ℕ) : ℝ) + 8 * (confidence + Real.log 2))
  let successorCount : ℝ := 16 * ((2 ^ dimension : ℕ) : ℝ) +
    8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)
  let tail : ℝ := 4 * Real.sqrt tailConstant
  have hdimensionReal : 0 < (dimension : ℝ) := by
    exact_mod_cast (lt_trans (by norm_num : 0 < 2) hdimension)
  have hpower : 0 < power := by
    dsimp [power]
    exact inv_pos.mpr hdimensionReal
  have hcount : Filter.Tendsto (fun count : ℕ => (count : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hpowCount : Filter.Tendsto (fun count : ℕ => (count : ℝ) ^ power)
      Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hpower |>.comp hcount
  have hscaleDiv : Filter.Tendsto (fun count : ℕ => scale / (count : ℝ) ^ power)
      Filter.atTop (nhds 0) := Filter.Tendsto.const_div_atTop hpowCount scale
  have hsqrtCount : Filter.Tendsto (fun count : ℕ => Real.sqrt (count : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hcount
  have hdivSqrt : ∀ constant : ℝ,
      Filter.Tendsto (fun count : ℕ => constant / Real.sqrt (count : ℝ))
        Filter.atTop (nhds 0) := by
    intro constant
    exact Filter.Tendsto.const_div_atTop hsqrtCount constant
  have hdiv : ∀ constant : ℝ,
      Filter.Tendsto (fun count : ℕ => constant / (count : ℝ))
        Filter.atTop (nhds 0) := by
    intro constant
    exact Filter.Tendsto.const_div_atTop hcount constant
  have hcentralBase : Filter.Tendsto (fun count : ℕ =>
      common * (scale / (count : ℝ) ^ power) +
        centralRoot / Real.sqrt (count : ℝ)) Filter.atTop (nhds 0) := by
    simpa using (hscaleDiv.const_mul common).add (hdivSqrt centralRoot)
  have hsuccessorBase : Filter.Tendsto (fun count : ℕ =>
      common * (scale / (count : ℝ) ^ power) +
        successorRoot / Real.sqrt (count : ℝ)) Filter.atTop (nhds 0) := by
    simpa using (hscaleDiv.const_mul common).add (hdivSqrt successorRoot)
  have hcentralFirst : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      ((2 * Real.sqrt dimension +
        Real.sqrt dimension * Real.sqrt 2 /
          (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
        ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
        (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
          Real.sqrt count)) Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun count : ℕ =>
        ((2 * Real.sqrt dimension +
          Real.sqrt dimension * Real.sqrt 2 /
            (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          ((16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
            (count : ℝ) ^ ((dimension : ℝ)⁻¹)) +
          (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) /
            Real.sqrt count)) Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.congr' ?_ hcentralBase
      filter_upwards with count
      dsimp [common, scale, centralRoot, power]
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  have hcentralSecond : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      (2 * Real.sqrt dimension *
        ((16 * ((2 ^ dimension : ℕ) : ℝ) +
          8 * (confidence + Real.log 2)) / (count : ℝ)))) Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun count : ℕ => 2 * Real.sqrt dimension *
        ((16 * ((2 ^ dimension : ℕ) : ℝ) +
          8 * (confidence + Real.log 2)) / (count : ℝ))) Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.congr' ?_ (hdiv centralCount)
      filter_upwards with count
      dsimp [centralCount]
      ring
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  have hsuccessorFirst : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      (((2 * Real.sqrt dimension +
        Real.sqrt dimension * Real.sqrt 2 /
          (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
        (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
          (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
        (2 * Real.sqrt dimension *
          Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) * tail)) Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun count : ℕ =>
        (((2 * Real.sqrt dimension +
          Real.sqrt dimension * Real.sqrt 2 /
            (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
          (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
            (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
            (2 * Real.sqrt dimension *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
              Real.sqrt count) * tail)) Filter.atTop (nhds 0) := by
      have hbase : Filter.Tendsto (fun count : ℕ =>
          ((2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
            (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
              (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
            (2 * Real.sqrt dimension *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
              Real.sqrt count)) Filter.atTop (nhds 0) := by
        refine Filter.Tendsto.congr' ?_ hsuccessorBase
        filter_upwards with count
        dsimp [common, scale, successorRoot, power]
        first | rfl | ring
      simpa using hbase.mul_const tail
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  have hroot := tendsto_sqrt_div_nat_nhds_zero successorCount
  let multiplier : ℝ := 2 * Real.sqrt dimension
  let transform : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (multiplier * x * tail)
  have hscalar : Continuous (fun x : ℝ => multiplier * x * tail) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have htransform : Continuous transform := ENNReal.continuous_ofReal.comp hscalar
  have hlimit := htransform.continuousAt.tendsto.comp hroot
  have htransform_zero : transform 0 = 0 := by simp [transform]
  rw [htransform_zero] at hlimit
  have hsuccessorSecond : Filter.Tendsto (fun count : ℕ => ENNReal.ofReal
      (2 * Real.sqrt dimension * Real.sqrt
        ((16 * ((2 ^ dimension : ℕ) : ℝ) +
          8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) * tail))
      Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ hlimit
    filter_upwards with count
    dsimp [successorCount, multiplier, transform, Function.comp_apply]
  unfold selectedShellGeometricHeadSchedule_dimensionGreaterTwo
  simpa only [selectedShellGeometricSupercriticalRateCoefficient, tail, add_zero] using
    (hcentralFirst.add hcentralSecond).add (hsuccessorFirst.add hsuccessorSecond)

/-- A fixed supercritical source head can be made smaller than any positive
deterministic tolerance by a positive finite batch count. -/
theorem exists_pos_selectedShellGeometricHeadSchedule_dimensionGreaterTwo_lt_of_pos
    (dimension cutoff : ℕ) (hdimension : 2 < dimension)
    (confidence tailConstant : ℝ) {tolerance : ℝ} (htolerance : 0 < tolerance) :
    ∃ count : ℕ, 0 < count ∧
      selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count
        confidence tailConstant < ENNReal.ofReal tolerance := by
  have htarget : 0 < ENNReal.ofReal tolerance := ENNReal.ofReal_pos.mpr htolerance
  have hevent : ∀ᶠ count : ℕ in Filter.atTop,
      selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count
        confidence tailConstant < ENNReal.ofReal tolerance :=
    tendsto_selectedShellGeometricHeadSchedule_dimensionGreaterTwo_nhds_zero
      dimension cutoff hdimension confidence tailConstant (isOpen_Iio.mem_nhds htarget)
  rcases (Filter.eventually_atTop.1 hevent) with ⟨count, hcount⟩
  refine ⟨max count 1, lt_of_lt_of_le (by norm_num) (Nat.le_max_right _ _), ?_⟩
  exact hcount _ (Nat.le_max_left _ _)

/--
The full one-dimensional finite compact head has a closed deterministic
schedule: the named central budget plus the compiled radial successor head.
-/
theorem selectedShellGeometricCompactHeadBudget_dimensionOne_le_scheduled
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    selectedShellGeometricCompactHeadBudget 1 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence ≤
      selectedShellGeometricCentralSchedule_dimensionOne count confidence +
        (ENNReal.ofReal
          ((128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
            ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
              2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
              Real.sqrt count) *
              (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        ENNReal.ofReal
          (2 * Real.sqrt
            ((16 * ((2 ^ 1 : ℕ) : ℝ) +
              8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
  apply selectedShellGeometricCompactHeadBudget_le_of_central_add_noncentral
    1 cutoff count law confidence
      (selectedShellGeometricCentralSchedule_dimensionOne count confidence)
      (ENNReal.ofReal
        ((128 / (count : ℝ)) * (2 * ((2 : ℝ) ^ cutoff - 1)) +
          ((2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
      ENNReal.ofReal
        (2 * Real.sqrt
          ((16 * ((2 ^ 1 : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))))
  · simpa [selectedShellGeometricCentralSchedule_dimensionOne] using
      (euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionOne_le
        cutoff count law confidence hcount hconfidence)
  · exact selectedShellGeometricCompactHeadBudget_dimensionOne_le_central_add_noncentral
      cutoff count law hcount hconfidence halpha hgamma hmoment

/-- The one-dimensional schedule restated with its radial-tail constant as a
visible argument. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionOne_le_headSchedule
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    selectedShellGeometricCompactHeadBudget 1 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence
        (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
  simpa [selectedShellGeometricHeadSchedule_dimensionOne] using
    (selectedShellGeometricCompactHeadBudget_dimensionOne_le_scheduled
      cutoff count law hcount hconfidence halpha hgamma hmoment)

/-- A uniform fifth-order tail bound can replace the law-specific constant in
the one-dimensional finite-head schedule. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionOne_le_headSchedule_of_tail_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    {alpha gamma confidence tailBound : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (htail : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound) :
    selectedShellGeometricCompactHeadBudget 1 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailBound := by
  calc
    selectedShellGeometricCompactHeadBudget 1 cutoff count law
        (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence
          (fifthOrderExponentialRadialTailConstant law alpha gamma) :=
      selectedShellGeometricCompactHeadBudget_dimensionOne_le_headSchedule
        cutoff count law hcount hconfidence halpha hgamma hmoment
    _ ≤ selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailBound := by
      have hsqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hsqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 :=
        Real.sq_sqrt (by norm_num)
      have hsqrt_two_one : 1 < Real.sqrt 2 := by
        nlinarith
      have hinv_lt_one : 1 / Real.sqrt 2 < 1 := by
        rw [div_lt_iff₀ hsqrt_two_pos]
        simpa using hsqrt_two_one
      have hbase_pos : 0 < 1 - 1 / Real.sqrt 2 := sub_pos.mpr hinv_lt_one
      have hinner_nonneg : 0 ≤ confidence +
          (cutoff + 1 : ℝ) * Real.log 2 := by
        apply add_nonneg hconfidence
        exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
      have hcoefficient_nonneg : 0 ≤
          (2 * (1 / (1 - 1 / Real.sqrt 2)) +
            2 * Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count := by
        apply div_nonneg
        · apply add_nonneg
          · exact mul_nonneg (by norm_num) (le_of_lt (one_div_pos.mpr hbase_pos))
          · positivity
        · positivity
      unfold selectedShellGeometricHeadSchedule_dimensionOne
      gcongr

/--
The full critical-dimensional finite compact head has a closed deterministic
schedule: the named central budget plus the compiled radial successor head.
-/
theorem selectedShellGeometricCompactHeadBudget_dimensionTwo_le_scheduled
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    selectedShellGeometricCompactHeadBudget 2 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence ≤
      selectedShellGeometricCentralSchedule_dimensionTwo count confidence +
        (ENNReal.ofReal
          (((32 * Real.sqrt 2 +
              4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
              2 * Real.sqrt 2 *
                Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
        ENNReal.ofReal
          (2 * Real.sqrt 2 * Real.sqrt
            ((16 * ((2 ^ 2 : ℕ) : ℝ) +
              8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
            (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma)))) := by
  apply selectedShellGeometricCompactHeadBudget_le_of_central_add_noncentral
    2 cutoff count law confidence
      (selectedShellGeometricCentralSchedule_dimensionTwo count confidence)
      (ENNReal.ofReal
        (((32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
          Real.sqrt count) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))) +
      ENNReal.ofReal
        (2 * Real.sqrt 2 * Real.sqrt
          ((16 * ((2 ^ 2 : ℕ) : ℝ) +
            8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) / (count : ℝ)) *
          (4 * Real.sqrt (fifthOrderExponentialRadialTailConstant law alpha gamma))))
  · simpa [selectedShellGeometricCentralSchedule_dimensionTwo] using
      (euclideanDyadicCubeShellMass_mul_selectedShellGeometricCompactHeadBudget_zero_dimensionTwo_le
        cutoff count law confidence hcount hconfidence)
  · exact selectedShellGeometricCompactHeadBudget_dimensionTwo_le_central_add_noncentral
      cutoff count law hcount hconfidence halpha hgamma hmoment

/-- The critical-dimensional schedule restated with its radial-tail constant
as a visible argument. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionTwo_le_headSchedule
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    selectedShellGeometricCompactHeadBudget 2 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence
        (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
  simpa [selectedShellGeometricHeadSchedule_dimensionTwo] using
    (selectedShellGeometricCompactHeadBudget_dimensionTwo_le_scheduled
      cutoff count law hcount hconfidence halpha hgamma hmoment)

/-- A uniform fifth-order tail bound can replace the law-specific constant in
the critical-dimensional finite-head schedule. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionTwo_le_headSchedule_of_tail_le
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    {alpha gamma confidence tailBound : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (htail : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound) :
    selectedShellGeometricCompactHeadBudget 2 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence tailBound := by
  calc
    selectedShellGeometricCompactHeadBudget 2 cutoff count law
        (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence
          (fifthOrderExponentialRadialTailConstant law alpha gamma) :=
      selectedShellGeometricCompactHeadBudget_dimensionTwo_le_headSchedule
        cutoff count law hcount hconfidence halpha hgamma hmoment
    _ ≤ selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence tailBound := by
      have hinner_nonneg : 0 ≤ confidence +
          (cutoff + 1 : ℝ) * Real.log 2 := by
        apply add_nonneg hconfidence
        exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
      have hcoefficient_nonneg : 0 ≤
          (32 * Real.sqrt 2 +
            4 * (Math.dyadicEffectiveCountDepth 2 ((count : ℝ) / 16)) +
            2 * Real.sqrt 2 *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
            Real.sqrt count := by
        positivity
      unfold selectedShellGeometricHeadSchedule_dimensionTwo
      gcongr

/-- The supercritical schedule restated with its radial-tail constant as a
visible argument. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence : ℝ} (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence
        (fifthOrderExponentialRadialTailConstant law alpha gamma) := by
  simpa [selectedShellGeometricHeadSchedule_dimensionGreaterTwo,
    selectedShellGeometricSupercriticalRateCoefficient] using
    (selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_scheduled
      dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment)

/-- A uniform fifth-order tail bound can replace the law-specific constant in
the supercritical finite-head schedule. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule_of_tail_le
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence tailBound : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (htail : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence
        tailBound := by
  calc
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence
          (fifthOrderExponentialRadialTailConstant law alpha gamma) :=
      selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule
        dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment
    _ ≤ selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence
        tailBound := by
      have hratio : 1 < Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 := by
        apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        simp only [one_mul]
        apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr
        have hpow : 2 ^ 2 < 2 ^ dimension :=
          Nat.pow_lt_pow_right (by norm_num) hdimension
        norm_num at hpow ⊢
        exact_mod_cast hpow
      have hden_nonneg : 0 ≤ Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1 := by
        linarith
      have hinner_nonneg : 0 ≤ confidence +
          (cutoff + 1 : ℝ) * Real.log 2 := by
        apply add_nonneg hconfidence
        exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
      have hcount_real_pos : 0 < (count : ℝ) := by exact_mod_cast hcount
      have hcoefficient_nonneg : 0 ≤
          (2 * Real.sqrt dimension +
            Real.sqrt dimension * Real.sqrt 2 /
              (4 * (Real.sqrt ((2 ^ dimension : ℕ) : ℝ) / 2 - 1))) *
            (16 * ((2 ^ dimension : ℕ) : ℝ) ^ 2) ^ ((dimension : ℝ)⁻¹) /
            (count : ℝ) ^ ((dimension : ℝ)⁻¹) +
            (2 * Real.sqrt dimension *
              Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2)) /
              Real.sqrt count := by
        positivity
      unfold selectedShellGeometricHeadSchedule_dimensionGreaterTwo
      gcongr

/-- A bounded exponential radial moment supplies the common tail constant in
the one-dimensional adaptive finite-head schedule. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionOne_le_headSchedule_of_boundedMoment
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    {alpha gamma confidence momentBound : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound) :
    selectedShellGeometricCompactHeadBudget 1 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence
        (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) := by
  apply selectedShellGeometricCompactHeadBudget_dimensionOne_le_headSchedule_of_tail_le
    cutoff count law hcount hconfidence halpha hgamma hmoment.hasExponentialRadialMoment
  exact fifthOrderExponentialRadialTailConstant_le_of_boundedExponentialRadialMoment
    law hgamma.le hmoment

/-- The explicit one-dimensional count selector bounds the actual adaptive
compact head for every law satisfying the shared bounded exponential-moment
premise.  This is the low-dimensional counterpart of the supercritical
concrete-count endpoint below. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionOne_le_of_boundedMoment_concreteEffectiveCount
    (cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
    {alpha gamma confidence momentBound radius : ℝ}
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound)
    (hradius : 0 < radius) :
    selectedShellGeometricCompactHeadBudget 1 cutoff
      (selectedShellGeometricDimensionOneEffectiveCount cutoff confidence
        (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius)
      law
      (selectedShellGeometricEffectiveHeadDepth 1 cutoff
        (selectedShellGeometricDimensionOneEffectiveCount cutoff confidence
          (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius)
        law confidence) confidence ≤ ENNReal.ofReal radius := by
  let tailBound : ℝ := ((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound
  let count := selectedShellGeometricDimensionOneEffectiveCount cutoff confidence tailBound radius
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_selectedShellGeometricDimensionOneEffectiveCount cutoff confidence tailBound radius)
  calc
    selectedShellGeometricCompactHeadBudget 1 cutoff count law
        (selectedShellGeometricEffectiveHeadDepth 1 cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailBound :=
      selectedShellGeometricCompactHeadBudget_dimensionOne_le_headSchedule_of_boundedMoment
        cutoff count law hcount hconfidence halpha hgamma hmoment
    _ ≤ ENNReal.ofReal radius :=
      selectedShellGeometricHeadSchedule_dimensionOne_le_of_concreteEffectiveCount
        cutoff confidence tailBound radius hradius

/-- A bounded exponential radial moment supplies the common tail constant in
the critical-dimensional adaptive finite-head schedule. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionTwo_le_headSchedule_of_boundedMoment
    (cutoff count : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    {alpha gamma confidence momentBound : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound) :
    selectedShellGeometricCompactHeadBudget 2 cutoff count law
      (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence
        (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) := by
  apply selectedShellGeometricCompactHeadBudget_dimensionTwo_le_headSchedule_of_tail_le
    cutoff count law hcount hconfidence halpha hgamma hmoment.hasExponentialRadialMoment
  exact fifthOrderExponentialRadialTailConstant_le_of_boundedExponentialRadialMoment
    law hgamma.le hmoment

/-- The explicit critical-dimensional count selector bounds the actual
adaptive compact head for every law satisfying the shared bounded
exponential-moment premise.  Its fourth-power radius dependence is a
conservative finite selector for the logarithmic depth term, not the sharp
critical Fournier--Guillin rate. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionTwo_le_of_boundedMoment_concreteEffectiveCount
    (cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    {alpha gamma confidence momentBound radius : ℝ}
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound)
    (hradius : 0 < radius) :
    selectedShellGeometricCompactHeadBudget 2 cutoff
      (selectedShellGeometricDimensionTwoEffectiveCount cutoff confidence
        (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius)
      law
      (selectedShellGeometricEffectiveHeadDepth 2 cutoff
        (selectedShellGeometricDimensionTwoEffectiveCount cutoff confidence
          (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius)
        law confidence) confidence ≤ ENNReal.ofReal radius := by
  let tailBound : ℝ := ((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound
  let count := selectedShellGeometricDimensionTwoEffectiveCount cutoff confidence tailBound radius
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_selectedShellGeometricDimensionTwoEffectiveCount cutoff confidence tailBound radius)
  calc
    selectedShellGeometricCompactHeadBudget 2 cutoff count law
        (selectedShellGeometricEffectiveHeadDepth 2 cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence tailBound :=
      selectedShellGeometricCompactHeadBudget_dimensionTwo_le_headSchedule_of_boundedMoment
        cutoff count law hcount hconfidence halpha hgamma hmoment
    _ ≤ ENNReal.ofReal radius :=
      selectedShellGeometricHeadSchedule_dimensionTwo_le_of_concreteEffectiveCount
        cutoff confidence tailBound radius hradius

/-- A bounded exponential radial moment supplies the common tail constant in
the supercritical adaptive finite-head schedule. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule_of_boundedMoment
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence momentBound : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence
        (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) := by
  apply selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule_of_tail_le
    dimension cutoff count hdimension law hcount hconfidence halpha hgamma
      hmoment.hasExponentialRadialMoment
  exact fifthOrderExponentialRadialTailConstant_le_of_boundedExponentialRadialMoment
    law hgamma.le hmoment

/-- A bounded exponential moment and explicit effective-count gates bound the
actual supercritical selected-shell compact head by a prescribed radius. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_of_boundedMoment_effectiveCountGates
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence momentBound radius : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound)
    (hradius : 0 < radius)
    (hcentralLeadingGate : selectedShellGeometricSupercriticalRateCoefficient dimension ^ dimension ≤
      (count : ℝ) * (radius / 6) ^ dimension)
    (hcentralRootGate : 6 ^ 2 *
      (2 * Real.sqrt dimension * Real.sqrt (confidence + Real.log 2)) ^ 2 ≤
        (count : ℝ) * radius ^ 2)
    (hcentralCountGate : 6 *
      (2 * Real.sqrt dimension *
        (16 * ((2 ^ dimension : ℕ) : ℝ) + 8 * (confidence + Real.log 2))) ≤
        (count : ℝ) * radius)
    (hsuccessorLeadingGate : (selectedShellGeometricSupercriticalRateCoefficient dimension *
      selectedShellGeometricTailMultiplier (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound)) ^
        dimension ≤ (count : ℝ) * (radius / 6) ^ dimension)
    (hsuccessorRootGate : 6 ^ 2 *
      (2 * Real.sqrt dimension *
        Real.sqrt (confidence + (cutoff + 1 : ℝ) * Real.log 2) *
        (4 * Real.sqrt (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound))) ^ 2 ≤
        (count : ℝ) * radius ^ 2)
    (hsuccessorCountGate : 6 ^ 2 *
      (2 * Real.sqrt dimension * Real.sqrt
        (16 * ((2 ^ dimension : ℕ) : ℝ) +
          8 * (confidence + (cutoff + 1 : ℝ) * Real.log 2)) *
        (4 * Real.sqrt (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound))) ^ 2 ≤
        (count : ℝ) * radius ^ 2) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      ENNReal.ofReal radius := by
  calc
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence
          (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) :=
      selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule_of_boundedMoment
        dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment
    _ ≤ ENNReal.ofReal radius :=
      selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_effectiveCountGates
        dimension cutoff count confidence
          (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius hdimension hcount hradius
          hcentralLeadingGate hcentralRootGate hcentralCountGate hsuccessorLeadingGate
          hsuccessorRootGate hsuccessorCountGate

/-- A bounded exponential moment and any count dominating the visible
six-way effective-count requirement bound the actual supercritical compact
head.  This is the compositional counterpart of the exact ceiling selector. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_of_boundedMoment_requirement_le
    (dimension cutoff count : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence momentBound radius : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound)
    (hradius : 0 < radius)
    (hrequirement :
      selectedShellGeometricSupercriticalEffectiveCountRequirement dimension cutoff confidence
        (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius ≤ (count : ℝ)) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      ENNReal.ofReal radius := by
  calc
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence
          (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) :=
      selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule_of_boundedMoment
        dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment
    _ ≤ ENNReal.ofReal radius :=
      selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_effectiveCountRequirement_le
        dimension cutoff count confidence
          (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius hdimension hcount hradius
          hrequirement

/-- The largest of the three explicit count thresholds for the source's
finite square-rate gates: the bounded-tail, selected-head, and geometric-tail
conditions. -/
noncomputable def pOneFournierGuillinUniformSquareRateEffectiveCountRequirement
    (eta alpha gamma tailBound scaledDeviation : ℝ) : ℝ :=
  max
    (1 / (pOneFournierGuillinShellCoefficient eta ^ 2 * scaledDeviation ^ 2 /
      (18 * tailBound)))
    (max
      (1 / (pOneFournierGuillinShellCoefficient eta * Real.rpow 2 (-(1 + eta)) *
        scaledDeviation ^ 2 * Real.log 9 / 8))
      (1 / ((pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 * gamma / 4) *
        (Real.rpow 2 (alpha - 1 - eta) - 1))))

/-- Any count dominating the explicit square-rate requirement meets all three
source finite-count gates. -/
theorem pOneFournierGuillinUniformSquareRateGates_of_requirement_le
    {eta alpha gamma tailBound scaledDeviation : ℝ} (count : ℕ)
    (heta : 0 < eta) (hgamma : 0 < gamma) (htailBound : 0 < tailBound)
    (hscaledDeviation : 0 < scaledDeviation) (halphaGap : 1 + eta < alpha)
    (hrequirement : pOneFournierGuillinUniformSquareRateEffectiveCountRequirement
      eta alpha gamma tailBound scaledDeviation ≤ (count : ℝ)) :
    1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        scaledDeviation ^ 2 / (18 * tailBound) ∧
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 ∧
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        scaledDeviation ^ 2 * gamma / 4) *
        (Real.rpow 2 (alpha - 1 - eta) - 1) := by
  let requirement := pOneFournierGuillinUniformSquareRateEffectiveCountRequirement
    eta alpha gamma tailBound scaledDeviation
  let coefficient : ℝ := pOneFournierGuillinShellCoefficient eta
  have hcoefficient : 0 < coefficient := by
    dsimp [coefficient]
    exact pOneFournierGuillinShellCoefficient_pos heta
  have hdecay : 0 < Real.rpow 2 (-(1 + eta)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlogNine : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hbase : 1 < Real.rpow 2 (alpha - 1 - eta) := by
    simpa only [Real.rpow_eq_pow] using
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
        (by linarith : 0 < alpha - 1 - eta)
  have hboundedRate : 0 < coefficient ^ 2 * scaledDeviation ^ 2 / (18 * tailBound) := by
    positivity
  have hheadRate : 0 < coefficient * Real.rpow 2 (-(1 + eta)) *
      scaledDeviation ^ 2 * Real.log 9 / 8 := by positivity
  have htailRate : 0 < (coefficient * scaledDeviation ^ 2 * gamma / 4) *
      (Real.rpow 2 (alpha - 1 - eta) - 1) := by
    apply mul_pos
    · positivity
    · linarith
  constructor
  · convert (div_le_iff₀ hboundedRate).mp (by
      calc
        1 / (coefficient ^ 2 * scaledDeviation ^ 2 / (18 * tailBound)) ≤ requirement := by
          dsimp [requirement, pOneFournierGuillinUniformSquareRateEffectiveCountRequirement,
            coefficient]
          exact le_max_left _ _
        _ ≤ count := hrequirement) using 1; simp [coefficient]; ring
  constructor
  · convert (div_le_iff₀ hheadRate).mp (by
      calc
        1 / (coefficient * Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8) ≤
            requirement := by
          dsimp [requirement, pOneFournierGuillinUniformSquareRateEffectiveCountRequirement,
            coefficient]
          exact (le_max_left _ _).trans (le_max_right _ _)
        _ ≤ count := hrequirement) using 1; simp [coefficient]; ring
  · convert (div_le_iff₀ htailRate).mp (by
      calc
        1 / ((coefficient * scaledDeviation ^ 2 * gamma / 4) *
          (Real.rpow 2 (alpha - 1 - eta) - 1)) ≤ requirement := by
          dsimp [requirement, pOneFournierGuillinUniformSquareRateEffectiveCountRequirement,
            coefficient]
          exact (le_max_right _ _).trans (le_max_right _ _)
        _ ≤ count := hrequirement) using 1; simp [coefficient]; ring

/-- The complete explicit count requirement in a supercritical dimension.
It joins the six compact-head gates, four all-shell mass gates, and three
source square-rate gates without an eventual or existential batch selector. -/
noncomputable def pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) : ℝ :=
  max
    (selectedShellGeometricSupercriticalEffectiveCountRequirement dimension cutoff confidence
      tailBound radius)
    (max
      (pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta deviation
        scaledDeviation gamma tailBound tolerance)
      (pOneFournierGuillinUniformSquareRateEffectiveCountRequirement eta alpha gamma tailBound
        scaledDeviation))

/-- The positive natural ceiling of the complete supercritical all-shell
requirement. -/
noncomputable def pOneFournierGuillinSupercriticalAllShellEffectiveCount
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) : ℕ :=
  Math.positiveNatCeil
    (pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement dimension cutoff eta alpha
      gamma tailBound deviation scaledDeviation confidence radius tolerance)

/-- The complete concrete effective count is nonzero. -/
theorem one_le_pOneFournierGuillinSupercriticalAllShellEffectiveCount
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    1 ≤ pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
      tailBound deviation scaledDeviation confidence radius tolerance := by
  unfold pOneFournierGuillinSupercriticalAllShellEffectiveCount
  exact Math.one_le_positiveNatCeil _

/-- The complete supercritical selector dominates its joint real requirement. -/
theorem pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement_le_count
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement dimension cutoff eta alpha
      gamma tailBound deviation scaledDeviation confidence radius tolerance ≤
      pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance := by
  unfold pOneFournierGuillinSupercriticalAllShellEffectiveCount
  exact Math.le_positiveNatCeil _

/-- The joint selector dominates the compact-head requirement. -/
theorem pOneFournierGuillinSupercriticalAllShell_head_requirement_le_count
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    selectedShellGeometricSupercriticalEffectiveCountRequirement dimension cutoff confidence
      tailBound radius ≤
      pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance := by
  calc
    selectedShellGeometricSupercriticalEffectiveCountRequirement dimension cutoff confidence
        tailBound radius ≤
        pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement dimension cutoff eta alpha
          gamma tailBound deviation scaledDeviation confidence radius tolerance := by
      unfold pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement
      exact le_max_left _ _
    _ ≤ pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
          tailBound deviation scaledDeviation confidence radius tolerance :=
      pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement_le_count
        dimension cutoff eta alpha gamma tailBound deviation scaledDeviation confidence radius tolerance

/-- The joint selector dominates the all-shell mass requirement. -/
theorem pOneFournierGuillinSupercriticalAllShell_mass_requirement_le_count
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta deviation scaledDeviation
        gamma tailBound tolerance ≤
      pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance := by
  calc
    pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta deviation scaledDeviation
        gamma tailBound tolerance ≤
        pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement dimension cutoff eta alpha
          gamma tailBound deviation scaledDeviation confidence radius tolerance := by
      unfold pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement
      exact (le_max_left _ _).trans (le_max_right _ _)
    _ ≤ pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
          tailBound deviation scaledDeviation confidence radius tolerance :=
      pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement_le_count
        dimension cutoff eta alpha gamma tailBound deviation scaledDeviation confidence radius tolerance

/-- The joint selector dominates the source square-rate requirement. -/
theorem pOneFournierGuillinSupercriticalAllShell_source_requirement_le_count
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    pOneFournierGuillinUniformSquareRateEffectiveCountRequirement eta alpha gamma tailBound
        scaledDeviation ≤
      pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance := by
  calc
    pOneFournierGuillinUniformSquareRateEffectiveCountRequirement eta alpha gamma tailBound
        scaledDeviation ≤
        pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement dimension cutoff eta alpha
          gamma tailBound deviation scaledDeviation confidence radius tolerance := by
      unfold pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement
      exact (le_max_right _ _).trans (le_max_right _ _)
    _ ≤ pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
          tailBound deviation scaledDeviation confidence radius tolerance :=
      pOneFournierGuillinSupercriticalAllShellEffectiveCountRequirement_le_count
        dimension cutoff eta alpha gamma tailBound deviation scaledDeviation confidence radius tolerance

/-- The concrete joint selector meets the complete uniform all-shell mass
budget. -/
theorem pOneFournierGuillinSupercriticalAllShellMassBudget_le
    (dimension cutoff : ℕ) {eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ}
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) (htolerance : 0 < tolerance) :
    pOneFournierGuillinUniformAllShellMassSquareRateBudget
      (pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance)
      eta deviation scaledDeviation gamma tailBound ≤ tolerance := by
  apply pOneFournierGuillinUniformAllShellMassSquareRateBudget_le_of_requirement_le
    _ heta hdeviation hscaledDeviation hgamma htailBound htolerance
    (lt_of_lt_of_le zero_lt_one
      (one_le_pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha
        gamma tailBound deviation scaledDeviation confidence radius tolerance))
  exact pOneFournierGuillinSupercriticalAllShell_mass_requirement_le_count dimension cutoff eta alpha
    gamma tailBound deviation scaledDeviation confidence radius tolerance

/-- The concrete joint selector meets each of the three source finite
square-rate gates. -/
theorem pOneFournierGuillinSupercriticalAllShellSquareRateGates
    (dimension cutoff : ℕ) {eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ}
    (heta : 0 < eta) (hgamma : 0 < gamma) (htailBound : 0 < tailBound)
    (hscaledDeviation : 0 < scaledDeviation) (halphaGap : 1 + eta < alpha) :
    1 ≤ (pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance : ℝ) *
        pOneFournierGuillinShellCoefficient eta ^ 2 * scaledDeviation ^ 2 / (18 * tailBound) ∧
      1 ≤ (pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance : ℝ) *
        pOneFournierGuillinShellCoefficient eta * Real.rpow 2 (-(1 + eta)) *
        scaledDeviation ^ 2 * Real.log 9 / 8 ∧
      1 ≤ ((pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance : ℝ) *
        pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 * gamma / 4) *
        (Real.rpow 2 (alpha - 1 - eta) - 1) := by
  apply pOneFournierGuillinUniformSquareRateGates_of_requirement_le _ heta hgamma htailBound
    hscaledDeviation halphaGap
  exact pOneFournierGuillinSupercriticalAllShell_source_requirement_le_count dimension cutoff eta
    alpha gamma tailBound deviation scaledDeviation confidence radius tolerance

/-- The joint supercritical all-shell count also meets its deterministic
compact-head schedule, independently of the law used in that round. -/
theorem selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_supercriticalAllShellCount
    (dimension cutoff : ℕ) (hdimension : 2 < dimension)
    {eta alpha gamma tailBound deviation scaledDeviation confidence radius tolerance : ℝ}
    (hradius : 0 < radius) :
    selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff
      (pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance)
      confidence tailBound ≤ ENNReal.ofReal radius := by
  let count := pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha
    gamma tailBound deviation scaledDeviation confidence radius tolerance
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
      tailBound deviation scaledDeviation confidence radius tolerance)
  exact selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_effectiveCountRequirement_le
    dimension cutoff count confidence tailBound radius hdimension hcount hradius
    (pOneFournierGuillinSupercriticalAllShell_head_requirement_le_count dimension cutoff eta alpha
      gamma tailBound deviation scaledDeviation confidence radius tolerance)

/-- Given a uniform fifth-order tail envelope, the concrete joint selector
also bounds the actual supercritical compact head by its prescribed radius. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_of_supercriticalAllShellCount
    (dimension cutoff : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta alpha gamma tailBound deviation scaledDeviation confidence radius tolerance : ℝ}
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (htail : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (hradius : 0 < radius) :
    selectedShellGeometricCompactHeadBudget dimension cutoff
      (pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance)
      law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff
        (pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
          tailBound deviation scaledDeviation confidence radius tolerance)
        law confidence) confidence ≤ ENNReal.ofReal radius := by
  let count := pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha
    gamma tailBound deviation scaledDeviation confidence radius tolerance
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha
      gamma tailBound deviation scaledDeviation confidence radius tolerance)
  calc
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence tailBound :=
      selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule_of_tail_le
        dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment htail
    _ ≤ ENNReal.ofReal radius :=
      selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_effectiveCountRequirement_le
        dimension cutoff count confidence tailBound radius hdimension hcount hradius
        (pOneFournierGuillinSupercriticalAllShell_head_requirement_le_count dimension cutoff eta alpha
          gamma tailBound deviation scaledDeviation confidence radius tolerance)


/-- The concrete six-way effective-count selector bounds the actual compact
head of every law satisfying the shared bounded exponential-moment premise. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_of_boundedMoment_concreteEffectiveCount
    (dimension cutoff : ℕ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence momentBound radius : ℝ}
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound)
    (hradius : 0 < radius) :
    selectedShellGeometricCompactHeadBudget dimension cutoff
      (selectedShellGeometricSupercriticalEffectiveCount dimension cutoff confidence
        (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius)
      law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff
        (selectedShellGeometricSupercriticalEffectiveCount dimension cutoff confidence
          (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius)
        law confidence) confidence ≤ ENNReal.ofReal radius := by
  let tailBound : ℝ := ((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound
  let count := selectedShellGeometricSupercriticalEffectiveCount dimension cutoff confidence
    tailBound radius
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_selectedShellGeometricSupercriticalEffectiveCount dimension cutoff confidence
      tailBound radius)
  calc
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence tailBound :=
      selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule_of_boundedMoment
        dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment
    _ ≤ ENNReal.ofReal radius :=
      selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_concreteEffectiveCount
        dimension cutoff confidence tailBound radius hdimension hradius

/-- The concrete supercritical count schedule gives the same actual compact-
head bound at each adaptively allocated confidence level. -/
theorem selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_of_boundedMoment_concreteCountSchedule
    (dimension cutoff : ℕ) (confidence : ℕ → ℝ) (hdimension : 2 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma momentBound radius : ℝ}
    (iteration : ℕ) (hconfidence : 0 ≤ confidence iteration)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound)
    (hradius : 0 < radius) :
    selectedShellGeometricCompactHeadBudget dimension cutoff
      (selectedShellGeometricSupercriticalConcreteCountSchedule dimension cutoff confidence
        (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius iteration)
      law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff
        (selectedShellGeometricSupercriticalConcreteCountSchedule dimension cutoff confidence
          (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) radius iteration)
        law (confidence iteration)) (confidence iteration) ≤ ENNReal.ofReal radius := by
  simpa [selectedShellGeometricSupercriticalConcreteCountSchedule] using
    (selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_of_boundedMoment_concreteEffectiveCount
      dimension cutoff hdimension law hconfidence halpha hgamma hmoment hradius)

/-- The dimension-regime compact-head schedule used by the corrected
Fournier--Guillin/PZ concentration interface.  The `d = 1`, `d = 2`, and
`d > 2` cases deliberately retain their distinct verified schedules. -/
noncomputable def selectedShellGeometricHeadSchedule_byDimension
    (dimension cutoff count : ℕ) (confidence tailConstant : ℝ) : ℝ≥0∞ :=
  if hdimensionOne : dimension = 1 then
    selectedShellGeometricHeadSchedule_dimensionOne cutoff count confidence tailConstant
  else if hdimensionTwo : dimension = 2 then
    selectedShellGeometricHeadSchedule_dimensionTwo cutoff count confidence tailConstant
  else
    selectedShellGeometricHeadSchedule_dimensionGreaterTwo dimension cutoff count confidence
      tailConstant

/-- The explicit compact-head count requirement selected by ambient dimension.
The critical branch is intentionally conservative: its logarithmic depth is
absorbed into fourth-power radius gates rather than advertised as the sharp
dimension-two rate. -/
noncomputable def selectedShellGeometricHeadEffectiveCountRequirement_byDimension
    (dimension cutoff : ℕ) (confidence tailConstant radius : ℝ) : ℝ :=
  if hdimensionOne : dimension = 1 then
    selectedShellGeometricDimensionOneEffectiveCountRequirement cutoff confidence tailConstant
      radius
  else if hdimensionTwo : dimension = 2 then
    selectedShellGeometricDimensionTwoEffectiveCountRequirement cutoff confidence tailConstant
      radius
  else
    selectedShellGeometricSupercriticalEffectiveCountRequirement dimension cutoff confidence
      tailConstant radius

/-- Any positive count dominating the regime-selected head requirement bounds
the corresponding deterministic compact-head schedule. -/
theorem selectedShellGeometricHeadSchedule_byDimension_le_of_effectiveCountRequirement_le
    (dimension cutoff count : ℕ) (hdimension : 0 < dimension)
    (confidence tailConstant radius : ℝ) (hcount : 0 < count) (hradius : 0 < radius)
    (hrequirement :
      selectedShellGeometricHeadEffectiveCountRequirement_byDimension dimension cutoff confidence
        tailConstant radius ≤ (count : ℝ)) :
    selectedShellGeometricHeadSchedule_byDimension dimension cutoff count confidence tailConstant ≤
      ENNReal.ofReal radius := by
  classical
  by_cases hdimensionOne : dimension = 1
  · subst dimension
    simpa [selectedShellGeometricHeadSchedule_byDimension,
      selectedShellGeometricHeadEffectiveCountRequirement_byDimension] using
      selectedShellGeometricHeadSchedule_dimensionOne_le_of_effectiveCountRequirement_le
        cutoff count confidence tailConstant radius hcount hradius hrequirement
  by_cases hdimensionTwo : dimension = 2
  · subst dimension
    simpa [selectedShellGeometricHeadSchedule_byDimension,
      selectedShellGeometricHeadEffectiveCountRequirement_byDimension, hdimensionOne] using
      selectedShellGeometricHeadSchedule_dimensionTwo_le_of_effectiveCountRequirement_le
        cutoff count confidence tailConstant radius hcount hradius hrequirement
  have hdimensionGreaterTwo : 2 < dimension := by omega
  have hrequirementGreaterTwo :
      selectedShellGeometricSupercriticalEffectiveCountRequirement dimension cutoff confidence
        tailConstant radius ≤ (count : ℝ) := by
    simpa [selectedShellGeometricHeadEffectiveCountRequirement_byDimension, hdimensionOne,
      hdimensionTwo] using hrequirement
  simpa [selectedShellGeometricHeadSchedule_byDimension, hdimensionOne, hdimensionTwo] using
    selectedShellGeometricHeadSchedule_dimensionGreaterTwo_le_of_effectiveCountRequirement_le
      dimension cutoff count confidence tailConstant radius hdimensionGreaterTwo hcount hradius
      hrequirementGreaterTwo

/-- For each positive ambient dimension, the corresponding compact-head
schedule vanishes along growing positive batch counts. -/
theorem tendsto_selectedShellGeometricHeadSchedule_byDimension_nhds_zero
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    (confidence tailConstant : ℝ) :
    Filter.Tendsto
      (fun count : ℕ =>
        selectedShellGeometricHeadSchedule_byDimension dimension cutoff count confidence tailConstant)
      Filter.atTop (nhds 0) := by
  classical
  by_cases hdimensionOne : dimension = 1
  · subst dimension
    simpa [selectedShellGeometricHeadSchedule_byDimension] using
      tendsto_selectedShellGeometricHeadSchedule_dimensionOne_nhds_zero
        cutoff confidence tailConstant
  by_cases hdimensionTwo : dimension = 2
  · subst dimension
    simpa [selectedShellGeometricHeadSchedule_byDimension, hdimensionOne] using
      tendsto_selectedShellGeometricHeadSchedule_dimensionTwo_nhds_zero
        cutoff confidence tailConstant
  have hdimensionGreaterTwo : 2 < dimension := by omega
  simpa [selectedShellGeometricHeadSchedule_byDimension, hdimensionOne, hdimensionTwo] using
    tendsto_selectedShellGeometricHeadSchedule_dimensionGreaterTwo_nhds_zero
      dimension cutoff hdimensionGreaterTwo confidence tailConstant

/-- The dimension-regime schedule uniformly bounds the actual compact head
under a bounded radial exponential moment. -/
theorem selectedShellGeometricCompactHeadBudget_le_headSchedule_byDimension_of_boundedMoment
    (dimension cutoff count : ℕ) (hdimension : 0 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence momentBound : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasBoundedExponentialRadialMoment law alpha gamma momentBound) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_byDimension dimension cutoff count confidence
        (((5 : ℕ).factorial : ℝ) * gamma⁻¹ ^ 5 * momentBound) := by
  classical
  by_cases hdimensionOne : dimension = 1
  · subst dimension
    simpa [selectedShellGeometricHeadSchedule_byDimension] using
      selectedShellGeometricCompactHeadBudget_dimensionOne_le_headSchedule_of_boundedMoment
        cutoff count law hcount hconfidence halpha hgamma hmoment
  by_cases hdimensionTwo : dimension = 2
  · subst dimension
    simpa [selectedShellGeometricHeadSchedule_byDimension, hdimensionOne] using
      selectedShellGeometricCompactHeadBudget_dimensionTwo_le_headSchedule_of_boundedMoment
        cutoff count law hcount hconfidence halpha hgamma hmoment
  have hdimensionGreaterTwo : 2 < dimension := by omega
  simpa [selectedShellGeometricHeadSchedule_byDimension, hdimensionOne, hdimensionTwo] using
    selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule_of_boundedMoment
      dimension cutoff count hdimensionGreaterTwo law hcount hconfidence halpha hgamma hmoment

/-- A uniform fifth-order radial-tail envelope bounds the actual compact head
through the schedule selected by dimension. -/
theorem selectedShellGeometricCompactHeadBudget_le_headSchedule_byDimension_of_tail_le
    (dimension cutoff count : ℕ) (hdimension : 0 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {alpha gamma confidence tailBound : ℝ} (hcount : 0 < count)
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (htail : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound) :
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      selectedShellGeometricHeadSchedule_byDimension dimension cutoff count confidence tailBound := by
  classical
  by_cases hdimensionOne : dimension = 1
  · subst dimension
    simpa [selectedShellGeometricHeadSchedule_byDimension] using
      selectedShellGeometricCompactHeadBudget_dimensionOne_le_headSchedule_of_tail_le
        cutoff count law hcount hconfidence halpha hgamma hmoment htail
  by_cases hdimensionTwo : dimension = 2
  · subst dimension
    simpa [selectedShellGeometricHeadSchedule_byDimension, hdimensionOne] using
      selectedShellGeometricCompactHeadBudget_dimensionTwo_le_headSchedule_of_tail_le
        cutoff count law hcount hconfidence halpha hgamma hmoment htail
  have hdimensionGreaterTwo : 2 < dimension := by omega
  simpa [selectedShellGeometricHeadSchedule_byDimension, hdimensionOne, hdimensionTwo] using
    selectedShellGeometricCompactHeadBudget_dimensionGreaterTwo_le_headSchedule_of_tail_le
      dimension cutoff count hdimensionGreaterTwo law hcount hconfidence halpha hgamma hmoment htail

/-- The complete explicit all-dimensional count requirement.  It combines the
regime-selected compact-head gates with the common all-shell mass and source
square-rate gates. -/
noncomputable def pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) : ℝ :=
  max
    (selectedShellGeometricHeadEffectiveCountRequirement_byDimension dimension cutoff confidence
      tailBound radius)
    (max
      (pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta deviation
        scaledDeviation gamma tailBound tolerance)
      (pOneFournierGuillinUniformSquareRateEffectiveCountRequirement eta alpha gamma tailBound
        scaledDeviation))

/-- The positive natural ceiling of the complete all-dimensional requirement. -/
noncomputable def pOneFournierGuillinAllDimensionalAllShellEffectiveCount
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) : ℕ :=
  Math.positiveNatCeil
    (pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement dimension cutoff eta alpha
      gamma tailBound deviation scaledDeviation confidence radius tolerance)

theorem one_le_pOneFournierGuillinAllDimensionalAllShellEffectiveCount
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    1 ≤ pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
      tailBound deviation scaledDeviation confidence radius tolerance := by
  unfold pOneFournierGuillinAllDimensionalAllShellEffectiveCount
  exact Math.one_le_positiveNatCeil _

theorem pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement_le_count
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement dimension cutoff eta alpha
      gamma tailBound deviation scaledDeviation confidence radius tolerance ≤
      pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance := by
  unfold pOneFournierGuillinAllDimensionalAllShellEffectiveCount
  exact Math.le_positiveNatCeil _

theorem pOneFournierGuillinAllDimensionalAllShell_head_requirement_le_count
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    selectedShellGeometricHeadEffectiveCountRequirement_byDimension dimension cutoff confidence
        tailBound radius ≤
      pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance := by
  calc
    selectedShellGeometricHeadEffectiveCountRequirement_byDimension dimension cutoff confidence
        tailBound radius ≤
        pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement dimension cutoff eta
          alpha gamma tailBound deviation scaledDeviation confidence radius tolerance := by
      unfold pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement
      exact le_max_left _ _
    _ ≤ pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
          tailBound deviation scaledDeviation confidence radius tolerance :=
      pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement_le_count
        dimension cutoff eta alpha gamma tailBound deviation scaledDeviation confidence radius
          tolerance

theorem pOneFournierGuillinAllDimensionalAllShell_mass_requirement_le_count
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta deviation scaledDeviation
        gamma tailBound tolerance ≤
      pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance := by
  calc
    pOneFournierGuillinUniformAllShellMassEffectiveCountRequirement eta deviation scaledDeviation
        gamma tailBound tolerance ≤
        pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement dimension cutoff eta
          alpha gamma tailBound deviation scaledDeviation confidence radius tolerance := by
      unfold pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement
      exact (le_max_left _ _).trans (le_max_right _ _)
    _ ≤ pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
          tailBound deviation scaledDeviation confidence radius tolerance :=
      pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement_le_count
        dimension cutoff eta alpha gamma tailBound deviation scaledDeviation confidence radius
          tolerance

theorem pOneFournierGuillinAllDimensionalAllShell_source_requirement_le_count
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ) :
    pOneFournierGuillinUniformSquareRateEffectiveCountRequirement eta alpha gamma tailBound
        scaledDeviation ≤
      pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance := by
  calc
    pOneFournierGuillinUniformSquareRateEffectiveCountRequirement eta alpha gamma tailBound
        scaledDeviation ≤
        pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement dimension cutoff eta
          alpha gamma tailBound deviation scaledDeviation confidence radius tolerance := by
      unfold pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement
      exact (le_max_right _ _).trans (le_max_right _ _)
    _ ≤ pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
          tailBound deviation scaledDeviation confidence radius tolerance :=
      pOneFournierGuillinAllDimensionalAllShellEffectiveCountRequirement_le_count
        dimension cutoff eta alpha gamma tailBound deviation scaledDeviation confidence radius
          tolerance

/-- The complete count meets the deterministic compact-head schedule in every
positive dimension. -/
theorem selectedShellGeometricHeadSchedule_byDimension_le_of_allDimensionalAllShellCount
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma tailBound deviation scaledDeviation confidence radius tolerance : ℝ}
    (hradius : 0 < radius) :
    selectedShellGeometricHeadSchedule_byDimension dimension cutoff
      (pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance)
      confidence tailBound ≤ ENNReal.ofReal radius := by
  apply selectedShellGeometricHeadSchedule_byDimension_le_of_effectiveCountRequirement_le
    dimension cutoff _ hdimension confidence tailBound radius
  · exact lt_of_lt_of_le zero_lt_one
      (one_le_pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha
        gamma tailBound deviation scaledDeviation confidence radius tolerance)
  · exact hradius
  · exact pOneFournierGuillinAllDimensionalAllShell_head_requirement_le_count dimension cutoff eta
      alpha gamma tailBound deviation scaledDeviation confidence radius tolerance

/-- The complete count meets the common all-shell mass budget. -/
theorem pOneFournierGuillinAllDimensionalAllShellMassBudget_le
    (dimension cutoff : ℕ) {eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ}
    (heta : 0 < eta) (hdeviation : 0 < deviation) (hscaledDeviation : 0 < scaledDeviation)
    (hgamma : 0 < gamma) (htailBound : 0 < tailBound) (htolerance : 0 < tolerance) :
    pOneFournierGuillinUniformAllShellMassSquareRateBudget
      (pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance)
      eta deviation scaledDeviation gamma tailBound ≤ tolerance := by
  apply pOneFournierGuillinUniformAllShellMassSquareRateBudget_le_of_requirement_le
    _ heta hdeviation hscaledDeviation hgamma htailBound htolerance
    (lt_of_lt_of_le zero_lt_one
      (one_le_pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha
        gamma tailBound deviation scaledDeviation confidence radius tolerance))
  exact pOneFournierGuillinAllDimensionalAllShell_mass_requirement_le_count dimension cutoff eta
    alpha gamma tailBound deviation scaledDeviation confidence radius tolerance

/-- The complete count meets all three common source square-rate gates. -/
theorem pOneFournierGuillinAllDimensionalAllShellSquareRateGates
    (dimension cutoff : ℕ) {eta alpha gamma tailBound deviation scaledDeviation confidence radius
      tolerance : ℝ}
    (heta : 0 < eta) (hgamma : 0 < gamma) (htailBound : 0 < tailBound)
    (hscaledDeviation : 0 < scaledDeviation) (halphaGap : 1 + eta < alpha) :
    1 ≤ (pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance : ℝ) *
        pOneFournierGuillinShellCoefficient eta ^ 2 * scaledDeviation ^ 2 / (18 * tailBound) ∧
      1 ≤ (pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance : ℝ) *
        pOneFournierGuillinShellCoefficient eta * Real.rpow 2 (-(1 + eta)) *
        scaledDeviation ^ 2 * Real.log 9 / 8 ∧
      1 ≤ ((pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance : ℝ) *
        pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 * gamma / 4) *
        (Real.rpow 2 (alpha - 1 - eta) - 1) := by
  apply pOneFournierGuillinUniformSquareRateGates_of_requirement_le _ heta hgamma htailBound
    hscaledDeviation halphaGap
  exact pOneFournierGuillinAllDimensionalAllShell_source_requirement_le_count dimension cutoff eta
    alpha gamma tailBound deviation scaledDeviation confidence radius tolerance

/-- Given a common radial-tail envelope, the complete count bounds the actual
adaptive compact head in every positive dimension. -/
theorem selectedShellGeometricCompactHeadBudget_le_of_allDimensionalAllShellCount
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta alpha gamma tailBound deviation scaledDeviation confidence radius tolerance : ℝ}
    (hconfidence : 0 ≤ confidence) (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (htail : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (hradius : 0 < radius) :
    selectedShellGeometricCompactHeadBudget dimension cutoff
      (pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
        tailBound deviation scaledDeviation confidence radius tolerance)
      law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff
        (pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
          tailBound deviation scaledDeviation confidence radius tolerance)
        law confidence) confidence ≤ ENNReal.ofReal radius := by
  let count := pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha
    gamma tailBound deviation scaledDeviation confidence radius tolerance
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
      tailBound deviation scaledDeviation confidence radius tolerance)
  calc
    selectedShellGeometricCompactHeadBudget dimension cutoff count law
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
        selectedShellGeometricHeadSchedule_byDimension dimension cutoff count confidence tailBound :=
      selectedShellGeometricCompactHeadBudget_le_headSchedule_byDimension_of_tail_le
        dimension cutoff count hdimension law hcount hconfidence halpha hgamma hmoment htail
    _ ≤ ENNReal.ofReal radius :=
      selectedShellGeometricHeadSchedule_byDimension_le_of_allDimensionalAllShellCount
        dimension cutoff hdimension hradius

/--
For any finite collection of noncentral source-shell offsets, the coarse
zero-depth compact contribution is bounded by the fifth-order radial tail.
The second law is arbitrary: only its common shell mass with the source law
is used, so this lemma applies in particular to empirical laws.
-/
theorem sum_selectedCompactShellZeroDepthTail_le_fifthOrderExponentialRadialTail
    (dimension cutoff : ℕ)
    (law nu : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (offsets : Finset ℕ) (threshold : ℕ → ℕ → ℝ)
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ offset ∈ offsets,
      min (euclideanDyadicCubeShellMass dimension law (cutoff + offset + 1))
        (euclideanDyadicCubeShellMass dimension nu (cutoff + offset + 1)) *
        finiteIIDCompactShellDyadicWassersteinBudget dimension (fun _ => 0)
          threshold (cutoff + offset + 1)) ≤
      ENNReal.ofReal
        ((2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
            (16 : ℝ) ^ cutoff)) := by
  let sourceTerm : ℕ → ℝ := fun offset =>
    (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
      (euclideanDyadicCubeShell dimension (cutoff + offset + 1)) *
      euclideanDyadicCubeRadius (cutoff + offset + 1)
  let sourceTermENN : ℕ → ℝ≥0∞ := fun offset => ENNReal.ofReal (sourceTerm offset)
  let terminalCost : ℝ≥0∞ := ENNReal.ofReal (2 * Real.sqrt dimension)
  have hterminal_nonneg : 0 ≤ 2 * Real.sqrt dimension := by positivity
  have hsourceMass : ∀ offset,
      euclideanDyadicCubeShellMass dimension law (cutoff + offset + 1) =
        ENNReal.ofReal
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (cutoff + offset + 1))) := by
    intro offset
    unfold euclideanDyadicCubeShellMass
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  have hterm_le : ∀ offset,
      min (euclideanDyadicCubeShellMass dimension law (cutoff + offset + 1))
        (euclideanDyadicCubeShellMass dimension nu (cutoff + offset + 1)) *
        finiteIIDCompactShellDyadicWassersteinBudget dimension (fun _ => 0)
          threshold (cutoff + offset + 1) ≤
        terminalCost * sourceTermENN offset := by
    intro offset
    let shell := cutoff + offset + 1
    have hmin : min (euclideanDyadicCubeShellMass dimension law shell)
        (euclideanDyadicCubeShellMass dimension nu shell) ≤
        euclideanDyadicCubeShellMass dimension law shell := min_le_left _ _
    calc
      min (euclideanDyadicCubeShellMass dimension law shell)
          (euclideanDyadicCubeShellMass dimension nu shell) *
          finiteIIDCompactShellDyadicWassersteinBudget dimension (fun _ => 0)
            threshold shell ≤
          euclideanDyadicCubeShellMass dimension law shell *
            finiteIIDCompactShellDyadicWassersteinBudget dimension (fun _ => 0)
              threshold shell :=
        mul_le_mul_left hmin _
      _ = terminalCost * sourceTermENN offset := by
        rw [hsourceMass offset,
          finiteIIDCompactShellDyadicWassersteinBudget_zeroDepth]
        dsimp [sourceTermENN, sourceTerm, terminalCost, shell]
        rw [← mul_assoc, ← ENNReal.ofReal_mul MeasureTheory.measureReal_nonneg]
        ac_rfl
  have hfinite_le_tsum : (∑ offset ∈ offsets, sourceTermENN offset) ≤
      ∑' offset : ℕ, sourceTermENN offset :=
    ENNReal.sum_le_tsum offsets
  have htsum_le :=
    tsum_ofReal_measureReal_euclideanDyadicCubeShell_succ_mul_radius_le_fifthOrderExponentialRadialTail
      dimension cutoff law halpha hgamma hmoment
  calc
    (∑ offset ∈ offsets,
        min (euclideanDyadicCubeShellMass dimension law (cutoff + offset + 1))
          (euclideanDyadicCubeShellMass dimension nu (cutoff + offset + 1)) *
          finiteIIDCompactShellDyadicWassersteinBudget dimension (fun _ => 0)
            threshold (cutoff + offset + 1)) ≤
        ∑ offset ∈ offsets, terminalCost * sourceTermENN offset := by
      apply Finset.sum_le_sum
      intro offset _
      exact hterm_le offset
    _ = terminalCost * (∑ offset ∈ offsets, sourceTermENN offset) := by
      rw [Finset.mul_sum]
    _ ≤ terminalCost * (∑' offset : ℕ, sourceTermENN offset) :=
      mul_le_mul_right hfinite_le_tsum _
    _ ≤ terminalCost * ENNReal.ofReal
        ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
          (16 : ℝ) ^ cutoff) :=
      mul_le_mul_right htsum_le _
    _ = ENNReal.ofReal
        ((2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
            (16 : ℝ) ^ cutoff)) := by
      dsimp [terminalCost]
      symm
      exact ENNReal.ofReal_mul hterminal_nonneg

/--
The occupied empirical source shells beyond `cutoff` admit the zero-depth
coarse transport bound directly.  The finite empirical support is reindexed
by its noncentral offsets, so no countable empirical-support assumption is
introduced.
-/
theorem sum_empiricalSelectedCompactShellZeroDepthTail_le_fifthOrderExponentialRadialTail
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension)) (threshold : ℕ → ℕ → ℝ)
    {alpha gamma : ℝ} (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma) :
    (∑ shell ∈ (empiricalEuclideanDyadicCubeShellSupport dimension sample).filter
        (fun shell => cutoff < shell),
      min (euclideanDyadicCubeShellMass dimension law shell)
        (euclideanDyadicCubeShellMass dimension
          (empiricalSampleProbabilityMeasure sample) shell) *
        finiteIIDCompactShellDyadicWassersteinBudget dimension (fun _ => 0)
          threshold shell) ≤
      ENNReal.ofReal
        ((2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
            (16 : ℝ) ^ cutoff)) := by
  let empirical := empiricalSampleProbabilityMeasure sample
  let tailShells : Finset ℕ :=
    (empiricalEuclideanDyadicCubeShellSupport dimension sample).filter
      (fun shell => cutoff < shell)
  let offsets : Finset ℕ := tailShells.image (fun shell => shell - cutoff - 1)
  let terminalTerm : ℕ → ℝ≥0∞ := fun shell =>
    min (euclideanDyadicCubeShellMass dimension law shell)
      (euclideanDyadicCubeShellMass dimension empirical shell) *
      finiteIIDCompactShellDyadicWassersteinBudget dimension (fun _ => 0)
        threshold shell
  have himage : offsets.image (fun offset => cutoff + offset + 1) = tailShells := by
    ext shell
    constructor
    · intro hshell
      rcases Finset.mem_image.mp hshell with ⟨offset, hoffset, heq⟩
      rcases Finset.mem_image.mp hoffset with ⟨source, hsource, hsourceOffset⟩
      have hsource_lt : cutoff < source := (Finset.mem_filter.mp hsource).2
      have hsame : shell = source := by omega
      simpa [hsame] using hsource
    · intro hshell
      have hshell_lt : cutoff < shell := (Finset.mem_filter.mp hshell).2
      apply Finset.mem_image.mpr
      refine ⟨shell - cutoff - 1, ?_, ?_⟩
      · apply Finset.mem_image.mpr
        exact ⟨shell, hshell, rfl⟩
      · omega
  have hinj : Set.InjOn (fun offset : ℕ => cutoff + offset + 1) (↑offsets : Set ℕ) := by
    intro first _ second _ heq
    exact Nat.add_left_cancel (Nat.add_right_cancel heq)
  have hsum_reindex : (∑ shell ∈ tailShells, terminalTerm shell) =
      ∑ offset ∈ offsets, terminalTerm (cutoff + offset + 1) := by
    calc
      (∑ shell ∈ tailShells, terminalTerm shell) =
          ∑ shell ∈ offsets.image (fun offset => cutoff + offset + 1), terminalTerm shell := by
        rw [himage]
      _ = ∑ offset ∈ offsets, terminalTerm (cutoff + offset + 1) :=
        Finset.sum_image hinj
  change (∑ shell ∈ tailShells, terminalTerm shell) ≤ _
  calc
    (∑ shell ∈ tailShells, terminalTerm shell) =
        ∑ offset ∈ offsets, terminalTerm (cutoff + offset + 1) := hsum_reindex
    _ ≤ ENNReal.ofReal
        ((2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
            (16 : ℝ) ^ cutoff)) := by
      simpa [terminalTerm] using
        (sum_selectedCompactShellZeroDepthTail_le_fifthOrderExponentialRadialTail
          dimension cutoff law empirical offsets threshold halpha hgamma hmoment)

theorem wassersteinOne_euclideanDyadicCubeShells_le_selectedCompactBudgets
    {count : ℕ} [Nonempty (Fin count)]
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    (depth : ℕ → ℕ) (threshold : ℕ → ℕ → ℝ)
    (hgood : ∀ shell,
      ¬ finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count (depth shell) (threshold shell) sample) :
    ProbabilityCoupling.wassersteinOne law (empiricalSampleProbabilityMeasure sample) ≤
      (∑' shell, euclideanDyadicCubeShellMassDiscrepancy dimension law
        (empiricalSampleProbabilityMeasure sample) shell *
        ENNReal.ofReal (Real.sqrt dimension * euclideanDyadicCubeRadius shell)) +
      ∑ shell ∈ empiricalEuclideanDyadicCubeShellSupport dimension sample,
        min (euclideanDyadicCubeShellMass dimension law shell)
          (euclideanDyadicCubeShellMass dimension
            (empiricalSampleProbabilityMeasure sample) shell) *
          finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell := by
  let empirical := empiricalSampleProbabilityMeasure sample
  let support := empiricalEuclideanDyadicCubeShellSupport dimension sample
  have hbase := wassersteinOne_euclideanDyadicCubeShells_le_discrepancyWasserstein_empirical
    dimension law sample
  refine hbase.trans ?_
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro shell hshell
  let shellSet := euclideanDyadicCubeShell dimension shell
  let selected := empiricalSampleIndicesInSet sample shellSet
  have hselected : selected.Nonempty := by
    rcases Finset.mem_image.mp hshell with ⟨index, _, hindex⟩
    refine ⟨index, ?_⟩
    apply (empiricalFintypeIndicesInSet_mem_iff sample shellSet index).mpr
    change sample index ∈ euclideanDyadicCubeShell dimension shell
    have hindex' : euclideanDyadicCubeShellIndex dimension (sample index) = shell := by
      simpa [Function.comp_apply] using hindex
    rw [← hindex']
    exact mem_euclideanDyadicCubeShellIndex dimension (sample index)
  have hempirical : empirical.toFiniteMeasure.restrict shellSet ≠ 0 := by
    exact empiricalSampleProbabilityMeasure_restrict_ne_zero sample shellSet
      (measurableSet_euclideanDyadicCubeShell dimension shell) hselected
  by_cases hnonzero : law.toFiniteMeasure.restrict shellSet ≠ 0
  · have hcompact : ProbabilityCoupling.wassersteinOne
        (euclideanDyadicCubeShellCompactLaw dimension shell law)
        (euclideanDyadicCubeShellCompactLaw dimension shell empirical) ≤
        ENNReal.ofReal (dyadicMultiscaleThresholdBound dimension
          (depth shell) (threshold shell)) := by
      apply le_of_not_gt
      intro hgt
      apply hgood shell
      refine ⟨hselected, ?_⟩
      rw [ProbabilityCoupling.wassersteinOne_comm] at hgt
      rw [← empiricalCompactShellSample_eq_compactLaw dimension shell sample hselected] at hgt
      simpa [empiricalWassersteinOne, selected, shellSet, empirical] using hgt
    have hscaled := wassersteinOne_euclideanDyadicCubeShellLaw_le
      dimension shell law empirical hnonzero hempirical
    calc
      min (euclideanDyadicCubeShellMass dimension law shell)
          (euclideanDyadicCubeShellMass dimension empirical shell) *
          ProbabilityCoupling.wassersteinOne
            (euclideanDyadicCubeShellLaw dimension shell law)
            (euclideanDyadicCubeShellLaw dimension shell empirical) ≤
          min (euclideanDyadicCubeShellMass dimension law shell)
            (euclideanDyadicCubeShellMass dimension empirical shell) *
            (((NNReal.mk (euclideanDyadicCubeRadius shell)
              (euclideanDyadicCubeRadius_pos shell).le : NNReal) : ℝ≥0∞) *
              ProbabilityCoupling.wassersteinOne
                (euclideanDyadicCubeShellCompactLaw dimension shell law)
                (euclideanDyadicCubeShellCompactLaw dimension shell empirical)) := by
            exact mul_le_mul_right hscaled _
      _ ≤ min (euclideanDyadicCubeShellMass dimension law shell)
            (euclideanDyadicCubeShellMass dimension empirical shell) *
            finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell := by
            change min (euclideanDyadicCubeShellMass dimension law shell)
                (euclideanDyadicCubeShellMass dimension empirical shell) *
                (((NNReal.mk (euclideanDyadicCubeRadius shell)
                  (euclideanDyadicCubeRadius_pos shell).le : NNReal) : ℝ≥0∞) *
                  ProbabilityCoupling.wassersteinOne
                    (euclideanDyadicCubeShellCompactLaw dimension shell law)
                    (euclideanDyadicCubeShellCompactLaw dimension shell empirical)) ≤
              min (euclideanDyadicCubeShellMass dimension law shell)
                (euclideanDyadicCubeShellMass dimension empirical shell) *
                (((NNReal.mk (euclideanDyadicCubeRadius shell)
                  (euclideanDyadicCubeRadius_pos shell).le : NNReal) : ℝ≥0∞) *
                  ENNReal.ofReal (dyadicMultiscaleThresholdBound dimension
                    (depth shell) (threshold shell)))
            exact mul_le_mul_right (mul_le_mul_right hcompact _) _
  · have hzero : law.toFiniteMeasure.restrict shellSet = 0 := not_ne_iff.mp hnonzero
    have hmass_zero : euclideanDyadicCubeShellMass dimension law shell = 0 := by
      unfold euclideanDyadicCubeShellMass
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      apply ENNReal.coe_eq_zero.mpr
      exact (FiniteMeasure.restrict_eq_zero_iff _ _).mp hzero
    simp [hmass_zero]

/--
The global source-shell transport bound with both literal good-event inputs
exposed: totalized relative shell-mass control for `Z_N` and selected compact
W₁ control for `V_N`.  It deliberately leaves the source's numerical schedule
as the caller's target bound rather than hiding rate algebra in this bridge.
-/
theorem wassersteinOne_euclideanDyadicCubeShells_le_relativeMassAndSelectedCompactBudgets
    {count : ℕ} [Nonempty (Fin count)]
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    (z : ℕ → ℝ) (depth : ℕ → ℕ) (threshold : ℕ → ℕ → ℝ)
    (hmassGood : ∀ shell,
      ¬ finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
        dimension law count shell (z shell) sample)
    (hcompactGood : ∀ shell,
      ¬ finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count (depth shell) (threshold shell) sample) :
    ProbabilityCoupling.wassersteinOne law (empiricalSampleProbabilityMeasure sample) ≤
      (∑' shell,
        ENNReal.ofReal ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) * z shell) *
          ENNReal.ofReal (Real.sqrt dimension * euclideanDyadicCubeRadius shell)) +
      ∑ shell ∈ empiricalEuclideanDyadicCubeShellSupport dimension sample,
        min (euclideanDyadicCubeShellMass dimension law shell)
          (euclideanDyadicCubeShellMass dimension
            (empiricalSampleProbabilityMeasure sample) shell) *
          finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell := by
  have htransport := wassersteinOne_euclideanDyadicCubeShells_le_selectedCompactBudgets
    dimension law sample depth threshold hcompactGood
  refine htransport.trans ?_
  apply add_le_add_left
  apply ENNReal.tsum_le_tsum
  intro shell
  exact mul_le_mul_left
    (euclideanDyadicCubeShellMassDiscrepancy_empirical_le_of_not_relativeTailTotalized
      dimension law sample shell (z shell) (hmassGood shell)) _

/--
The source p-one relative shell allocation turns the global mass-discrepancy
part of the dyadic transport bound into exactly one `sqrt dimension`-scaled
deviation budget.  The selected compact-shell contribution remains explicit
for the independent conditional compact schedule.
-/
theorem wassersteinOne_euclideanDyadicCubeShells_le_pOneRelativeMassAndSelectedCompactBudgets
    {count : ℕ} [Nonempty (Fin count)]
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    {eta deviation : ℝ} (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    (depth : ℕ → ℕ) (threshold : ℕ → ℕ → ℝ)
    (hmassGood : ∀ shell,
      ¬ finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
        dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell) sample)
    (hcompactGood : ∀ shell,
      ¬ finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count (depth shell) (threshold shell) sample) :
    ProbabilityCoupling.wassersteinOne law (empiricalSampleProbabilityMeasure sample) ≤
      ENNReal.ofReal (Real.sqrt dimension * deviation) +
      ∑ shell ∈ empiricalEuclideanDyadicCubeShellSupport dimension sample,
        min (euclideanDyadicCubeShellMass dimension law shell)
          (euclideanDyadicCubeShellMass dimension
            (empiricalSampleProbabilityMeasure sample) shell) *
          finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell := by
  have htransport := wassersteinOne_euclideanDyadicCubeShells_le_relativeMassAndSelectedCompactBudgets
    dimension law sample
      (fun shell => pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell)) shell)
      depth threshold hmassGood hcompactGood
  refine htransport.trans ?_
  simpa only using add_le_add_left
    (tsum_pOneFournierGuillin_relativeMassBudget_mul_euclideanDyadicCubeRadius_le
      dimension law heta_pos hdeviation_nonneg) _

/--
Once a compact schedule retains no dyadic levels past `cutoff`, its source
shell coupling splits into a finite effective-count head and the explicit
fifth-order coarse transport tail.  This is a deterministic bridge: the
probability cost of the zero-depth tail is already zero, while the finite head
is left for the concrete conditional concentration schedule.
-/
theorem wassersteinOne_euclideanDyadicCubeShells_le_pOneRelativeMassAndHeadPlusZeroDepthTail
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    {eta deviation alpha gamma : ℝ} (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (depth : ℕ → ℕ) (threshold : ℕ → ℕ → ℝ)
    (hzeroDepth : ∀ shell, cutoff < shell → depth shell = 0)
    (hmassGood : ∀ shell,
      ¬ finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
        dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell) sample)
    (hcompactGood : ∀ shell,
      ¬ finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count (depth shell) (threshold shell) sample) :
    ProbabilityCoupling.wassersteinOne law (empiricalSampleProbabilityMeasure sample) ≤
      ENNReal.ofReal (Real.sqrt dimension * deviation) +
        ENNReal.ofReal
          ((2 * Real.sqrt dimension) *
            ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
              (16 : ℝ) ^ cutoff)) +
        ∑ shell ∈ (empiricalEuclideanDyadicCubeShellSupport dimension sample).filter
            (fun shell => shell ≤ cutoff),
          min (euclideanDyadicCubeShellMass dimension law shell)
            (euclideanDyadicCubeShellMass dimension
              (empiricalSampleProbabilityMeasure sample) shell) *
            finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell := by
  let support := empiricalEuclideanDyadicCubeShellSupport dimension sample
  let empirical := empiricalSampleProbabilityMeasure sample
  let compactTerm : ℕ → ℝ≥0∞ := fun shell =>
    min (euclideanDyadicCubeShellMass dimension law shell)
      (euclideanDyadicCubeShellMass dimension empirical shell) *
      finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell
  let zeroDepthTerm : ℕ → ℝ≥0∞ := fun shell =>
    min (euclideanDyadicCubeShellMass dimension law shell)
      (euclideanDyadicCubeShellMass dimension empirical shell) *
      finiteIIDCompactShellDyadicWassersteinBudget dimension (fun _ => 0) threshold shell
  let tailBound : ℝ≥0∞ := ENNReal.ofReal
    ((2 * Real.sqrt dimension) *
      ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
        (16 : ℝ) ^ cutoff))
  have hbase := wassersteinOne_euclideanDyadicCubeShells_le_pOneRelativeMassAndSelectedCompactBudgets
    dimension law sample heta_pos hdeviation_nonneg depth threshold hmassGood hcompactGood
  have hsplit : (∑ shell ∈ support, compactTerm shell) =
      (∑ shell ∈ support.filter (fun shell => cutoff < shell), compactTerm shell) +
        ∑ shell ∈ support.filter (fun shell => ¬ cutoff < shell), compactTerm shell := by
    exact (Finset.sum_filter_add_sum_filter_not support (fun shell => cutoff < shell)
      compactTerm).symm
  have htail_eq :
      (∑ shell ∈ support.filter (fun shell => cutoff < shell), compactTerm shell) =
        ∑ shell ∈ support.filter (fun shell => cutoff < shell), zeroDepthTerm shell := by
    apply Finset.sum_congr rfl
    intro shell hshell
    have hshell_lt : cutoff < shell := (Finset.mem_filter.mp hshell).2
    dsimp [compactTerm, zeroDepthTerm]
    unfold finiteIIDCompactShellDyadicWassersteinBudget
    rw [hzeroDepth shell hshell_lt]
  have htail : ∑ shell ∈ support.filter (fun shell => cutoff < shell),
      zeroDepthTerm shell ≤ tailBound := by
    dsimp [support, zeroDepthTerm, tailBound, empirical]
    exact sum_empiricalSelectedCompactShellZeroDepthTail_le_fifthOrderExponentialRadialTail
      dimension cutoff law sample threshold halpha hgamma hmoment
  change ProbabilityCoupling.wassersteinOne law empirical ≤ _
  calc
    ProbabilityCoupling.wassersteinOne law empirical ≤
        ENNReal.ofReal (Real.sqrt dimension * deviation) +
          ∑ shell ∈ support, compactTerm shell := by
      simpa [empirical, support, compactTerm] using hbase
    _ = ENNReal.ofReal (Real.sqrt dimension * deviation) +
        ((∑ shell ∈ support.filter (fun shell => cutoff < shell), compactTerm shell) +
          ∑ shell ∈ support.filter (fun shell => ¬ cutoff < shell), compactTerm shell) := by
      rw [hsplit]
    _ = ENNReal.ofReal (Real.sqrt dimension * deviation) +
        ((∑ shell ∈ support.filter (fun shell => cutoff < shell), zeroDepthTerm shell) +
          ∑ shell ∈ support.filter (fun shell => ¬ cutoff < shell), compactTerm shell) := by
      rw [htail_eq]
    _ ≤ ENNReal.ofReal (Real.sqrt dimension * deviation) +
        (tailBound +
          ∑ shell ∈ support.filter (fun shell => ¬ cutoff < shell), compactTerm shell) := by
      gcongr
    _ = ENNReal.ofReal (Real.sqrt dimension * deviation) + tailBound +
        ∑ shell ∈ support.filter (fun shell => shell ≤ cutoff), compactTerm shell := by
      simp only [Nat.not_lt]
      ac_rfl

/--
Combining the source mass allocation, deterministic low-mass tail, and the
real-effective-count compact estimate leaves a fully explicit finite shell
head.  The event assumptions are the literal selected-shell events on the
ambient IID sample; source-null head shells contribute zero transport mass.
-/
theorem wassersteinOne_euclideanDyadicCubeShells_le_pOneRelativeMassAndHeadPlusZeroDepthTail_selectedShellGeometric
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    {eta deviation alpha gamma : ℝ} (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (depth : ℕ → ℕ) (confidence : ℝ)
    (hzeroDepth : ∀ shell, cutoff < shell → depth shell = 0)
    (hmassGood : ∀ shell,
      ¬ finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
        dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell) sample)
    (hcompactGood : ∀ shell,
      ¬ finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count (depth shell)
          (fun level => selectedShellDyadicGeometricConfidenceThreshold
            dimension count level
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell))
              (selectedShellGeometricConfidence confidence shell)) sample) :
    ProbabilityCoupling.wassersteinOne law (empiricalSampleProbabilityMeasure sample) ≤
      ENNReal.ofReal (Real.sqrt dimension * deviation) +
        ENNReal.ofReal
          ((2 * Real.sqrt dimension) *
            ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
              (16 : ℝ) ^ cutoff)) +
        ∑ shell ∈ (empiricalEuclideanDyadicCubeShellSupport dimension sample).filter
            (fun shell => shell ≤ cutoff),
          min (euclideanDyadicCubeShellMass dimension law shell)
            (euclideanDyadicCubeShellMass dimension
              (empiricalSampleProbabilityMeasure sample) shell) *
            selectedShellGeometricCompactBudget
              dimension count law depth confidence shell := by
  let threshold : ℕ → ℕ → ℝ := fun sourceShell level =>
    selectedShellDyadicGeometricConfidenceThreshold dimension count level
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension sourceShell))
      (selectedShellGeometricConfidence confidence sourceShell)
  have hbase := wassersteinOne_euclideanDyadicCubeShells_le_pOneRelativeMassAndHeadPlusZeroDepthTail
    dimension cutoff law sample heta_pos hdeviation_nonneg halpha hgamma hmoment
    depth threshold hzeroDepth hmassGood (by
      intro shell
      simpa [threshold] using hcompactGood shell)
  let empirical := empiricalSampleProbabilityMeasure sample
  let support := empiricalEuclideanDyadicCubeShellSupport dimension sample
  have hhead : ∑ shell ∈ support.filter (fun shell => shell ≤ cutoff),
      min (euclideanDyadicCubeShellMass dimension law shell)
        (euclideanDyadicCubeShellMass dimension empirical shell) *
        finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell ≤
      ∑ shell ∈ support.filter (fun shell => shell ≤ cutoff),
        min (euclideanDyadicCubeShellMass dimension law shell)
          (euclideanDyadicCubeShellMass dimension empirical shell) *
          selectedShellGeometricCompactBudget
            dimension count law depth confidence shell := by
    apply Finset.sum_le_sum
    intro shell hshell
    rw [show finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell =
        selectedShellGeometricCompactBudget dimension count law depth confidence shell by
      dsimp [threshold]
      exact finiteIIDCompactShellDyadicWassersteinBudget_eq_selectedShellGeometricCompactBudget
        dimension shell count law depth confidence]
  change ProbabilityCoupling.wassersteinOne law empirical ≤ _
  calc
    ProbabilityCoupling.wassersteinOne law empirical ≤
        ENNReal.ofReal (Real.sqrt dimension * deviation) +
          ENNReal.ofReal
            ((2 * Real.sqrt dimension) *
              ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                (16 : ℝ) ^ cutoff)) +
          ∑ shell ∈ support.filter (fun shell => shell ≤ cutoff),
            min (euclideanDyadicCubeShellMass dimension law shell)
              (euclideanDyadicCubeShellMass dimension empirical shell) *
              finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell := by
      simpa [empirical, support, threshold] using hbase
    _ ≤ ENNReal.ofReal (Real.sqrt dimension * deviation) +
          ENNReal.ofReal
            ((2 * Real.sqrt dimension) *
              ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                (16 : ℝ) ^ cutoff)) +
          ∑ shell ∈ support.filter (fun shell => shell ≤ cutoff),
            min (euclideanDyadicCubeShellMass dimension law shell)
              (euclideanDyadicCubeShellMass dimension empirical shell) *
              selectedShellGeometricCompactBudget
                dimension count law depth confidence shell := by
      gcongr
    _ = _ := by rfl

/--
The empirical finite head is bounded by the deterministic source-mass head.
This removes the realized support and empirical shell masses from the
remaining numerical schedule condition.
-/
theorem sum_empiricalSelectedShellGeometricCompactBudget_head_le_sourceHeadBudget
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    (depth : ℕ → ℕ) (confidence : ℝ) :
    (∑ shell ∈ (empiricalEuclideanDyadicCubeShellSupport dimension sample).filter
        (fun shell => shell ≤ cutoff),
      min (euclideanDyadicCubeShellMass dimension law shell)
        (euclideanDyadicCubeShellMass dimension
          (empiricalSampleProbabilityMeasure sample) shell) *
        selectedShellGeometricCompactBudget
          dimension count law depth confidence shell) ≤
      selectedShellGeometricCompactHeadBudget
        dimension cutoff count law depth confidence := by
  let empirical := empiricalSampleProbabilityMeasure sample
  let support := empiricalEuclideanDyadicCubeShellSupport dimension sample
  change (∑ shell ∈ support.filter (fun shell => shell ≤ cutoff),
      min (euclideanDyadicCubeShellMass dimension law shell)
        (euclideanDyadicCubeShellMass dimension empirical shell) *
        selectedShellGeometricCompactBudget
          dimension count law depth confidence shell) ≤ _
  unfold selectedShellGeometricCompactHeadBudget
  calc
    (∑ shell ∈ support.filter (fun shell => shell ≤ cutoff),
      min (euclideanDyadicCubeShellMass dimension law shell)
        (euclideanDyadicCubeShellMass dimension empirical shell) *
        selectedShellGeometricCompactBudget
          dimension count law depth confidence shell) ≤
        ∑ shell ∈ support.filter (fun shell => shell ≤ cutoff),
          euclideanDyadicCubeShellMass dimension law shell *
            selectedShellGeometricCompactBudget
              dimension count law depth confidence shell := by
      apply Finset.sum_le_sum
      intro shell hshell
      exact mul_le_mul_left (min_le_left _ _)
        (selectedShellGeometricCompactBudget
          dimension count law depth confidence shell)
    _ ≤ ∑ shell ∈ Finset.range (cutoff + 1),
        euclideanDyadicCubeShellMass dimension law shell *
          selectedShellGeometricCompactBudget
            dimension count law depth confidence shell := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro shell hshell
        exact Finset.mem_range.mpr (by
          have hle : shell ≤ cutoff := (Finset.mem_filter.mp hshell).2
          omega)
      · intro shell _ _
        exact bot_le

/--
The source-shell transport bound with an entirely deterministic finite-head
budget.  A numerical Fournier--Guillin schedule now needs only to control this
finite source-mass sum and the displayed selected-shell effective-count gates.
-/
theorem wassersteinOne_euclideanDyadicCubeShells_le_pOneRelativeMassAndSourceHeadBudget_selectedShellGeometric
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    {eta deviation alpha gamma : ℝ} (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (depth : ℕ → ℕ) (confidence : ℝ)
    (hzeroDepth : ∀ shell, cutoff < shell → depth shell = 0)
    (hmassGood : ∀ shell,
      ¬ finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
        dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell) sample)
    (hcompactGood : ∀ shell,
      ¬ finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count (depth shell)
          (fun level => selectedShellDyadicGeometricConfidenceThreshold
            dimension count level
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell))
              (selectedShellGeometricConfidence confidence shell)) sample) :
    ProbabilityCoupling.wassersteinOne law (empiricalSampleProbabilityMeasure sample) ≤
      ENNReal.ofReal (Real.sqrt dimension * deviation) +
        ENNReal.ofReal
          ((2 * Real.sqrt dimension) *
            ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
              (16 : ℝ) ^ cutoff)) +
        selectedShellGeometricCompactHeadBudget
          dimension cutoff count law depth confidence := by
  refine (wassersteinOne_euclideanDyadicCubeShells_le_pOneRelativeMassAndHeadPlusZeroDepthTail_selectedShellGeometric
    dimension cutoff law sample heta_pos hdeviation_nonneg halpha hgamma hmoment
    depth confidence hzeroDepth hmassGood hcompactGood).trans ?_
  gcongr
  exact sum_empiricalSelectedShellGeometricCompactBudget_head_le_sourceHeadBudget
    dimension cutoff law sample depth confidence

/--
A measurable certificate for the source-shell empirical-`W₁` transport bound.
It retains the shell mass failures and the finite, realized partition failures
which witness the compact-shell multiscale bounds.  In particular, it avoids
placing a measurability obligation on the infimum-over-couplings definition of
`W₁` itself.
-/
def pOneFournierGuillinSelectedShellPartitionCertificate
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation : ℝ)
    (depth : ℕ → ℕ) (confidence : ℝ) :
    Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
  (⋃ shell,
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
      dimension law count shell
        (pOneFournierGuillinShellToleranceWithEta eta deviation
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) shell)) ∪
  (⋃ shell, ⋃ level ∈ Finset.range (depth shell),
    finiteIIDRealizedCompactShellDyadicPartitionTail
      dimension shell law count (level + 1)
        (selectedShellDyadicGeometricConfidenceThreshold dimension count (level + 1)
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell))
          (selectedShellGeometricConfidence confidence shell)))

/-- The selected-shell partition certificate is measurable in the IID sample. -/
theorem measurableSet_pOneFournierGuillinSelectedShellPartitionCertificate
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation : ℝ)
    (depth : ℕ → ℕ) (confidence : ℝ) :
    MeasurableSet (pOneFournierGuillinSelectedShellPartitionCertificate
      dimension law count eta deviation depth confidence) := by
  unfold pOneFournierGuillinSelectedShellPartitionCertificate
  apply MeasurableSet.union
  · apply MeasurableSet.iUnion
    intro shell
    exact measurableSet_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
      dimension law count shell _
  · apply MeasurableSet.iUnion
    intro shell
    apply MeasurableSet.iUnion
    intro level
    apply MeasurableSet.iUnion
    intro hlevel
    exact measurableSet_finiteIIDRealizedCompactShellDyadicPartitionTail
      dimension shell law count (level + 1) _

/--
Outside the measurable selected-shell partition certificate, the deterministic
source-shell transport argument supplies the displayed empirical-`W₁` bound.
-/
theorem wassersteinOne_euclideanDyadicCubeShells_le_pOneSourceHeadBudget_of_not_selectedShellPartitionCertificate
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    {eta deviation alpha gamma : ℝ} (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (depth : ℕ → ℕ) (confidence : ℝ)
    (hzeroDepth : ∀ shell, cutoff < shell → depth shell = 0)
    (hgood : ¬ pOneFournierGuillinSelectedShellPartitionCertificate
      dimension law count eta deviation depth confidence sample) :
    ProbabilityCoupling.wassersteinOne law (empiricalSampleProbabilityMeasure sample) ≤
      ENNReal.ofReal (Real.sqrt dimension * deviation) +
        ENNReal.ofReal
          ((2 * Real.sqrt dimension) *
            ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
              (16 : ℝ) ^ cutoff)) +
        selectedShellGeometricCompactHeadBudget
          dimension cutoff count law depth confidence := by
  apply wassersteinOne_euclideanDyadicCubeShells_le_pOneRelativeMassAndSourceHeadBudget_selectedShellGeometric
    dimension cutoff law sample heta_pos hdeviation_nonneg halpha hgamma hmoment
      depth confidence hzeroDepth
  · intro shell hmass
    apply hgood
    unfold pOneFournierGuillinSelectedShellPartitionCertificate
    apply Set.mem_union_left
    exact Set.mem_iUnion.mpr ⟨shell, hmass⟩
  · intro shell hcompact
    have hpartition :=
      finiteIIDRealizedCompactShellDyadicWassersteinTail_subset_biUnion_partitionTail
        dimension shell law count (depth shell)
          (fun level => selectedShellDyadicGeometricConfidenceThreshold
            dimension count level
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell))
              (selectedShellGeometricConfidence confidence shell)) hcompact
    rcases Set.mem_iUnion.mp hpartition with ⟨level, hpartition⟩
    rcases Set.mem_iUnion.mp hpartition with ⟨hlevel, hpartition⟩
    apply hgood
    unfold pOneFournierGuillinSelectedShellPartitionCertificate
    apply Set.mem_union_right
    exact Set.mem_iUnion.mpr ⟨shell, Set.mem_iUnion.mpr ⟨level,
      Set.mem_iUnion.mpr ⟨hlevel, hpartition⟩⟩⟩

/--
An explicit source-shell schedule gives a global empirical-W₁ tail bound once
its mass-event allocation, selected-shell effective-count gates, and finite
source-mass head are supplied.  The theorem performs only the logically
necessary event composition; numerical schedule selection remains visible in
the displayed bound.
-/
theorem measureReal_finiteIID_empiricalWassersteinOne_gt_pOneSourceHeadBudget_le
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta deviation alpha gamma : ℝ} (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (depth : ℕ → ℕ) (confidence massBudget : ℝ)
    (hzeroDepth : ∀ shell, cutoff < shell → depth shell = 0)
    (hmassFailure :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ shell,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
            dimension law count shell
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell)) shell)) ≤ massBudget)
    (hcompactFailure :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ shell,
          finiteIIDRealizedCompactShellDyadicWassersteinTail
            dimension shell law count (depth shell)
            (fun level => selectedShellDyadicGeometricConfidenceThreshold
              dimension count level
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell))
                (selectedShellGeometricConfidence confidence shell))) ≤
          Real.exp (-confidence)) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      {sample |
        ENNReal.ofReal (Real.sqrt dimension * deviation) +
          ENNReal.ofReal
            ((2 * Real.sqrt dimension) *
              ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                (16 : ℝ) ^ cutoff)) +
          selectedShellGeometricCompactHeadBudget
            dimension cutoff count law depth confidence <
          ProbabilityCoupling.wassersteinOne law
            (empiricalSampleProbabilityMeasure sample)} ≤
      massBudget + Real.exp (-confidence) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  let massBad : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) := ⋃ shell,
    finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
      dimension law count shell
      (pOneFournierGuillinShellToleranceWithEta eta deviation
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell)) shell)
  let compactBad : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) := ⋃ shell,
    finiteIIDRealizedCompactShellDyadicWassersteinTail
      dimension shell law count (depth shell)
      (fun level => selectedShellDyadicGeometricConfidenceThreshold
        dimension count level
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell))
          (selectedShellGeometricConfidence confidence shell))
  let target : ℝ≥0∞ :=
    ENNReal.ofReal (Real.sqrt dimension * deviation) +
      ENNReal.ofReal
        ((2 * Real.sqrt dimension) *
          ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
            (16 : ℝ) ^ cutoff)) +
      selectedShellGeometricCompactHeadBudget
        dimension cutoff count law depth confidence
  let targetBad : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) := {sample |
    target < ProbabilityCoupling.wassersteinOne law
      (empiricalSampleProbabilityMeasure sample)}
  have hsubset : targetBad ⊆ massBad ∪ compactBad := by
    intro sample hsample
    change target < ProbabilityCoupling.wassersteinOne law
      (empiricalSampleProbabilityMeasure sample) at hsample
    by_contra hnot
    have hmassGood : ∀ shell,
        ¬ finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell
          (pOneFournierGuillinShellToleranceWithEta eta deviation
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) shell) sample := by
      intro shell htail
      apply hnot
      apply Set.mem_union_left
      exact Set.mem_iUnion.2 ⟨shell, htail⟩
    have hcompactGood : ∀ shell,
        ¬ finiteIIDRealizedCompactShellDyadicWassersteinTail
          dimension shell law count (depth shell)
          (fun level => selectedShellDyadicGeometricConfidenceThreshold
            dimension count level
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell))
              (selectedShellGeometricConfidence confidence shell)) sample := by
      intro shell htail
      apply hnot
      apply Set.mem_union_right
      exact Set.mem_iUnion.2 ⟨shell, htail⟩
    have hdet :=
      wassersteinOne_euclideanDyadicCubeShells_le_pOneRelativeMassAndSourceHeadBudget_selectedShellGeometric
        dimension cutoff law sample heta_pos hdeviation_nonneg halpha hgamma hmoment
        depth confidence hzeroDepth hmassGood hcompactGood
    exact (not_lt_of_ge (by simpa [target] using hdet)) hsample
  have hcompactFailure' : sampleLaw.real compactBad ≤ Real.exp (-confidence) := by
    simpa [sampleLaw, compactBad] using hcompactFailure
  calc
    sampleLaw.real targetBad ≤ sampleLaw.real (massBad ∪ compactBad) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ sampleLaw.real massBad + sampleLaw.real compactBad :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ massBudget + Real.exp (-confidence) := by
      apply add_le_add
      · simpa [sampleLaw, massBad] using hmassFailure
      · exact hcompactFailure'

/--
The realized selected-shell compact tail is contained in the finite union of
its fixed membership-pattern forms, and hence inherits the positive-shell
count-plus-compact concentration bound.
-/
theorem measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    (hnonzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDRealizedCompactShellDyadicPartitionTail
        dimension shell law count level error) ≤
      Real.exp (-((1 / 2 - Real.exp (-1)) * (count : ℝ) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell)))) +
      (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) * error ^ 2) / 4) := by
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  let shellSet := euclideanDyadicCubeShell dimension shell
  let tailUnion : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
    ⋃ inside : Finset (Fin count),
      finiteIIDMembershipPattern count inside shellSet ∩
        ((finiteIIDSampleMap (euclideanDyadicCubeShellScaleExtension dimension shell) ∘
          finiteIIDSampleOnFinsetToFin inside) ⁻¹'
          {selectedSample |
            error ≤ dyadicPartitionL1Deviation dimension
              (euclideanDyadicCubeShellCompactLaw dimension shell law)
              inside.card level selectedSample})
  have hsubset : finiteIIDRealizedCompactShellDyadicPartitionTail
      dimension shell law count level error ⊆ tailUnion := by
    intro sample hsample
    rcases hsample with ⟨hselected, htail⟩
    let inside := empiricalSampleIndicesInSet sample shellSet
    refine Set.mem_iUnion.2 ⟨inside, ?_⟩
    constructor
    · exact (mem_finiteIIDMembershipPattern_iff_empiricalSampleIndicesInSet_eq
        sample inside shellSet).mpr rfl
    · simpa [inside, shellSet] using htail
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count level error) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          tailUnion := measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ _ := by
      dsimp [tailUnion, shellSet]
      exact measureReal_iUnion_finiteIIDMembershipPattern_inter_compactShellDyadicPartitionTail_le
        dimension shell law count hcount hnonzero level error herror

/--
A finite family of positive source shells can share one explicit union bound
for their realized compact partition tails.  The statement deliberately keeps
the shellwise errors explicit: a later source-faithful cutoff/allocation
chooses them and controls the complementary outer shells.

It reuses Mathlib's finite real-measure union bound
`measureReal_biUnion_finset_le`, already pinned and credited through the local
finite-union API; no external Lean source is copied or ported.
-/
theorem measureReal_biUnion_finiteIIDRealizedCompactShellDyadicPartitionTail_le
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    (shells : Finset ℕ)
    (hnonzero : ∀ shell ∈ shells, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell ∈ shells,
        finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count level error) ≤
      ∑ shell ∈ shells, (
        Real.exp (-((1 / 2 - Real.exp (-1)) * (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)))) +
        (2 ^ (2 ^ (dimension * level)) : ℕ) *
          Real.exp (-((count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) * error ^ 2) / 4)) := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun shell : ℕ =>
    finiteIIDRealizedCompactShellDyadicPartitionTail dimension shell law count level error
  calc
    sampleLaw.real (⋃ shell ∈ shells, tail shell) ≤
        ∑ shell ∈ shells, sampleLaw.real (tail shell) :=
      measureReal_biUnion_finset_le (μ := sampleLaw) shells tail
    _ ≤ ∑ shell ∈ shells, (
        Real.exp (-((1 / 2 - Real.exp (-1)) * (count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)))) +
        (2 ^ (2 ^ (dimension * level)) : ℕ) *
          Real.exp (-((count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) * error ^ 2) / 4)) := by
      apply Finset.sum_le_sum
      intro shell hshell
      dsimp [sampleLaw, tail]
      exact measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le
        dimension shell law count hcount (hnonzero shell hshell) level error herror

/--
Countably many positive shells admit any explicitly summable allocation that
dominates their one-shell failure probabilities.  This is the countable union
interface for a source-faithful shell cutoff: the caller must still establish
summability from the chosen shell radii and moment hypotheses.

It applies the checked local real-valued countable-union bound
`measureReal_iUnion_le_tsum_ofReal_bound`; no external Lean source is copied
or ported.
-/
theorem measureReal_iUnion_finiteIIDRealizedCompactShellDyadicPartitionTail_le_tsum_ofReal_bound
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    (shellIndex : ℕ → ℕ)
    (hnonzero : ∀ index, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension (shellIndex index)) ≠ 0)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error)
    (budget : ℕ → ℝ) (hbudget_nonneg : ∀ index, 0 ≤ budget index)
    (hbudget : ∀ index,
      Real.exp (-((1 / 2 - Real.exp (-1)) * (count : ℝ) *
        ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension (shellIndex index))))) +
      (2 ^ (2 ^ (dimension * level)) : ℕ) *
        Real.exp (-((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension (shellIndex index))) * error ^ 2) / 4) ≤
        budget index)
    (hsum : (∑' index, ENNReal.ofReal (budget index)) ≠ ⊤) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ index,
        finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension (shellIndex index) law count level error) ≤
      (∑' index, ENNReal.ofReal (budget index)).toReal := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun index : ℕ =>
    finiteIIDRealizedCompactShellDyadicPartitionTail
      dimension (shellIndex index) law count level error
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  apply measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget hbudget_nonneg
  · intro index
    dsimp [sampleLaw, tail]
    exact (measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le
      dimension (shellIndex index) law count hcount (hnonzero index) level error herror).trans
        (hbudget index)
  · exact hsum

/--
If the population assigns zero mass to a shell, the realized selected-shell
event has probability zero: it requires at least one iid observation in that
null shell.  This removes the positivity side condition from a subsequent
all-shell countable allocation without treating a null event as empty.
-/
theorem measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_eq_zero_of_restrict_eq_zero
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count level : ℕ) (error : ℝ)
    (hzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) = 0) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDRealizedCompactShellDyadicPartitionTail
        dimension shell law count level error) = 0 := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let shellSet := euclideanDyadicCubeShell dimension shell
  let tail := finiteIIDRealizedCompactShellDyadicPartitionTail
    dimension shell law count level error
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hmass_zero : (law : Measure (EuclideanSpace ℝ (Fin dimension))) shellSet = 0 := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    apply ENNReal.coe_eq_zero.mpr
    exact (FiniteMeasure.restrict_eq_zero_iff _ _).mp hzero
  have hsubset : tail ⊆ {sample | ∃ index, sample index ∈ shellSet} := by
    intro sample htail
    rcases htail with ⟨hselected, _⟩
    rcases hselected with ⟨index, hindex⟩
    exact ⟨index, (empiricalFintypeIndicesInSet_mem_iff sample shellSet index).mp hindex⟩
  apply le_antisymm
  · calc
      sampleLaw.real tail ≤ sampleLaw.real {sample | ∃ index, sample index ∈ shellSet} :=
        measureReal_mono hsubset (measure_ne_top _ _)
      _ ≤ count * (law : Measure (EuclideanSpace ℝ (Fin dimension))).real shellSet :=
        measure_finiteIID_exists_coordinate_mem_le
          (law : Measure (EuclideanSpace ℝ (Fin dimension))) count shellSet
          (measurableSet_euclideanDyadicCubeShell dimension shell)
      _ = 0 := by simp [Measure.real, hmass_zero]
  · exact measureReal_nonneg

/-- A null source shell contributes no selected partition failure. -/
theorem measureReal_biUnion_finiteIIDRealizedCompactShellDyadicPartitionTail_eq_zero_of_restrict_eq_zero
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count depth : ℕ) (threshold : ℕ → ℝ)
    (hzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) = 0) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ level ∈ Finset.range depth,
        finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count (level + 1) (threshold (level + 1))) = 0 := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun level : ℕ => finiteIIDRealizedCompactShellDyadicPartitionTail
    dimension shell law count (level + 1) (threshold (level + 1))
  apply le_antisymm
  · calc
      sampleLaw.real (⋃ level ∈ Finset.range depth, tail level) ≤
          ∑ level ∈ Finset.range depth, sampleLaw.real (tail level) :=
        measureReal_biUnion_finset_le (μ := sampleLaw) (Finset.range depth) tail
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro level hlevel
        exact measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_eq_zero_of_restrict_eq_zero
          dimension shell law count (level + 1) (threshold (level + 1)) hzero
  · exact measureReal_nonneg

/--
An all-source-shell allocation.  Positive shells use the compiled one-shell
bound; a zero-mass shell contributes an event of probability zero.  Therefore
an explicit summable budget can control the literal countable union over every
dyadic source shell.
-/
theorem measureReal_iUnion_all_finiteIIDRealizedCompactShellDyadicPartitionTail_le_tsum_ofReal_bound
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    (level : ℕ) (error : ℝ) (herror : 0 ≤ error)
    (budget : ℕ → ℝ) (hbudget_nonneg : ∀ shell, 0 ≤ budget shell)
    (hbudget : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      finiteIIDCompactShellDyadicPartitionFailureBound
        dimension law count shell level error ≤ budget shell)
    (hsum : (∑' shell, ENNReal.ofReal (budget shell)) ≠ ⊤) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell,
        finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count level error) ≤
      (∑' shell, ENNReal.ofReal (budget shell)).toReal := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun shell : ℕ =>
    finiteIIDRealizedCompactShellDyadicPartitionTail dimension shell law count level error
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  apply measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget hbudget_nonneg
  · intro shell
    dsimp [sampleLaw, tail]
    by_cases hnonzero : law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension shell) ≠ 0
    · exact (measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le
        dimension shell law count hcount hnonzero level error herror).trans
          (by simpa [finiteIIDCompactShellDyadicPartitionFailureBound]
            using hbudget shell hnonzero)
    · have hzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension shell) = 0 := not_ne_iff.mp hnonzero
      rw [measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_eq_zero_of_restrict_eq_zero
        dimension shell law count level error hzero]
      exact hbudget_nonneg shell
  · exact hsum

/--
The source-style all-shell allocation retaining the exact binomial MGF factor.
Unlike the preceding selected-count bound, the compact-tail penalty is averaged
over the random selected cardinality before shells are summed.  The caller
supplies the shell-dependent level/error schedule and proves its budget is
summable; this is the interface needed for Fournier--Guillin Section 6's
`z_n` allocation.
-/
theorem measureReal_iUnion_all_finiteIIDRealizedCompactShellDyadicPartitionTail_le_tsum_ofReal_mgf_bound
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ)
    (level : ℕ → ℕ) (error : ℕ → ℝ) (herror : ∀ shell, 0 ≤ error shell)
    (budget : ℕ → ℝ) (hbudget_nonneg : ∀ shell, 0 ≤ budget shell)
    (hbudget : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      (2 ^ (2 ^ (dimension * level shell)) : ℕ) *
        Real.exp (-((count : ℝ) *
          ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell)) *
          (1 - Real.exp (-(error shell ^ 2 / 2))))) ≤ budget shell)
    (hsum : (∑' shell, ENNReal.ofReal (budget shell)) ≠ ⊤) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell,
        finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count (level shell) (error shell)) ≤
      (∑' shell, ENNReal.ofReal (budget shell)).toReal := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun shell : ℕ =>
    finiteIIDRealizedCompactShellDyadicPartitionTail
      dimension shell law count (level shell) (error shell)
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  apply measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget hbudget_nonneg
  · intro shell
    dsimp [sampleLaw, tail]
    by_cases hnonzero : law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension shell) ≠ 0
    · exact (measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_le_mgf
        dimension shell law count hnonzero (level shell) (error shell)
        (herror shell)).trans (hbudget shell hnonzero)
    · have hzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension shell) = 0 := not_ne_iff.mp hnonzero
      rw [measureReal_finiteIIDRealizedCompactShellDyadicPartitionTail_eq_zero_of_restrict_eq_zero
        dimension shell law count (level shell) (error shell) hzero]
      exact hbudget_nonneg shell
  · exact hsum

/--
If a source shell has zero population mass, its realized selected compact-W₁
event is null because it requires a sample observation in that shell.
-/
theorem measureReal_finiteIIDRealizedCompactShellDyadicWassersteinTail_eq_zero_of_restrict_eq_zero
    (dimension shell : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count depth : ℕ) (threshold : ℕ → ℝ)
    (hzero : law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) = 0) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDRealizedCompactShellDyadicWassersteinTail
        dimension shell law count depth threshold) = 0 := by
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let shellSet := euclideanDyadicCubeShell dimension shell
  let tail := finiteIIDRealizedCompactShellDyadicWassersteinTail
    dimension shell law count depth threshold
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hmass_zero : (law : Measure (EuclideanSpace ℝ (Fin dimension))) shellSet = 0 := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    apply ENNReal.coe_eq_zero.mpr
    exact (FiniteMeasure.restrict_eq_zero_iff _ _).mp hzero
  have hsubset : tail ⊆ {sample | ∃ index, sample index ∈ shellSet} := by
    intro sample htail
    rcases htail with ⟨hselected, _⟩
    rcases hselected with ⟨index, hindex⟩
    exact ⟨index, (empiricalFintypeIndicesInSet_mem_iff sample shellSet index).mp hindex⟩
  apply le_antisymm
  · calc
      sampleLaw.real tail ≤ sampleLaw.real {sample | ∃ index, sample index ∈ shellSet} :=
        measureReal_mono hsubset (measure_ne_top _ _)
      _ ≤ count * (law : Measure (EuclideanSpace ℝ (Fin dimension))).real shellSet :=
        measure_finiteIID_exists_coordinate_mem_le
          (law : Measure (EuclideanSpace ℝ (Fin dimension))) count shellSet
          (measurableSet_euclideanDyadicCubeShell dimension shell)
      _ = 0 := by simp [Measure.real, hmass_zero]
  · exact measureReal_nonneg

/--
Countable source-shell allocation for the literal finite-depth compact-W₁
events.  Every shell may choose its own depth and levelwise thresholds; a
summable displayed budget controls their union while zero-mass shells are
discharged as null events.
-/
theorem measureReal_iUnion_all_finiteIIDRealizedCompactShellDyadicWassersteinTail_le_tsum_ofReal_mgf_bound
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (depth : ℕ → ℕ) (threshold : ℕ → ℕ → ℝ)
    (hthreshold : ∀ shell level, 0 ≤ threshold shell level)
    (budget : ℕ → ℝ) (hbudget_nonneg : ∀ shell, 0 ≤ budget shell)
    (hbudget : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      (∑ level ∈ Finset.range (depth shell),
        (2 ^ (2 ^ (dimension * (level + 1))) : ℕ) *
          Real.exp (-((count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) *
            (1 - Real.exp (-(threshold shell (level + 1) ^ 2 / 2))))) ≤ budget shell))
    (hsum : (∑' shell, ENNReal.ofReal (budget shell)) ≠ ⊤) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell,
        finiteIIDRealizedCompactShellDyadicWassersteinTail
          dimension shell law count (depth shell) (threshold shell)) ≤
      (∑' shell, ENNReal.ofReal (budget shell)).toReal := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let tail := fun shell : ℕ =>
    finiteIIDRealizedCompactShellDyadicWassersteinTail
      dimension shell law count (depth shell) (threshold shell)
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  apply measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget hbudget_nonneg
  · intro shell
    dsimp [sampleLaw, tail]
    by_cases hnonzero : law.toFiniteMeasure.restrict
        (euclideanDyadicCubeShell dimension shell) ≠ 0
    · exact (measureReal_finiteIIDRealizedCompactShellDyadicWassersteinTail_le_mgf
        dimension shell law count (depth shell) hnonzero (threshold shell)
        (hthreshold shell)).trans (hbudget shell hnonzero)
    · have hzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension shell) = 0 := not_ne_iff.mp hnonzero
      rw [measureReal_finiteIIDRealizedCompactShellDyadicWassersteinTail_eq_zero_of_restrict_eq_zero
        dimension shell law count (depth shell) (threshold shell) hzero]
      exact hbudget_nonneg shell
  · exact hsum

/--
The concrete selected-shell geometric threshold has a literal countable
all-shell compact-W₁ failure bound.  Null shells contribute zero; positive
shells use their proved finite-depth conditional geometric allocation.
-/
theorem measureReal_iUnion_all_finiteIIDRealizedCompactShellDyadicWassersteinTail_le_selectedShellDyadicGeometricBudget
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (depth : ℕ → ℕ) (confidence : ℝ)
    (hdimension : 0 < dimension) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hgate : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      ∀ level, level ∈ Finset.range (depth shell) →
        4 * (2 * ((2 ^ (dimension * (level + 1)) : ℕ) : ℝ) +
          selectedShellGeometricConfidence confidence shell) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell))) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell,
        finiteIIDRealizedCompactShellDyadicWassersteinTail
          dimension shell law count (depth shell)
            (fun level => selectedShellDyadicGeometricConfidenceThreshold
              dimension count level
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell))
                (selectedShellGeometricConfidence confidence shell))) ≤
      Real.exp (-confidence) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let confidenceAt : ℕ → ℝ := selectedShellGeometricConfidence confidence
  let threshold : ℕ → ℕ → ℝ := fun shell level =>
    selectedShellDyadicGeometricConfidenceThreshold dimension count level
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) (confidenceAt shell)
  let tail : ℕ → Set (Fin count → EuclideanSpace ℝ (Fin dimension)) := fun shell =>
    finiteIIDRealizedCompactShellDyadicWassersteinTail
      dimension shell law count (depth shell) (threshold shell)
  let budget : ℕ → ℝ := fun shell => Real.exp (-(confidenceAt shell))
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hconfidenceAt_nonneg : ∀ shell, 0 ≤ confidenceAt shell := by
    intro shell
    dsimp [confidenceAt, selectedShellGeometricConfidence]
    have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact add_nonneg hconfidence (mul_nonneg (by positivity) hlog_nonneg)
  have hbudget_nonneg : ∀ shell, 0 ≤ budget shell := by
    intro shell
    exact (Real.exp_pos _).le
  have hbudget_eq : budget = fun shell : ℕ =>
      Real.exp (-confidence) * (1 / 2 : ℝ) ^ (shell + 1) := by
    funext shell
    dsimp [budget, confidenceAt]
    exact exp_neg_selectedShellGeometricConfidence confidence shell
  have hbudget_summable : Summable budget := by
    rw [hbudget_eq]
    have hshift : (fun shell : ℕ =>
        Real.exp (-confidence) * (1 / 2 : ℝ) ^ (shell + 1)) =
        fun shell : ℕ => (Real.exp (-confidence) * (1 / 2 : ℝ)) *
          (1 / 2 : ℝ) ^ shell := by
      funext shell
      rw [pow_succ]
      ring
    rw [hshift]
    exact summable_geometric_two.mul_left _
  have hsum_ne_top : (∑' shell, ENNReal.ofReal (budget shell)) ≠ ⊤ :=
    hbudget_summable.tsum_ofReal_ne_top
  have hunion := measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget
    hbudget_nonneg (by
      intro shell
      dsimp [sampleLaw, tail, threshold, budget, confidenceAt]
      by_cases hnonzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension shell) ≠ 0
      · have hmass_ne_zero : (law : Measure (EuclideanSpace ℝ (Fin dimension)))
            (euclideanDyadicCubeShell dimension shell) ≠ 0 := by
          intro hzero
          apply hnonzero
          rw [FiniteMeasure.restrict_eq_zero_iff]
          apply ENNReal.coe_eq_zero.mp
          simpa using hzero
        have hmass_pos : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell) :=
          ENNReal.toReal_pos hmass_ne_zero (measure_ne_top _ _)
        simpa only using
          measureReal_finiteIIDRealizedCompactShellDyadicWassersteinTail_le_selectedShellDyadicGeometricBudget
            dimension shell law count (depth shell)
              (selectedShellGeometricConfidence confidence shell) hnonzero hdimension hcount
              (hconfidenceAt_nonneg shell) hmass_pos (hgate shell hnonzero)
      · have hzero : law.toFiniteMeasure.restrict
            (euclideanDyadicCubeShell dimension shell) = 0 := not_ne_iff.mp hnonzero
        rw [measureReal_finiteIIDRealizedCompactShellDyadicWassersteinTail_eq_zero_of_restrict_eq_zero
          dimension shell law count (depth shell)
            (fun level => selectedShellDyadicGeometricConfidenceThreshold
              dimension count level
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell))
                (selectedShellGeometricConfidence confidence shell)) hzero]
        exact (Real.exp_pos _).le) hsum_ne_top
  have htsum : ∑' shell : ℕ, budget shell = Real.exp (-confidence) := by
      rw [hbudget_eq]
      calc
        ∑' shell : ℕ, Real.exp (-confidence) * (1 / 2 : ℝ) ^ (shell + 1) =
            ∑' shell : ℕ, (Real.exp (-confidence) * (1 / 2 : ℝ)) *
              (1 / 2 : ℝ) ^ shell := by
          apply tsum_congr
          intro shell
          rw [pow_succ]
          ring
        _ = (Real.exp (-confidence) * (1 / 2 : ℝ)) *
            (∑' shell : ℕ, (1 / 2 : ℝ) ^ shell) := by rw [tsum_mul_left]
        _ = Real.exp (-confidence) := by rw [tsum_geometric_two]; ring
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ shell,
          finiteIIDRealizedCompactShellDyadicWassersteinTail
            dimension shell law count (depth shell)
              (fun level => selectedShellDyadicGeometricConfidenceThreshold
                dimension count level
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension shell))
                  (selectedShellGeometricConfidence confidence shell))) =
        sampleLaw.real (⋃ shell, tail shell) := by rfl
    _ ≤ (∑' shell, ENNReal.ofReal (budget shell)).toReal := hunion
    _ = ∑' shell, budget shell := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hbudget_nonneg hbudget_summable]
      exact ENNReal.toReal_ofReal (tsum_nonneg hbudget_nonneg)
    _ = Real.exp (-confidence) := htsum

/--
The countable union of measurable selected-shell partition witnesses has the
same geometric confidence budget.  This is the measurable event used when an
adaptive sampling argument needs a literal bad-event predicate.
-/
theorem measureReal_iUnion_biUnion_all_finiteIIDRealizedCompactShellDyadicPartitionTail_le_selectedShellDyadicGeometricBudget
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (depth : ℕ → ℕ) (confidence : ℝ)
    (hdimension : 0 < dimension) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hgate : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      ∀ level, level ∈ Finset.range (depth shell) →
        4 * (2 * ((2 ^ (dimension * (level + 1)) : ℕ) : ℝ) +
          selectedShellGeometricConfidence confidence shell) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell))) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (⋃ shell, ⋃ level ∈ Finset.range (depth shell),
        finiteIIDRealizedCompactShellDyadicPartitionTail
          dimension shell law count (level + 1)
            (selectedShellDyadicGeometricConfidenceThreshold dimension count (level + 1)
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell))
              (selectedShellGeometricConfidence confidence shell))) ≤
      Real.exp (-confidence) := by
  classical
  let sampleLaw := finiteIIDSampleLaw
    (law : Measure (EuclideanSpace ℝ (Fin dimension))) count
  let confidenceAt : ℕ → ℝ := selectedShellGeometricConfidence confidence
  let threshold : ℕ → ℕ → ℝ := fun shell level =>
    selectedShellDyadicGeometricConfidenceThreshold dimension count level
      ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
        (euclideanDyadicCubeShell dimension shell)) (confidenceAt shell)
  let tail : ℕ → Set (Fin count → EuclideanSpace ℝ (Fin dimension)) := fun shell =>
    ⋃ level ∈ Finset.range (depth shell),
      finiteIIDRealizedCompactShellDyadicPartitionTail
        dimension shell law count (level + 1) (threshold shell (level + 1))
  let budget : ℕ → ℝ := fun shell => Real.exp (-(confidenceAt shell))
  letI : IsProbabilityMeasure sampleLaw := by
    dsimp [sampleLaw, finiteIIDSampleLaw]
    infer_instance
  have hconfidenceAt_nonneg : ∀ shell, 0 ≤ confidenceAt shell := by
    intro shell
    dsimp [confidenceAt, selectedShellGeometricConfidence]
    have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact add_nonneg hconfidence (mul_nonneg (by positivity) hlog_nonneg)
  have hbudget_nonneg : ∀ shell, 0 ≤ budget shell := by
    intro shell
    exact (Real.exp_pos _).le
  have hbudget_eq : budget = fun shell : ℕ =>
      Real.exp (-confidence) * (1 / 2 : ℝ) ^ (shell + 1) := by
    funext shell
    dsimp [budget, confidenceAt]
    exact exp_neg_selectedShellGeometricConfidence confidence shell
  have hbudget_summable : Summable budget := by
    rw [hbudget_eq]
    have hshift : (fun shell : ℕ =>
        Real.exp (-confidence) * (1 / 2 : ℝ) ^ (shell + 1)) =
        fun shell : ℕ => (Real.exp (-confidence) * (1 / 2 : ℝ)) *
          (1 / 2 : ℝ) ^ shell := by
      funext shell
      rw [pow_succ]
      ring
    rw [hshift]
    exact summable_geometric_two.mul_left _
  have hsum_ne_top : (∑' shell, ENNReal.ofReal (budget shell)) ≠ ⊤ :=
    hbudget_summable.tsum_ofReal_ne_top
  have hunion := measureReal_iUnion_le_tsum_ofReal_bound sampleLaw tail budget
    hbudget_nonneg (by
      intro shell
      dsimp [sampleLaw, tail, threshold, budget, confidenceAt]
      by_cases hnonzero : law.toFiniteMeasure.restrict
          (euclideanDyadicCubeShell dimension shell) ≠ 0
      · have hmass_ne_zero : (law : Measure (EuclideanSpace ℝ (Fin dimension)))
            (euclideanDyadicCubeShell dimension shell) ≠ 0 := by
          intro hzero
          apply hnonzero
          rw [FiniteMeasure.restrict_eq_zero_iff]
          apply ENNReal.coe_eq_zero.mp
          simpa using hzero
        have hmass_pos : 0 < (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
            (euclideanDyadicCubeShell dimension shell) :=
          ENNReal.toReal_pos hmass_ne_zero (measure_ne_top _ _)
        simpa only using
          measureReal_biUnion_finiteIIDRealizedCompactShellDyadicPartitionTail_le_selectedShellDyadicGeometricBudget
            dimension shell law count (depth shell)
              (selectedShellGeometricConfidence confidence shell) hnonzero hdimension hcount
              (hconfidenceAt_nonneg shell) hmass_pos (hgate shell hnonzero)
      · have hzero : law.toFiniteMeasure.restrict
            (euclideanDyadicCubeShell dimension shell) = 0 := not_ne_iff.mp hnonzero
        rw [measureReal_biUnion_finiteIIDRealizedCompactShellDyadicPartitionTail_eq_zero_of_restrict_eq_zero
          dimension shell law count (depth shell)
            (fun level => selectedShellDyadicGeometricConfidenceThreshold
              dimension count level
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell))
                (selectedShellGeometricConfidence confidence shell)) hzero]
        exact (Real.exp_pos _).le) hsum_ne_top
  have htsum : ∑' shell : ℕ, budget shell = Real.exp (-confidence) := by
      rw [hbudget_eq]
      calc
        ∑' shell : ℕ, Real.exp (-confidence) * (1 / 2 : ℝ) ^ (shell + 1) =
            ∑' shell : ℕ, (Real.exp (-confidence) * (1 / 2 : ℝ)) *
              (1 / 2 : ℝ) ^ shell := by
          apply tsum_congr
          intro shell
          rw [pow_succ]
          ring
        _ = (Real.exp (-confidence) * (1 / 2 : ℝ)) *
            (∑' shell : ℕ, (1 / 2 : ℝ) ^ shell) := by rw [tsum_mul_left]
        _ = Real.exp (-confidence) := by rw [tsum_geometric_two]; ring
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ shell, ⋃ level ∈ Finset.range (depth shell),
          finiteIIDRealizedCompactShellDyadicPartitionTail
            dimension shell law count (level + 1)
              (selectedShellDyadicGeometricConfidenceThreshold dimension count (level + 1)
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell))
                (selectedShellGeometricConfidence confidence shell))) =
        sampleLaw.real (⋃ shell, tail shell) := by rfl
    _ ≤ (∑' shell, ENNReal.ofReal (budget shell)).toReal := hunion
    _ = ∑' shell, budget shell := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hbudget_nonneg hbudget_summable]
      exact ENNReal.toReal_ofReal (tsum_nonneg hbudget_nonneg)
    _ = Real.exp (-confidence) := htsum

/--
The measurable selected-shell partition certificate has the sum of the
displayed mass-allocation and geometric compact-allocation failure budgets.
-/
theorem measureReal_pOneFournierGuillinSelectedShellPartitionCertificate_le
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation : ℝ)
    (depth : ℕ → ℕ) (confidence massBudget : ℝ)
    (hdimension : 0 < dimension) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hmassFailure :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ shell,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
            dimension law count shell
              (pOneFournierGuillinShellToleranceWithEta eta deviation
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell)) shell)) ≤ massBudget)
    (hgate : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      ∀ level, level ∈ Finset.range (depth shell) →
        4 * (2 * ((2 ^ (dimension * (level + 1)) : ℕ) : ℝ) +
          selectedShellGeometricConfidence confidence shell) ≤
          (count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell))) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (pOneFournierGuillinSelectedShellPartitionCertificate
        dimension law count eta deviation depth confidence) ≤
      massBudget + Real.exp (-confidence) := by
  unfold pOneFournierGuillinSelectedShellPartitionCertificate
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        ((⋃ shell,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
            dimension law count shell
              (pOneFournierGuillinShellToleranceWithEta eta deviation
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell)) shell)) ∪
          (⋃ shell, ⋃ level ∈ Finset.range (depth shell),
            finiteIIDRealizedCompactShellDyadicPartitionTail
              dimension shell law count (level + 1)
                (selectedShellDyadicGeometricConfidenceThreshold dimension count (level + 1)
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension shell))
                  (selectedShellGeometricConfidence confidence shell)))) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ shell,
            finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
              dimension law count shell
                (pOneFournierGuillinShellToleranceWithEta eta deviation
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension shell)) shell)) +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ shell, ⋃ level ∈ Finset.range (depth shell),
            finiteIIDRealizedCompactShellDyadicPartitionTail
              dimension shell law count (level + 1)
                (selectedShellDyadicGeometricConfidenceThreshold dimension count (level + 1)
                  ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                    (euclideanDyadicCubeShell dimension shell))
                  (selectedShellGeometricConfidence confidence shell))) :=
      measureReal_union_le _ _
    _ ≤ massBudget + Real.exp (-confidence) := by
      apply add_le_add hmassFailure
      exact
        measureReal_iUnion_biUnion_all_finiteIIDRealizedCompactShellDyadicPartitionTail_le_selectedShellDyadicGeometricBudget
          dimension law count depth confidence hdimension hcount hconfidence hgate

/--
The canonical effective-head depth discharges the selected-shell partition
gate, so a PZ/Fournier--Guillin application need only provide its all-shell
mass allocation in addition to the displayed geometric confidence term.
-/
theorem measureReal_pOneFournierGuillinSelectedShellPartitionCertificateEffectiveHead_le
    (dimension cutoff : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (eta deviation confidence massBudget : ℝ)
    (hdimension : 0 < dimension) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hmassFailure :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ shell,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
            dimension law count shell
              (pOneFournierGuillinShellToleranceWithEta eta deviation
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell)) shell)) ≤ massBudget) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (pOneFournierGuillinSelectedShellPartitionCertificate
        dimension law count eta deviation
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
        confidence) ≤
      massBudget + Real.exp (-confidence) := by
  obtain ⟨_, hgate⟩ := selectedShellGeometricEffectiveHeadDepth_gate
    dimension cutoff count law confidence hdimension hconfidence
  exact measureReal_pOneFournierGuillinSelectedShellPartitionCertificate_le
    dimension law count eta deviation
    (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
    confidence massBudget hdimension hcount hconfidence hmassFailure hgate

/--
The source's small-deviation shell-mass gates instantiate the measurable
effective-head partition certificate directly.  This is the certificate form
of the same all-shell allocation used in the empirical-`W₁` schedule; unlike
the raw transport event, its bad set is available for adaptive measurability
arguments.
-/
theorem exists_pOneFournierGuillin_selectedShellPartitionCertificateEffectiveHead_smallDeviation_squareRate
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta alpha gamma : ℝ} (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence) :
    ∃ gateScale : ℕ, ∀ {deviation scaledDeviation : ℝ},
      scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
      0 < scaledDeviation → scaledDeviation ≤ 1 →
      scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        scaledDeviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
        gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (pOneFournierGuillinSelectedShellPartitionCertificate
          dimension law count eta deviation
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
          confidence) ≤
        pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
          scaledDeviation alpha gamma + Real.exp (-confidence) := by
  obtain ⟨gateScale, hmass⟩ :=
    exists_pOneFournierGuillin_allShellMassTailUnion_smallDeviation_squareRate
      dimension law count hcount heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨gateScale, fun {deviation scaledDeviation} hscaled hscaled_pos hscaled_le_one
    hscaled_gate hbounded_rate hhead_rate htail_floor => ?_⟩
  have hdecay_nonneg : 0 ≤ Real.rpow 2 (-(1 + eta)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hdeviation_pos : 0 < deviation := by
    apply pos_of_mul_pos_left (by simpa [hscaled] using hscaled_pos) hdecay_nonneg
  apply measureReal_pOneFournierGuillinSelectedShellPartitionCertificateEffectiveHead_le
    dimension cutoff law count eta deviation confidence
      (pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
        scaledDeviation alpha gamma) hdimension hcount hconfidence
  simpa [pOneFournierGuillinAllShellMassSquareRateBudget] using
    (hmass hscaled hscaled_pos hscaled_le_one hscaled_gate hbounded_rate hhead_rate htail_floor)

/--
Uniform all-count form of the measurable selected-shell certificate bound.
It has the same source mass gates as the arbitrary-law empirical-`W₁` result,
but exposes the certificate event required by an adaptive trace.
-/
theorem exists_pOneFournierGuillin_uniformSelectedShellPartitionCertificateEffectiveHead_smallDeviation_squareRate_allCounts
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound : ℝ} (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ (confidence : ℝ), 0 ≤ confidence →
      ∀ (count : ℕ) [Nonempty (Fin count)], 0 < count →
      ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        ∀ {deviation scaledDeviation : ℝ},
          scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
          0 < scaledDeviation → scaledDeviation ≤ 1 →
          scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            scaledDeviation ^ 2 /
              (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
          1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
            gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (pOneFournierGuillinSelectedShellPartitionCertificate
              dimension law count eta deviation
              (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
              confidence) ≤
            pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
              scaledDeviation alpha gamma + Real.exp (-confidence) := by
  obtain ⟨gateScale, hmass⟩ :=
    exists_pOneFournierGuillin_uniformAllShellMassTailUnion_smallDeviation_squareRate_allCounts
      dimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun confidence hconfidence count _ hcount law hmoment
      {deviation scaledDeviation} hscaled hscaled_pos hscaled_le_one hscaled_gate
      hbounded_rate hhead_rate htail_floor => ?_⟩
  have hdecay_nonneg : 0 ≤ Real.rpow 2 (-(1 + eta)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hdeviation_pos : 0 < deviation := by
    apply pos_of_mul_pos_left (by simpa [hscaled] using hscaled_pos) hdecay_nonneg
  apply measureReal_pOneFournierGuillinSelectedShellPartitionCertificateEffectiveHead_le
    dimension cutoff law count eta deviation confidence
      (pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
        scaledDeviation alpha gamma) hdimension hcount hconfidence
  simpa [pOneFournierGuillinAllShellMassSquareRateBudget] using
    (hmass count hcount law hmoment hscaled hscaled_pos hscaled_le_one hscaled_gate
      hbounded_rate hhead_rate htail_floor)

/--
The explicit effective-count head depth automatically discharges the entire
selected-shell compact confidence gate.  Thus any compatible shell-mass
failure allocation yields a global empirical-W₁ concentration bound with no
remaining compact-event certificate.
-/
theorem measureReal_finiteIID_empiricalWassersteinOne_gt_pOneEffectiveHeadBudget_le
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta deviation alpha gamma : ℝ} (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (confidence massBudget : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (hmassFailure :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ shell,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
            dimension law count shell
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell)) shell)) ≤ massBudget) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      {sample |
        ENNReal.ofReal (Real.sqrt dimension * deviation) +
          ENNReal.ofReal
            ((2 * Real.sqrt dimension) *
              ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                (16 : ℝ) ^ cutoff)) +
          selectedShellGeometricCompactHeadBudget dimension cutoff count law
            (selectedShellGeometricEffectiveHeadDepth
              dimension cutoff count law confidence) confidence <
          ProbabilityCoupling.wassersteinOne law
            (empiricalSampleProbabilityMeasure sample)} ≤
      massBudget + Real.exp (-confidence) := by
  obtain ⟨hzeroDepth, hgate⟩ :=
    selectedShellGeometricEffectiveHeadDepth_gate
      dimension cutoff count law confidence hdimension hconfidence
  apply measureReal_finiteIID_empiricalWassersteinOne_gt_pOneSourceHeadBudget_le
    dimension cutoff law heta_pos hdeviation_nonneg halpha hgamma hmoment
    (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
    confidence massBudget hzeroDepth hmassFailure
  exact measureReal_iUnion_all_finiteIIDRealizedCompactShellDyadicWassersteinTail_le_selectedShellDyadicGeometricBudget
    dimension law count
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
      confidence hdimension hcount hconfidence hgate

/--
A verified deterministic upper schedule for the finite compact head may replace
the raw head in the all-shell empirical-W₁ bound.  This monotonic bridge keeps
the probability argument independent of the dimension-specific arithmetic
used to construct that schedule.
-/
theorem measureReal_finiteIID_empiricalWassersteinOne_gt_pOneScheduledHeadBudget_le
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta deviation alpha gamma : ℝ} (heta_pos : 0 < eta) (hdeviation_nonneg : 0 ≤ deviation)
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (confidence massBudget : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (headBudget : ℝ≥0∞)
    (hheadBudget : selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      headBudget)
    (hmassFailure :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (⋃ shell,
          finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
            dimension law count shell
            (pOneFournierGuillinShellToleranceWithEta eta deviation
              ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                (euclideanDyadicCubeShell dimension shell)) shell)) ≤ massBudget) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      {sample |
        ENNReal.ofReal (Real.sqrt dimension * deviation) +
          ENNReal.ofReal
            ((2 * Real.sqrt dimension) *
              ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                (16 : ℝ) ^ cutoff)) +
          headBudget <
          ProbabilityCoupling.wassersteinOne law
            (empiricalSampleProbabilityMeasure sample)} ≤
      massBudget + Real.exp (-confidence) := by
  letI : IsProbabilityMeasure
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count) := by
    dsimp [finiteIIDSampleLaw]
    infer_instance
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        {sample |
          ENNReal.ofReal (Real.sqrt dimension * deviation) +
            ENNReal.ofReal
              ((2 * Real.sqrt dimension) *
                ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                  (16 : ℝ) ^ cutoff)) +
            headBudget <
            ProbabilityCoupling.wassersteinOne law
              (empiricalSampleProbabilityMeasure sample)} ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          {sample |
            ENNReal.ofReal (Real.sqrt dimension * deviation) +
              ENNReal.ofReal
                ((2 * Real.sqrt dimension) *
                  ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                    (16 : ℝ) ^ cutoff)) +
              selectedShellGeometricCompactHeadBudget dimension cutoff count law
                (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
                  confidence <
              ProbabilityCoupling.wassersteinOne law
                (empiricalSampleProbabilityMeasure sample)} := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro sample hsample
          exact lt_of_le_of_lt
            (add_le_add_right hheadBudget
              (ENNReal.ofReal (Real.sqrt dimension * deviation) +
                ENNReal.ofReal
                  ((2 * Real.sqrt dimension) *
                    ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                      (16 : ℝ) ^ cutoff)))) hsample
    _ ≤ massBudget + Real.exp (-confidence) :=
      measureReal_finiteIID_empiricalWassersteinOne_gt_pOneEffectiveHeadBudget_le
        dimension cutoff hdimension law heta_pos hdeviation_nonneg halpha hgamma hmoment
        confidence massBudget hcount hconfidence hmassFailure

/--
The source-shaped all-shell mass construction and any verified finite compact
head schedule compose into one empirical-W₁ concentration bound.  No
dimension-rate inversion is hidden here: the head schedule and every
small-deviation gate remain explicit.
-/
theorem exists_pOneFournierGuillin_empiricalWassersteinOne_scheduledHead_smallDeviation_squareRate
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    {eta alpha gamma : ℝ} (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence)
    (headBudget : ℝ≥0∞)
    (hheadBudget : selectedShellGeometricCompactHeadBudget dimension cutoff count law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence) confidence ≤
      headBudget) :
    ∃ gateScale : ℕ, ∀ {deviation scaledDeviation : ℝ},
      scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
      0 < scaledDeviation → scaledDeviation ≤ 1 →
      scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        scaledDeviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
        Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
      1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
        gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        {sample |
          ENNReal.ofReal (Real.sqrt dimension * deviation) +
            ENNReal.ofReal
              ((2 * Real.sqrt dimension) *
                ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                  (16 : ℝ) ^ cutoff)) +
            headBudget <
            ProbabilityCoupling.wassersteinOne law
              (empiricalSampleProbabilityMeasure sample)} ≤
        pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
          scaledDeviation alpha gamma + Real.exp (-confidence) := by
  obtain ⟨gateScale, hmass⟩ :=
    exists_pOneFournierGuillin_allShellMassTailUnion_smallDeviation_squareRate
      dimension law count hcount heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap hmoment
  refine ⟨gateScale, fun {deviation scaledDeviation} hscaled hscaled_pos hscaled_le_one
    hscaled_gate hbounded_rate hhead_rate htail_floor => ?_⟩
  have hdecay_pos : 0 < Real.rpow 2 (-(1 + eta)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hscaled_product_pos := hscaled_pos
  rw [hscaled] at hscaled_product_pos
  have hdeviation_pos : 0 < deviation :=
    pos_of_mul_pos_left hscaled_product_pos hdecay_pos.le
  have halpha : 1 ≤ alpha := by linarith
  apply measureReal_finiteIID_empiricalWassersteinOne_gt_pOneScheduledHeadBudget_le
    dimension cutoff hdimension law heta_pos hdeviation_pos.le halpha hgamma_pos hmoment
    confidence
      (pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
        scaledDeviation alpha gamma)
      hcount hconfidence headBudget hheadBudget
  simpa [pOneFournierGuillinAllShellMassSquareRateBudget] using
    (hmass hscaled hscaled_pos hscaled_le_one hscaled_gate hbounded_rate hhead_rate htail_floor)

/--
The source-shaped empirical-`W₁` estimate has one small-deviation gate for
every law in a bounded-exponential-moment class.  The compact-head budget is
left as an explicit input, allowing the existing dimension-specific uniform
head schedules to be selected by downstream applications.
-/
theorem exists_pOneFournierGuillin_uniformEmpiricalWassersteinOne_scheduledHead_smallDeviation_squareRate
    {count : ℕ} [Nonempty (Fin count)]
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound : ℝ} (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (confidence : ℝ) (hcount : 0 < count) (hconfidence : 0 ≤ confidence) :
    ∃ gateScale : ℕ, ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      ∀ (headBudget : ℝ≥0∞),
        selectedShellGeometricCompactHeadBudget dimension cutoff count law
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
          confidence ≤ headBudget →
      ∀ {deviation scaledDeviation : ℝ},
        scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
        0 < scaledDeviation → scaledDeviation ≤ 1 →
        scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
        1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
          gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          {sample |
            ENNReal.ofReal (Real.sqrt dimension * deviation) +
              ENNReal.ofReal
                ((2 * Real.sqrt dimension) *
                  ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                    (16 : ℝ) ^ cutoff)) +
              headBudget <
              ProbabilityCoupling.wassersteinOne law
                (empiricalSampleProbabilityMeasure sample)} ≤
          pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
            scaledDeviation alpha gamma + Real.exp (-confidence) := by
  obtain ⟨gateScale, hmass⟩ :=
    exists_pOneFournierGuillin_uniformAllShellMassTailUnion_smallDeviation_squareRate
      dimension count hcount heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun law hmoment headBudget hheadBudget {deviation scaledDeviation}
      hscaled hscaled_pos hscaled_le_one hscaled_gate hbounded_rate hhead_rate htail_floor => ?_⟩
  have hdecay_pos : 0 < Real.rpow 2 (-(1 + eta)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hscaled_product_pos := hscaled_pos
  rw [hscaled] at hscaled_product_pos
  have hdeviation_pos : 0 < deviation :=
    pos_of_mul_pos_left hscaled_product_pos hdecay_pos.le
  have halpha : 1 ≤ alpha := by linarith
  apply measureReal_finiteIID_empiricalWassersteinOne_gt_pOneScheduledHeadBudget_le
    dimension cutoff hdimension law heta_pos hdeviation_pos.le halpha hgamma_pos
      hmoment.hasExponentialRadialMoment confidence
      (pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
        scaledDeviation alpha gamma)
      hcount hconfidence headBudget hheadBudget
  simpa [pOneFournierGuillinAllShellMassSquareRateBudget] using
    (hmass law hmoment hscaled hscaled_pos hscaled_le_one hscaled_gate hbounded_rate hhead_rate
      htail_floor)

/-- The bounded-moment empirical-`W₁` estimate with a single deterministic
small-deviation gate for every positive sample count.  The compact-head
budget remains explicit so downstream round schedules may use the existing
dimension-specific head selectors. -/
theorem exists_pOneFournierGuillin_uniformEmpiricalWassersteinOne_scheduledHead_smallDeviation_squareRate_allCounts
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound : ℝ} (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∃ gateScale : ℕ, ∀ (confidence : ℝ), 0 ≤ confidence →
      ∀ (count : ℕ) [Nonempty (Fin count)], 0 < count →
      ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        ∀ (headBudget : ℝ≥0∞),
          selectedShellGeometricCompactHeadBudget dimension cutoff count law
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
            confidence ≤ headBudget →
        ∀ {deviation scaledDeviation : ℝ},
          scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
          0 < scaledDeviation → scaledDeviation ≤ 1 →
          scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            scaledDeviation ^ 2 / (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
          1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
            gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            {sample |
              ENNReal.ofReal (Real.sqrt dimension * deviation) +
                ENNReal.ofReal
                  ((2 * Real.sqrt dimension) *
                    ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                      (16 : ℝ) ^ cutoff)) +
                headBudget <
                ProbabilityCoupling.wassersteinOne law
                  (empiricalSampleProbabilityMeasure sample)} ≤
            pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
              scaledDeviation alpha gamma + Real.exp (-confidence) := by
  obtain ⟨gateScale, hmass⟩ :=
    exists_pOneFournierGuillin_uniformAllShellMassTailUnion_smallDeviation_squareRate_allCounts
      dimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun confidence hconfidence count _ hcount law hmoment headBudget hheadBudget {deviation scaledDeviation}
      hscaled hscaled_pos hscaled_le_one hscaled_gate hbounded_rate hhead_rate htail_floor => ?_⟩
  have hdecay_pos : 0 < Real.rpow 2 (-(1 + eta)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hscaled_product_pos := hscaled_pos
  rw [hscaled] at hscaled_product_pos
  have hdeviation_pos : 0 < deviation :=
    pos_of_mul_pos_left hscaled_product_pos hdecay_pos.le
  have halpha : 1 ≤ alpha := by linarith
  apply measureReal_finiteIID_empiricalWassersteinOne_gt_pOneScheduledHeadBudget_le
    dimension cutoff hdimension law heta_pos hdeviation_pos.le halpha hgamma_pos
      hmoment.hasExponentialRadialMoment confidence
      (pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
        scaledDeviation alpha gamma)
      hcount hconfidence headBudget hheadBudget
  simpa [pOneFournierGuillinAllShellMassSquareRateBudget] using
    (hmass count hcount law hmoment hscaled hscaled_pos hscaled_le_one hscaled_gate hbounded_rate
      hhead_rate htail_floor)

/-- Corrected all-dimensional uniform empirical-`W₁` schedule construction.
The supplied tail envelope is explicit, the small-deviation gate is chosen
before the confidence and batch schedules, and the three compact-head regimes
are selected by the ambient dimension.  This is a concentration endpoint; a
caller still supplies the measurable adaptive sampling kernel when lifting it
to an all-round trace. -/
theorem exists_pOneFournierGuillin_uniformEmpiricalWassersteinOneCountSchedule_byDimension
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound deviation scaledDeviation tailBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hscaled : scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)))
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (htailBound_pos : 0 < tailBound)
    (htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (failureBudget headTolerance : ℕ → ℝ)
    (hfailureBudget : ∀ round, 0 < failureBudget round)
    (hheadTolerance : ∀ round, 0 < headTolerance round) :
    ∃ gateScale : ℕ,
      scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      ∃ confidence : ℕ → ℝ, ∃ countSchedule : ℕ → ℕ,
        ∃ hcountPositive : ∀ round, 0 < countSchedule round,
        (∀ round, 0 ≤ confidence round) ∧
        (∀ round, Real.exp (-(confidence round)) < failureBudget round / 2) ∧
        (∀ round,
          selectedShellGeometricHeadSchedule_byDimension dimension cutoff (countSchedule round)
            (confidence round) ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound) <
              ENNReal.ofReal (headTolerance round)) ∧
        ∀ round (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension))),
          HasBoundedExponentialRadialMoment law alpha gamma momentBound →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
            (countSchedule round)).real
            {sample |
              ENNReal.ofReal (Real.sqrt dimension * deviation) +
                ENNReal.ofReal
                  ((2 * Real.sqrt dimension) *
                    ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                      (16 : ℝ) ^ cutoff)) +
                selectedShellGeometricHeadSchedule_byDimension dimension cutoff
                  (countSchedule round) (confidence round)
                    ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound) <
                ProbabilityCoupling.wassersteinOne law
                  (empiricalSampleProbabilityMeasureOfPos (hcountPositive round) sample)} ≤
            failureBudget round := by
  obtain ⟨gateScale, hconcentration⟩ :=
    exists_pOneFournierGuillin_uniformEmpiricalWassersteinOne_scheduledHead_smallDeviation_squareRate_allCounts
      dimension cutoff hdimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun hscaled_gate => ?_⟩
  obtain ⟨confidence, hconfidence, hconfidenceBudget⟩ :=
    AppliedModelingLib.Math.exists_nonneg_exp_neg_schedule_lt_of_pos
      (fun round => failureBudget round / 2)
      (fun round => half_pos (hfailureBudget round))
  have hdeviation_pos : 0 < deviation := by
    have hdecay_pos : 0 < Real.rpow 2 (-(1 + eta)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hscaled_product_pos := hscaled_pos
    rw [hscaled] at hscaled_product_pos
    exact pos_of_mul_pos_left hscaled_product_pos hdecay_pos.le
  obtain ⟨countSchedule, hcountSchedule⟩ :=
    exists_pOneFournierGuillinUniformCountSchedule_of_pos
      heta_pos hdeviation_pos
      hscaled_pos hgamma_pos htailBound_pos halpha_gap
      (fun round => failureBudget round / 2) headTolerance
      (fun round => half_pos (hfailureBudget round)) hheadTolerance
      (fun round count =>
        selectedShellGeometricHeadSchedule_byDimension dimension cutoff count
          (confidence round) ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound))
      (fun round =>
        tendsto_selectedShellGeometricHeadSchedule_byDimension_nhds_zero
          dimension cutoff hdimension (confidence round)
          ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound))
  refine ⟨confidence, countSchedule, fun round => (hcountSchedule round).1,
    hconfidence, hconfidenceBudget, ?_, ?_⟩
  · intro round
    exact (hcountSchedule round).2.2.1
  · intro round law hmoment
    obtain ⟨hcount_pos, hmassBudget, hheadBudget, hboundedRate, hheadRate, htailRate⟩ :=
      hcountSchedule round
    letI : Nonempty (Fin (countSchedule round)) := Fin.pos_iff_nonempty.mp hcount_pos
    have halpha : 1 ≤ alpha := by linarith
    have htailActual : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound :=
      htailEnvelope law hmoment
    have htailActual_pos : 0 < fifthOrderExponentialRadialTailConstant law alpha gamma :=
      fifthOrderExponentialRadialTailConstant_pos law hgamma_pos hmoment.hasExponentialRadialMoment
    have hnumerator_nonneg : 0 ≤ (countSchedule round : ℝ) *
        pOneFournierGuillinShellCoefficient eta ^ 2 * scaledDeviation ^ 2 := by
      positivity
    have hboundedRateActual :
        1 ≤ (countSchedule round : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 /
            (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) := by
      apply hboundedRate.trans
      apply div_le_div_of_nonneg_left hnumerator_nonneg
      · positivity
      · exact mul_le_mul_of_nonneg_left htailActual (by norm_num)
    have hheadActual :=
      selectedShellGeometricCompactHeadBudget_le_headSchedule_byDimension_of_boundedMoment
        dimension cutoff (countSchedule round) hdimension law hcount_pos
        (hconfidence round) halpha hgamma_pos hmoment
    have hprob := hconcentration (confidence round) (hconfidence round)
      (countSchedule round) hcount_pos law hmoment
      (selectedShellGeometricHeadSchedule_byDimension dimension cutoff (countSchedule round)
        (confidence round) ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound)) hheadActual
      hscaled hscaled_pos hscaled_le_one hscaled_gate hboundedRateActual hheadRate htailRate
    have hmassActual :=
      pOneFournierGuillinAllShellMassSquareRateBudget_le_uniform_of_tail_le
        law (countSchedule round) eta deviation scaledDeviation alpha gamma tailBound
        hgamma_pos hmoment.hasExponentialRadialMoment htailBound_pos htailActual
    have hprob' :
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
          (countSchedule round)).real
          {sample |
            ENNReal.ofReal (Real.sqrt dimension * deviation) +
              ENNReal.ofReal
                ((2 * Real.sqrt dimension) *
                  ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                    (16 : ℝ) ^ cutoff)) +
              selectedShellGeometricHeadSchedule_byDimension dimension cutoff
                (countSchedule round) (confidence round)
                  ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound) <
              ProbabilityCoupling.wassersteinOne law
                (empiricalSampleProbabilityMeasureOfPos (hcountSchedule round).1 sample)} ≤
          pOneFournierGuillinAllShellMassSquareRateBudget law (countSchedule round)
            eta deviation scaledDeviation alpha gamma + Real.exp (-(confidence round)) := by
      simpa [empiricalSampleProbabilityMeasureOfPos] using hprob
    exact (calc
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
          (countSchedule round)).real
          {sample |
            ENNReal.ofReal (Real.sqrt dimension * deviation) +
              ENNReal.ofReal
                ((2 * Real.sqrt dimension) *
                  ((32 / 15 : ℝ) * fifthOrderExponentialRadialTailConstant law alpha gamma /
                    (16 : ℝ) ^ cutoff)) +
              selectedShellGeometricHeadSchedule_byDimension dimension cutoff
                (countSchedule round) (confidence round)
                  ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound) <
              ProbabilityCoupling.wassersteinOne law
                (empiricalSampleProbabilityMeasureOfPos (hcountSchedule round).1 sample)} ≤
          pOneFournierGuillinAllShellMassSquareRateBudget law (countSchedule round)
            eta deviation scaledDeviation alpha gamma + Real.exp (-(confidence round)) := hprob'
      _ ≤ pOneFournierGuillinUniformAllShellMassSquareRateBudget (countSchedule round)
            eta deviation scaledDeviation gamma tailBound + Real.exp (-(confidence round)) :=
          by simpa [add_comm] using add_le_add_left hmassActual (Real.exp (-(confidence round)))
      _ < failureBudget round / 2 + failureBudget round / 2 :=
          add_lt_add hmassBudget (hconfidenceBudget round)
      _ = failureBudget round := by ring).le

/--
The same uniform count construction can be stated directly for the measurable
selected-shell partition certificate.  It preserves the explicit head
schedule needed by the deterministic W₁ bridge while making the per-round
certificate probability available to an adaptive Ionescu--Tulcea argument.
-/
theorem exists_pOneFournierGuillin_uniformSelectedShellPartitionCertificateCountSchedule_byDimension
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound deviation scaledDeviation tailBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hscaled : scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)))
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (htailBound_pos : 0 < tailBound)
    (htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (failureBudget headTolerance : ℕ → ℝ)
    (hfailureBudget : ∀ round, 0 < failureBudget round)
    (hheadTolerance : ∀ round, 0 < headTolerance round) :
    ∃ gateScale : ℕ,
      scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      ∃ confidence : ℕ → ℝ, ∃ countSchedule : ℕ → ℕ,
        ∃ hcountPositive : ∀ round, 0 < countSchedule round,
        (∀ round, 0 ≤ confidence round) ∧
        (∀ round, Real.exp (-(confidence round)) < failureBudget round / 2) ∧
        (∀ round,
          selectedShellGeometricHeadSchedule_byDimension dimension cutoff (countSchedule round)
            (confidence round) ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound) <
              ENNReal.ofReal (headTolerance round)) ∧
        ∀ round (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension))),
          HasBoundedExponentialRadialMoment law alpha gamma momentBound →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
            (countSchedule round)).real
            (pOneFournierGuillinSelectedShellPartitionCertificate
              dimension law (countSchedule round) eta deviation
              (selectedShellGeometricEffectiveHeadDepth dimension cutoff
                (countSchedule round) law (confidence round))
              (confidence round)) ≤ failureBudget round := by
  obtain ⟨gateScale, hconcentration⟩ :=
    exists_pOneFournierGuillin_uniformSelectedShellPartitionCertificateEffectiveHead_smallDeviation_squareRate_allCounts
      dimension cutoff hdimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun hscaled_gate => ?_⟩
  obtain ⟨confidence, hconfidence, hconfidenceBudget⟩ :=
    AppliedModelingLib.Math.exists_nonneg_exp_neg_schedule_lt_of_pos
      (fun round => failureBudget round / 2)
      (fun round => half_pos (hfailureBudget round))
  have hdeviation_pos : 0 < deviation := by
    have hdecay_pos : 0 < Real.rpow 2 (-(1 + eta)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hscaled_product_pos := hscaled_pos
    rw [hscaled] at hscaled_product_pos
    exact pos_of_mul_pos_left hscaled_product_pos hdecay_pos.le
  obtain ⟨countSchedule, hcountSchedule⟩ :=
    exists_pOneFournierGuillinUniformCountSchedule_of_pos
      heta_pos hdeviation_pos hscaled_pos hgamma_pos htailBound_pos halpha_gap
      (fun round => failureBudget round / 2) headTolerance
      (fun round => half_pos (hfailureBudget round)) hheadTolerance
      (fun round count =>
        selectedShellGeometricHeadSchedule_byDimension dimension cutoff count
          (confidence round) ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound))
      (fun round =>
        tendsto_selectedShellGeometricHeadSchedule_byDimension_nhds_zero
          dimension cutoff hdimension (confidence round)
          ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound))
  refine ⟨confidence, countSchedule, fun round => (hcountSchedule round).1,
    hconfidence, hconfidenceBudget, ?_, ?_⟩
  · intro round
    exact (hcountSchedule round).2.2.1
  · intro round law hmoment
    obtain ⟨hcount_pos, hmassBudget, hheadBudget, hboundedRate, hheadRate, htailRate⟩ :=
      hcountSchedule round
    letI : Nonempty (Fin (countSchedule round)) := Fin.pos_iff_nonempty.mp hcount_pos
    have htailActual : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound :=
      htailEnvelope law hmoment
    have htailActual_pos : 0 < fifthOrderExponentialRadialTailConstant law alpha gamma :=
      fifthOrderExponentialRadialTailConstant_pos law hgamma_pos hmoment.hasExponentialRadialMoment
    have hnumerator_nonneg : 0 ≤ (countSchedule round : ℝ) *
        pOneFournierGuillinShellCoefficient eta ^ 2 * scaledDeviation ^ 2 := by
      positivity
    have hboundedRateActual :
        1 ≤ (countSchedule round : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 /
            (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) := by
      apply hboundedRate.trans
      apply div_le_div_of_nonneg_left hnumerator_nonneg
      · positivity
      · exact mul_le_mul_of_nonneg_left htailActual (by norm_num)
    have hcertificate := hconcentration (confidence round) (hconfidence round)
      (countSchedule round) hcount_pos law hmoment
      hscaled hscaled_pos hscaled_le_one hscaled_gate hboundedRateActual hheadRate htailRate
    have hmassActual :=
      pOneFournierGuillinAllShellMassSquareRateBudget_le_uniform_of_tail_le
        law (countSchedule round) eta deviation scaledDeviation alpha gamma tailBound
        hgamma_pos hmoment.hasExponentialRadialMoment htailBound_pos htailActual
    exact (calc
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
          (countSchedule round)).real
          (pOneFournierGuillinSelectedShellPartitionCertificate
            dimension law (countSchedule round) eta deviation
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff
              (countSchedule round) law (confidence round))
            (confidence round)) ≤
          pOneFournierGuillinAllShellMassSquareRateBudget law (countSchedule round)
            eta deviation scaledDeviation alpha gamma + Real.exp (-(confidence round)) :=
        hcertificate
      _ ≤ pOneFournierGuillinUniformAllShellMassSquareRateBudget (countSchedule round)
            eta deviation scaledDeviation gamma tailBound + Real.exp (-(confidence round)) :=
          by simpa [add_comm] using add_le_add_left hmassActual (Real.exp (-(confidence round)))
      _ < failureBudget round / 2 + failureBudget round / 2 :=
          add_lt_add hmassBudget (hconfidenceBudget round)
      _ = failureBudget round := by ring).le

/-- The measurable selected-shell schedule needs no caller-supplied radial-tail
envelope when all deployed laws share one bounded exponential radial moment.
The envelope is constructed once from that moment bound and is independent of
the law subsequently selected by an adaptive history. -/
theorem exists_pOneFournierGuillin_uniformSelectedShellPartitionCertificateCountSchedule_byDimension_of_boundedExponentialRadialMoment
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound deviation scaledDeviation : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hscaled : scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)))
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (failureBudget headTolerance : ℕ → ℝ)
    (hfailureBudget : ∀ round, 0 < failureBudget round)
    (hheadTolerance : ∀ round, 0 < headTolerance round) :
    ∃ gateScale : ℕ,
      scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      ∃ confidence : ℕ → ℝ, ∃ countSchedule : ℕ → ℕ,
        ∃ hcountPositive : ∀ round, 0 < countSchedule round,
        (∀ round, 0 ≤ confidence round) ∧
        (∀ round, Real.exp (-(confidence round)) < failureBudget round / 2) ∧
        (∀ round,
          selectedShellGeometricHeadSchedule_byDimension dimension cutoff (countSchedule round)
            (confidence round) ((Nat.factorial 5 : ℝ) * gamma⁻¹ ^ 5 * momentBound) <
              ENNReal.ofReal (headTolerance round)) ∧
        ∀ round (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension))),
          HasBoundedExponentialRadialMoment law alpha gamma momentBound →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
            (countSchedule round)).real
            (pOneFournierGuillinSelectedShellPartitionCertificate
              dimension law (countSchedule round) eta deviation
              (selectedShellGeometricEffectiveHeadDepth dimension cutoff
                (countSchedule round) law (confidence round))
              (confidence round)) ≤ failureBudget round := by
  obtain ⟨tailBound, htailBound_pos, htailEnvelope⟩ :=
    exists_positive_fifthOrderExponentialRadialTailEnvelope_of_boundedExponentialRadialMoment
      (E := EuclideanSpace ℝ (Fin dimension)) hgamma_pos
  exact exists_pOneFournierGuillin_uniformSelectedShellPartitionCertificateCountSchedule_byDimension
    dimension cutoff hdimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
    hscaled hscaled_pos hscaled_le_one htailBound_pos htailEnvelope failureBudget headTolerance
    hfailureBudget hheadTolerance

/--
The literal combined bad event for a finite-IID source-shell schedule: either
one totalized relative shell-mass error (`Z_N`) or one selected compact W₁
error (`V_N`) occurs.
-/
def finiteIIDEuclideanDyadicCubeShellConcentrationFailure
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (z : ℕ → ℝ) (depth : ℕ → ℕ)
    (threshold : ℕ → ℕ → ℝ) : Set (Fin count → EuclideanSpace ℝ (Fin dimension)) :=
  (⋃ shell, finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
    dimension law count shell (z shell)) ∪
  (⋃ shell, finiteIIDRealizedCompactShellDyadicWassersteinTail
    dimension shell law count (depth shell) (threshold shell))

/--
The countable-probability composition for a source-shell schedule.  The
quantitative source theorem is reduced to its two explicitly displayed
summable budget obligations; no rate inversion is hidden in the union bound.
-/
theorem measureReal_finiteIIDEuclideanDyadicCubeShellConcentrationFailure_le_tsum_ofReal_budgets
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (count : ℕ) (hcount : 0 < count)
    (z : ℕ → ℝ) (hz_nonneg : ∀ shell, 0 ≤ z shell)
    (hz_le_two : ∀ shell, z shell ≤ 2)
    (depth : ℕ → ℕ) (threshold : ℕ → ℕ → ℝ)
    (hthreshold : ∀ shell level, 0 ≤ threshold shell level)
    (massBudget compactBudget : ℕ → ℝ)
    (hmassBudget_nonneg : ∀ shell, 0 ≤ massBudget shell)
    (hcompactBudget_nonneg : ∀ shell, 0 ≤ compactBudget shell)
    (hmassBudget : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      2 * Real.exp (-((count : ℝ) *
        (law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) * (z shell ^ 2 / 4))) ≤
        massBudget shell)
    (hcompactBudget : ∀ shell, law.toFiniteMeasure.restrict
      (euclideanDyadicCubeShell dimension shell) ≠ 0 →
      (∑ level ∈ Finset.range (depth shell),
        (2 ^ (2 ^ (dimension * (level + 1))) : ℕ) *
          Real.exp (-((count : ℝ) *
            ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
              (euclideanDyadicCubeShell dimension shell)) *
            (1 - Real.exp (-(threshold shell (level + 1) ^ 2 / 2))))) ≤
          compactBudget shell))
    (hmassSum : (∑' shell, ENNReal.ofReal (massBudget shell)) ≠ ⊤)
    (hcompactSum : (∑' shell, ENNReal.ofReal (compactBudget shell)) ≠ ⊤) :
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (finiteIIDEuclideanDyadicCubeShellConcentrationFailure
        dimension law count z depth threshold) ≤
      (∑' shell, ENNReal.ofReal (massBudget shell)).toReal +
        (∑' shell, ENNReal.ofReal (compactBudget shell)).toReal := by
  dsimp [finiteIIDEuclideanDyadicCubeShellConcentrationFailure]
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        ((⋃ shell, finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
          dimension law count shell (z shell)) ∪
        (⋃ shell, finiteIIDRealizedCompactShellDyadicWassersteinTail
          dimension shell law count (depth shell) (threshold shell))) ≤
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ shell, finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized
            dimension law count shell (z shell)) +
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ shell, finiteIIDRealizedCompactShellDyadicWassersteinTail
            dimension shell law count (depth shell) (threshold shell)) :=
      measureReal_union_le _ _
    _ ≤ (∑' shell, ENNReal.ofReal (massBudget shell)).toReal +
        (∑' shell, ENNReal.ofReal (compactBudget shell)).toReal := by
      gcongr
      · exact
          measureReal_iUnion_all_finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized_le_tsum_ofReal_bound
            dimension law count hcount z hz_nonneg hz_le_two massBudget hmassBudget_nonneg
            hmassBudget hmassSum
      · exact measureReal_iUnion_all_finiteIIDRealizedCompactShellDyadicWassersteinTail_le_tsum_ofReal_mgf_bound
          dimension law count depth threshold hthreshold compactBudget hcompactBudget_nonneg
          hcompactBudget hcompactSum

/--
Outside the combined literal failure event, the global empirical W₁ law is
bounded by the mass and selected compact budgets that appear in the source
shell decomposition.
-/
theorem wassersteinOne_euclideanDyadicCubeShells_le_of_not_concentrationFailure
    {count : ℕ} [Nonempty (Fin count)]
    (dimension : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (sample : Fin count → EuclideanSpace ℝ (Fin dimension))
    (z : ℕ → ℝ) (depth : ℕ → ℕ) (threshold : ℕ → ℕ → ℝ)
    (hgood : ¬ finiteIIDEuclideanDyadicCubeShellConcentrationFailure
      dimension law count z depth threshold sample) :
    ProbabilityCoupling.wassersteinOne law (empiricalSampleProbabilityMeasure sample) ≤
      (∑' shell,
        ENNReal.ofReal ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
          (euclideanDyadicCubeShell dimension shell) * z shell) *
          ENNReal.ofReal (Real.sqrt dimension * euclideanDyadicCubeRadius shell)) +
      ∑ shell ∈ empiricalEuclideanDyadicCubeShellSupport dimension sample,
        min (euclideanDyadicCubeShellMass dimension law shell)
          (euclideanDyadicCubeShellMass dimension
            (empiricalSampleProbabilityMeasure sample) shell) *
          finiteIIDCompactShellDyadicWassersteinBudget dimension depth threshold shell := by
  apply wassersteinOne_euclideanDyadicCubeShells_le_relativeMassAndSelectedCompactBudgets
    dimension law sample z depth threshold
  · intro shell hmass
    apply hgood
    left
    exact Set.mem_iUnion.mpr ⟨shell, hmass⟩
  · intro shell hcompact
    apply hgood
    right
    exact Set.mem_iUnion.mpr ⟨shell, hcompact⟩

/-- The fully explicit all-dimensional batch-count schedule for a per-round
failure allocation.  The confidence selector reserves one half of the budget
for the exponential source-confidence term; the joint count selector handles
the compact head, all-shell mass, and source square-rate gates. -/
noncomputable def pOneFournierGuillinAllDimensionalAllShellConcreteCountSchedule
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation : ℝ)
    (failureBudget radiusSchedule : ℕ → ℝ) : ℕ → ℕ := fun round =>
  pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
    tailBound deviation scaledDeviation
    (Math.expConfidenceForHalfBudget (failureBudget round))
    (radiusSchedule round) (failureBudget round / 2)

/-- At every round, a positive target radius and common fifth-order tail
envelope make the all-dimensional concrete schedule bound the actual adaptive
compact head. -/
theorem selectedShellGeometricCompactHeadBudget_le_of_allDimensionalConcreteCountSchedule
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    (eta alpha gamma tailBound deviation scaledDeviation : ℝ)
    (failureBudget radiusSchedule : ℕ → ℝ) (round : ℕ)
    (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)))
    (hconfidence : 0 ≤ Math.expConfidenceForHalfBudget (failureBudget round))
    (halpha : 1 ≤ alpha) (hgamma : 0 < gamma)
    (hmoment : HasExponentialRadialMoment law alpha gamma)
    (htail : fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (hradius : 0 < radiusSchedule round) :
    selectedShellGeometricCompactHeadBudget dimension cutoff
      (pOneFournierGuillinAllDimensionalAllShellConcreteCountSchedule dimension cutoff eta alpha
        gamma tailBound deviation scaledDeviation failureBudget radiusSchedule round)
      law
      (selectedShellGeometricEffectiveHeadDepth dimension cutoff
        (pOneFournierGuillinAllDimensionalAllShellConcreteCountSchedule dimension cutoff eta alpha
          gamma tailBound deviation scaledDeviation failureBudget radiusSchedule round)
        law (Math.expConfidenceForHalfBudget (failureBudget round)))
      (Math.expConfidenceForHalfBudget (failureBudget round)) ≤
        ENNReal.ofReal (radiusSchedule round) := by
  simpa [pOneFournierGuillinAllDimensionalAllShellConcreteCountSchedule] using
    (selectedShellGeometricCompactHeadBudget_le_of_allDimensionalAllShellCount
      dimension cutoff hdimension law hconfidence halpha hgamma hmoment htail hradius
      (eta := eta) (deviation := deviation) (scaledDeviation := scaledDeviation)
      (tolerance := failureBudget round / 2))

/-- Corrected selected-shell certificates in every positive dimension with a
completely explicit confidence and count schedule.  The count schedule is
independent of the law chosen at a round, so it remains valid under an adaptive
finite-IID sampling kernel. -/
theorem exists_pOneFournierGuillin_uniformSelectedShellPartitionCertificate_allDimensionalConcreteCountSchedule
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound deviation scaledDeviation tailBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hscaled : scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)))
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (htailBound_pos : 0 < tailBound)
    (htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (failureBudget radiusSchedule : ℕ → ℝ)
    (hfailureBudget : ∀ round, 0 < failureBudget round) :
    ∃ gateScale : ℕ,
      scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      ∀ round (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension))),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
          (pOneFournierGuillinAllDimensionalAllShellConcreteCountSchedule dimension cutoff eta alpha
            gamma tailBound deviation scaledDeviation failureBudget radiusSchedule round)).real
          (pOneFournierGuillinSelectedShellPartitionCertificate dimension law
            (pOneFournierGuillinAllDimensionalAllShellConcreteCountSchedule dimension cutoff eta alpha
              gamma tailBound deviation scaledDeviation failureBudget radiusSchedule round)
            eta deviation
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff
              (pOneFournierGuillinAllDimensionalAllShellConcreteCountSchedule dimension cutoff eta
                alpha gamma tailBound deviation scaledDeviation failureBudget radiusSchedule round)
              law (Math.expConfidenceForHalfBudget (failureBudget round)))
            (Math.expConfidenceForHalfBudget (failureBudget round))) ≤ failureBudget round := by
  obtain ⟨gateScale, hconcentration⟩ :=
    exists_pOneFournierGuillin_uniformSelectedShellPartitionCertificateEffectiveHead_smallDeviation_squareRate_allCounts
      dimension cutoff hdimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun hscaled_gate round law hmoment => ?_⟩
  let confidence := Math.expConfidenceForHalfBudget (failureBudget round)
  let tolerance := failureBudget round / 2
  let count := pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha
    gamma tailBound deviation scaledDeviation confidence (radiusSchedule round) tolerance
  have hconfidence : 0 ≤ confidence := Math.expConfidenceForHalfBudget_nonneg _
  have htolerance : 0 < tolerance := half_pos (hfailureBudget round)
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_pOneFournierGuillinAllDimensionalAllShellEffectiveCount dimension cutoff eta alpha gamma
      tailBound deviation scaledDeviation confidence (radiusSchedule round) tolerance)
  letI : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp hcount
  have htailActual := htailEnvelope law hmoment
  have htailActual_pos : 0 < fifthOrderExponentialRadialTailConstant law alpha gamma :=
    fifthOrderExponentialRadialTailConstant_pos law hgamma_pos hmoment.hasExponentialRadialMoment
  obtain ⟨hboundedRate, hheadRate, htailRate⟩ :=
    pOneFournierGuillinAllDimensionalAllShellSquareRateGates dimension cutoff heta_pos hgamma_pos
      htailBound_pos hscaled_pos halpha_gap
      (eta := eta) (alpha := alpha) (tailBound := tailBound) (deviation := deviation)
      (confidence := confidence) (radius := radiusSchedule round) (tolerance := tolerance)
  have hnumerator_nonneg : 0 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
      scaledDeviation ^ 2 := by positivity
  have hboundedRateActual :
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 * scaledDeviation ^ 2 /
        (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) := by
    apply hboundedRate.trans
    apply div_le_div_of_nonneg_left hnumerator_nonneg
    · exact mul_pos (by norm_num) htailActual_pos
    · exact mul_le_mul_of_nonneg_left htailActual (by norm_num)
  have hcertificate := hconcentration confidence hconfidence count hcount law hmoment
    hscaled hscaled_pos hscaled_le_one hscaled_gate hboundedRateActual hheadRate htailRate
  have hmassActual :=
    pOneFournierGuillinAllShellMassSquareRateBudget_le_uniform_of_tail_le
      law count eta deviation scaledDeviation alpha gamma tailBound hgamma_pos
      hmoment.hasExponentialRadialMoment htailBound_pos htailActual
  have hmassUniform :=
    pOneFournierGuillinAllDimensionalAllShellMassBudget_le dimension cutoff heta_pos
      (by
        have hdecay : 0 < Real.rpow 2 (-(1 + eta)) := Real.rpow_pos_of_pos (by norm_num) _
        have hproduct : 0 < deviation * Real.rpow 2 (-(1 + eta)) := by
          simpa [hscaled] using hscaled_pos
        exact pos_of_mul_pos_left hproduct hdecay.le)
      hscaled_pos hgamma_pos htailBound_pos htolerance
      (eta := eta) (alpha := alpha) (tailBound := tailBound) (confidence := confidence)
      (radius := radiusSchedule round)
  change (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (pOneFournierGuillinSelectedShellPartitionCertificate dimension law count eta deviation
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
        confidence) ≤ failureBudget round
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (pOneFournierGuillinSelectedShellPartitionCertificate dimension law count eta deviation
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
          confidence) ≤
        pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation scaledDeviation alpha
          gamma + Real.exp (-confidence) := hcertificate
    _ ≤ pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
          scaledDeviation gamma tailBound + Real.exp (-confidence) :=
      by simpa [add_comm] using add_le_add_left hmassActual (Real.exp (-confidence))
    _ ≤ tolerance + Real.exp (-confidence) :=
      by simpa [add_comm] using add_le_add_left hmassUniform (Real.exp (-confidence))
    _ ≤ tolerance + tolerance :=
      by simpa [confidence, tolerance, add_comm] using
        add_le_add_right (Math.exp_neg_expConfidenceForHalfBudget_le_half (hfailureBudget round))
          tolerance
    _ = failureBudget round := by dsimp [tolerance]; ring

/-- The fully explicit supercritical all-shell batch count for a per-round
failure allocation.  It uses the logarithmic confidence selector which reserves
one half of each budget for the exponential source-confidence term. -/
noncomputable def pOneFournierGuillinSupercriticalAllShellConcreteCountSchedule
    (dimension cutoff : ℕ) (eta alpha gamma tailBound deviation scaledDeviation : ℝ)
    (failureBudget radiusSchedule : ℕ → ℝ) : ℕ → ℕ := fun round =>
  pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
    tailBound deviation scaledDeviation
    (Math.expConfidenceForHalfBudget (failureBudget round))
    (radiusSchedule round) (failureBudget round / 2)

/-- Corrected supercritical selected-shell certificates with a completely
specified confidence and count schedule.  The schedule is independent of the
law selected at a round, so it can be used under an adaptive finite-IID kernel. -/
theorem exists_pOneFournierGuillin_uniformSelectedShellPartitionCertificate_supercriticalConcreteCountSchedule
    (dimension cutoff : ℕ) (hdimension : 2 < dimension)
    {eta alpha gamma momentBound deviation scaledDeviation tailBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hscaled : scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)))
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (htailBound_pos : 0 < tailBound)
    (htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (failureBudget radiusSchedule : ℕ → ℝ)
    (hfailureBudget : ∀ round, 0 < failureBudget round) :
    ∃ gateScale : ℕ,
      scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
      ∀ round (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension))),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
          (pOneFournierGuillinSupercriticalAllShellConcreteCountSchedule dimension cutoff eta alpha
            gamma tailBound deviation scaledDeviation failureBudget radiusSchedule round)).real
          (pOneFournierGuillinSelectedShellPartitionCertificate dimension law
            (pOneFournierGuillinSupercriticalAllShellConcreteCountSchedule dimension cutoff eta alpha
              gamma tailBound deviation scaledDeviation failureBudget radiusSchedule round)
            eta deviation
            (selectedShellGeometricEffectiveHeadDepth dimension cutoff
              (pOneFournierGuillinSupercriticalAllShellConcreteCountSchedule dimension cutoff eta alpha
                gamma tailBound deviation scaledDeviation failureBudget radiusSchedule round)
              law (Math.expConfidenceForHalfBudget (failureBudget round)))
            (Math.expConfidenceForHalfBudget (failureBudget round))) ≤ failureBudget round := by
  obtain ⟨gateScale, hconcentration⟩ :=
    exists_pOneFournierGuillin_uniformSelectedShellPartitionCertificateEffectiveHead_smallDeviation_squareRate_allCounts
      dimension cutoff (by omega) heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
  refine ⟨gateScale, fun hscaled_gate round law hmoment => ?_⟩
  let confidence := Math.expConfidenceForHalfBudget (failureBudget round)
  let tolerance := failureBudget round / 2
  let count := pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha
    gamma tailBound deviation scaledDeviation confidence (radiusSchedule round) tolerance
  have hconfidence : 0 ≤ confidence := Math.expConfidenceForHalfBudget_nonneg _
  have htolerance : 0 < tolerance := half_pos (hfailureBudget round)
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
      tailBound deviation scaledDeviation confidence (radiusSchedule round) tolerance)
  letI : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp hcount
  have htailActual := htailEnvelope law hmoment
  have htailActual_pos : 0 < fifthOrderExponentialRadialTailConstant law alpha gamma :=
    fifthOrderExponentialRadialTailConstant_pos law hgamma_pos hmoment.hasExponentialRadialMoment
  obtain ⟨hboundedRate, hheadRate, htailRate⟩ :=
    pOneFournierGuillinSupercriticalAllShellSquareRateGates dimension cutoff heta_pos hgamma_pos
      htailBound_pos hscaled_pos halpha_gap
      (eta := eta) (alpha := alpha) (tailBound := tailBound) (deviation := deviation)
      (confidence := confidence) (radius := radiusSchedule round) (tolerance := tolerance)
  have hnumerator_nonneg : 0 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
      scaledDeviation ^ 2 := by positivity
  have hboundedRateActual :
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 * scaledDeviation ^ 2 /
        (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) := by
    apply hboundedRate.trans
    apply div_le_div_of_nonneg_left hnumerator_nonneg
    · exact mul_pos (by norm_num) htailActual_pos
    · exact mul_le_mul_of_nonneg_left htailActual (by norm_num)
  have hcertificate := hconcentration confidence hconfidence count hcount law hmoment
    hscaled hscaled_pos hscaled_le_one hscaled_gate hboundedRateActual hheadRate htailRate
  have hmassActual :=
    pOneFournierGuillinAllShellMassSquareRateBudget_le_uniform_of_tail_le
      law count eta deviation scaledDeviation alpha gamma tailBound hgamma_pos
      hmoment.hasExponentialRadialMoment htailBound_pos htailActual
  have hmassUniform :=
    pOneFournierGuillinSupercriticalAllShellMassBudget_le dimension cutoff heta_pos
      (by
        have hdecay : 0 < Real.rpow 2 (-(1 + eta)) := Real.rpow_pos_of_pos (by norm_num) _
        have hproduct : 0 < deviation * Real.rpow 2 (-(1 + eta)) := by simpa [hscaled] using hscaled_pos
        exact pos_of_mul_pos_left hproduct hdecay.le)
      hscaled_pos hgamma_pos htailBound_pos htolerance
      (eta := eta) (alpha := alpha) (tailBound := tailBound) (confidence := confidence)
      (radius := radiusSchedule round)
  change (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (pOneFournierGuillinSelectedShellPartitionCertificate dimension law count eta deviation
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
        confidence) ≤ failureBudget round
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (pOneFournierGuillinSelectedShellPartitionCertificate dimension law count eta deviation
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
          confidence) ≤
        pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation scaledDeviation alpha
          gamma + Real.exp (-confidence) := hcertificate
    _ ≤ pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta deviation
          scaledDeviation gamma tailBound + Real.exp (-confidence) :=
      by simpa [add_comm] using add_le_add_left hmassActual (Real.exp (-confidence))
    _ ≤ tolerance + Real.exp (-confidence) :=
      by simpa [add_comm] using add_le_add_left hmassUniform (Real.exp (-confidence))
    _ ≤ tolerance + tolerance :=
      by simpa [confidence, tolerance, add_comm] using
        add_le_add_right (Math.exp_neg_expConfidenceForHalfBudget_le_half (hfailureBudget round))
          tolerance
    _ = failureBudget round := by dsimp [tolerance]; ring

/--
A gate scale is uniform for the all-shell mass estimate when it works for every
positive sample count and every law in the same bounded exponential-moment
class.  Naming this property lets deterministic batch schedules use one
canonical gate before an adaptive law is selected.
-/
def IsPOneFournierGuillinUniformAllShellMassGateScale
    (dimension : ℕ) (eta alpha gamma momentBound : ℝ) (gateScale : ℕ) : Prop :=
  ∀ count : ℕ, 0 < count →
    ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      ∀ {deviation scaledDeviation : ℝ},
        scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
        0 < scaledDeviation → scaledDeviation ≤ 1 →
        scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta gateScale →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
          scaledDeviation ^ 2 /
            (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
        1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
          Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
        1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
          gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
        (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
          (⋃ shell,
            finiteIIDEuclideanDyadicCubeShellMassRelativeTailTotalized dimension law count shell
              (pOneFournierGuillinShellToleranceWithEta eta deviation
                ((law : Measure (EuclideanSpace ℝ (Fin dimension))).real
                  (euclideanDyadicCubeShell dimension shell)) shell)) ≤
          2 * Real.exp
            (-((count : ℝ) * pOneFournierGuillinShellWeight eta deviation 0) ^ 2 /
              (2 * (count : ℝ) * (1 / 4 : ℝ))) +
            (4 * Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
              scaledDeviation ^ 2 /
                (18 * fifthOrderExponentialRadialTailConstant law alpha gamma))) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 4)) +
            Real.exp (-((count : ℝ) * pOneFournierGuillinShellCoefficient eta *
              scaledDeviation ^ 2 * gamma / 4)) / (1 - Real.exp (-1)))

/-- A canonical uniform moment-class gate for the all-shell mass estimate. -/
noncomputable def pOneFournierGuillinUniformAllShellMassGateScale
    (dimension : ℕ) (eta alpha gamma momentBound : ℝ) : ℕ :=
  Classical.epsilon
    (IsPOneFournierGuillinUniformAllShellMassGateScale
      dimension eta alpha gamma momentBound)

/-- The canonical uniform gate has the all-count property under the source parameters. -/
theorem pOneFournierGuillinUniformAllShellMassGateScale_spec
    (dimension : ℕ) {eta alpha gamma momentBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    IsPOneFournierGuillinUniformAllShellMassGateScale
      dimension eta alpha gamma momentBound
      (pOneFournierGuillinUniformAllShellMassGateScale
        dimension eta alpha gamma momentBound) := by
  apply Classical.epsilon_spec
  simpa only [IsPOneFournierGuillinUniformAllShellMassGateScale] using
    (exists_pOneFournierGuillin_uniformAllShellMassTailUnion_smallDeviation_squareRate_allCounts
      dimension heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap)

/-- The target deviation capped at the uniform moment-class head radius. -/
def pOneFournierGuillinCappedScaledDeviation
    (eta : ℝ) (gateScale : ℕ) (scaledDeviation : ℝ) : ℝ :=
  min scaledDeviation (pOneFournierGuillinHeadGateRadius eta gateScale)

/-- The unscaled target corresponding exactly to the capped scaled deviation. -/
def pOneFournierGuillinCappedDeviation
    (eta : ℝ) (gateScale : ℕ) (scaledDeviation : ℝ) : ℝ :=
  pOneFournierGuillinCappedScaledDeviation eta gateScale scaledDeviation /
    Real.rpow 2 (-(1 + eta))

/-- A positive scaled target remains positive after capping and satisfies both bounds. -/
theorem pOneFournierGuillinCappedScaledDeviation_spec
    {eta scaledDeviation : ℝ} (gateScale : ℕ)
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1) :
    0 < pOneFournierGuillinCappedScaledDeviation eta gateScale scaledDeviation ∧
      pOneFournierGuillinCappedScaledDeviation eta gateScale scaledDeviation ≤ 1 ∧
      pOneFournierGuillinCappedScaledDeviation eta gateScale scaledDeviation ≤
        pOneFournierGuillinHeadGateRadius eta gateScale := by
  have hgate_pos : 0 < pOneFournierGuillinHeadGateRadius eta gateScale := by
    unfold pOneFournierGuillinHeadGateRadius
    exact Real.rpow_pos_of_pos (pow_pos (by norm_num) _) _
  exact ⟨lt_min hscaled_pos hgate_pos,
    (min_le_left _ _).trans hscaled_le_one, min_le_right _ _⟩

/-- The capped raw and scaled targets obey the same dyadic scaling identity. -/
theorem pOneFournierGuillinCappedScaledDeviation_eq
    {eta scaledDeviation : ℝ} (gateScale : ℕ) :
    pOneFournierGuillinCappedScaledDeviation eta gateScale scaledDeviation =
      pOneFournierGuillinCappedDeviation eta gateScale scaledDeviation *
        Real.rpow 2 (-(1 + eta)) := by
  unfold pOneFournierGuillinCappedDeviation
  exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne').symm

/-- Capping the scaled target cannot increase its corresponding raw target. -/
theorem pOneFournierGuillinCappedDeviation_le
    {eta deviation scaledDeviation : ℝ} (gateScale : ℕ)
    (hscaled : scaledDeviation = deviation * Real.rpow 2 (-(1 + eta))) :
    pOneFournierGuillinCappedDeviation eta gateScale scaledDeviation ≤ deviation := by
  have hfactor : 0 < Real.rpow 2 (-(1 + eta)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  calc
    pOneFournierGuillinCappedDeviation eta gateScale scaledDeviation =
        pOneFournierGuillinCappedScaledDeviation eta gateScale scaledDeviation /
          Real.rpow 2 (-(1 + eta)) := rfl
    _ ≤ scaledDeviation / Real.rpow 2 (-(1 + eta)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hfactor.le
    _ = deviation := by
      rw [hscaled]
      exact mul_div_cancel_right₀ deviation hfactor.ne'

/-- A nonnegative scaled target has a nonnegative corresponding capped raw target. -/
theorem pOneFournierGuillinCappedDeviation_nonneg
    {eta scaledDeviation : ℝ} (gateScale : ℕ) (hscaled_nonneg : 0 ≤ scaledDeviation) :
    0 ≤ pOneFournierGuillinCappedDeviation eta gateScale scaledDeviation := by
  have hfactor_pos : 0 < Real.rpow 2 (-(1 + eta)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  unfold pOneFournierGuillinCappedDeviation pOneFournierGuillinCappedScaledDeviation
  apply div_nonneg
  · apply le_min hscaled_nonneg
    unfold pOneFournierGuillinHeadGateRadius
    exact (Real.rpow_pos_of_pos (pow_pos (by norm_num) _) _).le
  · exact hfactor_pos.le

/-- The scaled target capped at the canonical uniform moment-class gate. -/
def pOneFournierGuillinUniformCappedScaledDeviation
    (dimension : ℕ) (eta alpha gamma momentBound scaledDeviation : ℝ) : ℝ :=
  pOneFournierGuillinCappedScaledDeviation eta
    (pOneFournierGuillinUniformAllShellMassGateScale
      dimension eta alpha gamma momentBound) scaledDeviation

/-- The raw target corresponding to the canonical uniformly capped target. -/
def pOneFournierGuillinUniformCappedDeviation
    (dimension : ℕ) (eta alpha gamma momentBound scaledDeviation : ℝ) : ℝ :=
  pOneFournierGuillinCappedDeviation eta
    (pOneFournierGuillinUniformAllShellMassGateScale
      dimension eta alpha gamma momentBound) scaledDeviation

/--
The measurable selected-shell certificate is valid at the canonical uniform
moment-class gate.  This is the fixed-gate form used by capped schedules.
-/
theorem pOneFournierGuillin_uniformSelectedShellPartitionCertificateEffectiveHead_le_of_uniformGateScale
    (dimension cutoff : ℕ) (hdimension : 0 < dimension)
    {eta alpha gamma momentBound : ℝ} (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha) :
    ∀ (confidence : ℝ), 0 ≤ confidence →
      ∀ (count : ℕ) [Nonempty (Fin count)], 0 < count →
      ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
        HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        ∀ {deviation scaledDeviation : ℝ},
          scaledDeviation = deviation * Real.rpow 2 (-(1 + eta)) →
          0 < scaledDeviation → scaledDeviation ≤ 1 →
          scaledDeviation ≤ pOneFournierGuillinHeadGateRadius eta
            (pOneFournierGuillinUniformAllShellMassGateScale
              dimension eta alpha gamma momentBound) →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
            scaledDeviation ^ 2 /
              (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) →
          1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta *
            Real.rpow 2 (-(1 + eta)) * scaledDeviation ^ 2 * Real.log 9 / 8 →
          1 ≤ ((count : ℝ) * pOneFournierGuillinShellCoefficient eta * scaledDeviation ^ 2 *
            gamma / 4) * (Real.rpow 2 (alpha - 1 - eta) - 1) →
          (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
            (pOneFournierGuillinSelectedShellPartitionCertificate
              dimension law count eta deviation
              (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
              confidence) ≤
            pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
              scaledDeviation alpha gamma + Real.exp (-confidence) := by
  intro confidence hconfidence count _ hcount law hmoment deviation scaledDeviation hscaled
    hscaled_pos hscaled_le_one hscaled_gate hbounded_rate hhead_rate htail_floor
  have hmass := pOneFournierGuillinUniformAllShellMassGateScale_spec dimension
    heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap count hcount law hmoment
      hscaled hscaled_pos hscaled_le_one hscaled_gate hbounded_rate hhead_rate htail_floor
  have hdecay_nonneg : 0 ≤ Real.rpow 2 (-(1 + eta)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hdeviation_pos : 0 < deviation := by
    apply pos_of_mul_pos_left (by simpa [hscaled] using hscaled_pos) hdecay_nonneg
  apply measureReal_pOneFournierGuillinSelectedShellPartitionCertificateEffectiveHead_le
    dimension cutoff law count eta deviation confidence
      (pOneFournierGuillinAllShellMassSquareRateBudget law count eta deviation
        scaledDeviation alpha gamma) hdimension hcount hconfidence
  simpa [pOneFournierGuillinAllShellMassSquareRateBudget] using hmass

/--
The supercritical count schedule evaluated at the canonical capped tolerance.
Its dependence on the uniform moment envelope is explicit and it remains
independent of the adaptively selected law at each round.
-/
noncomputable def pOneFournierGuillinSupercriticalCappedAllShellConcreteCountSchedule
    (dimension cutoff : ℕ) (eta alpha gamma momentBound tailBound scaledDeviation : ℝ)
    (failureBudget radiusSchedule : ℕ → ℝ) : ℕ → ℕ := fun round =>
  pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
    tailBound
    (pOneFournierGuillinUniformCappedDeviation
      dimension eta alpha gamma momentBound scaledDeviation)
    (pOneFournierGuillinUniformCappedScaledDeviation
      dimension eta alpha gamma momentBound scaledDeviation)
    (Math.expConfidenceForHalfBudget (failureBudget round))
    (radiusSchedule round) (failureBudget round / 2)

/--
The canonical capped schedule gives an unconditional supercritical
selected-shell concentration bound for every law in the uniform moment class.
-/
theorem measureReal_pOneFournierGuillin_uniformSelectedShellPartitionCertificate_le_supercriticalCappedConcreteCountSchedule
    (dimension cutoff : ℕ) (hdimension : 2 < dimension)
    {eta alpha gamma momentBound scaledDeviation tailBound : ℝ}
    (heta_pos : 0 < eta) (heta_le_one : eta ≤ 1)
    (halpha_pos : 0 < alpha) (hgamma_pos : 0 < gamma)
    (halpha_gap : 1 + eta < alpha)
    (hscaled_pos : 0 < scaledDeviation) (hscaled_le_one : scaledDeviation ≤ 1)
    (htailBound_pos : 0 < tailBound)
    (htailEnvelope : ∀ law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension)),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
        fifthOrderExponentialRadialTailConstant law alpha gamma ≤ tailBound)
    (failureBudget radiusSchedule : ℕ → ℝ)
    (hfailureBudget : ∀ round, 0 < failureBudget round) :
    ∀ round (law : ProbabilityMeasure (EuclideanSpace ℝ (Fin dimension))),
      HasBoundedExponentialRadialMoment law alpha gamma momentBound →
      (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension)))
        (pOneFournierGuillinSupercriticalCappedAllShellConcreteCountSchedule
          dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation
          failureBudget radiusSchedule round)).real
        (pOneFournierGuillinSelectedShellPartitionCertificate dimension law
          (pOneFournierGuillinSupercriticalCappedAllShellConcreteCountSchedule
            dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation
            failureBudget radiusSchedule round)
          eta (pOneFournierGuillinUniformCappedDeviation
            dimension eta alpha gamma momentBound scaledDeviation)
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff
            (pOneFournierGuillinSupercriticalCappedAllShellConcreteCountSchedule
              dimension cutoff eta alpha gamma momentBound tailBound scaledDeviation
              failureBudget radiusSchedule round)
            law (Math.expConfidenceForHalfBudget (failureBudget round)))
          (Math.expConfidenceForHalfBudget (failureBudget round))) ≤ failureBudget round := by
  intro round law hmoment
  let confidence := Math.expConfidenceForHalfBudget (failureBudget round)
  let tolerance := failureBudget round / 2
  let cappedDeviation :=
    pOneFournierGuillinUniformCappedDeviation
      dimension eta alpha gamma momentBound scaledDeviation
  let cappedScaledDeviation :=
    pOneFournierGuillinUniformCappedScaledDeviation
      dimension eta alpha gamma momentBound scaledDeviation
  let count := pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha
    gamma tailBound cappedDeviation cappedScaledDeviation confidence (radiusSchedule round) tolerance
  have hconfidence : 0 ≤ confidence := Math.expConfidenceForHalfBudget_nonneg _
  have htolerance : 0 < tolerance := half_pos (hfailureBudget round)
  have hcount : 0 < count := lt_of_lt_of_le zero_lt_one
    (one_le_pOneFournierGuillinSupercriticalAllShellEffectiveCount dimension cutoff eta alpha gamma
      tailBound cappedDeviation cappedScaledDeviation confidence (radiusSchedule round) tolerance)
  letI : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp hcount
  have hcappedSpec := pOneFournierGuillinCappedScaledDeviation_spec
    (pOneFournierGuillinUniformAllShellMassGateScale
      dimension eta alpha gamma momentBound)
    (eta := eta) hscaled_pos hscaled_le_one
  have hcapped_pos : 0 < cappedScaledDeviation := by
    simpa [cappedScaledDeviation, pOneFournierGuillinUniformCappedScaledDeviation] using
      hcappedSpec.1
  have hcapped_le_one : cappedScaledDeviation ≤ 1 := by
    simpa [cappedScaledDeviation, pOneFournierGuillinUniformCappedScaledDeviation] using
      hcappedSpec.2.1
  have hcapped_gate : cappedScaledDeviation ≤
      pOneFournierGuillinHeadGateRadius eta
        (pOneFournierGuillinUniformAllShellMassGateScale
          dimension eta alpha gamma momentBound) := by
    simpa [cappedScaledDeviation, pOneFournierGuillinUniformCappedScaledDeviation] using
      hcappedSpec.2.2
  have hcapped_eq : cappedScaledDeviation =
      cappedDeviation * Real.rpow 2 (-(1 + eta)) := by
    simpa [cappedScaledDeviation, cappedDeviation,
      pOneFournierGuillinUniformCappedScaledDeviation,
      pOneFournierGuillinUniformCappedDeviation] using
      (pOneFournierGuillinCappedScaledDeviation_eq
        (pOneFournierGuillinUniformAllShellMassGateScale
          dimension eta alpha gamma momentBound)
        (eta := eta) (scaledDeviation := scaledDeviation))
  have htailActual := htailEnvelope law hmoment
  have htailActual_pos : 0 < fifthOrderExponentialRadialTailConstant law alpha gamma :=
    fifthOrderExponentialRadialTailConstant_pos law hgamma_pos
      hmoment.hasExponentialRadialMoment
  obtain ⟨hboundedRate, hheadRate, htailRate⟩ :=
    pOneFournierGuillinSupercriticalAllShellSquareRateGates dimension cutoff heta_pos hgamma_pos
      htailBound_pos hcapped_pos halpha_gap
      (eta := eta) (alpha := alpha) (tailBound := tailBound)
      (deviation := cappedDeviation) (confidence := confidence)
      (radius := radiusSchedule round) (tolerance := tolerance)
  have hnumerator_nonneg :
      0 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        cappedScaledDeviation ^ 2 := by
    positivity
  have hboundedRateActual :
      1 ≤ (count : ℝ) * pOneFournierGuillinShellCoefficient eta ^ 2 *
        cappedScaledDeviation ^ 2 /
          (18 * fifthOrderExponentialRadialTailConstant law alpha gamma) := by
    apply hboundedRate.trans
    apply div_le_div_of_nonneg_left hnumerator_nonneg
    · exact mul_pos (by norm_num) htailActual_pos
    · exact mul_le_mul_of_nonneg_left htailActual (by norm_num)
  have hcertificate :=
    pOneFournierGuillin_uniformSelectedShellPartitionCertificateEffectiveHead_le_of_uniformGateScale
      dimension cutoff (by omega) heta_pos heta_le_one halpha_pos hgamma_pos halpha_gap
      confidence hconfidence count hcount law hmoment hcapped_eq hcapped_pos hcapped_le_one
      hcapped_gate hboundedRateActual hheadRate htailRate
  have hmassActual :=
    pOneFournierGuillinAllShellMassSquareRateBudget_le_uniform_of_tail_le
      law count eta cappedDeviation cappedScaledDeviation alpha gamma tailBound hgamma_pos
      hmoment.hasExponentialRadialMoment htailBound_pos htailActual
  have hmassUniform :=
    pOneFournierGuillinSupercriticalAllShellMassBudget_le dimension cutoff heta_pos
      (by
        have hdecay : 0 < Real.rpow 2 (-(1 + eta)) :=
          Real.rpow_pos_of_pos (by norm_num) _
        have hproduct : 0 < cappedDeviation * Real.rpow 2 (-(1 + eta)) := by
          simpa [hcapped_eq] using hcapped_pos
        exact pos_of_mul_pos_left hproduct hdecay.le)
      hcapped_pos hgamma_pos htailBound_pos htolerance
      (eta := eta) (alpha := alpha) (tailBound := tailBound)
      (confidence := confidence) (radius := radiusSchedule round)
  change (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
      (pOneFournierGuillinSelectedShellPartitionCertificate dimension law count eta cappedDeviation
        (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
        confidence) ≤ failureBudget round
  calc
    (finiteIIDSampleLaw (law : Measure (EuclideanSpace ℝ (Fin dimension))) count).real
        (pOneFournierGuillinSelectedShellPartitionCertificate dimension law count eta cappedDeviation
          (selectedShellGeometricEffectiveHeadDepth dimension cutoff count law confidence)
          confidence) ≤
        pOneFournierGuillinAllShellMassSquareRateBudget law count eta cappedDeviation
          cappedScaledDeviation alpha gamma + Real.exp (-confidence) := hcertificate
    _ ≤ pOneFournierGuillinUniformAllShellMassSquareRateBudget count eta cappedDeviation
          cappedScaledDeviation gamma tailBound + Real.exp (-confidence) := by
      simpa [add_comm] using add_le_add_left hmassActual (Real.exp (-confidence))
    _ ≤ tolerance + Real.exp (-confidence) := by
      simpa [add_comm] using add_le_add_left hmassUniform (Real.exp (-confidence))
    _ ≤ tolerance + tolerance := by
      simpa [confidence, tolerance, add_comm] using
        add_le_add_right
          (Math.exp_neg_expConfidenceForHalfBudget_le_half (hfailureBudget round)) tolerance
    _ = failureBudget round := by
      dsimp [tolerance]
      ring

end

end Probability
end AppliedModelingLib

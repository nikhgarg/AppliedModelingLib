import PZMH20PerformativePrediction.SourceDataSupportEmpiricalRRM
import PZMH20PerformativePrediction.LogarithmicBurnIn

/-!
# Entry and retention for actual empirical retraining sequences

A finite extended Wasserstein bound supplies a genuine finite-cost coupling
and the corresponding real Wasserstein bound. The source-support sampled
minimizer inequality then gives the two-region contraction used in Appendix
E.4. The observations, finite losses and actual minimizing iterates remain
explicit; no population optimizer or expected gradient is required.
-/

namespace PZMH20PerformativePrediction.SourceDataSupportRERMConvergence

open AppliedModelingLib MeasureTheory SourceDataSupportTransport
open SourceDataSupportExpectedRisk SourceDataSupportEmpiricalRRM
open scoped ENNReal

variable {Data : Type*} [MeasurableSpace Data] [MetricSpace Data]
variable [OpensMeasurableSpace Data] [SecondCountableTopology Data]

/-- A bounded extended W₁ infimum gives finite transport and the same bound
for real W₁, without assuming an attained optimal coupling. -/
theorem exists_finite_real_wasserstein_le
    (firstLaw secondLaw : ProbabilityMeasure Data) {budget : ℝ} (hbudget : 0 ≤ budget)
    (hWasserstein : ProbabilityCoupling.wassersteinOne firstLaw secondLaw ≤
      ENNReal.ofReal budget) :
    ∃ hfinite : (ProbabilityCoupling.expectedDistanceCosts firstLaw secondLaw).Nonempty,
      ProbabilityCoupling.wassersteinOneReal firstLaw secondLaw hfinite ≤ budget := by
  let cost : Data × Data → ℝ := fun pair => dist pair.1 pair.2
  have hc : Measurable cost := measurable_fst.dist measurable_snd
  have hn : ∀ pair, 0 ≤ cost pair := fun _ => dist_nonneg
  have heq : ProbabilityCoupling.transportCost (fun pair => ENNReal.ofReal (cost pair))
      firstLaw secondLaw = ProbabilityCoupling.wassersteinOne firstLaw secondLaw := by
    simp only [ProbabilityCoupling.wassersteinOne,cost,edist_dist]
  have hfiniteCost : ProbabilityCoupling.transportCost
      (fun pair => ENNReal.ofReal (cost pair)) firstLaw secondLaw ≠ ∞ := by
    rw [heq]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWasserstein
  obtain ⟨plan⟩ := (ProbabilityCoupling.transportCost_ofReal_lt_top_iff cost hc hn).mp
    (lt_top_iff_ne_top.mpr hfiniteCost)
  have hfinite : (ProbabilityCoupling.expectedDistanceCosts firstLaw secondLaw).Nonempty :=
    ⟨∫ pair, cost pair ∂(plan.1.joint : Measure (Data × Data)),plan.1,plan.2,rfl⟩
  refine ⟨hfinite, ?_⟩
  have hreal : ProbabilityCoupling.wassersteinOneReal firstLaw secondLaw hfinite ≤
      (ProbabilityCoupling.transportCost (fun pair => ENNReal.ofReal (cost pair))
        firstLaw secondLaw).toReal := by
    apply le_of_forall_pos_le_add
    intro epsilon hepsilon
    obtain ⟨π,hπ⟩ := ProbabilityCoupling.exists_finiteCostCoupling_lt_transportCost_toReal_add
      cost hc hn hfiniteCost epsilon hepsilon
    exact (ProbabilityCoupling.wassersteinOneReal_le_expectedDistance hfinite π.1 π.2).trans hπ.le
  have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hWasserstein
  rw [ENNReal.toReal_ofReal hbudget] at hbound
  rw [heq] at hreal
  exact hreal.trans hbound

variable {Parameter : Type*}
variable [NormedAddCommGroup Parameter] [InnerProductSpace ℝ Parameter]
variable [CompleteSpace Parameter] [MeasurableSingletonClass Data] {domain : Set Parameter}

/-- On an actual supported sample sequence with every empirical W₁ error
bounded by εδ, empirical RRM enters and stays in the δ-ball by the source
logarithmic threshold. -/
theorem source_rerm_enters_and_stays
    (model : MeasurePerformativeModelOn Parameter Data domain)
    (gradient : Data → domain → Parameter) (hconvex : Convex ℝ domain)
    (smoothness : NNReal) (hsmoothness : 0 < (smoothness : ℝ))
    {modulus sensitivity radius : ℝ} (hmodulus : 0 < modulus)
    (hsensitivity : 0 ≤ sensitivity)
    (hsmall : sensitivity < modulus/(2*(smoothness : ℝ))) (hradius : 0 < radius)
    (hstrong : IsSourceGradientStronglyConvex model gradient modulus)
    (hdata : ∀ left ∈ inducedDataSupport model.dataLaw,
      ∀ right ∈ inducedDataSupport model.dataLaw, ∀ parameter : domain,
      ‖gradient left parameter-gradient right parameter‖ ≤ (smoothness : ℝ)*dist left right)
    (hsensitive : model.IsWassersteinSensitive sensitivity)
    (count : ℕ → ℕ) (hcount : ∀ round, 0 < count round)
    (sample : ∀ round, Fin (count round) → Data)
    (state : ℕ → domain) (stable : domain)
    (hstable : ∀ candidate,
      model.decoupledPerformativeRisk stable stable ≤
        model.decoupledPerformativeRisk stable candidate)
    (hmin : ∀ round, ∀ candidate : domain,
      (count round : ℝ)⁻¹ * ∑ index, model.loss (sample round index) (state (round+1)) ≤
        (count round : ℝ)⁻¹ * ∑ index, model.loss (sample round index) candidate)
    (hsupport : ∀ round index, sample round index ∈ inducedDataSupport model.dataLaw)
    (herror : ∀ round, ProbabilityCoupling.wassersteinOne
      (empiricalSampleProbabilityMeasureOfPos (hcount round) (sample round))
      (model.dataLaw (state round)) ≤ ENNReal.ofReal (sensitivity*radius))
    (entry : ℕ)
    (hentry : Real.log (dist (state 0 : Parameter) (stable : Parameter)/radius)/
      (1-2*(sensitivity*(smoothness : ℝ)/modulus)) ≤ (entry : ℝ)) :
    ∀ round, entry ≤ round → dist (state round : Parameter) (stable : Parameter) ≤ radius := by
  let q := sensitivity*(smoothness : ℝ)/modulus
  let distance : ℕ → ℝ := fun round => dist (state round : Parameter) (stable : Parameter)
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hsensitivity hsmoothness.le) hmodulus.le
  have hqHalf : q < 1/2 := by
    apply (div_lt_iff₀ hmodulus).mpr
    have hbound := (lt_div_iff₀ (show 0 < 2*(smoothness : ℝ) by positivity)).mp hsmall
    nlinarith only [hbound]
  have hstep : ∀ round, distance (round+1) ≤ q*distance round+q*radius := by
    intro round
    obtain ⟨hfinite,hreal⟩ := exists_finite_real_wasserstein_le _ _
      (mul_nonneg hsensitivity hradius.le) (herror round)
    have h := source_dist_empiricalMinimizer_stable_le model gradient hconvex smoothness
      hmodulus (mul_nonneg hsensitivity hradius.le) hstrong hdata hsensitive
      (hcount round) (sample round) (hsupport round) (state round) (state (round+1)) stable
      (hmin round) hstable hfinite hreal
    change distance (round+1) ≤ q*distance round+q*radius
    calc
      _ ≤ (sensitivity*(smoothness : ℝ)/modulus)*distance round+
          ((smoothness : ℝ)/modulus)*(sensitivity*radius) := h
      _ = _ := by dsimp only [q]; ring
  apply two_phase_contraction_enters_and_stays_of_log_bound
    (contraction := 2*q) (radius := radius) (by positivity) (by linarith)
    (dist_nonneg : 0 ≤ distance 0) hradius ?_ ?_ entry hentry
  · intro round hout
    calc
      _ ≤ q*distance round+q*radius := hstep round
      _ ≤ q*distance round+q*distance round := by gcongr
      _ = (2*q)*distance round := by ring
  · intro round hin
    calc
      _ ≤ q*distance round+q*radius := hstep round
      _ ≤ q*radius+q*radius := by gcongr
      _ = (2*q)*radius := by ring
      _ ≤ 1*radius := mul_le_mul_of_nonneg_right (by linarith) hradius.le
      _ = radius := one_mul _

end PZMH20PerformativePrediction.SourceDataSupportRERMConvergence

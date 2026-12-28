import GKGMM19IterativeLocalVoting.Assumptions
import GKGMM19IterativeLocalVoting.RandomErrorDescent

/-! Additional Appendix Theorem 5 assumptions and convergence results. -/

open MeasureTheory ProbabilityTheory Filter
open AppliedModelingLib
open scoped BigOperators MeasureTheory

namespace GKGMM19IterativeLocalVoting.Supplementary

/--
Concrete source-shaped statement of Appendix Theorem 5. It exposes the
probability space, filtration, bounded closed convex feasible set, convex
objective with a unique minimizer, projected update, step sizes, subgradients,
conditional mean-zero noise, conditional bounded second moments, bounded bias,
and almost-sure summability before concluding almost-sure convergence.
-/
structure AppendixTheorem5Hypotheses
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ) : Prop where
  solutionSpace_nonempty : solutionSpace.Nonempty
  solutionSpace_bounded : Bornology.IsBounded solutionSpace
  solutionSpace_closed : IsClosed solutionSpace
  solutionSpace_convex : Convex ℝ solutionSpace
  objective_convex : ConvexOn ℝ solutionSpace objective
  target_mem_solutionSpace : xstar ∈ solutionSpace
  target_minimizes : IsMinOn objective solutionSpace xstar
  target_unique : ∀ y, y ∈ solutionSpace → objective y = objective xstar → y = xstar
  step_sizes : SSGMStepSizeConditions radius
  closest_point_projection : ∀ y,
    project y ∈ solutionSpace ∧
      IsMinOn
        (fun x => finiteCoordinateDistance SourceNorm.l2 x y)
        solutionSpace (project y)
  update : ∀ t, ∀ᵐ omega ∂mu,
    trajectory (t + 1) omega =
      project (fun i =>
        trajectory t omega i -
          radius (t + 1) *
            (meanSubgradient t omega i + noise t omega i + bias t i))
  trajectory_adapted : ∀ i,
    StronglyAdapted filtration (fun t omega => trajectory t omega i)
  mean_subgradient_adapted : ∀ i,
    StronglyAdapted filtration (fun t omega => meanSubgradient t omega i)
  trajectory_subgradient : ∀ t, ∀ᵐ omega ∂mu,
    trajectory t omega ∈ solutionSpace ∧
      FiniteSubgradientWithinAt objective solutionSpace (trajectory t omega)
        (meanSubgradient t omega)
  bounded_subgradients : ∃ C1 : ℝ, 0 ≤ C1 ∧
    (∀ t, ∀ᵐ omega ∂mu,
      finiteCoordinateNorm SourceNorm.l2 (meanSubgradient t omega) ≤ C1) ∧
    (∀ x, x ∈ solutionSpace → ∃ g,
      FiniteSubgradientWithinAt objective solutionSpace x g ∧
        finiteCoordinateNorm SourceNorm.l2 g ≤ C1)
  noise_coordinate_integrable : ∀ t i,
    Integrable (fun omega => noise t omega i) mu
  noise_mean_zero : ∀ t i,
    mu[fun omega => noise t omega i | filtration t] =ᵐ[mu] 0
  noise_energy_integrable : ∀ t,
    Integrable (fun omega =>
      finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2) mu
  bounded_noise_energy : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ t,
    mu[fun omega =>
      finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2 | filtration t]
        ≤ᵐ[mu] fun _ => C2
  bounded_bias : ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ t,
    finiteCoordinateNorm SourceNorm.l2 (bias t) ≤ C3
  step_bias_summable : Summable (fun t =>
    radius (t + 1) * finiteCoordinateNorm SourceNorm.l2 (bias t))

/-- The exact source-shaped implication recorded as Appendix Theorem 5. -/
def AppendixTheorem5Statement
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ) : Prop :=
  AppendixTheorem5Hypotheses mu filtration solutionSpace objective project
    trajectory meanSubgradient noise bias radius xstar →
    ∀ᵐ omega ∂mu,
      Tendsto (fun t => trajectory t omega) atTop (nhds xstar)

/--
The minimizer-set replacement for Appendix Theorem 5.  The printed theorem
assumes a unique minimizer, but the main-text `L1`/median applications need
only convergence to the (possibly non-singleton) set of minimizers.  This
record states the same projected stochastic-subgradient hypotheses with the
target identification made set-valued; it contains no convergence conclusion.
-/
structure AppendixTheorem5MinimizerSetHypotheses
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace targetSet : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (reference : Coord → ℝ) : Prop where
  solutionSpace_nonempty : solutionSpace.Nonempty
  solutionSpace_bounded : Bornology.IsBounded solutionSpace
  solutionSpace_closed : IsClosed solutionSpace
  solutionSpace_convex : Convex ℝ solutionSpace
  objective_convex : ConvexOn ℝ solutionSpace objective
  reference_mem_targetSet : reference ∈ targetSet
  targetSet_subset_solutionSpace : targetSet ⊆ solutionSpace
  targetSet_minimizes : ∀ target, target ∈ targetSet →
    IsMinOn objective solutionSpace target
  minimizer_mem_targetSet : ∀ x, x ∈ solutionSpace →
    IsMinOn objective solutionSpace x → x ∈ targetSet
  step_sizes : SSGMStepSizeConditions radius
  closest_point_projection : ∀ y,
    project y ∈ solutionSpace ∧
      IsMinOn
        (fun x => finiteCoordinateDistance SourceNorm.l2 x y)
        solutionSpace (project y)
  update : ∀ t, ∀ᵐ omega ∂mu,
    trajectory (t + 1) omega =
      project (fun i =>
        trajectory t omega i -
          radius (t + 1) *
            (meanSubgradient t omega i + noise t omega i + bias t i))
  trajectory_adapted : ∀ i,
    StronglyAdapted filtration (fun t omega => trajectory t omega i)
  trajectory_subgradient : ∀ t, ∀ᵐ omega ∂mu,
    trajectory t omega ∈ solutionSpace ∧
      FiniteSubgradientWithinAt objective solutionSpace (trajectory t omega)
        (meanSubgradient t omega)
  bounded_subgradients : ∃ C : ℝ, 0 ≤ C ∧
    (∀ t, ∀ᵐ omega ∂mu,
      finiteCoordinateNorm SourceNorm.l2 (meanSubgradient t omega) ≤ C) ∧
    (∀ x, x ∈ solutionSpace → ∃ g,
      FiniteSubgradientWithinAt objective solutionSpace x g ∧
        finiteCoordinateNorm SourceNorm.l2 g ≤ C)
  noise_coordinate_integrable : ∀ t i,
    Integrable (fun omega => noise t omega i) mu
  noise_mean_zero : ∀ t i,
    mu[fun omega => noise t omega i | filtration t] =ᵐ[mu] 0
  noise_energy_integrable : ∀ t,
    Integrable (fun omega =>
      finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2) mu
  bounded_noise_energy : ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
    mu[fun omega =>
      finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2 | filtration t]
        ≤ᵐ[mu] fun _ => C
  bounded_bias : ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
    finiteCoordinateNorm SourceNorm.l2 (bias t) ≤ C
  step_bias_summable : Summable (fun t =>
    radius (t + 1) * finiteCoordinateNorm SourceNorm.l2 (bias t))

/--
Regularity hypotheses for the minimizer-set replacement.  Conditional
expectation, potential, and integrability facts are target-dependent because
the corrected conclusion ranges over all social optima, not a preselected one.
-/
structure AppendixTheorem5MinimizerSetRegularity
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace targetSet : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (reference : Coord → ℝ) where
  target_objective_gap_adapted : ∀ target, target ∈ targetSet →
    StronglyAdapted filtration
      (fun t omega => objective (trajectory t omega) - objective target)
  target_potential_integrable : ∀ target, target ∈ targetSet → ∀ t, Integrable
    (fun omega => AppliedModelingLib.FiniteDimensionalNorms.l2Sq
      (fun i => trajectory t omega i - target i)) mu
  target_objective_gap_integrable : ∀ target, target ∈ targetSet → ∀ t, Integrable
    (fun omega => objective (trajectory t omega) - objective target) mu
  target_noise_product_integrable : ∀ target, target ∈ targetSet → ∀ t i, Integrable
    (fun omega => (trajectory t omega i - target i) * noise t omega i) mu
  target_distanceBound : (Coord → ℝ) → ℝ
  target_distanceBound_nonneg : ∀ target, target ∈ targetSet →
    0 ≤ target_distanceBound target
  target_distance_bound : ∀ target, target ∈ targetSet → ∀ t, ∀ᵐ omega ∂mu,
    AppliedModelingLib.FiniteDimensionalNorms.l2
      (fun i => trajectory t omega i - target i) ≤ target_distanceBound target

/--
The corrected Appendix Theorem 5 conclusion: each sample path converges to
some objective minimizer.  This is the conclusion needed by the set-valued
main-text results, including the median branch.
-/
def AppendixTheorem5MinimizerSetStatement
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace targetSet : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (reference : Coord → ℝ) : Prop :=
  AppendixTheorem5MinimizerSetHypotheses mu filtration solutionSpace targetSet
    objective project trajectory meanSubgradient noise bias radius reference →
  AppendixTheorem5MinimizerSetRegularity mu filtration solutionSpace targetSet
    objective project trajectory meanSubgradient noise bias radius reference →
  AppliedModelingLib.Optimization.OutcomeIndexedConvergesToSet mu trajectory targetSet

/--
Build the reusable minimizer-set execution from the corrected Appendix 5
source conditions.  In particular, this construction has no uniqueness field
and no stored convergence result.
-/
noncomputable def AppendixTheorem5MinimizerSetRegularity.toProjectedSSGMExecution
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace targetSet : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (reference : Coord → ℝ)
    (h : AppendixTheorem5MinimizerSetHypotheses mu filtration solutionSpace targetSet
      objective project trajectory meanSubgradient noise bias radius reference)
    (R : AppendixTheorem5MinimizerSetRegularity mu filtration solutionSpace targetSet
      objective project trajectory meanSubgradient noise bias radius reference) :
    AppliedModelingLib.Optimization.ProjectedStochasticSubgradientMinimizerSetExecution Coord := by
  letI := mOmega
  have hproject :
      AppliedModelingLib.Optimization.SquaredDistanceNonexpansiveOn solutionSpace project := by
    apply AppliedModelingLib.Optimization.euclideanProjection_squaredDistanceNonexpansive
      h.solutionSpace_convex
    intro y
    simpa [AppliedModelingLib.Optimization.EuclideanProjectionOnto,
      finiteCoordinateDistance, finiteCoordinateNorm, SourceNorm.l2,
      AppliedModelingLib.FiniteDimensionalNorms.l2] using h.closest_point_projection y
  have hcompact : IsCompact solutionSpace :=
    AppliedModelingLib.FiniteDimensionalNorms.isCompact_of_isClosed_of_bounded
      h.solutionSpace_closed h.solutionSpace_bounded
  let C : ℝ := Classical.choose h.bounded_subgradients
  have hC : 0 ≤ C ∧
      (∀ t, ∀ᵐ omega ∂mu,
        finiteCoordinateNorm SourceNorm.l2 (meanSubgradient t omega) ≤ C) ∧
      (∀ x, x ∈ solutionSpace → ∃ g,
        FiniteSubgradientWithinAt objective solutionSpace x g ∧
          finiteCoordinateNorm SourceNorm.l2 g ≤ C) :=
    Classical.choose_spec h.bounded_subgradients
  let noiseBound : ℝ := Classical.choose h.bounded_noise_energy
  have hnoiseBound : 0 ≤ noiseBound ∧ ∀ t,
      mu[fun omega => finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2
        | filtration t] ≤ᵐ[mu] fun _ => noiseBound :=
    Classical.choose_spec h.bounded_noise_energy
  let biasBound : ℝ := Classical.choose h.bounded_bias
  have hbiasBound : 0 ≤ biasBound ∧ ∀ t,
      finiteCoordinateNorm SourceNorm.l2 (bias t) ≤ biasBound :=
    Classical.choose_spec h.bounded_bias
  refine
    { Ω := Omega
      measurableSpace := mOmega
      μ := mu
      probability := inferInstance
      filtration := filtration
      trajectory := trajectory
      meanSubgradient := meanSubgradient
      noise := noise
      bias := bias
      radius := radius
      solutionSpace := solutionSpace
      objective := objective
      project := project
      targetSet := targetSet
      reference := reference
      reference_mem_targetSet := h.reference_mem_targetSet
      targetSet_subset_solutionSpace := h.targetSet_subset_solutionSpace
      targetSet_minimizes := h.targetSet_minimizes
      minimizer_mem_targetSet := h.minimizer_mem_targetSet
      project_nonexpansive := hproject
      trajectory_adapted := h.trajectory_adapted
      target_objective_gap_adapted := R.target_objective_gap_adapted
      target_potential_integrable := R.target_potential_integrable
      target_objective_gap_integrable := R.target_objective_gap_integrable
      target_noise_product_integrable := R.target_noise_product_integrable
      noise_coordinate_integrable := h.noise_coordinate_integrable
      noise_mean_zero := h.noise_mean_zero
      noise_energy_integrable := ?_
      C := C
      noiseBound := noiseBound
      target_distanceBound := R.target_distanceBound
      C_nonneg := hC.1
      noiseBound_nonneg := hnoiseBound.1
      target_distanceBound_nonneg := R.target_distanceBound_nonneg
      noise_energy_bound := ?_
      update := h.update
      subgradient := ?_
      gradient_bound := ?_
      target_distance_bound := R.target_distance_bound
      radius_nonneg := ?_
      biasBound := biasBound
      biasBound_nonneg := hbiasBound.1
      bias_bound := hbiasBound.2
      step_bias_summable := ?_
      radius_sq_summable := h.step_sizes.2.1
      radius_diverges := h.step_sizes.2.2
      trajectory_mem_solutionSpace := ?_
      compact_solutionSpace := hcompact
      objective_continuous := ?_ }
  · intro t
    simpa [finiteCoordinateNorm, SourceNorm.l2,
      AppliedModelingLib.FiniteDimensionalNorms.normL2_sq_eq_normL2Sq] using
      h.noise_energy_integrable t
  · intro t
    simpa [finiteCoordinateNorm, SourceNorm.l2,
      AppliedModelingLib.FiniteDimensionalNorms.normL2_sq_eq_normL2Sq] using hnoiseBound.2 t
  · intro t
    filter_upwards [h.trajectory_subgradient t] with omega htrajectory
    exact htrajectory.2
  · intro t
    exact hC.2.1 t
  · intro t
    exact le_of_lt (h.step_sizes.1 (t + 1) (Nat.succ_pos t))
  · simpa [finiteCoordinateNorm, SourceNorm.l2] using h.step_bias_summable
  · exact ae_all_iff.2 fun t =>
      (h.trajectory_subgradient t).mono fun _ htrajectory => htrajectory.1
  · apply AppliedModelingLib.Optimization.continuousOn_of_exists_bounded_subgradientOn hC.1
    intro x hx
    rcases hC.2.2 x hx with ⟨g, hg, hbound⟩
    exact ⟨g, hg, hbound⟩

/-- The corrected Appendix 5 assumptions imply convergence to the full minimizer set. -/
theorem AppendixTheorem5MinimizerSetRegularity.outcomeIndexed_convergesToSet
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace targetSet : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (reference : Coord → ℝ)
    (h : AppendixTheorem5MinimizerSetHypotheses mu filtration solutionSpace targetSet
      objective project trajectory meanSubgradient noise bias radius reference)
    (R : AppendixTheorem5MinimizerSetRegularity mu filtration solutionSpace targetSet
      objective project trajectory meanSubgradient noise bias radius reference) :
    AppliedModelingLib.Optimization.OutcomeIndexedConvergesToSet mu trajectory targetSet := by
  let S := R.toProjectedSSGMExecution mu filtration solutionSpace targetSet objective project
    trajectory meanSubgradient noise bias radius reference h
  convert S.outcomeIndexedConvergesToSet using 1

/--
The closed/bounded/convex feasible-set and closest-point-projection portion of
Appendix Theorem 5 is exactly the reusable Euclidean projection geometry.
-/
theorem AppendixTheorem5Hypotheses.euclideanProjectionSourceGeometry
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5Hypotheses mu filtration solutionSpace objective project
      trajectory meanSubgradient noise bias radius xstar) :
    AppliedModelingLib.Optimization.EuclideanProjectionSourceGeometry
      Coord solutionSpace project := by
  refine
    { closed_solutionSpace := h.solutionSpace_closed
      bounded_solutionSpace := h.solutionSpace_bounded
      convex_solutionSpace := h.solutionSpace_convex
      closest_point_projection := ?_ }
  intro y
  simpa [finiteCoordinateDistance, finiteCoordinateNorm, SourceNorm.l2,
    AppliedModelingLib.FiniteDimensionalNorms.l2] using h.closest_point_projection y

/-- Appendix Theorem 5's closest-point projection is nonexpansive in the
squared Euclidean distance used by the reusable stochastic descent theorem. -/
theorem AppendixTheorem5Hypotheses.project_nonexpansive
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5Hypotheses mu filtration solutionSpace objective project
      trajectory meanSubgradient noise bias radius xstar) :
    AppliedModelingLib.Optimization.SquaredDistanceNonexpansiveOn solutionSpace project :=
  h.euclideanProjectionSourceGeometry mu filtration solutionSpace objective project
    trajectory meanSubgradient noise bias radius xstar |>.squaredDistance_nonexpansive

/-- A finite-coordinate Appendix Theorem 5 feasible set is compact. -/
theorem AppendixTheorem5Hypotheses.compact_solutionSpace
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5Hypotheses mu filtration solutionSpace objective project
      trajectory meanSubgradient noise bias radius xstar) :
    IsCompact solutionSpace :=
  h.euclideanProjectionSourceGeometry mu filtration solutionSpace objective project
    trajectory meanSubgradient noise bias radius xstar |>.compact_solutionSpace

/--
Measurability and integrability data needed to interpret Appendix Theorem 5 on
an actual probability space.  The printed theorem uses conditional
expectations and almost-sure statements, so these are its standard
well-definedness conditions made explicit for Lean.  They are separate from
the displayed analytic bounds in `AppendixTheorem5Hypotheses` and contain no
convergence conclusion.
-/
structure AppendixTheorem5ExecutionRegularity
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ) where
  objective_gap_adapted : StronglyAdapted filtration
    (fun t omega => objective (trajectory t omega) - objective xstar)
  potential_integrable : ∀ t, Integrable
    (fun omega => AppliedModelingLib.FiniteDimensionalNorms.l2Sq
      (fun i => trajectory t omega i - xstar i)) mu
  objective_gap_integrable : ∀ t, Integrable
    (fun omega => objective (trajectory t omega) - objective xstar) mu
  noise_product_integrable : ∀ t i, Integrable
    (fun omega => (trajectory t omega i - xstar i) * noise t omega i) mu
  distanceBound : ℝ
  distanceBound_nonneg : 0 ≤ distanceBound
  distance_bound : ∀ t, ∀ᵐ omega ∂mu,
    AppliedModelingLib.FiniteDimensionalNorms.l2
      (fun i => trajectory t omega i - xstar i) ≤ distanceBound

/--
The source-facing Appendix Theorem 5 conditions and their explicit
well-definedness data instantiate the reusable projected stochastic
subgradient execution.  This is a source-to-library bridge only: the
almost-sure convergence result itself is supplied by the generic library
theorem for the resulting execution.
-/
noncomputable def AppendixTheorem5ExecutionRegularity.toProjectedSSGMExecution
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5Hypotheses mu filtration solutionSpace objective project
      trajectory meanSubgradient noise bias radius xstar)
    (R : AppendixTheorem5ExecutionRegularity mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar) :
    AppliedModelingLib.Optimization.ProjectedStochasticSubgradientExecution Coord := by
  letI := mOmega
  have hproject_nonexpansive :=
    h.project_nonexpansive mu filtration solutionSpace objective project
      trajectory meanSubgradient noise bias radius xstar
  have hcompact :=
    h.compact_solutionSpace mu filtration solutionSpace objective project
      trajectory meanSubgradient noise bias radius xstar
  let C1 : ℝ := Classical.choose h.bounded_subgradients
  have hC1 : 0 ≤ C1 ∧
      (∀ t, ∀ᵐ omega ∂mu,
        finiteCoordinateNorm SourceNorm.l2 (meanSubgradient t omega) ≤ C1) ∧
      (∀ x, x ∈ solutionSpace → ∃ g,
        FiniteSubgradientWithinAt objective solutionSpace x g ∧
          finiteCoordinateNorm SourceNorm.l2 g ≤ C1) :=
    Classical.choose_spec h.bounded_subgradients
  let C2 : ℝ := Classical.choose h.bounded_noise_energy
  have hC2 : 0 ≤ C2 ∧ ∀ t,
      mu[fun omega => finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2
        | filtration t] ≤ᵐ[mu] fun _ => C2 :=
    Classical.choose_spec h.bounded_noise_energy
  let biasBound : ℝ := Classical.choose h.bounded_bias
  have hbias : 0 ≤ biasBound ∧ ∀ t,
      finiteCoordinateNorm SourceNorm.l2 (bias t) ≤ biasBound :=
    Classical.choose_spec h.bounded_bias
  refine
    { Ω := Omega
      measurableSpace := mOmega
      μ := mu
      probability := inferInstance
      filtration := filtration
      trajectory := trajectory
      meanSubgradient := meanSubgradient
      noise := noise
      bias := bias
      radius := radius
      solutionSpace := solutionSpace
      objective := objective
      project := project
      target := xstar
      target_mem_solutionSpace := h.target_mem_solutionSpace
      project_nonexpansive := hproject_nonexpansive
      trajectory_adapted := h.trajectory_adapted
      objective_gap_adapted := R.objective_gap_adapted
      potential_integrable := R.potential_integrable
      objective_gap_integrable := R.objective_gap_integrable
      noise_product_integrable := R.noise_product_integrable
      noise_coordinate_integrable := h.noise_coordinate_integrable
      noise_mean_zero := h.noise_mean_zero
      noise_energy_integrable := ?_
      C1 := C1
      C2 := C2
      distanceBound := R.distanceBound
      C1_nonneg := hC1.1
      C2_nonneg := hC2.1
      distanceBound_nonneg := R.distanceBound_nonneg
      noise_energy_bound := ?_
      update := h.update
      subgradient := ?_
      gradient_bound := ?_
      distance_bound := R.distance_bound
      radius_nonneg := ?_
      biasBound := biasBound
      biasBound_nonneg := hbias.1
      bias_bound := hbias.2
      step_bias_summable := ?_
      radius_sq_summable := h.step_sizes.2.1
      radius_diverges := h.step_sizes.2.2
      trajectory_mem_solutionSpace := ?_
      compact_solutionSpace := hcompact
      subgradient_exists_bounded := ?_
      target_minimizes := h.target_minimizes
      target_unique := h.target_unique }
  · intro t
    simpa [finiteCoordinateNorm, SourceNorm.l2,
      AppliedModelingLib.FiniteDimensionalNorms.normL2_sq_eq_normL2Sq] using
      h.noise_energy_integrable t
  · intro t
    simpa [finiteCoordinateNorm, SourceNorm.l2,
      AppliedModelingLib.FiniteDimensionalNorms.normL2_sq_eq_normL2Sq] using hC2.2 t
  · intro t
    filter_upwards [h.trajectory_subgradient t] with omega homega
    exact homega.2
  · intro t
    exact hC1.2.1 t
  · intro t
    exact le_of_lt (h.step_sizes.1 (t + 1) (Nat.succ_pos t))
  · simpa [finiteCoordinateNorm, SourceNorm.l2] using h.step_bias_summable
  · exact ae_all_iff.2 fun t =>
      (h.trajectory_subgradient t).mono fun _ homega => homega.1
  · intro x hx
    rcases hC1.2.2 x hx with ⟨g, hg, hbound⟩
    exact ⟨g, hg, hbound⟩

/--
The source-facing Appendix Theorem 5 hypotheses, together with the explicit
well-definedness data for their stochastic process, imply almost-sure
convergence by the reusable projected stochastic-subgradient theorem.
-/
theorem AppendixTheorem5ExecutionRegularity.ae_tendsto
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5Hypotheses mu filtration solutionSpace objective project
      trajectory meanSubgradient noise bias radius xstar)
    (R : AppendixTheorem5ExecutionRegularity mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar) :
    ∀ᵐ omega ∂mu, Tendsto (fun t => trajectory t omega) atTop (nhds xstar) := by
  let S := R.toProjectedSSGMExecution mu filtration solutionSpace objective project
    trajectory meanSubgradient noise bias radius xstar h
  convert S.ae_tendsto using 1

/--
Appendix Theorem 5 with the source's adapted random bias process.  The
displayed analytic hypotheses are unchanged from the printed theorem; unlike
the deterministic specialization above, the update and both bias bounds are
stated on sample paths.
-/
structure AppendixTheorem5AdaptedBiasHypotheses
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise bias : ℕ → Omega → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ) : Prop where
  solutionSpace_nonempty : solutionSpace.Nonempty
  solutionSpace_bounded : Bornology.IsBounded solutionSpace
  solutionSpace_closed : IsClosed solutionSpace
  solutionSpace_convex : Convex ℝ solutionSpace
  objective_convex : ConvexOn ℝ solutionSpace objective
  target_mem_solutionSpace : xstar ∈ solutionSpace
  target_minimizes : IsMinOn objective solutionSpace xstar
  target_unique : ∀ y, y ∈ solutionSpace → objective y = objective xstar → y = xstar
  step_sizes : SSGMStepSizeConditions radius
  closest_point_projection : ∀ y,
    project y ∈ solutionSpace ∧
      IsMinOn (fun x => finiteCoordinateDistance SourceNorm.l2 x y)
        solutionSpace (project y)
  update : ∀ t, ∀ᵐ omega ∂mu,
    trajectory (t + 1) omega =
      project (fun i => trajectory t omega i - radius (t + 1) *
        (meanSubgradient t omega i + noise t omega i + bias t omega i))
  trajectory_adapted : ∀ i,
    StronglyAdapted filtration (fun t omega => trajectory t omega i)
  bias_adapted : ∀ i,
    StronglyAdapted filtration (fun t omega => bias t omega i)
  trajectory_subgradient : ∀ t, ∀ᵐ omega ∂mu,
    trajectory t omega ∈ solutionSpace ∧
      FiniteSubgradientWithinAt objective solutionSpace (trajectory t omega)
        (meanSubgradient t omega)
  bounded_subgradients : ∃ C1 : ℝ, 0 ≤ C1 ∧
    (∀ t, ∀ᵐ omega ∂mu,
      finiteCoordinateNorm SourceNorm.l2 (meanSubgradient t omega) ≤ C1) ∧
    (∀ x, x ∈ solutionSpace → ∃ g,
      FiniteSubgradientWithinAt objective solutionSpace x g ∧
        finiteCoordinateNorm SourceNorm.l2 g ≤ C1)
  noise_coordinate_integrable : ∀ t i,
    Integrable (fun omega => noise t omega i) mu
  noise_mean_zero : ∀ t i,
    mu[fun omega => noise t omega i | filtration t] =ᵐ[mu] 0
  noise_energy_integrable : ∀ t,
    Integrable (fun omega => finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2) mu
  bounded_noise_energy : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ t,
    mu[fun omega => finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2
      | filtration t] ≤ᵐ[mu] fun _ => C2
  bounded_bias : ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ t, ∀ᵐ omega ∂mu,
    finiteCoordinateNorm SourceNorm.l2 (bias t omega) ≤ C3
  step_bias_summable : ∀ᵐ omega ∂mu,
    Summable (fun t => radius (t + 1) *
      finiteCoordinateNorm SourceNorm.l2 (bias t omega))

/--
Distance and noise-product data for the adapted-bias execution. Compact
source geometry, adapted states and coordinate-integrable noise construct
these data; no noise-increment history is required.
-/
structure AppendixTheorem5AdaptedBiasRegularity
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise bias : ℕ → Omega → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ) where
  noise_product_integrable : ∀ t i, Integrable
    (fun omega => (trajectory t omega i - xstar i) * noise t omega i) mu
  distanceBound : ℝ
  distanceBound_nonneg : 0 ≤ distanceBound
  distance_bound : ∀ t, ∀ᵐ omega ∂mu,
    AppliedModelingLib.FiniteDimensionalNorms.l2
      (fun i => trajectory t omega i - xstar i) ≤ distanceBound

/-- Compact source geometry and integrable noise construct the distance and
noise-product regularity used by the conditional-potential proof. -/
noncomputable def AppendixTheorem5AdaptedBiasHypotheses.executionRegularity
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ)) (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise bias : ℕ → Omega → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5AdaptedBiasHypotheses mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar) :
    AppendixTheorem5AdaptedBiasRegularity mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar := by
  letI := mOmega
  have hcompact : IsCompact solutionSpace :=
    FiniteDimensionalNorms.isCompact_of_isClosed_of_bounded
      h.solutionSpace_closed h.solutionSpace_bounded
  have hexists := hcompact.exists_isMaxOn h.solutionSpace_nonempty
    (FiniteDimensionalNorms.continuous_l2_sub xstar).continuousOn
  let u := Classical.choose hexists
  have hu := (Classical.choose_spec hexists).1
  have hmax := (Classical.choose_spec hexists).2
  let D : ℝ := FiniteDimensionalNorms.l2 (fun i => u i - xstar i)
  have hD : ∀ y, y ∈ solutionSpace →
      FiniteDimensionalNorms.l2 (fun i => y i - xstar i) ≤ D := hmax
  refine { distanceBound := D
           distanceBound_nonneg := FiniteDimensionalNorms.normL2_nonneg _
           distance_bound := ?_
           noise_product_integrable := ?_ }
  · intro t i
    have hstate : StronglyMeasurable
        (fun omega => trajectory t omega i - xstar i) :=
      ((h.trajectory_adapted i t).mono (filtration.le t)).sub stronglyMeasurable_const
    apply ((h.noise_coordinate_integrable t i).norm.const_mul D).mono'
      (hstate.aestronglyMeasurable.mul
        (h.noise_coordinate_integrable t i).aestronglyMeasurable)
    filter_upwards [h.trajectory_subgradient t] with omega homega
    have hcoordinate : |trajectory t omega i - xstar i| ≤ D :=
      (FiniteDimensionalNorms.normL2_coord_abs_le
        (fun j => trajectory t omega j - xstar j) i).trans (hD _ homega.1)
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right hcoordinate (abs_nonneg (noise t omega i))
  · intro t
    filter_upwards [h.trajectory_subgradient t] with omega homega
    exact hD _ homega.1

/--
The pointwise descent estimate behind the adapted-bias version of Appendix
Theorem 5.  Crucially, the linear bias term remains a realized sample-path
increment; replacing it by the uniform envelope would give a non-summable
multiple of `radius`.
-/
theorem AppendixTheorem5AdaptedBiasHypotheses.raw_descent
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise bias : ℕ → Omega → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5AdaptedBiasHypotheses mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar)
    (R : AppendixTheorem5AdaptedBiasRegularity mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ t, ∀ᵐ omega ∂mu,
      AppliedModelingLib.FiniteDimensionalNorms.l2Sq
        (fun i => trajectory (t + 1) omega i - xstar i) ≤
        AppliedModelingLib.FiniteDimensionalNorms.l2Sq
          (fun i => trajectory t omega i - xstar i) -
          2 * radius (t + 1) *
            (objective (trajectory t omega) - objective xstar) -
          2 * radius (t + 1) * AppliedModelingLib.FiniteDimensionalNorms.dot
            (noise t omega) (fun i => trajectory t omega i - xstar i) +
          2 * radius (t + 1) * R.distanceBound *
            AppliedModelingLib.FiniteDimensionalNorms.l2 (bias t omega) +
          3 * radius (t + 1) ^ 2 *
            (C1 ^ 2 + AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) +
              AppliedModelingLib.FiniteDimensionalNorms.l2Sq (bias t omega)) := by
  letI := mOmega
  obtain ⟨C1, hC1_nonneg, hC1⟩ := h.bounded_subgradients
  refine ⟨C1, hC1_nonneg, ?_⟩
  have hproject : AppliedModelingLib.Optimization.SquaredDistanceNonexpansiveOn
      solutionSpace project := by
    apply AppliedModelingLib.Optimization.euclideanProjection_squaredDistanceNonexpansive
      h.solutionSpace_convex
    intro y
    simpa [finiteCoordinateDistance, finiteCoordinateNorm, SourceNorm.l2,
      AppliedModelingLib.FiniteDimensionalNorms.l2] using h.closest_point_projection y
  intro t
  filter_upwards [h.update t, h.trajectory_subgradient t, R.distance_bound t,
      hC1.1 t] with omega hupdate hsub hdistance hselected_bound
  have hgradient_bound :
      AppliedModelingLib.FiniteDimensionalNorms.l2 (meanSubgradient t omega) ≤ C1 := by
    simpa [finiteCoordinateNorm, SourceNorm.l2] using
      hselected_bound
  have hradius : 0 ≤ radius (t + 1) :=
    le_of_lt (h.step_sizes.1 (t + 1) (Nat.succ_pos t))
  have hstep :=
    AppliedModelingLib.Optimization.l2Sq_projected_subgradient_noise_bias_step_le_bounded
      (noise := noise t omega) (bias := bias t omega) hproject hsub.2
      h.target_mem_solutionSpace hradius hgradient_bound hdistance
  simpa [hupdate] using hstep

/--
The weighted centered-noise term in Appendix Theorem 5 has an almost-surely
convergent partial sum.  This is the explicit finite-dimensional martingale
orthogonality calculation supplied by the source's conditional C2 bound and
the feasible-distance envelope.
-/
theorem AppendixTheorem5AdaptedBiasHypotheses.noise_dot_ae_tendsto
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise bias : ℕ → Omega → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5AdaptedBiasHypotheses mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar)
    (R : AppendixTheorem5AdaptedBiasRegularity mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar)
    (hadapted : StronglyAdapted filtration
      (fun k omega => ∑ t ∈ Finset.range k,
        -(2 * radius (t + 1)) * AppliedModelingLib.FiniteDimensionalNorms.dot
          (noise t omega) (fun i => trajectory t omega i - xstar i))) :
    ∀ᵐ omega ∂mu, ∃ limit : ℝ,
      Tendsto (fun k => ∑ t ∈ Finset.range k,
        -(2 * radius (t + 1)) * AppliedModelingLib.FiniteDimensionalNorms.dot
          (noise t omega) (fun i => trajectory t omega i - xstar i))
        atTop (nhds limit) := by
  letI := mOmega
  let Y : ℕ → Omega → ℝ := fun t omega =>
    -(2 * radius (t + 1)) * AppliedModelingLib.FiniteDimensionalNorms.dot
      (noise t omega) (fun i => trajectory t omega i - xstar i)
  have hY_centered : ∀ t, mu[Y t | filtration t] =ᵐ[mu] 0 := by
    intro t
    have hdot :
        mu[fun omega => AppliedModelingLib.FiniteDimensionalNorms.dot
          (noise t omega) (fun i => trajectory t omega i - xstar i)
          | filtration t] =ᵐ[mu] 0 := by
      apply AppliedModelingLib.Optimization.condExp_finiteDot_eq_zero_of_coordinatewise
      · intro i
        exact (h.trajectory_adapted i t).sub stronglyMeasurable_const
      · intro i
        simpa [mul_comm] using R.noise_product_integrable t i
      · exact h.noise_coordinate_integrable t
      · exact h.noise_mean_zero t
    calc
      mu[Y t | filtration t] =ᵐ[mu]
          (-(2 * radius (t + 1))) •
            mu[fun omega => AppliedModelingLib.FiniteDimensionalNorms.dot
              (noise t omega) (fun i => trajectory t omega i - xstar i)
              | filtration t] := by
            simpa [Y, Pi.smul_apply, smul_eq_mul] using
              (condExp_smul (μ := mu) (-(2 * radius (t + 1)))
                (fun omega => AppliedModelingLib.FiniteDimensionalNorms.dot
                  (noise t omega) (fun i => trajectory t omega i - xstar i))
                (filtration t))
      _ =ᵐ[mu] 0 := by
        filter_upwards [hdot] with omega hzero
        simp [hzero]
  rcases h.bounded_noise_energy with ⟨C2, hC2_nonneg, hC2⟩
  have hnoise_energy_integrable : ∀ t,
      Integrable (fun omega =>
        AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega)) mu := by
    intro t
    simpa [finiteCoordinateNorm, SourceNorm.l2,
      AppliedModelingLib.FiniteDimensionalNorms.normL2_sq_eq_normL2Sq] using
      h.noise_energy_integrable t
  have hnoise_energy_bound : ∀ t,
      mu[fun omega => AppliedModelingLib.FiniteDimensionalNorms.l2Sq
        (noise t omega) | filtration t] ≤ᵐ[mu] fun _ => C2 := by
    intro t
    simpa [finiteCoordinateNorm, SourceNorm.l2,
      AppliedModelingLib.FiniteDimensionalNorms.normL2_sq_eq_normL2Sq] using hC2 t
  have hnoise_integral_le : ∀ t,
      (∫ omega, AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) ∂mu) ≤ C2 := by
    intro t
    calc
      (∫ omega, AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) ∂mu) =
          ∫ omega, mu[fun omega =>
            AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega)
            | filtration t] omega ∂mu := by
              exact (integral_condExp (μ := mu)
                (f := fun omega => AppliedModelingLib.FiniteDimensionalNorms.l2Sq
                  (noise t omega)) (m := filtration t) (m₀ := mOmega)
                (filtration.le t)).symm
      _ ≤ ∫ _omega : Omega, C2 ∂mu := by
            exact integral_mono_ae integrable_condExp (integrable_const C2)
              (hnoise_energy_bound t)
      _ = C2 := by simp
  let secondBound : ℕ → ℝ := fun t =>
    4 * radius (t + 1) ^ 2 * R.distanceBound ^ 2 * C2
  have hY_sq_point : ∀ t, ∀ᵐ omega ∂mu,
      (Y t omega) ^ 2 ≤
        (4 * radius (t + 1) ^ 2 * R.distanceBound ^ 2) *
          AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) := by
    intro t
    filter_upwards [R.distance_bound t] with omega hdistance
    have hdot_sq := AppliedModelingLib.FiniteDimensionalNorms.dot_sq_le_l2Sq_mul_l2Sq
      (noise t omega) (fun i => trajectory t omega i - xstar i)
    have hdistance_sq :
        AppliedModelingLib.FiniteDimensionalNorms.l2
          (fun i => trajectory t omega i - xstar i) ^ 2 ≤ R.distanceBound ^ 2 :=
      (sq_le_sq₀ (AppliedModelingLib.FiniteDimensionalNorms.normL2_nonneg _)
        R.distanceBound_nonneg).mpr hdistance
    have hscaled :
        4 * radius (t + 1) ^ 2 *
            AppliedModelingLib.FiniteDimensionalNorms.dot (noise t omega)
              (fun i => trajectory t omega i - xstar i) ^ 2 ≤
          4 * radius (t + 1) ^ 2 *
            (AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) *
              AppliedModelingLib.FiniteDimensionalNorms.l2Sq
                (fun i => trajectory t omega i - xstar i)) := by
      exact mul_le_mul_of_nonneg_left hdot_sq (by positivity)
    calc
      (Y t omega) ^ 2 =
          4 * radius (t + 1) ^ 2 *
            AppliedModelingLib.FiniteDimensionalNorms.dot (noise t omega)
              (fun i => trajectory t omega i - xstar i) ^ 2 := by
                dsimp [Y]
                ring
      _ ≤ 4 * radius (t + 1) ^ 2 *
            (AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) *
              AppliedModelingLib.FiniteDimensionalNorms.l2Sq
                (fun i => trajectory t omega i - xstar i)) := hscaled
      _ ≤ 4 * radius (t + 1) ^ 2 *
            (AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) *
              R.distanceBound ^ 2) := by
                apply mul_le_mul_of_nonneg_left
                · exact mul_le_mul_of_nonneg_left
                    (by simpa [← AppliedModelingLib.FiniteDimensionalNorms.normL2_sq_eq_normL2Sq]
                      using hdistance_sq)
                    (AppliedModelingLib.FiniteDimensionalNorms.normL2Sq_nonneg _)
                · positivity
      _ = (4 * radius (t + 1) ^ 2 * R.distanceBound ^ 2) *
            AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) := by ring
  have hY_sq_integrable : ∀ t, Integrable (fun omega => (Y t omega) ^ 2) mu := by
    intro t
    have hdot_integrable : Integrable (fun omega =>
        AppliedModelingLib.FiniteDimensionalNorms.dot (noise t omega)
          (fun i => trajectory t omega i - xstar i)) mu := by
      simpa [AppliedModelingLib.FiniteDimensionalNorms.dot, mul_comm] using
        integrable_finset_sum (Finset.univ : Finset Coord)
          (fun i _hi => R.noise_product_integrable t i)
    refine Integrable.mono'
      ((hnoise_energy_integrable t).const_mul
        (4 * radius (t + 1) ^ 2 * R.distanceBound ^ 2)) ?_ ?_
    · convert
        ((hdot_integrable.const_mul (-(2 * radius (t + 1)))).aestronglyMeasurable.pow 2)
        using 1
    · filter_upwards [hY_sq_point t] with omega hpoint
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint
  have hY_memLp : ∀ t, MemLp (Y t) 2 mu := by
    intro t
    apply (memLp_two_iff_integrable_sq ?_).2 (hY_sq_integrable t)
    have hdot_integrable : Integrable (fun omega =>
        AppliedModelingLib.FiniteDimensionalNorms.dot (noise t omega)
          (fun i => trajectory t omega i - xstar i)) mu := by
      simpa [AppliedModelingLib.FiniteDimensionalNorms.dot, mul_comm] using
        integrable_finset_sum (Finset.univ : Finset Coord)
          (fun i _hi => R.noise_product_integrable t i)
    simpa [Y] using
      (hdot_integrable.const_mul (-(2 * radius (t + 1)))).aestronglyMeasurable
  have hY_second : ∀ t, (∫ omega, (Y t omega) ^ 2 ∂mu) ≤ secondBound t := by
    intro t
    calc
      (∫ omega, (Y t omega) ^ 2 ∂mu) ≤
          ∫ omega, (4 * radius (t + 1) ^ 2 * R.distanceBound ^ 2) *
            AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) ∂mu := by
              exact integral_mono_ae (hY_sq_integrable t)
                ((hnoise_energy_integrable t).const_mul _) (hY_sq_point t)
      _ = (4 * radius (t + 1) ^ 2 * R.distanceBound ^ 2) *
          ∫ omega, AppliedModelingLib.FiniteDimensionalNorms.l2Sq (noise t omega) ∂mu := by
            rw [integral_const_mul]
      _ ≤ 4 * radius (t + 1) ^ 2 * R.distanceBound ^ 2 * C2 := by
            exact mul_le_mul_of_nonneg_left (hnoise_integral_le t) (by positivity)
      _ = secondBound t := rfl
  have hsecond_nonneg : ∀ t, 0 ≤ secondBound t := by
    intro t
    dsimp [secondBound]
    positivity
  have hsecond_summable : Summable secondBound := by
    have hsquare := h.step_sizes.2.1.mul_left (4 * R.distanceBound ^ 2 * C2)
    convert hsquare using 1
    ext t
    dsimp [secondBound]
    ring
  simpa [Y] using
    (AppliedModelingLib.ae_tendsto_partial_sum_of_condExp_zero_of_summable_secondMoments
      hadapted hY_memLp hY_centered hY_second
      hsecond_summable hsecond_nonneg)

/--
The adapted squared-distance potential has a finite limit and summable
objective loss. Conditional mean-zero noise cancels in the descent bound;
the realized bias gives an adapted pathwise summable error budget.
-/
theorem AppendixTheorem5AdaptedBiasRegularity.ae_tendsto
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise bias : ℕ → Omega → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5AdaptedBiasHypotheses mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar)
    (R : AppendixTheorem5AdaptedBiasRegularity mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar) :
    ∀ᵐ omega ∂mu, Tendsto (fun t => trajectory t omega) atTop (nhds xstar) := by
  letI := mOmega
  classical
  rcases h.raw_descent mu filtration solutionSpace objective project trajectory
    meanSubgradient noise bias radius xstar R with ⟨C, hC_nonneg, hdescent⟩
  rcases h.bounded_noise_energy with ⟨C2, hC2_nonneg, hC2⟩
  rcases h.bounded_bias with ⟨C3, hC3_nonneg, hC3⟩
  rcases h.bounded_subgradients with ⟨sourceC, hsourceC_nonneg, hsourceC⟩
  have hsupports : ∀ x, x ∈ solutionSpace → ∃ g,
      AppliedModelingLib.Optimization.FiniteSubgradientOn objective solutionSpace x g ∧
        FiniteDimensionalNorms.l2 g ≤ sourceC := by
    simpa [finiteCoordinateNorm, SourceNorm.l2] using hsourceC.2
  have hcompact : IsCompact solutionSpace :=
    FiniteDimensionalNorms.isCompact_of_isClosed_of_bounded
      h.solutionSpace_closed h.solutionSpace_bounded
  have hcontinuous : ContinuousOn objective solutionSpace :=
    AppliedModelingLib.Optimization.continuousOn_of_exists_bounded_subgradientOn
      hsourceC_nonneg hsupports
  let potential : ℕ → Omega → ℝ := fun t omega =>
    FiniteDimensionalNorms.l2Sq (fun i => trajectory t omega i - xstar i)
  let gapFunction : (Coord → ℝ) → ℝ := fun y =>
    if y ∈ solutionSpace then objective y - objective xstar else 0
  let gap : ℕ → Omega → ℝ := fun t omega => gapFunction (trajectory t omega)
  let loss : ℕ → Omega → ℝ := fun t omega => 2 * radius (t + 1) * gap t omega
  let error : ℕ → Omega → ℝ := fun t omega =>
    3 * radius (t + 1) ^ 2 * (C ^ 2 + C2) +
      (2 * radius (t + 1) * R.distanceBound * FiniteDimensionalNorms.l2 (bias t omega) +
        3 * radius (t + 1) ^ 2 * FiniteDimensionalNorms.l2Sq (bias t omega))
  let noiseIncrement : ℕ → Omega → ℝ := fun t omega =>
    -(2 * radius (t + 1)) * FiniteDimensionalNorms.dot
      (noise t omega) (fun i => trajectory t omega i - xstar i)
  let noiseResidual : ℕ → Omega → ℝ := fun t omega =>
    3 * radius (t + 1) ^ 2 * (FiniteDimensionalNorms.l2Sq (noise t omega) - C2)
  have hradius : ∀ t, 0 ≤ radius (t + 1) :=
    fun t => le_of_lt (h.step_sizes.1 (t + 1) (Nat.succ_pos t))
  have hD : 0 ≤ R.distanceBound := R.distanceBound_nonneg
  have htrajectory_measurable : ∀ t,
      @Measurable Omega (Coord → ℝ) (filtration t) _ (trajectory t) := by
    intro t
    letI : MeasurableSpace Omega := filtration t
    apply measurable_pi_lambda
    intro i
    exact (h.trajectory_adapted i t).measurable
  have hpotential_adapted : StronglyAdapted filtration potential := by
    apply AppliedModelingLib.Optimization.stronglyAdapted_finiteL2Sq
    intro i
    exact (h.trajectory_adapted i).sub (fun _ => stronglyMeasurable_const)
  have hgapFunction : Measurable gapFunction := by
    have hcontGap : ContinuousOn (fun y => objective y - objective xstar) solutionSpace :=
      hcontinuous.sub continuousOn_const
    have hmeas := hcontGap.measurable_piecewise
      (continuousOn_const : ContinuousOn (fun _ : Coord → ℝ => (0 : ℝ)) solutionSpaceᶜ)
      h.solutionSpace_closed.measurableSet
    simpa [gapFunction, Set.piecewise] using hmeas
  have hgap_adapted : StronglyAdapted filtration gap := by
    intro t
    exact (hgapFunction.comp (htrajectory_measurable t)).stronglyMeasurable
  have hgap_eq : ∀ t, gap t =ᵐ[mu] fun omega =>
      objective (trajectory t omega) - objective xstar := by
    intro t
    filter_upwards [h.trajectory_subgradient t] with omega homega
    simp [gap, gapFunction, homega.1]
  have hbias_sq_adapted : StronglyAdapted filtration
      (fun t omega => FiniteDimensionalNorms.l2Sq (bias t omega)) := by
    apply AppliedModelingLib.Optimization.stronglyAdapted_finiteL2Sq
    exact h.bias_adapted
  have hbias_norm_adapted : StronglyAdapted filtration
      (fun t omega => FiniteDimensionalNorms.l2 (bias t omega)) := by
    intro t
    exact Real.continuous_sqrt.comp_stronglyMeasurable (hbias_sq_adapted t)
  have herror_adapted : StronglyAdapted filtration error := by
    intro t
    exact stronglyMeasurable_const.add
      (((hbias_norm_adapted t).const_mul (2 * radius (t + 1) * R.distanceBound)).add
        ((hbias_sq_adapted t).const_mul (3 * radius (t + 1) ^ 2)))
  have hloss_adapted : StronglyAdapted filtration loss := by
    intro t
    exact (hgap_adapted t).const_mul _
  have hpotential_nonneg : ∀ t, ∀ omega, 0 ≤ potential t omega :=
    fun _ _ => FiniteDimensionalNorms.normL2Sq_nonneg _
  have herror_nonneg : ∀ t, ∀ omega, 0 ≤ error t omega := by
    intro t omega
    have hb := FiniteDimensionalNorms.normL2_nonneg (bias t omega)
    have hbs := FiniteDimensionalNorms.normL2Sq_nonneg (bias t omega)
    have hr := hradius t
    dsimp [error]
    positivity
  have hpotential_integrable : ∀ t, Integrable (potential t) mu := by
    intro t
    apply (integrable_const (R.distanceBound ^ 2)).mono'
      ((hpotential_adapted t).mono (filtration.le t)).aestronglyMeasurable
    filter_upwards [R.distance_bound t] with omega hdistance
    rw [Real.norm_of_nonneg (hpotential_nonneg t omega)]
    dsimp [potential]
    rw [← FiniteDimensionalNorms.normL2_sq_eq_normL2Sq]
    exact (sq_le_sq₀ (FiniteDimensionalNorms.normL2_nonneg _) hD).mpr hdistance
  have hgap_integrable : ∀ t, Integrable (gap t) mu := by
    intro t
    apply (integrable_const (sourceC * R.distanceBound)).mono'
      ((hgap_adapted t).mono (filtration.le t)).aestronglyMeasurable
    filter_upwards [h.trajectory_subgradient t, R.distance_bound t, hgap_eq t]
      with omega htrajectory hdistance hgap
    rw [Real.norm_eq_abs, hgap]
    exact (AppliedModelingLib.Optimization.abs_sub_objective_le_l2_of_exists_bounded_subgradientOn
      hsourceC_nonneg hsupports htrajectory.1 h.target_mem_solutionSpace).trans
        (mul_le_mul_of_nonneg_left hdistance hsourceC_nonneg)
  have hloss_integrable : ∀ t, Integrable (loss t) mu := by
    intro t
    exact (hgap_integrable t).const_mul _
  have herror_integrable : ∀ t, Integrable (error t) mu := by
    intro t
    apply (integrable_const (3 * radius (t + 1) ^ 2 * (C ^ 2 + C2) +
        2 * radius (t + 1) * R.distanceBound * C3 +
        3 * radius (t + 1) ^ 2 * C3 ^ 2)).mono'
      ((herror_adapted t).mono (filtration.le t)).aestronglyMeasurable
    filter_upwards [hC3 t] with omega hbias
    have hsquare : FiniteDimensionalNorms.l2Sq (bias t omega) ≤ C3 ^ 2 := by
      rw [← FiniteDimensionalNorms.normL2_sq_eq_normL2Sq]
      exact (sq_le_sq₀ (FiniteDimensionalNorms.normL2_nonneg _) hC3_nonneg).mpr hbias
    rw [Real.norm_of_nonneg (herror_nonneg t omega)]
    have hlinear : 2 * radius (t + 1) * R.distanceBound *
        FiniteDimensionalNorms.l2 (bias t omega) ≤
        2 * radius (t + 1) * R.distanceBound * C3 :=
      mul_le_mul_of_nonneg_left hbias
        (mul_nonneg (mul_nonneg (by norm_num) (hradius t)) hD)
    have hquadratic : 3 * radius (t + 1) ^ 2 *
        FiniteDimensionalNorms.l2Sq (bias t omega) ≤
        3 * radius (t + 1) ^ 2 * C3 ^ 2 :=
      mul_le_mul_of_nonneg_left hsquare (by positivity)
    dsimp [error]
    linarith
  have hloss_nonneg : ∀ t, ∀ᵐ omega ∂mu, 0 ≤ loss t omega := by
    intro t
    filter_upwards [h.trajectory_subgradient t, hgap_eq t] with omega htrajectory hgap
    dsimp [loss]
    rw [hgap]
    exact mul_nonneg (mul_nonneg (by norm_num) (hradius t))
      (sub_nonneg.mpr (h.target_minimizes htrajectory.1))
  have hnoise_energy_integrable : ∀ t, Integrable
      (fun omega => FiniteDimensionalNorms.l2Sq (noise t omega)) mu := by
    intro t
    simpa [finiteCoordinateNorm, SourceNorm.l2,
      FiniteDimensionalNorms.normL2_sq_eq_normL2Sq] using h.noise_energy_integrable t
  have hnoise_integrable : ∀ t, Integrable (noiseIncrement t) mu := by
    intro t
    simpa [noiseIncrement, FiniteDimensionalNorms.dot, mul_comm] using
      ((integrable_finset_sum (Finset.univ : Finset Coord)
        (fun i _ => R.noise_product_integrable t i)).const_mul (-(2 * radius (t + 1))))
  have hresidual_integrable : ∀ t, Integrable (noiseResidual t) mu := by
    intro t
    exact ((hnoise_energy_integrable t).sub (integrable_const C2)).const_mul _
  have hnoise_centered : ∀ t, mu[noiseIncrement t | filtration t] =ᵐ[mu] 0 := by
    intro t
    have hdot : mu[fun omega => FiniteDimensionalNorms.dot
        (noise t omega) (fun i => trajectory t omega i - xstar i)
        | filtration t] =ᵐ[mu] 0 := by
      apply AppliedModelingLib.Optimization.condExp_finiteDot_eq_zero_of_coordinatewise
      · intro i
        exact (h.trajectory_adapted i t).sub stronglyMeasurable_const
      · intro i
        simpa [mul_comm] using R.noise_product_integrable t i
      · exact h.noise_coordinate_integrable t
      · exact h.noise_mean_zero t
    calc
      mu[noiseIncrement t | filtration t] =ᵐ[mu]
          (-(2 * radius (t + 1))) •
            mu[fun omega => FiniteDimensionalNorms.dot
              (noise t omega) (fun i => trajectory t omega i - xstar i)
              | filtration t] := by
        simpa [noiseIncrement, Pi.smul_apply, smul_eq_mul] using
          (condExp_smul (μ := mu) (-(2 * radius (t + 1)))
            (fun omega => FiniteDimensionalNorms.dot
              (noise t omega) (fun i => trajectory t omega i - xstar i)) (filtration t))
      _ =ᵐ[mu] 0 := by
        filter_upwards [hdot] with omega hz
        simp [hz]
  have hresidual_nonpos : ∀ t,
      mu[noiseResidual t | filtration t] ≤ᵐ[mu] 0 := by
    intro t
    have hscale := condExp_smul (μ := mu) (3 * radius (t + 1) ^ 2)
      (fun omega => FiniteDimensionalNorms.l2Sq (noise t omega) - C2) (filtration t)
    have hsub := condExp_sub (hnoise_energy_integrable t) (integrable_const C2) (filtration t)
    have henergy : mu[fun omega => FiniteDimensionalNorms.l2Sq (noise t omega)
        | filtration t] ≤ᵐ[mu] fun _ => C2 := by
      simpa [finiteCoordinateNorm, SourceNorm.l2,
        FiniteDimensionalNorms.normL2_sq_eq_normL2Sq] using hC2 t
    filter_upwards [hscale, hsub, henergy] with omega hscale hsub henergy
    simp only [Pi.smul_apply, smul_eq_mul, condExp_const (filtration.le t)] at hscale hsub
    change mu[(3 * radius (t + 1) ^ 2) •
      (fun omega => FiniteDimensionalNorms.l2Sq (noise t omega) - C2)
      | filtration t] omega ≤ 0
    rw [hscale]
    change 3 * radius (t + 1) ^ 2 *
      mu[(fun omega => FiniteDimensionalNorms.l2Sq (noise t omega)) -
        (fun _ => C2) | filtration t] omega ≤ 0
    rw [hsub]
    simp only [Pi.sub_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr henergy)
  have hstep : ∀ t, mu[potential (t + 1) | filtration t] ≤ᵐ[mu]
      fun omega => potential t omega + error t omega - loss t omega := by
    intro t
    let base : Omega → ℝ := fun omega => potential t omega + error t omega - loss t omega
    have hbase_integrable : Integrable base mu :=
      ((hpotential_integrable t).add (herror_integrable t)).sub (hloss_integrable t)
    have hbase_adapted : StronglyMeasurable[filtration t] base :=
      ((hpotential_adapted t).add (herror_adapted t)).sub (hloss_adapted t)
    have hraw : potential (t + 1) ≤ᵐ[mu]
        fun omega => base omega + noiseIncrement t omega + noiseResidual t omega := by
      filter_upwards [hdescent t, hgap_eq t] with omega hd hg
      dsimp [potential, base, error, loss, noiseIncrement, noiseResidual]
      rw [hg]
      nlinarith [hd]
    have hc := condExp_mono (m := filtration t) (hpotential_integrable (t + 1))
      ((hbase_integrable.add (hnoise_integrable t)).add (hresidual_integrable t)) hraw
    have hsum1 := condExp_add (hbase_integrable.add (hnoise_integrable t))
      (hresidual_integrable t) (filtration t)
    have hsum2 := condExp_add hbase_integrable (hnoise_integrable t) (filtration t)
    have hbase : mu[base | filtration t] = base :=
      condExp_of_stronglyMeasurable (filtration.le t) hbase_adapted hbase_integrable
    filter_upwards [hc, hsum1, hsum2, hnoise_centered t, hresidual_nonpos t]
      with omega hc hsum1 hsum2 hnoise hresidual
    rw [hsum1] at hc
    simp only [Pi.add_apply, Pi.zero_apply] at hc hsum2 hnoise hresidual
    rw [hsum2, hbase] at hc
    dsimp [base] at hc
    linarith
  have hdet_summable : Summable (fun t => 3 * radius (t + 1) ^ 2 * (C ^ 2 + C2)) := by
    convert h.step_sizes.2.1.mul_left (3 * (C ^ 2 + C2)) using 1
    ext t
    ring
  have hbias_summable := ae_summable_randomBiasError_of_ae_summable_step
    mu radius (fun omega t => bias t omega) R.distanceBound C3 h.step_sizes.2.1
    hC3_nonneg (by simpa using h.step_bias_summable) (ae_all_iff.2 hC3)
  have herror_summable : ∀ᵐ omega ∂mu, Summable (fun t => error t omega) := by
    filter_upwards [hbias_summable] with omega hb
    exact hdet_summable.add hb
  have hconclusions := ae_tendsto_potential_and_summable_loss_of_random_condExp_descent
    hpotential_adapted hloss_adapted herror_adapted hpotential_integrable
    hloss_integrable herror_integrable
    (fun t => Filter.Eventually.of_forall (hpotential_nonneg t)) hloss_nonneg
    (fun t => Filter.Eventually.of_forall (herror_nonneg t)) hstep herror_summable
  have hpotential_tendsto : ∀ᵐ omega ∂mu, ∃ limit : ℝ,
      Tendsto (fun t => potential t omega) atTop (nhds limit) :=
    hconclusions.mono (fun _ hc => hc.1)
  have hloss_summable : ∀ᵐ omega ∂mu, Summable (fun t => loss t omega) :=
    hconclusions.mono (fun _ hc => hc.2)
  have htrajectory_mem : ∀ᵐ omega ∂mu, ∀ t, trajectory t omega ∈ solutionSpace :=
    ae_all_iff.2 fun t => (h.trajectory_subgradient t).mono fun _ htrajectory => htrajectory.1
  have hloss_separation : ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ ∀ t omega,
        trajectory t omega ∈ solutionSpace → epsilon ≤ potential t omega →
          delta * radius (t + 1) ≤ loss t omega := by
    intro epsilon hepsilon
    rcases AppliedModelingLib.FiniteDimensionalNorms.exists_pos_le_objective_gap_of_isCompact_of_continuousOn_of_unique_min
      hcompact hcontinuous h.target_minimizes h.target_unique epsilon hepsilon with
        ⟨delta, hdelta_pos, hgap⟩
    refine ⟨2 * delta, mul_pos (by norm_num) hdelta_pos, ?_⟩
    intro t omega hmem hpotential
    have hgap_value := hgap (trajectory t omega) hmem hpotential
    dsimp [loss, gap, gapFunction]
    rw [if_pos hmem]
    have hfactor_nonneg : 0 ≤ 2 * radius (t + 1) :=
      mul_nonneg (by norm_num) (le_of_lt (h.step_sizes.1 (t + 1) (Nat.succ_pos t)))
    have hscale := mul_le_mul_of_nonneg_left hgap_value hfactor_nonneg
    nlinarith
  have hpotential_zero :=
    AppliedModelingLib.Optimization.ae_tendsto_potential_zero_of_tendsto_and_summable_of_ae_valid_loss_separation
      (fun t => Filter.Eventually.of_forall (hpotential_nonneg t))
      hpotential_tendsto hloss_summable
      (fun t => le_of_lt (h.step_sizes.1 (t + 1) (Nat.succ_pos t)))
      h.step_sizes.2.2 htrajectory_mem hloss_separation
  filter_upwards [hpotential_zero] with omega hzero
  exact AppliedModelingLib.FiniteDimensionalNorms.tendsto_pi_of_tendsto_l2Sq_sub_zero hzero

/-- The source hypotheses construct their execution regularity and imply
almost-sure convergence to the unique minimizer. -/
theorem AppendixTheorem5AdaptedBiasHypotheses.ae_tendsto
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ)) (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise bias : ℕ → Omega → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ)
    (h : AppendixTheorem5AdaptedBiasHypotheses mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar) :
    ∀ᵐ omega ∂mu, Tendsto (fun t => trajectory t omega) atTop (nhds xstar) := by
  exact (h.executionRegularity mu filtration solutionSpace objective project
    trajectory meanSubgradient noise bias radius xstar).ae_tendsto mu filtration
      solutionSpace objective project trajectory meanSubgradient noise bias radius xstar h

end GKGMM19IterativeLocalVoting.Supplementary

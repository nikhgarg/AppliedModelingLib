import GKGMM19IterativeLocalVoting.PaperInterface
import GKGMM19IterativeLocalVoting.AmbientSubgradientTransport
import GKGMM19IterativeLocalVoting.GeneralSourceBridge
import GKGMM19IterativeLocalVoting.SupplementaryAppendix5
import GKGMM19IterativeLocalVoting.Theorem3BoundedProjectionCounterexample

/-! Supplementary population and subgradient results for iterative local voting. -/

open MeasureTheory
open AppliedModelingLib
open scoped BigOperators ENNReal

namespace GKGMM19IterativeLocalVoting

/-- A convergent trajectory cannot sustain positive scalar population drift
when its centered fluctuation is eventually bounded. -/
theorem PopulationTheorem3FullspaceTrace.not_pos_drift_of_converges
    {Voter Coord : Type*} [MeasurableSpace Voter] [Fintype Coord] [Nonempty Coord]
    {E : ILVEnvironment Voter (Coord → ℝ)}
    {M : PopulationTheorem3DirectionalFieldModel E}
    (T : PopulationTheorem3FullspaceTrace M) {omega : T.Omega} {xstar : Coord → ℝ}
    (a : Coord → ℝ)
    (hfluctuation : ∃ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∑ t ∈ Finset.range n, ilvRadius T.r0 (t + 1) *
        finiteDot a (populationTheorem3DirectionalField M.population M.utilityGradient
          (T.trajectory t omega))) - B ≤
        -finiteDot a T.initial + finiteDot a (T.trajectory n omega))
    (hconverges : PopulationTheorem3OutcomeConvergesTo T.trajectory omega xstar)
    (hpositive : ∃ N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ finiteDot a (populationTheorem3DirectionalField M.population M.utilityGradient
        (T.trajectory (n + N) omega))) : False := by
  rcases hpositive with ⟨N, c, hc, hdrift⟩
  rcases hfluctuation with ⟨fluctuationBound, T0, hfluctuation⟩
  let K : ℕ := N + T0
  let rawExpected : ℕ → ℝ := fun m =>
    ∑ t ∈ Finset.range m,
      ilvRadius T.r0 (t + 1) *
        finiteDot a
          (populationTheorem3DirectionalField M.population M.utilityGradient
            (T.trajectory t omega))
  let tailExpected : ℕ → ℝ := fun n =>
    ∑ t ∈ Finset.range n,
      ilvTailRadius T.r0 K t *
        finiteDot a
          (populationTheorem3DirectionalField M.population M.utilityGradient
            (T.trajectory (K + t) omega))
  have hraw_split : ∀ n : ℕ, rawExpected (K + n) = rawExpected K + tailExpected n := by
    intro n
    dsimp [rawExpected, tailExpected]
    rw [Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    simp [ilvTailRadius, Nat.add_assoc, Nat.add_comm]
  have htail_lower : ∀ n : ℕ,
      c * (∑ t ∈ Finset.range n, ilvTailRadius T.r0 K t) ≤ tailExpected n := by
    intro n
    calc
      c * (∑ t ∈ Finset.range n, ilvTailRadius T.r0 K t) =
          ∑ t ∈ Finset.range n, c * ilvTailRadius T.r0 K t := by
            rw [Finset.mul_sum]
      _ = ∑ t ∈ Finset.range n, ilvTailRadius T.r0 K t * c := by
            apply Finset.sum_congr rfl
            intro t _
            ring
      _ ≤ ∑ t ∈ Finset.range n, ilvTailRadius T.r0 K t *
          finiteDot a
            (populationTheorem3DirectionalField M.population M.utilityGradient
              (T.trajectory (K + t) omega)) := by
            apply Finset.sum_le_sum
            intro t _
            have hstep : c ≤ finiteDot a
                (populationTheorem3DirectionalField M.population M.utilityGradient
                  (T.trajectory (K + t) omega)) := by
              simpa [K, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                hdrift (T0 + t)
            exact mul_le_mul_of_nonneg_left hstep
              (ilvTailRadius_nonneg (le_of_lt T.r0_pos) K t)
      _ = tailExpected n := rfl
  let base : ℝ := rawExpected K - fluctuationBound + finiteDot a T.initial
  have hlower : ∀ n : ℕ,
      base + c * (∑ t ∈ Finset.range n, ilvTailRadius T.r0 K t) ≤
        finiteDot a (T.trajectory (K + n) omega) := by
    intro n
    have hK : T0 ≤ K + n := by
      dsimp [K]
      omega
    have hfluctuation_n := hfluctuation (K + n) hK
    have hfluctuation_n' :
        rawExpected (K + n) - fluctuationBound + finiteDot a T.initial ≤
          finiteDot a (T.trajectory (K + n) omega) := by
      calc
        rawExpected (K + n) - fluctuationBound + finiteDot a T.initial =
            finiteDot a T.initial + (rawExpected (K + n) - fluctuationBound) := by
              ring
        _ ≤ finiteDot a (T.trajectory (K + n) omega) := by
              simpa [rawExpected] using hfluctuation_n
    have htail := htail_lower n
    calc
      base + c * (∑ t ∈ Finset.range n, ilvTailRadius T.r0 K t) ≤
          rawExpected K - fluctuationBound + finiteDot a T.initial + tailExpected n := by
            dsimp [base]
            linarith
      _ = rawExpected (K + n) - fluctuationBound + finiteDot a T.initial := by
            rw [hraw_split]
            ring
      _ ≤ finiteDot a (T.trajectory (K + n) omega) := hfluctuation_n'
  have hscalar_converges :
      Filter.Tendsto (fun n : ℕ => finiteDot a (T.trajectory (K + n) omega))
        Filter.atTop (nhds (finiteDot a xstar)) := by
    have hshift : Filter.Tendsto (fun n : ℕ => K + n) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.2 ?_
      intro m
      exact Filter.eventually_atTop.2
        ⟨m, fun n hn => by omega⟩
    exact (finiteDot_tendsto_of_coordinatewise a hconverges).comp
      hshift
  exact scalar_convergence_contradiction_of_accumulated_drift
    hc (ilvTailRadius_sum_tendsto_atTop T.r0_pos K) hlower hscalar_converges


/-- One event covers all sample-path limits: finitely many signed coordinate
fluctuation events suffice, without intersecting over possible limits. -/
theorem PopulationTheorem3FullspaceTrace.ae_all_convergent_limits_field_eq_zero
    {Voter Coord : Type*} [MeasurableSpace Voter] [Fintype Coord] [Nonempty Coord]
    {E : ILVEnvironment Voter (Coord → ℝ)}
    {M : PopulationTheorem3DirectionalFieldModel E}
    (T : PopulationTheorem3FullspaceTrace M) :
    ∀ᵐ omega ∂T.mu, ∀ xstar : Coord → ℝ,
      PopulationTheorem3OutcomeConvergesTo T.trajectory omega xstar →
        populationTheorem3DirectionalField M.population M.utilityGradient xstar =
          fun _ => (0 : ℝ) := by
  classical
  have hcoordinate : ∀ i : Coord, ∀ sign : Bool,
      ∀ᵐ omega ∂T.mu,
        ∃ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          (∑ t ∈ Finset.range n, ilvRadius T.r0 (t + 1) *
            finiteDot (Pi.single i (if sign then 1 else -1))
              (populationTheorem3DirectionalField M.population M.utilityGradient
                (T.trajectory t omega))) - B ≤
            -finiteDot (Pi.single i (if sign then 1 else -1)) T.initial +
              finiteDot (Pi.single i (if sign then 1 else -1)) (T.trajectory n omega) := by
    intro i sign
    exact T.eventual_finiteDot_fluctuation (Pi.single i (if sign then 1 else -1))
  have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hcoordinate i))
  filter_upwards [hall] with omega homega
  intro xstar hconverges
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, populationTheorem3DirectionalField
      M.population M.utilityGradient xstar i ≠ 0 := by
    by_contra! hallzero
    apply hne
    funext i
    exact hallzero i
  let sign : Bool := decide (0 < populationTheorem3DirectionalField
    M.population M.utilityGradient xstar i)
  let a : Coord → ℝ := Pi.single i (if sign then 1 else -1)
  have ha : 0 < finiteDot a
      (populationTheorem3DirectionalField M.population M.utilityGradient xstar) := by
    dsimp [a, sign]
    by_cases hpos : 0 < populationTheorem3DirectionalField
        M.population M.utilityGradient xstar i
    · simpa [finiteDot, Pi.single_apply, hpos] using hpos
    · have hneg : populationTheorem3DirectionalField
          M.population M.utilityGradient xstar i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hi
      simpa [finiteDot, Pi.single_apply, hpos] using neg_pos.mpr hneg
  have htendsto := finiteDot_tendsto_of_coordinatewise a (fun j =>
    populationTheorem3DirectionalField_coordinate_tendsto_of_converges
      M T.field_continuity.to_coordinate_continuity hconverges j)
  have heventually : ∀ᶠ n in Filter.atTop,
      finiteDot a (populationTheorem3DirectionalField M.population M.utilityGradient
        (T.trajectory n omega)) ≥
        finiteDot a (populationTheorem3DirectionalField M.population M.utilityGradient xstar) / 2 := by
    have hhalf : finiteDot a
        (populationTheorem3DirectionalField M.population M.utilityGradient xstar) / 2 <
        finiteDot a (populationTheorem3DirectionalField M.population M.utilityGradient xstar) := by
      linarith
    exact (htendsto.eventually (eventually_gt_nhds hhalf)).mono (fun _ h => le_of_lt h)
  rcases Filter.eventually_atTop.mp heventually with ⟨N, hN⟩
  apply T.not_pos_drift_of_converges a (homega i sign) hconverges
  refine ⟨N, finiteDot a
    (populationTheorem3DirectionalField M.population M.utilityGradient xstar) / 2,
    half_pos ha, ?_⟩
  intro n
  exact hN (n + N) (Nat.le_add_left N n)

/-- The literal iid source has one full-measure event on which every
convergent sample path has a directional-equilibrium limit. -/
theorem PopulationTheorem3IidTraceSource.ae_all_convergent_limits_directional_equilibrium
    {Voter Coord : Type*} [MetricSpace Voter] [SecondCountableTopology Voter]
    [MeasurableSpace Voter] [BorelSpace Voter] [StandardBorelSpace Voter]
    [Nonempty Voter] [Fintype Coord] [Nonempty Coord]
    {E : ILVEnvironment Voter (Coord → ℝ)}
    {M : PopulationTheorem3DirectionalFieldModel E}
    (S : PopulationTheorem3IidTraceSource M) :
    ∀ᵐ omega ∂iidSequenceMeasure M.population, ∀ xstar : Coord → ℝ,
      PopulationTheorem3OutcomeConvergesTo S.trajectory omega xstar →
        IsDirectionalEquilibrium E xstar := by
  have hall := S.toFullspaceTrace.ae_all_convergent_limits_field_eq_zero
  filter_upwards [hall] with omega homega
  intro xstar hconverges
  unfold IsDirectionalEquilibrium
  rw [M.directionalField_eq, M.zeroDirection_eq]
  exact homega xstar hconverges

/-- Proposition 1 on the original voter population and its literal feasible social optimum.
The whole weight/ideal pair is joint. Model B does not require a Model A response rule. -/
def proposition1_original_voter_populationSpec : Prop :=
  (∀ {Voter Coord Component : Type*} [MeasurableSpace Voter]
      [Fintype Coord] [Fintype Component] [Nonempty Coord]
      {E : ILVEnvironment Voter (Coord → ℝ)}
      (D : WeightedEuclideanJointSampleData Coord Component)
      {project : (Coord → ℝ) → Coord → ℝ}
      (S : FiniteModelBC1C2Source E D.idealDistribution project)
      (A : WeightedEuclideanJointSampleModelAResponseSource D)
      (μ : Measure Voter) [IsProbabilityMeasure μ]
      (voterData : Voter → (Component → ℝ) × (Coord → ℝ)),
      Measurable voterData → Measure.map voterData μ = D.jointMeasure →
      (∀ voter state, E.utility voter state =
        GeneralSourceBridge.voterUtility D voterData voter state) →
      ∀ {r0 : ℝ}, 0 < r0 →
      ∀ initial : Coord → ℝ, initial ∈ E.solutionSpace →
        finiteModelBC1C2SourceFormula S ∧
          weightedEuclideanJointSampleModelAResponseSourceFormula D A ∧
          AppliedModelingLib.Optimization.OutcomeIndexedConvergesToSet
            (Measure.infinitePi (fun _ : ℕ => μ))
            (fun n voters => weightedEuclideanJointSampleModelAOutcomeTrajectory
              A r0 project initial n (GeneralSourceBridge.jointSequence voterData voters))
            (GeneralSourceBridge.socialOptimalSet D μ voterData E.solutionSpace)) ∧
  (∀ {Voter Coord Component : Type*} [MeasurableSpace Voter]
      [Fintype Coord] [Fintype Component] [Nonempty Coord]
      {E : ILVEnvironment Voter (Coord → ℝ)}
      (D : WeightedEuclideanJointSampleData Coord Component)
      {project : (Coord → ℝ) → Coord → ℝ}
      (S : FiniteModelBC1C2Source E D.idealDistribution project)
      (μ : Measure Voter) [IsProbabilityMeasure μ]
      (voterData : Voter → (Component → ℝ) × (Coord → ℝ)),
      Measurable voterData → Measure.map voterData μ = D.jointMeasure →
      (∀ voter state, E.utility voter state =
        GeneralSourceBridge.voterUtility D voterData voter state) →
      ∀ {r0 : ℝ}, 0 < r0 →
      ∀ initial : Coord → ℝ, initial ∈ E.solutionSpace →
        finiteModelBC1C2SourceFormula S ∧
          AppliedModelingLib.Optimization.OutcomeIndexedConvergesToSet
            (Measure.infinitePi (fun _ : ℕ => μ))
            (fun n voters => weightedEuclideanJointSampleOutcomeTrajectory
              D r0 project initial n (GeneralSourceBridge.jointSequence voterData voters))
            (GeneralSourceBridge.socialOptimalSet D μ voterData E.solutionSpace))

/-- Construct the original social objective, then reuse and transport the checked convergence. -/
theorem proposition1_original_voter_population :
    proposition1_original_voter_populationSpec := by
  constructor
  · intro Voter Coord Component _ _ _ _ E D project S A μ _ voterData hmeas hlaw
      hutility r0 hr0 initial hinitial
    exact ⟨S.finiteModelBC1C2SourceFormula,
      ⟨A.rawResponse_measurable, A.rawResponse_exact_of_valid⟩,
      (GeneralSourceBridge.proposition1_original_voter_population
        D S A μ voterData hmeas hlaw hutility hr0 initial hinitial).1⟩
  · intro Voter Coord Component _ _ _ _ E D project S μ _ voterData hmeas hlaw
      hutility r0 hr0 initial hinitial
    refine ⟨S.finiteModelBC1C2SourceFormula, ?_⟩
    let S' := GeneralSourceBridge.sourceEnvironmentC1C2 S μ voterData hutility
    let T := GeneralSourceBridge.sourceSocialObjective E D μ voterData hmeas hlaw
    have hB :=
      weightedEuclideanJointSampleCanonicalMinimizerSetExecution_outcomeIndexedConvergesToSocialOptimal
        D S' hr0 initial hinitial T
    have hmap := GeneralSourceBridge.jointSequence_law D μ voterData hmeas hlaw
    have hm : Measurable (GeneralSourceBridge.jointSequence voterData) := by
      apply measurable_pi_lambda
      intro n
      exact hmeas.comp (measurable_pi_apply n)
    simp only [OutcomeIndexedILVConvergesToSocietalOptimal,
      AppliedModelingLib.Optimization.OutcomeIndexedConvergesToSet] at hB ⊢
    rw [← hmap] at hB
    exact MeasureTheory.ae_of_ae_map hm.aemeasurable hB

namespace Supplementary

/--
Appendix Theorem 4 for measurable ambient subgradient selections. The
neighborhood of finite expected costs supplies coordinate integrability; the
conclusion covers every comparison point with a finite defined expectation.
-/
def appendix_theorem4_expected_subgradient_boundarySpec
    {Theta Coord : Type*} [MeasurableSpace Theta] [Fintype Coord]
    (mu : Measure Theta) [IsProbabilityMeasure mu]
    (solutionSpace : Set (Coord → ℝ))
    (sampleCost : Theta → (Coord → ℝ) → ℝ)
    (x : Coord → ℝ) (sampleGradient : Theta → Coord → ℝ)
    (hX_nonempty : solutionSpace.Nonempty)
    (hX_bounded : Bornology.IsBounded solutionSpace)
    (hX_closed : IsClosed solutionSpace)
    (hX_convex : Convex ℝ solutionSpace)
    (hx : x ∈ solutionSpace)
    (hcost_integrable : ∀ y, y ∈ solutionSpace →
      Integrable (fun theta => sampleCost theta y) mu)
    (hgradient_measurable : ∀ i,
      AEStronglyMeasurable (fun theta => sampleGradient theta i) mu)
    (hsample_convex : ∀ theta, ConvexOn ℝ Set.univ (sampleCost theta))
    (hfinite_continuous_neighborhood : ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ y,
      dist y x < epsilon →
        Integrable (fun theta => sampleCost theta y) mu ∧
          ContinuousAt (fun z => ∫ theta, sampleCost theta z ∂mu) y)
    (hsample : ∀ theta,
      AppliedModelingLib.Optimization.FiniteSubgradientAt
        (sampleCost theta) x (sampleGradient theta)) : Prop :=
  ∀ y, Integrable (fun theta => sampleCost theta y) mu →
    (∫ theta, sampleCost theta x ∂mu) +
      AppliedModelingLib.FiniteDimensionalNorms.coordinateLinearFunctional
        (fun i => ∫ theta, sampleGradient theta i ∂mu)
        (fun i => y i - x i) ≤
      ∫ theta, sampleCost theta y ∂mu

/-- Expected ambient selected subgradients support the expected objective on
its finite-expectation domain. -/
theorem appendix_theorem4_expected_subgradient_boundary
    {Theta Coord : Type*} [MeasurableSpace Theta] [Fintype Coord]
    (mu : Measure Theta) [IsProbabilityMeasure mu]
    (solutionSpace : Set (Coord → ℝ))
    (sampleCost : Theta → (Coord → ℝ) → ℝ)
    (x : Coord → ℝ) (sampleGradient : Theta → Coord → ℝ)
    (hX_nonempty : solutionSpace.Nonempty)
    (hX_bounded : Bornology.IsBounded solutionSpace)
    (hX_closed : IsClosed solutionSpace)
    (hX_convex : Convex ℝ solutionSpace)
    (hx : x ∈ solutionSpace)
    (hcost_integrable : ∀ y, y ∈ solutionSpace →
      Integrable (fun theta => sampleCost theta y) mu)
    (hgradient_measurable : ∀ i,
      AEStronglyMeasurable (fun theta => sampleGradient theta i) mu)
    (hsample_convex : ∀ theta, ConvexOn ℝ Set.univ (sampleCost theta))
    (hfinite_continuous_neighborhood : ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ y,
      dist y x < epsilon →
        Integrable (fun theta => sampleCost theta y) mu ∧
          ContinuousAt (fun z => ∫ theta, sampleCost theta z ∂mu) y)
    (hsample : ∀ theta,
      AppliedModelingLib.Optimization.FiniteSubgradientAt
        (sampleCost theta) x (sampleGradient theta)) :
    appendix_theorem4_expected_subgradient_boundarySpec mu solutionSpace
      sampleCost x sampleGradient hX_nonempty hX_bounded hX_closed hX_convex hx
      hcost_integrable hgradient_measurable hsample_convex
      hfinite_continuous_neighborhood hsample := by
  have hneighborhood : ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ y,
      dist y x < epsilon → Integrable (fun theta => sampleCost theta y) mu := by
    rcases hfinite_continuous_neighborhood with ⟨epsilon, hepsilon, hlocal⟩
    exact ⟨epsilon, hepsilon, fun y hy => (hlocal y hy).1⟩
  have hgradient := ambient_subgradient_coordinate_integrable_of_finite_neighborhood
    mu sampleCost x sampleGradient hgradient_measurable hneighborhood hsample
  exact expected_ambient_subgradient_on_finite_domain mu sampleCost x
    sampleGradient (hcost_integrable x hx) hgradient hsample

/--
Transparent source-facing target for Appendix Theorem 5.  The source-shaped
hypothesis bundle is paired with the explicit measurability and integrability
data needed to interpret the paper's conditional expectations, and concludes
with the displayed almost-sure convergence proposition.
-/
def appendix_theorem5_ssgm_convergence_boundarySpec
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
  solutionSpace.Nonempty →
    Bornology.IsBounded solutionSpace →
      IsClosed solutionSpace →
        Convex ℝ solutionSpace →
          ConvexOn ℝ solutionSpace objective →
            xstar ∈ solutionSpace →
              IsMinOn objective solutionSpace xstar →
                (∀ y, y ∈ solutionSpace → objective y = objective xstar → y = xstar) →
                  (∀ t : ℕ, 0 < t → 0 < radius t) →
                    Summable (fun t : ℕ => (radius (t + 1)) ^ 2) →
                      Filter.Tendsto
                        (fun n : ℕ => ∑ t ∈ Finset.range n, radius (t + 1))
                        Filter.atTop Filter.atTop →
                        (∀ y,
                          project y ∈ solutionSpace ∧
                            IsMinOn
                              (fun z => finiteCoordinateDistance SourceNorm.l2 z y)
                              solutionSpace (project y)) →
                          (∀ t, ∀ᵐ omega ∂mu,
                            trajectory (t + 1) omega =
                              project (fun i =>
                                trajectory t omega i -
                                  radius (t + 1) *
                                    (meanSubgradient t omega i + noise t omega i + bias t i))) →
                            (∀ i,
                              StronglyAdapted filtration (fun t omega => trajectory t omega i)) →
                              (∀ i,
                                StronglyAdapted filtration (fun t omega => meanSubgradient t omega i)) →
                                (∀ t, ∀ᵐ omega ∂mu,
                                  trajectory t omega ∈ solutionSpace ∧
                                    FiniteSubgradientWithinAt objective solutionSpace
                                      (trajectory t omega) (meanSubgradient t omega)) →
                                  (∃ C1 : ℝ, 0 ≤ C1 ∧
                                    (∀ t, ∀ᵐ omega ∂mu,
                                      finiteCoordinateNorm SourceNorm.l2
                                        (meanSubgradient t omega) ≤ C1) ∧
                                    (∀ y, y ∈ solutionSpace → ∃ g,
                                      FiniteSubgradientWithinAt objective solutionSpace y g ∧
                                        finiteCoordinateNorm SourceNorm.l2 g ≤ C1)) →
                                    (∀ t i, Integrable (fun omega => noise t omega i) mu) →
                                      (∀ t i,
                                        mu[fun omega => noise t omega i | filtration t] =ᵐ[mu] 0) →
                                        (∀ t, Integrable (fun omega =>
                                          finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2) mu) →
                                          (∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ t,
                                            mu[fun omega =>
                                              finiteCoordinateNorm SourceNorm.l2 (noise t omega) ^ 2
                                              | filtration t] ≤ᵐ[mu] fun _ => C2) →
                                            (∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ t,
                                              finiteCoordinateNorm SourceNorm.l2 (bias t) ≤ C3) →
                                              Summable (fun t =>
                                                radius (t + 1) *
                                                  finiteCoordinateNorm SourceNorm.l2 (bias t)) →
                                                StronglyAdapted filtration
                                                  (fun t omega =>
                                                    objective (trajectory t omega) - objective xstar) →
                                                  (∀ t, Integrable
                                                    (fun omega =>
                                                      AppliedModelingLib.FiniteDimensionalNorms.l2Sq
                                                        (fun i => trajectory t omega i - xstar i)) mu) →
                                                    (∀ t, Integrable
                                                      (fun omega =>
                                                        objective (trajectory t omega) - objective xstar) mu) →
                                                      (∀ t i, Integrable
                                                        (fun omega =>
                                                          (trajectory t omega i - xstar i) * noise t omega i) mu) →
                                                        (∃ distanceBound : ℝ, 0 ≤ distanceBound ∧ ∀ t,
                                                          ∀ᵐ omega ∂mu,
                                                            AppliedModelingLib.FiniteDimensionalNorms.l2
                                                              (fun i => trajectory t omega i - xstar i) ≤
                                                                distanceBound) →
                                                          (∀ y, y ∈ solutionSpace → ∃ g,
                                                            FiniteSubgradientWithinAt objective solutionSpace y g) →
                                                            ∀ᵐ omega ∂mu,
                                                              Filter.Tendsto
                                                                (fun t => trajectory t omega)
                                                                Filter.atTop (nhds xstar)

/-- Appendix Theorem 5: source-shaped stochastic-subgradient assumptions,
plus explicit probability-space regularity, imply almost-sure convergence. -/
theorem appendix_theorem5_ssgm_convergence_boundary
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ) :
    appendix_theorem5_ssgm_convergence_boundarySpec
      mu filtration solutionSpace objective project trajectory meanSubgradient
      noise bias radius xstar := by
  intro hnonempty hbounded hclosed hconvex hobjective_convex htarget
    htarget_minimizes htarget_unique hstep_pos hstep_sq hstep_diverges
    hclosest_projection hupdate htrajectory_adapted hmean_subgradient_adapted
    htrajectory_subgradient hbounded_subgradients hnoise_coordinate_integrable
    hnoise_mean_zero hnoise_energy_integrable hbounded_noise_energy hbounded_bias
    hstep_bias_summable hobjective_gap_adapted hpotential_integrable
    hobjective_gap_integrable hnoise_product_integrable hdistance hsubgradient_exists
  rcases hdistance with ⟨distanceBound, hdistance_nonneg, hdistance_bound⟩
  let hsource :
      AppendixTheorem5Hypotheses mu filtration solutionSpace objective project
        trajectory meanSubgradient noise bias radius xstar :=
    { solutionSpace_nonempty := hnonempty
      solutionSpace_bounded := hbounded
      solutionSpace_closed := hclosed
      solutionSpace_convex := hconvex
      objective_convex := hobjective_convex
      target_mem_solutionSpace := htarget
      target_minimizes := htarget_minimizes
      target_unique := htarget_unique
      step_sizes := ⟨hstep_pos, hstep_sq, hstep_diverges⟩
      closest_point_projection := hclosest_projection
      update := hupdate
      trajectory_adapted := htrajectory_adapted
      mean_subgradient_adapted := hmean_subgradient_adapted
      trajectory_subgradient := htrajectory_subgradient
      bounded_subgradients := hbounded_subgradients
      noise_coordinate_integrable := hnoise_coordinate_integrable
      noise_mean_zero := hnoise_mean_zero
      noise_energy_integrable := hnoise_energy_integrable
      bounded_noise_energy := hbounded_noise_energy
      bounded_bias := hbounded_bias
      step_bias_summable := hstep_bias_summable }
  let hregular :
      AppendixTheorem5ExecutionRegularity mu filtration solutionSpace objective project
        trajectory meanSubgradient noise bias radius xstar :=
    { objective_gap_adapted := hobjective_gap_adapted
      potential_integrable := hpotential_integrable
      objective_gap_integrable := hobjective_gap_integrable
      noise_product_integrable := hnoise_product_integrable
      distanceBound := distanceBound
      distanceBound_nonneg := hdistance_nonneg
      distance_bound := hdistance_bound }
  exact hregular.ae_tendsto mu filtration solutionSpace objective project
    trajectory meanSubgradient noise bias radius xstar hsource

/--
Adapted-bias reading of Appendix Theorem 5 with explicit selected-gradient
bounds and bounded supporting vectors. Compact source geometry and the
stochastic hypotheses construct the execution regularity; the conclusion
requires no separate martingale or convergence input.
-/
def appendix_theorem5_adapted_biasSpec
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise bias : ℕ → Omega → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ) : Prop :=
  ∀ (h : AppendixTheorem5AdaptedBiasHypotheses mu filtration solutionSpace objective
      project trajectory meanSubgradient noise bias radius xstar),
    ∀ᵐ omega ∂mu, Filter.Tendsto (fun t => trajectory t omega) Filter.atTop (nhds xstar)

/-- The adapted-bias Appendix Theorem 5 endpoint is realized in Lean. -/
theorem appendix_theorem5_adapted_bias
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise bias : ℕ → Omega → Coord → ℝ)
    (radius : ℕ → ℝ) (xstar : Coord → ℝ) :
    appendix_theorem5_adapted_biasSpec mu filtration solutionSpace objective project
      trajectory meanSubgradient noise bias radius xstar := by
  intro h
  exact h.ae_tendsto mu filtration solutionSpace objective project trajectory
    meanSubgradient noise bias radius xstar

/--
Corrected set-valued replacement for Appendix Theorem 5.  This is the route
for the main-text branches whose social optimum can be nonunique under C1--C3;
it proves convergence to the minimizer set rather than adding a uniqueness
premise absent from those branches.
-/
theorem appendix_theorem5_minimizer_set_replacement
    {Omega Coord : Type*} {mOmega : MeasurableSpace Omega}
    [Fintype Coord] [Nonempty Coord]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (filtration : Filtration (Ω := Omega) ℕ mOmega)
    (solutionSpace targetSet : Set (Coord → ℝ))
    (objective : (Coord → ℝ) → ℝ)
    (project : (Coord → ℝ) → Coord → ℝ)
    (trajectory meanSubgradient noise : ℕ → Omega → Coord → ℝ)
    (bias : ℕ → Coord → ℝ)
    (radius : ℕ → ℝ) (reference : Coord → ℝ) :
    AppendixTheorem5MinimizerSetStatement mu filtration solutionSpace targetSet
      objective project trajectory meanSubgradient noise bias radius reference := by
  intro hsource hregular
  exact hregular.outcomeIndexed_convergesToSet mu filtration solutionSpace targetSet
    objective project trajectory meanSubgradient noise bias radius reference hsource

/-- Semantic target for the corrected minimizer-set replacement of Appendix Theorem 5. -/
def appendix_theorem5_minimizer_set_replacementSpec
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
  AppendixTheorem5MinimizerSetStatement mu filtration solutionSpace targetSet
    objective project trajectory meanSubgradient noise bias radius reference

universe u v

/--
The literal general-population, full-space reading of Theorem 3.  The source
states an expectation over voters and a convergent iid Model B execution; this
contract keeps both at the paper boundary rather than replacing them with a
fixed finite trajectory.
-/
def theorem3_population_fullspaceSpec : Prop :=
  ∀ {Voter : Type u} {Coord : Type v}
    [MetricSpace Voter] [SecondCountableTopology Voter]
    [MeasurableSpace Voter] [BorelSpace Voter] [StandardBorelSpace Voter]
    [Nonempty Voter] [Fintype Coord] [Nonempty Coord]
    {E : ILVEnvironment Voter (Coord → ℝ)}
    (M : PopulationTheorem3DirectionalFieldModel E)
    (S : PopulationTheorem3IidTraceSource M),
    ∀ᵐ omega ∂iidSequenceMeasure M.population, ∀ xstar : Coord → ℝ,
      PopulationTheorem3OutcomeConvergesTo S.trajectory omega xstar →
        IsDirectionalEquilibrium E xstar

/-- Proof endpoint for the literal population/full-space Theorem 3 contract. -/
theorem theorem3_population_fullspace : theorem3_population_fullspaceSpec := by
  intro Voter Coord _ _ _ _ _ _ _ _ E M S
  exact S.ae_all_convergent_limits_directional_equilibrium

/--
Compatibility bundle retaining the formerly published two-part presentation.
The first conjunct is the source-facing Theorem 3 contract; the second is the
separately labelled finite projected-space alternative.
-/
def theorem3_population_full_space_and_restricted_spaceSpec : Prop :=
  theorem3_population_fullspaceSpec.{u, v} ∧
    (∀ {Voter : Type u} {Coord : Type v} [Fintype Voter]
      [MeasurableSpace Voter] [MeasurableSingletonClass Voter]
      [Fintype Coord] [Nonempty Coord]
      (E : ILVEnvironment Voter (Coord → ℝ))
      (M : FiniteCoordinateTheorem3SampledProjectedSourceSemantics E),
      ConditionsC123 E →
        E.directionalFieldUniformlyContinuous →
          E.respondsAccordingTo VoterResponseModel.modelB →
            ∀ xstar,
              FiniteCoordinateILVTrajectoryConvergesTo E SourceNorm.l2
                VoterResponseModel.modelB xstar →
                (finiteTheorem3DirectionalField M.theorem3_field.weight
                    M.theorem3_field.utilityGradient xstar =
                    fun _ => (0 : ℝ)) ∨
                  ¬ FiniteTheorem3AggregateFeasibleDirectionFormula
                    M.theorem3_field)

/-- Proof endpoint for the general-population full-space conclusion and the
explicit restricted-space alternative. -/
theorem theorem3_population_full_space_and_restricted_space :
    theorem3_population_full_space_and_restricted_spaceSpec := by
  constructor
  · exact theorem3_population_fullspace
  · exact theorem3_restricted_space_alternative

end Supplementary
end GKGMM19IterativeLocalVoting

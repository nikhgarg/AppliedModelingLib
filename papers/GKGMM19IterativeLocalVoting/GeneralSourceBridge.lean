import GKGMM19IterativeLocalVoting.ProofInterface

/-!
# Weighted Euclidean voting on the original population

Section 3 defines societal utility as the expectation of individual utility
under the voter population. Definition 2 assigns each voter a whole pair of
weights and ideal coordinates. Pushing forward this pair preserves their joint
dependence and identifies the concrete stochastic cost with the same societal
objective on the same feasible set.
-/

open MeasureTheory

namespace GKGMM19IterativeLocalVoting.GeneralSourceBridge

noncomputable section

variable {Voter Coord Component : Type*} [MeasurableSpace Voter]
  [Fintype Coord] [Fintype Component]

/-- Definition 2 utility of an original voter, using that voter's whole data pair. -/
def voterUtility (D : WeightedEuclideanJointSampleData Coord Component)
    (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (voter : Voter) (state : Coord → ℝ) : ℝ :=
  weightedEuclideanJointSampleUtility D (voterData voter) state

/-- Section 3 societal utility, integrated over the original voter population. -/
def societalUtility (D : WeightedEuclideanJointSampleData Coord Component)
    (μ : Measure Voter) (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (state : Coord → ℝ) : ℝ :=
  ∫ voter, voterUtility D voterData voter state ∂μ

/-- The feasible argmax in the source definition of societal optimality. -/
def socialOptimalSet (D : WeightedEuclideanJointSampleData Coord Component)
    (μ : Measure Voter) (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (solutionSpace : Set (Coord → ℝ)) : Set (Coord → ℝ) :=
  {state | state ∈ solutionSpace ∧
    IsMaxOn (societalUtility D μ voterData) solutionSpace state}

/-- A voter's sampled ideal has zero weighted distance cost. -/
theorem jointCost_at_sampledIdeal
    (D : WeightedEuclideanJointSampleData Coord Component)
    (sample : (Component → ℝ) × (Coord → ℝ)) :
    weightedEuclideanJointSampleCost D sample sample.2 = 0 := by
  classical
  simp [weightedEuclideanJointSampleCost, finiteCoordinateBlockL2Distance,
    WeightedEuclideanJointSampleData.sampleIdeal,
    AppliedModelingLib.FiniteDimensionalNorms.l2,
    AppliedModelingLib.FiniteDimensionalNorms.l2Sq]

/-- C2 uniqueness identifies original voter ideals with their sampled coordinates. -/
theorem originalIdeal_eq_sampledIdeal_ae
    {E : ILVEnvironment Voter (Coord → ℝ)}
    {D : WeightedEuclideanJointSampleData Coord Component}
    {project : (Coord → ℝ) → Coord → ℝ}
    (S : FiniteModelBC1C2Source E D.idealDistribution project)
    (μ : Measure Voter) (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (hmeas : Measurable voterData) (hlaw : Measure.map voterData μ = D.jointMeasure)
    (hutility : ∀ voter state, E.utility voter state = voterUtility D voterData voter state) :
    ∀ᵐ voter ∂μ, E.ideal voter = (voterData voter).2 := by
  have hvalid : ∀ᵐ sample ∂D.jointMeasure,
      sample.2 ∈ E.solutionSpace ∧
      (∀ k, 0 ≤ D.sampleWeight sample k) ∧ 0 < D.sampleWeightNorm2 sample := by
    filter_upwards [weightedEuclideanJointSample_ideal_mem_solutionSpace_ae_of_C1C2 S,
      D.sampleWeight_nonnegative_ae, D.sampleWeightNorm2_pos_ae] with sample hx hw hn
    exact ⟨hx, hw, hn⟩
  have hvalid_map : ∀ᵐ sample ∂Measure.map voterData μ,
      sample.2 ∈ E.solutionSpace ∧
      (∀ k, 0 ≤ D.sampleWeight sample k) ∧ 0 < D.sampleWeightNorm2 sample := by
    simpa only [hlaw] using hvalid
  filter_upwards [MeasureTheory.ae_of_ae_map hmeas.aemeasurable hvalid_map]
    with voter hv
  rcases S.ideal_is_unique_utility_maximizer voter with ⟨_hideal, hmax, hunique⟩
  have hnonneg := weightedEuclideanJointSampleCost_nonneg_of_valid D
    (E.ideal voter) (voterData voter) hv.2.1 hv.2.2
  have hzero := jointCost_at_sampledIdeal D (voterData voter)
  have hmaximal := hmax (voterData voter).2 hv.1
  rw [hutility, hutility] at hmaximal
  change -weightedEuclideanJointSampleCost D (voterData voter) (voterData voter).2 ≤
    -weightedEuclideanJointSampleCost D (voterData voter) (E.ideal voter) at hmaximal
  apply (hunique (voterData voter).2 hv.1 ?_).symm
  rw [hutility, hutility]
  change -weightedEuclideanJointSampleCost D (voterData voter) (voterData voter).2 =
    -weightedEuclideanJointSampleCost D (voterData voter) (E.ideal voter)
  rw [hzero] at hmaximal ⊢
  linarith

/-- The original population's actual ideals have the designated C3 ideal law. -/
theorem originalIdeal_law
    {E : ILVEnvironment Voter (Coord → ℝ)}
    {D : WeightedEuclideanJointSampleData Coord Component}
    {project : (Coord → ℝ) → Coord → ℝ}
    (S : FiniteModelBC1C2Source E D.idealDistribution project)
    (μ : Measure Voter) (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (hmeas : Measurable voterData) (hlaw : Measure.map voterData μ = D.jointMeasure)
    (hutility : ∀ voter state, E.utility voter state = voterUtility D voterData voter state) :
    Measure.map E.ideal μ = D.idealDistribution.idealMeasure := by
  calc
    Measure.map E.ideal μ = Measure.map (fun voter => (voterData voter).2) μ :=
      Measure.map_congr (originalIdeal_eq_sampledIdeal_ae S μ voterData hmeas hlaw hutility)
    _ = Measure.map Prod.snd (Measure.map voterData μ) :=
      (Measure.map_map measurable_snd hmeas).symm
    _ = D.idealDistribution.idealMeasure := by rw [hlaw, D.ideal_marginal]

/-- Expected utility agrees under the original population and its joint data law. -/
theorem societalUtility_eq_jointExpectation
    (D : WeightedEuclideanJointSampleData Coord Component) (μ : Measure Voter)
    (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (hmeas : Measurable voterData) (hlaw : Measure.map voterData μ = D.jointMeasure)
    (state : Coord → ℝ) :
    societalUtility D μ voterData state =
      weightedEuclideanJointSamplePopulationSocialUtility D state := by
  have hsample : AEStronglyMeasurable
      (fun sample => weightedEuclideanJointSampleUtility D sample state)
      (Measure.map voterData μ) := by
    rw [hlaw]
    exact (measurable_weightedEuclideanJointSampleCost D state).neg.aestronglyMeasurable
  have h := integral_map hmeas.aemeasurable hsample
  rw [hlaw] at h
  exact h.symm

/-- Bounded C1 geometry and C2 ideal support give integrable original-voter utility. -/
theorem integrable_voterUtility_of_C1C2
    {E : ILVEnvironment Voter (Coord → ℝ)}
    {D : WeightedEuclideanJointSampleData Coord Component}
    {project : (Coord → ℝ) → Coord → ℝ}
    (S : FiniteModelBC1C2Source E D.idealDistribution project)
    (μ : Measure Voter) (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (hmeas : Measurable voterData) (hlaw : Measure.map voterData μ = D.jointMeasure)
    (state : Coord → ℝ) :
    Integrable (fun voter => voterUtility D voterData voter state) μ := by
  have hcost := (integrable_weightedEuclideanJointSampleCost_of_C1C2 S state).neg
  have hcost' : Integrable
      (fun sample => weightedEuclideanJointSampleUtility D sample state)
      (Measure.map voterData μ) := by
    simpa only [hlaw, weightedEuclideanJointSampleUtility] using hcost
  exact hcost'.comp_aemeasurable hmeas.aemeasurable

/-- The source feasible argmax is the concrete joint-law minimizer set. -/
theorem socialOptimalSet_eq_jointMinimizerSet
    (D : WeightedEuclideanJointSampleData Coord Component) (μ : Measure Voter)
    (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (hmeas : Measurable voterData) (hlaw : Measure.map voterData μ = D.jointMeasure)
    (solutionSpace : Set (Coord → ℝ)) :
    socialOptimalSet D μ voterData solutionSpace =
      weightedEuclideanJointSamplePopulationMinimizerSet D solutionSpace := by
  have hutility : societalUtility D μ voterData =
      weightedEuclideanJointSamplePopulationSocialUtility D :=
    funext (societalUtility_eq_jointExpectation D μ voterData hmeas hlaw)
  simpa only [socialOptimalSet, hutility,
    weightedEuclideanJointSamplePopulationSocialOptimalSet] using
    weightedEuclideanJointSamplePopulationSocialOptimalSet_eq_minimizerSet D solutionSpace

/-- Equip the source geometry with literal individual, expected, and optimal utilities. -/
def sourceEnvironment (E : ILVEnvironment Voter (Coord → ℝ))
    (D : WeightedEuclideanJointSampleData Coord Component) (μ : Measure Voter)
    (voterData : Voter → (Component → ℝ) × (Coord → ℝ)) :
    ILVEnvironment Voter (Coord → ℝ) :=
  { E with
    utility := voterUtility D voterData
    societalUtility := societalUtility D μ voterData
    socialOptimal := socialOptimalSet D μ voterData E.solutionSpace }

/-- Literal Definition 2 utilities preserve the original C1/C2 source conditions. -/
def sourceEnvironmentC1C2
    {E : ILVEnvironment Voter (Coord → ℝ)}
    {D : WeightedEuclideanJointSampleData Coord Component}
    {project : (Coord → ℝ) → Coord → ℝ}
    (S : FiniteModelBC1C2Source E D.idealDistribution project)
    (μ : Measure Voter) (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (hutility : ∀ voter state, E.utility voter state = voterUtility D voterData voter state) :
    FiniteModelBC1C2Source (sourceEnvironment E D μ voterData)
      D.idealDistribution project where
  solutionSpace_nonempty := S.solutionSpace_nonempty
  geometry := S.geometry
  project_measurable := S.project_measurable
  ideal_is_unique_utility_maximizer := by
    have hfun : E.utility = voterUtility D voterData := funext fun voter =>
      funext (hutility voter)
    simpa only [HasUniqueIdealSolution, sourceEnvironment, ← hfun] using
      S.ideal_is_unique_utility_maximizer
  ideal_mem_solutionSpace_ae := S.ideal_mem_solutionSpace_ae

/-- The existing objective interface is constructed from source primitives. -/
def sourceSocialObjective
    (E : ILVEnvironment Voter (Coord → ℝ))
    (D : WeightedEuclideanJointSampleData Coord Component) (μ : Measure Voter)
    (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (hmeas : Measurable voterData) (hlaw : Measure.map voterData μ = D.jointMeasure) :
    WeightedEuclideanJointSampleSocialObjectiveSource (sourceEnvironment E D μ voterData) D where
  minimizerSet_eq_socialOptimal :=
    (socialOptimalSet_eq_jointMinimizerSet D μ voterData hmeas hlaw E.solutionSpace).symm

/-- Map every original iid voter to that voter's whole Definition 2 data pair. -/
def jointSequence (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (voters : ℕ → Voter) (n : ℕ) : (Component → ℝ) × (Coord → ℝ) :=
  voterData (voters n)

/-- Mapping the iid voter sequence produces the exact iid joint sample law. -/
theorem jointSequence_law
    (D : WeightedEuclideanJointSampleData Coord Component) (μ : Measure Voter)
    [IsProbabilityMeasure μ]
    (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (hmeas : Measurable voterData) (hlaw : Measure.map voterData μ = D.jointMeasure) :
    Measure.map (jointSequence voterData) (Measure.infinitePi (fun _ : ℕ => μ)) =
      AppliedModelingLib.iidSequenceMeasure D.jointMeasure := by
  simpa only [jointSequence, hlaw, AppliedModelingLib.iidSequenceMeasure] using
    Measure.infinitePi_map_pi (μ := fun _ : ℕ => μ) (fun _ => hmeas)

/-- The fresh joint sample is exactly the data of the fresh original voter. -/
theorem jointSequence_freshSample
    (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (voters : ℕ → Voter) (n : ℕ) :
    AppliedModelingLib.iidSequenceSample n (jointSequence voterData voters) =
      voterData (voters (n + 1)) := rfl

/-- Both correct response models converge under the original iid voter population. -/
theorem proposition1_original_voter_population
    [Nonempty Coord]
    {E : ILVEnvironment Voter (Coord → ℝ)}
    (D : WeightedEuclideanJointSampleData Coord Component)
    {project : (Coord → ℝ) → Coord → ℝ}
    (S : FiniteModelBC1C2Source E D.idealDistribution project)
    (A : WeightedEuclideanJointSampleModelAResponseSource D)
    (μ : Measure Voter) [IsProbabilityMeasure μ]
    (voterData : Voter → (Component → ℝ) × (Coord → ℝ))
    (hmeas : Measurable voterData) (hlaw : Measure.map voterData μ = D.jointMeasure)
    (hutility : ∀ voter state, E.utility voter state = voterUtility D voterData voter state)
    {r0 : ℝ} (hr0 : 0 < r0)
    (initial : Coord → ℝ) (hinitial : initial ∈ E.solutionSpace) :
    AppliedModelingLib.Optimization.OutcomeIndexedConvergesToSet
      (Measure.infinitePi (fun _ : ℕ => μ))
      (fun n voters => weightedEuclideanJointSampleModelAOutcomeTrajectory
        A r0 project initial n (jointSequence voterData voters))
      (socialOptimalSet D μ voterData E.solutionSpace) ∧
    AppliedModelingLib.Optimization.OutcomeIndexedConvergesToSet
      (Measure.infinitePi (fun _ : ℕ => μ))
      (fun n voters => weightedEuclideanJointSampleOutcomeTrajectory
        D r0 project initial n (jointSequence voterData voters))
      (socialOptimalSet D μ voterData E.solutionSpace) := by
  let S' := sourceEnvironmentC1C2 S μ voterData hutility
  let T := sourceSocialObjective E D μ voterData hmeas hlaw
  have hA :=
    weightedEuclideanJointSampleModelACanonicalPerturbedMinimizerSetExecution_outcomeIndexedConvergesToSocialOptimal
      D S' A hr0 initial hinitial T
  have hB :=
    weightedEuclideanJointSampleCanonicalMinimizerSetExecution_outcomeIndexedConvergesToSocialOptimal
      D S' hr0 initial hinitial T
  have hmap := jointSequence_law D μ voterData hmeas hlaw
  have hm : Measurable (jointSequence voterData) := by
    apply measurable_pi_lambda
    intro n
    exact hmeas.comp (measurable_pi_apply n)
  simp only [OutcomeIndexedILVConvergesToSocietalOptimal,
    AppliedModelingLib.Optimization.OutcomeIndexedConvergesToSet] at hA hB ⊢
  rw [← hmap] at hA hB
  exact ⟨MeasureTheory.ae_of_ae_map hm.aemeasurable hA,
    MeasureTheory.ae_of_ae_map hm.aemeasurable hB⟩

end

end GKGMM19IterativeLocalVoting.GeneralSourceBridge

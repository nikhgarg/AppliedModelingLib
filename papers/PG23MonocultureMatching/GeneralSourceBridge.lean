import PG23MonocultureMatching.ProofInterface

/-!
# Differential access from literal market clearing

A shared monoculture clearing cutoff determines the scalar demand used in
Theorem 3. Aggregate score-level nullity follows from the atomless value law;
conditional matching probabilities retain the literal weak choice events,
including when the noise law has atoms.
-/

namespace PG23MonocultureMatching

open Filter MeasureTheory Set
open AppliedModelingLib.Matching
open AL16SupplyDemandMatching

universe v

variable {College : Type v} [Fintype College]

/--
In the polyculture primitive law, a nonatomic value distribution likewise
makes every raw score level null.  Each coordinate score is the independent
sum of the value and that coordinate's noise, so no atomlessness of the noise
law is needed for this weak-affordability regularity.
-/
theorem pg23PolycultureTypeLaw_scoreLevelNull_of_noAtoms_value
    (valueLaw noiseLaw : Measure ℝ)
    [IsProbabilityMeasure valueLaw] [IsProbabilityMeasure noiseLaw]
    [NoAtoms valueLaw] :
    pg23SourceScoreLevelNull
      (pg23PolycultureTypeLaw (College := College) valueLaw noiseLaw) := by
  letI : IsProbabilityMeasure (pg23UniformRankingLaw (College := College)) :=
    pg23UniformRankingLaw_isProbabilityMeasure
  letI : IsProbabilityMeasure (Measure.pi fun _ : College => noiseLaw) := by
    infer_instance
  intro c score
  have htarget :
      MeasurableSet
        {theta : PG23ApplicantType College | pg23SourceScore theta c = score} := by
    change MeasurableSet
      ((fun theta : PG23ApplicantType College => pg23SourceScore theta c) ⁻¹'
        ({score} : Set ℝ))
    exact (MeasurableSet.singleton score).preimage (pg23SourceScore_measurable c)
  have hraw_meas :
      MeasurableSet
        {sample : PG23PolycultureSample College | sample.1.1 + sample.2 c = score} := by
    change MeasurableSet
      ((fun sample : PG23PolycultureSample College => sample.1.1 + sample.2 c) ⁻¹'
        ({score} : Set ℝ))
    exact (MeasurableSet.singleton score).preimage (by fun_prop)
  have hsection_zero : ∀ z : College -> ℝ,
      (valueLaw.prod (pg23UniformRankingLaw (College := College)))
        {sample : ℝ × PG23Ranking College | sample.1 + z c = score} = 0 := by
    intro z
    apply measure_mono_null
      (t := ({score - z c} : Set ℝ) ×ˢ (Set.univ : Set (PG23Ranking College)))
    · intro sample hsample
      constructor
      · change sample.1 = score - z c
        change sample.1 + z c = score at hsample
        linarith [hsample]
      · trivial
    · simp
  have hraw_zero :
      ((valueLaw.prod (pg23UniformRankingLaw (College := College))).prod
        (Measure.pi fun _ : College => noiseLaw))
        {sample : PG23PolycultureSample College | sample.1.1 + sample.2 c = score} = 0 := by
    rw [Measure.prod_apply_symm hraw_meas]
    exact (lintegral_eq_zero_iff
      (measurable_measure_prodMk_right hraw_meas)).mpr
      (Filter.Eventually.of_forall hsection_zero)
  unfold pg23PolycultureTypeLaw
  rw [Measure.map_apply pg23PolycultureSampleToType_measurable htarget]
  simpa [pg23PolycultureSampleToType, pg23PolycultureType, pg23SourceScore]
    using hraw_zero

/-- The literal source-model probability of matching conditional on a
positive-mass realized application-access atom. -/
noncomputable def pg23AccessConditionalDifferentialSourceMatchProbability
    {College : Type v} [Fintype College] {n : ℕ}
    (accessLaw : Measure (Fin n))
    (baseLaw : Measure (PG23ApplicantType College))
    (access : Fin n) (cutoff : College -> ℝ) : ℝ :=
  (pg23DifferentialTypeLaw (College := College) accessLaw baseLaw).real
      {theta | theta.1 = access ∧ ∃ c : College,
        pg23DifferentialSourceChoice cutoff theta = some c} /
    accessLaw.real ({access} : Set (Fin n))

/-- The source's fixed-value monoculture applicant law: value is held fixed,
while ranking and common noise remain independently drawn. -/
noncomputable def pg23FixedValueMonocultureApplicantLaw
    {College : Type v} [Fintype College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw] (value : ℝ) :
    Measure (PG23ApplicantType College) :=
  Measure.map
    (fun sample : PG23Ranking College × ℝ =>
      pg23MonocultureType value sample.2 sample.1)
    ((pg23UniformRankingLaw (College := College)).prod noiseLaw)

/-- The source's fixed-value polyculture applicant law: value is held fixed,
while ranking and college-indexed iid noise remain independently drawn. -/
noncomputable def pg23FixedValuePolycultureApplicantLaw
    {College : Type v} [Fintype College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw] (value : ℝ) :
    Measure (PG23ApplicantType College) :=
  Measure.map
    (fun sample : PG23Ranking College × (College -> ℝ) =>
      pg23PolycultureType value sample.1 sample.2)
    ((pg23UniformRankingLaw (College := College)).prod
      (Measure.pi fun _ : College => noiseLaw))

end PG23MonocultureMatching

namespace PG23MonocultureMatching
namespace PaperInterface

open Filter MeasureTheory Set
open PG23MonocultureMatching
open AppliedModelingLib.Matching
open AL16SupplyDemandMatching
open scoped Topology

universe v

variable {College : Type v} [Fintype College] [Nonempty College]

/-- The complete differential-access target from literal baseline and differential
market clearing, retaining the existing weak events and support-interior strictness. -/
def review_theorem3_differentialApplicationAccessFromClearingSpec : Prop :=
  ∀ {College : Type v} [Fintype College] [Nonempty College],
  ∀
    (valueLaw noiseLaw : Measure ℝ)
    [IsProbabilityMeasure valueLaw] [IsProbabilityMeasure noiseLaw]
    [NoAtoms valueLaw]
    (hvalue : pg23ConnectedSupport valueLaw)
    (hnoise : pg23ConnectedSupport noiseLaw)
    {n : ℕ} (accessLaw : Measure (Fin n)) [IsProbabilityMeasure accessLaw]
    {Pmono PmonoDiff PpolyDiff S : ℝ} (hS : 0 < S ∧ S < 1)
    (hmono_clear : pg23SourceMarketClearing
      (pg23SourceAggregateDemand
        (pg23MonocultureTypeLaw (College := College) valueLaw noiseLaw))
      (fun _ : College => S / (Fintype.card College : ℝ))
      (fun _ : College => Pmono))
    (hmonoDiff_clear :
      pg23DifferentialSourceMarketClearing
          (pg23DifferentialSourceAggregateDemand
            (pg23MonocultureDifferentialTypeLaw
              (College := College) accessLaw valueLaw noiseLaw))
          (fun _ : College => S / (Fintype.card College : ℝ))
          (fun _ : College => PmonoDiff)), (∀ (k : Fin n) (v : ℝ),
      noiseLaw.real {noise : ℝ |
        ∃ c : Fin (k.val + 1),
          pg23ActiveSourceChoice Finset.univ
              (fun _ : Fin (k.val + 1) => PmonoDiff)
              (pg23MonocultureType v noise
                (Fintype.equivFin (Fin (k.val + 1)))) = some c} =
        noiseLaw.real {noise : ℝ |
          ∃ c : Fin 1,
            pg23ActiveSourceChoice Finset.univ (fun _ : Fin 1 => Pmono)
              (pg23MonocultureType v noise (Fintype.equivFin (Fin 1))) = some c}) ∧
    (∀ (k₁ k₂ : Fin n) (v : ℝ),
      noiseLaw.real {noise : ℝ |
        ∃ c : Fin (k₁.val + 1),
          pg23ActiveSourceChoice Finset.univ
              (fun _ : Fin (k₁.val + 1) => PmonoDiff)
              (pg23MonocultureType v noise
                (Fintype.equivFin (Fin (k₁.val + 1)))) = some c} =
        noiseLaw.real {noise : ℝ |
          ∃ c : Fin (k₂.val + 1),
            pg23ActiveSourceChoice Finset.univ
                (fun _ : Fin (k₂.val + 1) => PmonoDiff)
                (pg23MonocultureType v noise
                  (Fintype.equivFin (Fin (k₂.val + 1)))) = some c}) ∧
    (∀ (k₁ k₂ : Fin n) (v : ℝ), k₁ ≤ k₂ ->
      (Measure.pi (fun _ : Fin (k₁.val + 1) => noiseLaw)).real
          {noise : Fin (k₁.val + 1) -> ℝ |
            ∃ c : Fin (k₁.val + 1),
              pg23ActiveSourceChoice Finset.univ
                  (fun _ : Fin (k₁.val + 1) => PpolyDiff)
                  (pg23PolycultureType v
                    (Fintype.equivFin (Fin (k₁.val + 1))) noise) = some c} ≤
        (Measure.pi (fun _ : Fin (k₂.val + 1) => noiseLaw)).real
          {noise : Fin (k₂.val + 1) -> ℝ |
            ∃ c : Fin (k₂.val + 1),
              pg23ActiveSourceChoice Finset.univ
                  (fun _ : Fin (k₂.val + 1) => PpolyDiff)
                  (pg23PolycultureType v
                    (Fintype.equivFin (Fin (k₂.val + 1))) noise) = some c}) ∧
    (∀ (v : ℝ), PpolyDiff - v ∈ interior noiseLaw.support ->
      ∀ {k₁ k₂ : Fin n}, k₁ < k₂ ->
        (Measure.pi (fun _ : Fin (k₁.val + 1) => noiseLaw)).real
            {noise : Fin (k₁.val + 1) -> ℝ |
              ∃ c : Fin (k₁.val + 1),
                pg23ActiveSourceChoice Finset.univ
                    (fun _ : Fin (k₁.val + 1) => PpolyDiff)
                    (pg23PolycultureType v
                      (Fintype.equivFin (Fin (k₁.val + 1))) noise) = some c} <
          (Measure.pi (fun _ : Fin (k₂.val + 1) => noiseLaw)).real
            {noise : Fin (k₂.val + 1) -> ℝ |
              ∃ c : Fin (k₂.val + 1),
                pg23ActiveSourceChoice Finset.univ
                    (fun _ : Fin (k₂.val + 1) => PpolyDiff)
                    (pg23PolycultureType v
                      (Fintype.equivFin (Fin (k₂.val + 1))) noise) = some c})

/-- The source-facing conditional statement of Theorem 3.  It is written over
the literal differential source choice, conditional only at positive-mass
access atoms.  The source support condition rules out encoded access counts
outside `1, ..., #College`; atomless values remain an explicit additional
condition used by the literal-clearing bridge. -/
def review_theorem3_actualConditionalSourceSpec : Prop :=
  ∀ {College : Type v} [Fintype College] [Nonempty College],
  ∀
    (valueLaw noiseLaw : Measure ℝ)
    [IsProbabilityMeasure valueLaw] [IsProbabilityMeasure noiseLaw]
    [NoAtoms valueLaw]
    (hvalue : pg23ConnectedSupport valueLaw)
    (hnoise : pg23ConnectedSupport noiseLaw)
    {n : ℕ} (accessLaw : Measure (Fin n)) [IsProbabilityMeasure accessLaw]
    {Pmono PmonoDiff PpolyDiff S : ℝ} (hS : 0 < S ∧ S < 1)
    (hmono_clear : pg23SourceMarketClearing
      (pg23SourceAggregateDemand
        (pg23MonocultureTypeLaw (College := College) valueLaw noiseLaw))
      (fun _ : College => S / (Fintype.card College : ℝ))
      (fun _ : College => Pmono))
    (hmonoDiff_clear :
      pg23DifferentialSourceMarketClearing
          (pg23DifferentialSourceAggregateDemand
            (pg23MonocultureDifferentialTypeLaw
              (College := College) accessLaw valueLaw noiseLaw))
          (fun _ : College => S / (Fintype.card College : ℝ))
          (fun _ : College => PmonoDiff))
    (haccess_support : ∀ access : Fin n,
      0 < accessLaw.real ({access} : Set (Fin n)) ->
        access.val + 1 ≤ Fintype.card College)
    (hpolyDiff_clear :
      pg23DifferentialSourceMarketClearing
          (pg23DifferentialSourceAggregateDemand
            (pg23PolycultureDifferentialTypeLaw
              (College := College) accessLaw valueLaw noiseLaw))
          (fun _ : College => S / (Fintype.card College : ℝ))
          (fun _ : College => PpolyDiff)),
    (∀ (k : Fin n) (v : ℝ),
      0 < accessLaw.real ({k} : Set (Fin n)) ->
      pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValueMonocultureApplicantLaw
            (College := College) noiseLaw v)
          k (fun _ : College => PmonoDiff) =
        (pg23FixedValueMonocultureApplicantLaw
          (College := College) noiseLaw v).real
          {eta : PG23ApplicantType College |
            ∃ c : College,
              pg23ActiveSourceChoice Finset.univ
                  (fun _ : College => Pmono) eta = some c}) ∧
    (∀ (k₁ k₂ : Fin n) (v : ℝ),
      0 < accessLaw.real ({k₁} : Set (Fin n)) ->
      0 < accessLaw.real ({k₂} : Set (Fin n)) ->
      pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValueMonocultureApplicantLaw
            (College := College) noiseLaw v)
          k₁ (fun _ : College => PmonoDiff) =
        pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValueMonocultureApplicantLaw
            (College := College) noiseLaw v)
          k₂ (fun _ : College => PmonoDiff)) ∧
    (∀ (k₁ k₂ : Fin n) (v : ℝ), k₁ ≤ k₂ ->
      0 < accessLaw.real ({k₁} : Set (Fin n)) ->
      0 < accessLaw.real ({k₂} : Set (Fin n)) ->
      pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValuePolycultureApplicantLaw
            (College := College) noiseLaw v)
          k₁ (fun _ : College => PpolyDiff) ≤
        pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValuePolycultureApplicantLaw
            (College := College) noiseLaw v)
          k₂ (fun _ : College => PpolyDiff)) ∧
    (∀ (v : ℝ), PpolyDiff - v ∈ interior noiseLaw.support ->
      ∀ {k₁ k₂ : Fin n}, k₁ < k₂ ->
        0 < accessLaw.real ({k₁} : Set (Fin n)) ->
        0 < accessLaw.real ({k₂} : Set (Fin n)) ->
        pg23AccessConditionalDifferentialSourceMatchProbability
            accessLaw
            (pg23FixedValuePolycultureApplicantLaw
              (College := College) noiseLaw v)
            k₁ (fun _ : College => PpolyDiff) <
          pg23AccessConditionalDifferentialSourceMatchProbability
            accessLaw
            (pg23FixedValuePolycultureApplicantLaw
              (College := College) noiseLaw v)
            k₂ (fun _ : College => PpolyDiff))

end PaperInterface

end PG23MonocultureMatching

namespace PG23MonocultureMatching.GeneralSourceBridge

open MeasureTheory Set
open PG23MonocultureMatching
open scoped Topology

universe u

/-- The elementary conditional probability of a noise event after observing a
positive-mass application-access realization in the independent source product
law. -/
noncomputable def pg23AccessConditionalNoiseEventProbability {n : ℕ}
    (accessLaw : Measure (Fin n)) (noiseLaw : Measure ℝ)
    (access : Fin n) (event : Set ℝ) : ℝ :=
  (accessLaw.prod noiseLaw).real ({access} ×ˢ event) /
    accessLaw.real ({access} : Set (Fin n))

/-- Independence makes conditioning on a positive-mass access realization leave
the noise-event probability unchanged. -/
theorem pg23AccessConditionalNoiseEventProbability_eq_noiseEvent {n : ℕ}
    (accessLaw : Measure (Fin n)) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure accessLaw] [IsProbabilityMeasure noiseLaw]
    (access : Fin n) (event : Set ℝ)
    (haccess : 0 < accessLaw.real ({access} : Set (Fin n))) :
    pg23AccessConditionalNoiseEventProbability accessLaw noiseLaw access event =
      noiseLaw.real event := by
  unfold pg23AccessConditionalNoiseEventProbability
  rw [measureReal_prod_prod]
  exact mul_div_cancel_left₀ _ (ne_of_gt haccess)

/-- At a common raw cutoff, the ordinary conditional matching probability for
a positive-mass access count is the literal weak monoculture choice event. -/
theorem pg23AccessConditionalMonocultureMatchProbability_eq_activeChoiceEvent {n : ℕ}
    (accessLaw : Measure (Fin n)) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure accessLaw] [IsProbabilityMeasure noiseLaw]
    (access : Fin n) (value cutoff : ℝ)
    (ranking : PG23Ranking (Fin (access.val + 1)))
    (haccess : 0 < accessLaw.real ({access} : Set (Fin n))) :
    pg23AccessConditionalNoiseEventProbability accessLaw noiseLaw access
        {noise : ℝ | cutoff ≤ value + noise} =
      noiseLaw.real {noise : ℝ |
        ∃ c : Fin (access.val + 1),
          pg23ActiveSourceChoice Finset.univ
              (fun _ : Fin (access.val + 1) => cutoff)
              (pg23MonocultureType value noise ranking) = some c} := by
  rw [pg23AccessConditionalNoiseEventProbability_eq_noiseEvent
    accessLaw noiseLaw access {noise : ℝ | cutoff ≤ value + noise} haccess]
  congr 1
  ext noise
  constructor
  · intro hweak
    apply
      (pg23MonocultureActiveSourceChoice_matched_iff_cutoffWeaklyCrossedOn
        value noise ranking Finset.univ
        (fun _ : Fin (access.val + 1) => cutoff)).2
    refine ⟨⟨0, Nat.zero_lt_succ access.val⟩, Finset.mem_univ _, ?_⟩
    simpa [AppliedModelingLib.Matching.noisyScore] using hweak
  · intro hmatch
    rcases
        (pg23MonocultureActiveSourceChoice_matched_iff_cutoffWeaklyCrossedOn
          value noise ranking Finset.univ
          (fun _ : Fin (access.val + 1) => cutoff)).1 hmatch with
      ⟨c, _, hcross⟩
    simpa [AppliedModelingLib.Matching.noisyScore] using hcross

/-- In the literal differential-access source model, a monoculture applicant
matches exactly when its common noise realization weakly crosses the shared raw
cutoff.  The active top-k set is nonempty because every encoded access count is
positive. -/
theorem pg23DifferentialMonocultureSourceChoice_matched_iff_cutoffWeaklyCrossed
    {College : Type u} [Fintype College] [Nonempty College] {n : ℕ}
    (access : Fin n) (value noise cutoff : ℝ) (ranking : PG23Ranking College) :
    (∃ c : College,
      pg23DifferentialSourceChoice (fun _ : College => cutoff)
        ⟨access, pg23MonocultureType value noise ranking⟩ = some c) ↔
      cutoff ≤ value + noise := by
  change
    (∃ c : College,
      pg23ActiveSourceChoice
          (pg23TopKApplicationSet (access.val + 1) ranking)
          (fun _ : College => cutoff)
          (pg23MonocultureType value noise ranking) = some c) ↔
        cutoff ≤ value + noise
  constructor
  · intro hmatch
    rcases
        (pg23MonocultureActiveSourceChoice_matched_iff_cutoffWeaklyCrossedOn
          value noise ranking
          (pg23TopKApplicationSet (access.val + 1) ranking)
          (fun _ : College => cutoff)).1 hmatch with
      ⟨c, _, hcross⟩
    simpa [AppliedModelingLib.Matching.noisyScore] using hcross
  · intro hweak
    apply
      (pg23MonocultureActiveSourceChoice_matched_iff_cutoffWeaklyCrossedOn
        value noise ranking
        (pg23TopKApplicationSet (access.val + 1) ranking)
        (fun _ : College => cutoff)).2
    refine ⟨ranking.symm ⟨0, Fintype.card_pos⟩, ?_, ?_⟩
    · exact pg23TopKApplicationSet_top_mem ranking (Nat.zero_lt_succ access.val)
    · simpa [AppliedModelingLib.Matching.noisyScore] using hweak

/-- In the literal differential-access source model, a polyculture applicant
matches exactly when an active top-k college weakly crosses the shared raw
cutoff. -/
theorem pg23DifferentialPolycultureSourceChoice_matched_iff_topKWeaklyCrossed
    {College : Type u} [Fintype College] {n : ℕ}
    (access : Fin n) (value cutoff : ℝ) (ranking : PG23Ranking College)
    (noise : College -> ℝ) :
    (∃ c : College,
      pg23DifferentialSourceChoice (fun _ : College => cutoff)
        ⟨access, pg23PolycultureType value ranking noise⟩ = some c) ↔
      ∃ c : College, c ∈ pg23TopKApplicationSet (access.val + 1) ranking ∧
        cutoff ≤ value + noise c := by
  change
    (∃ c : College,
      pg23ActiveSourceChoice
          (pg23TopKApplicationSet (access.val + 1) ranking)
          (fun _ : College => cutoff)
          (pg23PolycultureType value ranking noise) = some c) ↔
        ∃ c : College, c ∈ pg23TopKApplicationSet (access.val + 1) ranking ∧
          cutoff ≤ value + noise c
  rw [pg23ActiveSourceChoice_some_iff_exists_active_affordable]
  simp only [pg23Affordable, pg23PolycultureType_score]

/-- When an application count is admissible for the source's finite college
set, its `Fin k` component carrier is exactly the ranking-dependent top-k
active set. -/
noncomputable def pg23TopKApplicationIndexEquiv
    {College : Type u} [Fintype College]
    (ranking : PG23Ranking College) (k : ℕ) (hk : k ≤ Fintype.card College) :
    Fin k ≃ {c // c ∈ pg23TopKApplicationSet k ranking} where
  toFun i :=
    ⟨ranking.symm ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, by
      rw [pg23TopKApplicationSet_mem]
      simp⟩
  invFun c :=
    ⟨(ranking c).val, (pg23TopKApplicationSet_mem k ranking c).1 c.property⟩
  left_inv i := by
    apply Fin.ext
    simp
  right_inv c := by
    apply Subtype.ext
    simp

/-- For a fixed source ranking, restricting literal iid College-coordinate noise
to the ranking-dependent top-k set and reindexing it by
`pg23TopKApplicationIndexEquiv` has the iid `Fin k` law. This is a
finite-product transport only: it does not condition on, or assert independence
from, a random ranking. -/
theorem pg23TopKNoiseLaw_iid
    {College : Type u} [Fintype College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    (ranking : PG23Ranking College) (k : ℕ)
    (hk : k ≤ Fintype.card College) :
    (Measure.pi (fun _ : College => noiseLaw)).map
        (fun noise (i : Fin k) =>
          noise (pg23TopKApplicationIndexEquiv ranking k hk i)) =
      Measure.pi (fun _ : Fin k => noiseLaw) := by
  classical
  let p : College → Prop := fun c => c ∈ pg23TopKApplicationSet k ranking
  let e : Fin k ≃ {c // p c} := pg23TopKApplicationIndexEquiv ranking k hk
  letI : Fintype {c // p c} := Subtype.fintype p
  let hsplit := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (α := fun _ : College => ℝ) (μ := fun _ : College => noiseLaw) p
  let hproject := MeasureTheory.measurePreserving_fst
    (μ := Measure.pi fun _ : {c // p c} => noiseLaw)
    (ν := Measure.pi fun _ : {c // ¬ p c} => noiseLaw)
  let hreindex := MeasureTheory.measurePreserving_piCongrLeft
    (α := fun _ : Fin k => ℝ) (μ := fun _ : Fin k => noiseLaw) e.symm
  have htransport := hreindex.comp (hproject.comp hsplit)
  have hfun : (fun noise (i : Fin k) =>
      noise (pg23TopKApplicationIndexEquiv ranking k hk i)) =
      fun noise =>
        (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e.symm)
          (Prod.fst
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : College => ℝ) p) noise)) := by
    funext noise i
    conv_rhs => rw [← e.symm_apply_apply i]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  rw [hfun]
  exact htransport.map_eq

/-- The conditional component probability of a polyculture matching event after
fixing an application-access realization.  The noise-vector type is the one
appropriate to that access count. -/
noncomputable def pg23AccessConditionalPolycultureMatchProbability {n : ℕ}
    (accessLaw : Measure (Fin n)) (noiseLaw : Measure ℝ)
    (access : Fin n) (value cutoff : ℝ)
    (ranking : PG23Ranking (Fin (access.val + 1))) : ℝ :=
  (accessLaw.prod (Measure.pi fun _ : Fin (access.val + 1) => noiseLaw)).real
      ({access} ×ˢ {noise : Fin (access.val + 1) -> ℝ |
        ∃ c : Fin (access.val + 1),
          pg23ActiveSourceChoice Finset.univ
              (fun _ : Fin (access.val + 1) => cutoff)
              (pg23PolycultureType value ranking noise) = some c}) /
    accessLaw.real ({access} : Set (Fin n))

/-- For a positive-mass application count, the conditional component
probability is exactly the literal polyculture matching event used by Theorem
3's comparison. -/
theorem pg23AccessConditionalPolycultureMatchProbability_eq_activeChoiceEvent
    {n : ℕ} (accessLaw : Measure (Fin n)) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure accessLaw] [IsProbabilityMeasure noiseLaw]
    (access : Fin n) (value cutoff : ℝ)
    (ranking : PG23Ranking (Fin (access.val + 1)))
    (haccess : 0 < accessLaw.real ({access} : Set (Fin n))) :
    pg23AccessConditionalPolycultureMatchProbability
        accessLaw noiseLaw access value cutoff ranking =
      (Measure.pi fun _ : Fin (access.val + 1) => noiseLaw).real
        {noise : Fin (access.val + 1) -> ℝ |
          ∃ c : Fin (access.val + 1),
            pg23ActiveSourceChoice Finset.univ
                (fun _ : Fin (access.val + 1) => cutoff)
                (pg23PolycultureType value ranking noise) = some c} := by
  unfold pg23AccessConditionalPolycultureMatchProbability
  rw [measureReal_prod_prod]
  exact mul_div_cancel_left₀ _ (ne_of_gt haccess)

/-- Conditioning the actual differential source choice event on a positive-mass
access atom leaves precisely the fixed top-k source event under the underlying
applicant law. -/
theorem pg23AccessConditionalDifferentialSourceMatchProbability_eq_topKEvent
    {College : Type u} [Fintype College] {n : ℕ}
    (accessLaw : Measure (Fin n))
    (baseLaw : Measure (PG23ApplicantType College))
    [IsProbabilityMeasure accessLaw] [IsProbabilityMeasure baseLaw]
    (access : Fin n) (cutoff : College -> ℝ)
    (haccess_admissible : access.val + 1 ≤ Fintype.card College)
    (haccess : 0 < accessLaw.real ({access} : Set (Fin n))) :
    pg23AccessConditionalDifferentialSourceMatchProbability
        accessLaw baseLaw access cutoff =
      baseLaw.real {eta : PG23ApplicantType College |
        ∃ c : College,
          pg23ActiveSourceChoice
              (pg23TopKApplicationSet (access.val + 1) eta.1) cutoff eta = some c} := by
  have hset :
      {theta : PG23DifferentialApplicantType College n |
        theta.1 = access ∧ ∃ c : College,
          pg23DifferentialSourceChoice cutoff theta = some c} =
        ({access} : Set (Fin n)) ×ˢ
          {eta : PG23ApplicantType College |
            ∃ c : College,
              pg23ActiveSourceChoice
                  (pg23TopKApplicationSet (access.val + 1) eta.1) cutoff eta = some c} := by
    ext theta
    rcases theta with ⟨realizedAccess, eta⟩
    constructor
    · rintro ⟨haccess_eq, hmatch⟩
      change realizedAccess = access at haccess_eq
      subst realizedAccess
      refine ⟨rfl, ?_⟩
      simpa [pg23DifferentialSourceChoice, pg23DifferentialActiveSet] using hmatch
    · rintro ⟨haccess_eq, hmatch⟩
      change realizedAccess = access at haccess_eq
      subst realizedAccess
      refine ⟨rfl, ?_⟩
      simpa [pg23DifferentialSourceChoice, pg23DifferentialActiveSet] using hmatch
  unfold pg23AccessConditionalDifferentialSourceMatchProbability
  rw [pg23DifferentialTypeLaw, hset, measureReal_prod_prod]
  exact mul_div_cancel_left₀ _ (ne_of_gt haccess)

/-- For a fixed source ranking, the literal polyculture top-k source choice
event has the iid probability of its selected coordinates.  This transports
only the iid noise restriction; averaging over the random ranking remains a
separate step. -/
theorem pg23FixedRankingPolycultureTopKChoiceProbability_eq_iid
    {College : Type u} [Fintype College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    (ranking : PG23Ranking College) (k : ℕ)
    (hk : k ≤ Fintype.card College) (value cutoff : ℝ) :
    (Measure.pi (fun _ : College => noiseLaw)).real
        {noise : College -> ℝ |
          ∃ c : College,
            pg23ActiveSourceChoice (pg23TopKApplicationSet k ranking)
                (fun _ : College => cutoff)
                (pg23PolycultureType value ranking noise) = some c} =
      (Measure.pi (fun _ : Fin k => noiseLaw)).real
        {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} := by
  let e : Fin k ≃ {c // c ∈ pg23TopKApplicationSet k ranking} :=
    pg23TopKApplicationIndexEquiv ranking k hk
  have hrestriction_meas :
      Measurable (fun noise : College -> ℝ => fun i : Fin k => noise (e i)) := by
    fun_prop
  have hcanonical_meas :
      MeasurableSet {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} := by
    have hset :
        {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} =
          ⋃ i : Fin k, {noise : Fin k -> ℝ | cutoff ≤ value + noise i} := by
      ext noise
      simp
    rw [hset]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_le measurable_const (by fun_prop)
  have hpreimage :
      (fun noise : College -> ℝ => fun i : Fin k => noise (e i)) ⁻¹'
          {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} =
        {noise : College -> ℝ |
          ∃ c : College,
            pg23ActiveSourceChoice (pg23TopKApplicationSet k ranking)
                (fun _ : College => cutoff)
                (pg23PolycultureType value ranking noise) = some c} := by
    ext noise
    change
      (∃ i : Fin k, cutoff ≤ value + noise (e i)) ↔
        ∃ c : College,
          pg23ActiveSourceChoice (pg23TopKApplicationSet k ranking)
              (fun _ : College => cutoff)
              (pg23PolycultureType value ranking noise) = some c
    rw [pg23ActiveSourceChoice_some_iff_exists_active_affordable]
    simp only [pg23Affordable, pg23PolycultureType_score]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, (e i).property, by simpa using hi⟩
    · rintro ⟨c, hc, hweak⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨c, hc⟩
      refine ⟨i, ?_⟩
      have hci : (e i : College) = c := congrArg Subtype.val hi
      simpa [hci] using hweak
  have hiid :
      (Measure.pi (fun _ : College => noiseLaw)).map
          (fun noise (i : Fin k) => noise (e i)) =
        Measure.pi (fun _ : Fin k => noiseLaw) := by
    simpa [e] using pg23TopKNoiseLaw_iid noiseLaw ranking k hk
  calc
    (Measure.pi (fun _ : College => noiseLaw)).real
        {noise : College -> ℝ |
          ∃ c : College,
            pg23ActiveSourceChoice (pg23TopKApplicationSet k ranking)
                (fun _ : College => cutoff)
                (pg23PolycultureType value ranking noise) = some c} =
        (Measure.pi (fun _ : College => noiseLaw)).real
          ((fun noise : College -> ℝ => fun i : Fin k => noise (e i)) ⁻¹'
            {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i}) := by
          rw [hpreimage]
    _ = ((Measure.pi (fun _ : College => noiseLaw)).map
          (fun noise : College -> ℝ => fun i : Fin k => noise (e i))).real
            {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} :=
      (map_measureReal_apply hrestriction_meas hcanonical_meas).symm
    _ = (Measure.pi (fun _ : Fin k => noiseLaw)).real
          {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} := by
      rw [hiid]

/-- Averaging the fixed-ranking top-k choice event over the source's independent
uniform ranking leaves its iid `Fin k` probability unchanged.  This is only a
ranking/noise transport at a fixed value and cutoff; it makes no market-clearing
or equilibrium assertion. -/
theorem pg23UniformRankingPolycultureTopKChoiceProbability_eq_iid
    {College : Type u} [Fintype College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    (k : ℕ) (hk : k ≤ Fintype.card College) (value cutoff : ℝ) :
    ((pg23UniformRankingLaw (College := College)).prod
      (Measure.pi fun _ : College => noiseLaw)).real
        {sample : PG23Ranking College × (College -> ℝ) |
          ∃ c : College,
            pg23ActiveSourceChoice (pg23TopKApplicationSet k sample.1)
                (fun _ : College => cutoff)
                (pg23PolycultureType value sample.1 sample.2) = some c} =
      (Measure.pi (fun _ : Fin k => noiseLaw)).real
        {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} := by
  classical
  let rankingLaw : Measure (PG23Ranking College) :=
    pg23UniformRankingLaw (College := College)
  let iidNoiseLaw : Measure (College -> ℝ) :=
    Measure.pi fun _ : College => noiseLaw
  let canonicalNoiseLaw : Measure (Fin k -> ℝ) :=
    Measure.pi fun _ : Fin k => noiseLaw
  let event : Set (PG23Ranking College × (College -> ℝ)) :=
    {sample | ∃ c : College,
      pg23ActiveSourceChoice (pg23TopKApplicationSet k sample.1)
          (fun _ : College => cutoff)
          (pg23PolycultureType value sample.1 sample.2) = some c}
  letI : IsProbabilityMeasure rankingLaw := by
    simpa [rankingLaw] using
      (pg23UniformRankingLaw_isProbabilityMeasure (College := College))
  letI : IsProbabilityMeasure iidNoiseLaw := by
    dsimp [iidNoiseLaw]
    infer_instance
  have hsampleToType :
      Measurable (fun sample : PG23Ranking College × (College -> ℝ) =>
        pg23PolycultureType value sample.1 sample.2) := by
    unfold pg23PolycultureType
    fun_prop
  have hchoice (c : College) :
      MeasurableSet
        {sample : PG23Ranking College × (College -> ℝ) |
          pg23ActiveSourceChoice (pg23TopKApplicationSet k sample.1)
              (fun _ : College => cutoff)
              (pg23PolycultureType value sample.1 sample.2) = some c} := by
    simpa [pg23PolycultureType] using
      MeasurableSet.preimage
        (pg23TopKActiveSourceChoice_fiber_measurable
          (College := College) k (fun _ : College => cutoff) c)
        hsampleToType
  have hevent : MeasurableSet event := by
    have hevent_eq : event =
        ⋃ c : College,
          {sample : PG23Ranking College × (College -> ℝ) |
            pg23ActiveSourceChoice (pg23TopKApplicationSet k sample.1)
                (fun _ : College => cutoff)
                (pg23PolycultureType value sample.1 sample.2) = some c} := by
      ext sample
      simp [event]
    rw [hevent_eq]
    exact MeasurableSet.iUnion hchoice
  have hsection (ranking : PG23Ranking College) :
      iidNoiseLaw.real (Prod.mk ranking ⁻¹' event) =
        canonicalNoiseLaw.real
          {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} := by
    have hsection_set : Prod.mk ranking ⁻¹' event =
        {noise : College -> ℝ |
          ∃ c : College,
            pg23ActiveSourceChoice (pg23TopKApplicationSet k ranking)
                (fun _ : College => cutoff)
                (pg23PolycultureType value ranking noise) = some c} := by
      ext noise
      rfl
    rw [hsection_set]
    simpa [iidNoiseLaw, canonicalNoiseLaw] using
      pg23FixedRankingPolycultureTopKChoiceProbability_eq_iid
        noiseLaw ranking k hk value cutoff
  change (rankingLaw.prod iidNoiseLaw).real event =
    canonicalNoiseLaw.real
      {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i}
  calc
    (rankingLaw.prod iidNoiseLaw).real event =
        ∫ ranking, iidNoiseLaw.real (Prod.mk ranking ⁻¹' event) ∂rankingLaw :=
      (pg23_integral_sectionProbability_eq_productProbability
        rankingLaw iidNoiseLaw hevent).symm
    _ = ∫ _ : PG23Ranking College,
        canonicalNoiseLaw.real
          {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} ∂rankingLaw := by
      apply integral_congr_ae
      filter_upwards with ranking
      exact hsection ranking
    _ = canonicalNoiseLaw.real
        {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} := by
      simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]

/-- The fixed-value monoculture source law has total mass one. -/
theorem pg23FixedValueMonocultureApplicantLaw_isProbabilityMeasure
    {College : Type u} [Fintype College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw] (value : ℝ) :
    IsProbabilityMeasure
      (pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value) := by
  letI : IsProbabilityMeasure (pg23UniformRankingLaw (College := College)) :=
    pg23UniformRankingLaw_isProbabilityMeasure
  unfold pg23FixedValueMonocultureApplicantLaw
  exact Measure.isProbabilityMeasure_map (by
    unfold pg23MonocultureType
    fun_prop : Measurable (fun sample : PG23Ranking College × ℝ =>
      pg23MonocultureType value sample.2 sample.1)).aemeasurable

/-- At a positive literal application count, fixed-value monoculture matching
under the actual source law is exactly the common-noise weak-crossing event.
The ranking has no residual effect because every active college has the same
score. -/
theorem pg23FixedValueMonocultureApplicantLaw_topKChoiceProbability_eq_noiseEvent
    {College : Type u} [Fintype College] [Nonempty College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    (k : ℕ) (hk : k ≤ Fintype.card College) (hk_pos : 0 < k)
    (value cutoff : ℝ) :
    (pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value).real
        {eta : PG23ApplicantType College |
          ∃ c : College,
            pg23ActiveSourceChoice (pg23TopKApplicationSet k eta.1)
                (fun _ : College => cutoff) eta = some c} =
      noiseLaw.real {noise : ℝ | cutoff ≤ value + noise} := by
  classical
  letI : IsProbabilityMeasure (pg23UniformRankingLaw (College := College)) :=
    pg23UniformRankingLaw_isProbabilityMeasure
  let sampleToType : PG23Ranking College × ℝ -> PG23ApplicantType College :=
    fun sample => pg23MonocultureType value sample.2 sample.1
  let target : Set (PG23ApplicantType College) :=
    {eta | ∃ c : College,
      pg23ActiveSourceChoice (pg23TopKApplicationSet k eta.1)
          (fun _ : College => cutoff) eta = some c}
  let event : Set (PG23Ranking College × ℝ) :=
    {sample | ∃ c : College,
      pg23ActiveSourceChoice (pg23TopKApplicationSet k sample.1)
          (fun _ : College => cutoff)
          (pg23MonocultureType value sample.2 sample.1) = some c}
  let tail : Set ℝ := {noise | cutoff ≤ value + noise}
  have hsampleToType : Measurable sampleToType := by
    unfold sampleToType pg23MonocultureType
    fun_prop
  have htarget : MeasurableSet target := by
    have htarget_eq : target =
        ⋃ c : College,
          {eta : PG23ApplicantType College |
            pg23ActiveSourceChoice (pg23TopKApplicationSet k eta.1)
                (fun _ : College => cutoff) eta = some c} := by
      ext eta
      simp [target]
    rw [htarget_eq]
    exact MeasurableSet.iUnion fun c =>
      pg23TopKActiveSourceChoice_fiber_measurable
        (College := College) k (fun _ : College => cutoff) c
  have hpreimage : sampleToType ⁻¹' target = event := by
    ext sample
    rfl
  have hevent : event = Prod.snd ⁻¹' tail := by
    ext sample
    change
      (∃ c : College,
        pg23ActiveSourceChoice (pg23TopKApplicationSet k sample.1)
            (fun _ : College => cutoff)
            (pg23MonocultureType value sample.2 sample.1) = some c) ↔
        cutoff ≤ value + sample.2
    constructor
    · intro hmatch
      rcases
          (pg23MonocultureActiveSourceChoice_matched_iff_cutoffWeaklyCrossedOn
            value sample.2 sample.1 (pg23TopKApplicationSet k sample.1)
            (fun _ : College => cutoff)).1 hmatch with
        ⟨c, _hc, hcross⟩
      simpa [AppliedModelingLib.Matching.noisyScore] using hcross
    · intro hcross
      apply
        (pg23MonocultureActiveSourceChoice_matched_iff_cutoffWeaklyCrossedOn
          value sample.2 sample.1 (pg23TopKApplicationSet k sample.1)
          (fun _ : College => cutoff)).2
      refine ⟨sample.1.symm ⟨0, Fintype.card_pos⟩,
        pg23TopKApplicationSet_top_mem sample.1 hk_pos, ?_⟩
      simpa [AppliedModelingLib.Matching.noisyScore] using hcross
  have htail : MeasurableSet tail := by
    dsimp [tail]
    exact measurableSet_le measurable_const (measurable_const.add measurable_id)
  calc
    (pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value).real target =
        (Measure.map sampleToType
          ((pg23UniformRankingLaw (College := College)).prod noiseLaw)).real target := by
      rfl
    _ = ((pg23UniformRankingLaw (College := College)).prod noiseLaw).real
          (sampleToType ⁻¹' target) :=
      map_measureReal_apply hsampleToType htarget
    _ = ((pg23UniformRankingLaw (College := College)).prod noiseLaw).real event := by
      rw [hpreimage]
    _ = ((pg23UniformRankingLaw (College := College)).prod noiseLaw).real
          (Prod.snd ⁻¹' tail) := by
      rw [hevent]
    _ = (Measure.map Prod.snd
          ((pg23UniformRankingLaw (College := College)).prod noiseLaw)).real tail :=
      (map_measureReal_apply measurable_snd htail).symm
    _ = noiseLaw.real tail := by
      simpa using (Measure.map_snd_prod
        (μ := pg23UniformRankingLaw (College := College)) (ν := noiseLaw))

/-- Baseline fixed-value monoculture matching is the same common-noise event.
The full active set is obtained as the source top-`#College` set. -/
theorem pg23FixedValueMonocultureApplicantLaw_matchProbability_eq_noiseEvent
    {College : Type u} [Fintype College] [Nonempty College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw] (value cutoff : ℝ) :
    (pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value).real
        {eta : PG23ApplicantType College |
          ∃ c : College,
            pg23ActiveSourceChoice Finset.univ
                (fun _ : College => cutoff) eta = some c} =
      noiseLaw.real {noise : ℝ | cutoff ≤ value + noise} := by
  have htop :=
    pg23FixedValueMonocultureApplicantLaw_topKChoiceProbability_eq_noiseEvent
      (College := College) noiseLaw (Fintype.card College) le_rfl
      Fintype.card_pos value cutoff
  simpa only [pg23TopKApplicationSet_eq_univ_of_card_le _ le_rfl] using htop

/-- At a positive source access atom, the actual fixed-value monoculture
conditional probability is the common-noise weak-crossing probability. -/
theorem pg23AccessConditionalFixedValueMonocultureMatchProbability_eq_noiseEvent
    {College : Type u} [Fintype College] [Nonempty College] {n : ℕ}
    (accessLaw : Measure (Fin n)) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure accessLaw] [IsProbabilityMeasure noiseLaw]
    (access : Fin n) (value cutoff : ℝ)
    (haccess_admissible : access.val + 1 ≤ Fintype.card College)
    (haccess : 0 < accessLaw.real ({access} : Set (Fin n))) :
    pg23AccessConditionalDifferentialSourceMatchProbability
        accessLaw
        (pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value)
        access (fun _ : College => cutoff) =
      noiseLaw.real {noise : ℝ | cutoff ≤ value + noise} := by
  let baseLaw : Measure (PG23ApplicantType College) :=
    pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value
  letI : IsProbabilityMeasure baseLaw := by
    simpa [baseLaw] using
      (pg23FixedValueMonocultureApplicantLaw_isProbabilityMeasure
        (College := College) noiseLaw value)
  calc
    pg23AccessConditionalDifferentialSourceMatchProbability
        accessLaw baseLaw access (fun _ : College => cutoff) =
      baseLaw.real {eta : PG23ApplicantType College |
        ∃ c : College,
          pg23ActiveSourceChoice
              (pg23TopKApplicationSet (access.val + 1) eta.1)
              (fun _ : College => cutoff) eta = some c} :=
      pg23AccessConditionalDifferentialSourceMatchProbability_eq_topKEvent
        accessLaw baseLaw access (fun _ : College => cutoff)
          haccess_admissible haccess
    _ = noiseLaw.real {noise : ℝ | cutoff ≤ value + noise} := by
      exact pg23FixedValueMonocultureApplicantLaw_topKChoiceProbability_eq_noiseEvent
        noiseLaw (access.val + 1) haccess_admissible (Nat.zero_lt_succ _) value cutoff

/-- The actual fixed-value source conditional probability is equal to the
canonical weak monoculture event used by the existing Theorem 3 comparison. -/
theorem pg23AccessConditionalFixedValueMonocultureMatchProbability_eq_activeChoiceEvent
    {College : Type u} [Fintype College] [Nonempty College] {n : ℕ}
    (accessLaw : Measure (Fin n)) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure accessLaw] [IsProbabilityMeasure noiseLaw]
    (access : Fin n) (value cutoff : ℝ)
    (haccess_admissible : access.val + 1 ≤ Fintype.card College)
    (haccess : 0 < accessLaw.real ({access} : Set (Fin n))) :
    pg23AccessConditionalDifferentialSourceMatchProbability
        accessLaw
        (pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value)
        access (fun _ : College => cutoff) =
      noiseLaw.real {noise : ℝ |
        ∃ c : Fin (access.val + 1),
          pg23ActiveSourceChoice Finset.univ
              (fun _ : Fin (access.val + 1) => cutoff)
              (pg23MonocultureType value noise
                (Fintype.equivFin (Fin (access.val + 1)))) = some c} := by
  calc
    pg23AccessConditionalDifferentialSourceMatchProbability
        accessLaw
        (pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value)
        access (fun _ : College => cutoff) =
      noiseLaw.real {noise : ℝ | cutoff ≤ value + noise} :=
      pg23AccessConditionalFixedValueMonocultureMatchProbability_eq_noiseEvent
        accessLaw noiseLaw access value cutoff haccess_admissible haccess
    _ = pg23AccessConditionalNoiseEventProbability accessLaw noiseLaw access
        {noise : ℝ | cutoff ≤ value + noise} :=
      (pg23AccessConditionalNoiseEventProbability_eq_noiseEvent
        accessLaw noiseLaw access {noise : ℝ | cutoff ≤ value + noise} haccess).symm
    _ = noiseLaw.real {noise : ℝ |
        ∃ c : Fin (access.val + 1),
          pg23ActiveSourceChoice Finset.univ
              (fun _ : Fin (access.val + 1) => cutoff)
              (pg23MonocultureType value noise
                (Fintype.equivFin (Fin (access.val + 1)))) = some c} :=
      pg23AccessConditionalMonocultureMatchProbability_eq_activeChoiceEvent
        accessLaw noiseLaw access value cutoff
          (Fintype.equivFin (Fin (access.val + 1))) haccess

/-- The actual baseline fixed-value monoculture event is equal to the
one-application canonical weak event used on the right-hand side of the
source's first Theorem 3 clause. -/
theorem pg23FixedValueMonocultureApplicantLaw_matchProbability_eq_activeChoiceEvent
    {College : Type u} [Fintype College] [Nonempty College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw] (value cutoff : ℝ) :
    (pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value).real
        {eta : PG23ApplicantType College |
          ∃ c : College,
            pg23ActiveSourceChoice Finset.univ
                (fun _ : College => cutoff) eta = some c} =
      noiseLaw.real {noise : ℝ |
        ∃ c : Fin 1,
          pg23ActiveSourceChoice Finset.univ (fun _ : Fin 1 => cutoff)
              (pg23MonocultureType value noise (Fintype.equivFin (Fin 1))) = some c} := by
  calc
    (pg23FixedValueMonocultureApplicantLaw (College := College) noiseLaw value).real
        {eta : PG23ApplicantType College |
          ∃ c : College,
            pg23ActiveSourceChoice Finset.univ
                (fun _ : College => cutoff) eta = some c} =
      noiseLaw.real {noise : ℝ | cutoff ≤ value + noise} :=
      pg23FixedValueMonocultureApplicantLaw_matchProbability_eq_noiseEvent
        noiseLaw value cutoff
    _ = noiseLaw.real {noise : ℝ |
        ∃ c : Fin 1,
          pg23ActiveSourceChoice Finset.univ (fun _ : Fin 1 => cutoff)
              (pg23MonocultureType value noise (Fintype.equivFin (Fin 1))) = some c} := by
      congr 1
      ext noise
      constructor
      · intro hcross
        apply
          (pg23MonocultureActiveSourceChoice_matched_iff_cutoffWeaklyCrossedOn
            value noise (Fintype.equivFin (Fin 1)) Finset.univ
            (fun _ : Fin 1 => cutoff)).2
        refine ⟨0, Finset.mem_univ _, ?_⟩
        simpa [AppliedModelingLib.Matching.noisyScore] using hcross
      · intro hmatch
        rcases
            (pg23MonocultureActiveSourceChoice_matched_iff_cutoffWeaklyCrossedOn
              value noise (Fintype.equivFin (Fin 1)) Finset.univ
              (fun _ : Fin 1 => cutoff)).1 hmatch with
          ⟨_c, _hc, hcross⟩
        simpa [AppliedModelingLib.Matching.noisyScore] using hcross

/-- The fixed-value ranking/noise source law has total mass one. -/
theorem pg23FixedValuePolycultureApplicantLaw_isProbabilityMeasure
    {College : Type u} [Fintype College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw] (value : ℝ) :
    IsProbabilityMeasure
      (pg23FixedValuePolycultureApplicantLaw (College := College) noiseLaw value) := by
  letI : IsProbabilityMeasure (pg23UniformRankingLaw (College := College)) :=
    pg23UniformRankingLaw_isProbabilityMeasure
  letI : IsProbabilityMeasure (Measure.pi fun _ : College => noiseLaw) := by
    infer_instance
  unfold pg23FixedValuePolycultureApplicantLaw
  exact Measure.isProbabilityMeasure_map (by
    unfold pg23PolycultureType
    fun_prop : Measurable (fun sample : PG23Ranking College × (College -> ℝ) =>
      pg23PolycultureType value sample.1 sample.2)).aemeasurable

/-- Under the fixed-value source law, the actual top-k source choice event has
the canonical iid probability.  This identifies the source's conditional
ranking/noise distribution, not a market-clearing cutoff. -/
theorem pg23FixedValuePolycultureApplicantLaw_topKChoiceProbability_eq_iid
    {College : Type u} [Fintype College]
    (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    (k : ℕ) (hk : k ≤ Fintype.card College) (value cutoff : ℝ) :
    (pg23FixedValuePolycultureApplicantLaw (College := College) noiseLaw value).real
        {eta : PG23ApplicantType College |
          ∃ c : College,
            pg23ActiveSourceChoice (pg23TopKApplicationSet k eta.1)
                (fun _ : College => cutoff) eta = some c} =
      (Measure.pi (fun _ : Fin k => noiseLaw)).real
        {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} := by
  classical
  let sampleToType : PG23Ranking College × (College -> ℝ) ->
      PG23ApplicantType College :=
    fun sample => pg23PolycultureType value sample.1 sample.2
  let target : Set (PG23ApplicantType College) :=
    {eta | ∃ c : College,
      pg23ActiveSourceChoice (pg23TopKApplicationSet k eta.1)
          (fun _ : College => cutoff) eta = some c}
  let event : Set (PG23Ranking College × (College -> ℝ)) :=
    {sample | ∃ c : College,
      pg23ActiveSourceChoice (pg23TopKApplicationSet k sample.1)
          (fun _ : College => cutoff)
          (pg23PolycultureType value sample.1 sample.2) = some c}
  have hsampleToType : Measurable sampleToType := by
    unfold sampleToType pg23PolycultureType
    fun_prop
  have htarget : MeasurableSet target := by
    have htarget_eq : target =
        ⋃ c : College,
          {eta : PG23ApplicantType College |
            pg23ActiveSourceChoice (pg23TopKApplicationSet k eta.1)
                (fun _ : College => cutoff) eta = some c} := by
      ext eta
      simp [target]
    rw [htarget_eq]
    exact MeasurableSet.iUnion fun c =>
      pg23TopKActiveSourceChoice_fiber_measurable
        (College := College) k (fun _ : College => cutoff) c
  have hpreimage : sampleToType ⁻¹' target = event := by
    ext sample
    rfl
  calc
    (pg23FixedValuePolycultureApplicantLaw (College := College) noiseLaw value).real target =
        (Measure.map sampleToType
          ((pg23UniformRankingLaw (College := College)).prod
            (Measure.pi fun _ : College => noiseLaw))).real target := by
      rfl
    _ = ((pg23UniformRankingLaw (College := College)).prod
          (Measure.pi fun _ : College => noiseLaw)).real (sampleToType ⁻¹' target) :=
      map_measureReal_apply hsampleToType htarget
    _ = ((pg23UniformRankingLaw (College := College)).prod
          (Measure.pi fun _ : College => noiseLaw)).real event := by
      rw [hpreimage]
    _ = (Measure.pi (fun _ : Fin k => noiseLaw)).real
          {noise : Fin k -> ℝ | ∃ i : Fin k, cutoff ≤ value + noise i} := by
      exact pg23UniformRankingPolycultureTopKChoiceProbability_eq_iid
        noiseLaw k hk value cutoff

/-- At a positive-mass source access count, the actual differential choice
probability under the fixed-value polyculture law is the canonical iid top-k
weak-crossing probability.  The supplied scalar cutoff is not asserted to be
the market-clearing polyculture cutoff here. -/
theorem pg23AccessConditionalFixedValuePolycultureMatchProbability_eq_iid
    {College : Type u} [Fintype College] {n : ℕ}
    (accessLaw : Measure (Fin n)) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure accessLaw] [IsProbabilityMeasure noiseLaw]
    (access : Fin n) (value cutoff : ℝ)
    (haccess_admissible : access.val + 1 ≤ Fintype.card College)
    (haccess : 0 < accessLaw.real ({access} : Set (Fin n))) :
    pg23AccessConditionalDifferentialSourceMatchProbability
        accessLaw
        (pg23FixedValuePolycultureApplicantLaw (College := College) noiseLaw value)
        access (fun _ : College => cutoff) =
      (Measure.pi (fun _ : Fin (access.val + 1) => noiseLaw)).real
        {noise : Fin (access.val + 1) -> ℝ |
          ∃ i : Fin (access.val + 1), cutoff ≤ value + noise i} := by
  let baseLaw : Measure (PG23ApplicantType College) :=
    pg23FixedValuePolycultureApplicantLaw (College := College) noiseLaw value
  letI : IsProbabilityMeasure baseLaw := by
    simpa [baseLaw] using
      (pg23FixedValuePolycultureApplicantLaw_isProbabilityMeasure
        (College := College) noiseLaw value)
  calc
    pg23AccessConditionalDifferentialSourceMatchProbability
        accessLaw baseLaw access (fun _ : College => cutoff) =
      baseLaw.real {eta : PG23ApplicantType College |
        ∃ c : College,
          pg23ActiveSourceChoice
              (pg23TopKApplicationSet (access.val + 1) eta.1)
              (fun _ : College => cutoff) eta = some c} :=
      pg23AccessConditionalDifferentialSourceMatchProbability_eq_topKEvent
        accessLaw baseLaw access (fun _ : College => cutoff)
          haccess_admissible haccess
    _ = (Measure.pi (fun _ : Fin (access.val + 1) => noiseLaw)).real
        {noise : Fin (access.val + 1) -> ℝ |
          ∃ i : Fin (access.val + 1), cutoff ≤ value + noise i} := by
      exact pg23FixedValuePolycultureApplicantLaw_topKChoiceProbability_eq_iid
        noiseLaw (access.val + 1) haccess_admissible value cutoff

/-- The actual fixed-value polyculture conditional probability is equal to
the canonical active-choice event used by the existing Theorem 3 comparison. -/
theorem pg23AccessConditionalFixedValuePolycultureMatchProbability_eq_activeChoiceEvent
    {College : Type u} [Fintype College] {n : ℕ}
    (accessLaw : Measure (Fin n)) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure accessLaw] [IsProbabilityMeasure noiseLaw]
    (access : Fin n) (value cutoff : ℝ)
    (haccess_admissible : access.val + 1 ≤ Fintype.card College)
    (haccess : 0 < accessLaw.real ({access} : Set (Fin n))) :
    pg23AccessConditionalDifferentialSourceMatchProbability
        accessLaw
        (pg23FixedValuePolycultureApplicantLaw (College := College) noiseLaw value)
        access (fun _ : College => cutoff) =
      (Measure.pi (fun _ : Fin (access.val + 1) => noiseLaw)).real
        {noise : Fin (access.val + 1) -> ℝ |
          ∃ c : Fin (access.val + 1),
            pg23ActiveSourceChoice Finset.univ
                (fun _ : Fin (access.val + 1) => cutoff)
                (pg23PolycultureType value
                  (Fintype.equivFin (Fin (access.val + 1))) noise) = some c} := by
  calc
    pg23AccessConditionalDifferentialSourceMatchProbability
        accessLaw
        (pg23FixedValuePolycultureApplicantLaw (College := College) noiseLaw value)
        access (fun _ : College => cutoff) =
      (Measure.pi (fun _ : Fin (access.val + 1) => noiseLaw)).real
        {noise : Fin (access.val + 1) -> ℝ |
          ∃ i : Fin (access.val + 1), cutoff ≤ value + noise i} :=
      pg23AccessConditionalFixedValuePolycultureMatchProbability_eq_iid
        accessLaw noiseLaw access value cutoff haccess_admissible haccess
    _ = (Measure.pi (fun _ : Fin (access.val + 1) => noiseLaw)).real
        {noise : Fin (access.val + 1) -> ℝ |
          ∃ c : Fin (access.val + 1),
            pg23ActiveSourceChoice Finset.univ
                (fun _ : Fin (access.val + 1) => cutoff)
                (pg23PolycultureType value
                  (Fintype.equivFin (Fin (access.val + 1))) noise) = some c} := by
      congr 1
      ext noise
      change
        (∃ i : Fin (access.val + 1), cutoff ≤ value + noise i) ↔
          ∃ c : Fin (access.val + 1),
            pg23ActiveSourceChoice Finset.univ
                (fun _ : Fin (access.val + 1) => cutoff)
                (pg23PolycultureType value
                  (Fintype.equivFin (Fin (access.val + 1))) noise) = some c
      rw [pg23ActiveSourceChoice_some_iff_exists_active_affordable]
      simp only [Finset.mem_univ, true_and, pg23Affordable,
        pg23PolycultureType_score]

/-- Under the current atomless-value correction, the existing differential
polyculture equal-cutoff theorem supplies a literal common clearing cutoff.
At every source-admissible positive-mass count, its fixed-value conditional
choice probability is the canonical iid weak-crossing probability.  The
explicit support premise is the source requirement that access counts lie in
`{1, ..., #College}`. -/
theorem exists_pg23PolycultureDifferentialClearingScalar_conditionalMatchProbability_eq_iid
    {College : Type u} [Fintype College] [Nonempty College] {n : ℕ}
    (accessLaw : Measure (Fin n)) (valueLaw noiseLaw : Measure ℝ)
    [IsProbabilityMeasure accessLaw] [IsProbabilityMeasure valueLaw]
    [IsProbabilityMeasure noiseLaw] [NoAtoms valueLaw]
    (hvalue : pg23ConnectedSupport valueLaw)
    (hnoise : pg23ConnectedSupport noiseLaw)
    (S : ℝ) (hS : 0 < S ∧ S < 1)
    (haccess_support : ∀ access : Fin n,
      0 < accessLaw.real ({access} : Set (Fin n)) ->
        access.val + 1 ≤ Fintype.card College) :
    ∃ cutoff : ℝ,
      pg23DifferentialSourceMarketClearing
          (pg23DifferentialSourceAggregateDemand
            (pg23PolycultureDifferentialTypeLaw
              (College := College) accessLaw valueLaw noiseLaw))
          (fun _ : College => S / (Fintype.card College : ℝ))
          (fun _ : College => cutoff) ∧
        ∀ (access : Fin n) (value : ℝ),
          0 < accessLaw.real ({access} : Set (Fin n)) ->
          pg23AccessConditionalDifferentialSourceMatchProbability
              accessLaw
              (pg23FixedValuePolycultureApplicantLaw
                (College := College) noiseLaw value)
              access (fun _ : College => cutoff) =
            (Measure.pi (fun _ : Fin (access.val + 1) => noiseLaw)).real
              {noise : Fin (access.val + 1) -> ℝ |
                ∃ i : Fin (access.val + 1), cutoff ≤ value + noise i} := by
  have hlevel : pg23SourceScoreLevelNull
      (pg23PolycultureTypeLaw (College := College) valueLaw noiseLaw) :=
    pg23PolycultureTypeLaw_scoreLevelNull_of_noAtoms_value valueLaw noiseLaw
  rcases PaperInterface.review_lemma_equalCutoffs_differentialAccess_polyculture
      (College := College) accessLaw valueLaw noiseLaw hvalue hnoise hlevel S hS with
    ⟨P, hPclear, _hPunique, cutoff, hconstant⟩
  have hP : P = fun _ : College => cutoff := by
    funext c
    exact hconstant c
  refine ⟨cutoff, ?_, ?_⟩
  · simpa [hP] using hPclear
  · intro access value haccess
    exact pg23AccessConditionalFixedValuePolycultureMatchProbability_eq_iid
      accessLaw noiseLaw access value cutoff
        (haccess_support access haccess) haccess

/-- Literal baseline clearing supplies the source scalar monoculture demand. -/
theorem baseline_scalarDemand_of_literalClearing
    {College : Type u} [Fintype College] [Nonempty College]
    (valueLaw noiseLaw : Measure ℝ)
    [IsProbabilityMeasure valueLaw] [IsProbabilityMeasure noiseLaw]
    [NoAtoms valueLaw] {S cutoff : ℝ}
    (hclear : pg23SourceMarketClearing
      (pg23SourceAggregateDemand
        (pg23MonocultureTypeLaw (College := College) valueLaw noiseLaw))
      (fun _ : College => S / (Fintype.card College : ℝ))
      (fun _ : College => cutoff)) :
    pg23MonocultureScalarMatchDemand valueLaw noiseLaw cutoff = S := by
  letI : IsProbabilityMeasure
      (pg23MonocultureTypeLaw (College := College) valueLaw noiseLaw) :=
    pg23MonocultureTypeLaw_isProbabilityMeasure valueLaw noiseLaw
  have hlevel := pg23MonocultureTypeLaw_scoreLevelNull_of_noAtoms_value
    (College := College) valueLaw noiseLaw
  have htail := pg23SourceMarketClearing_commonCutoff_strictTail_eq_supply
    (pg23MonocultureTypeLaw (College := College) valueLaw noiseLaw) hlevel hclear
  rw [pg23MonocultureSourceMaxScoreLaw_eq_sumLaw] at htail
  rw [pg23MonocultureScalarMatchDemand_eq_sumLaw_strictTail]
  exact htail

/-- Theorem 3's four probability clauses from literal baseline and differential clearing. -/
theorem theorem3_from_literal_clearings :
    PaperInterface.review_theorem3_differentialApplicationAccessFromClearingSpec.{u} := by
  unfold PaperInterface.review_theorem3_differentialApplicationAccessFromClearingSpec
  intro College _ _ valueLaw noiseLaw _ _ _ hvalue hnoise n accessLaw _
    Pmono PmonoDiff PpolyDiff S hS hmono_clear hmonoDiff_clear
  have hmono := baseline_scalarDemand_of_literalClearing valueLaw noiseLaw hmono_clear
  exact @PaperInterface.review_theorem3_differentialApplicationAccessSpec_proof
    College _ _ valueLaw noiseLaw _ _ _ hvalue hnoise n accessLaw _
    Pmono PmonoDiff PpolyDiff S hS hmono hmonoDiff_clear

/-- The literal-clearing proof of the source-facing conditional Theorem 3
contract. Atomless values remain an explicit additional hypothesis. -/
theorem theorem3_actual_conditional_source_from_literal_clearings :
    PaperInterface.review_theorem3_actualConditionalSourceSpec := by
  unfold PaperInterface.review_theorem3_actualConditionalSourceSpec
  intro College _ _ valueLaw noiseLaw _ _ _ hvalue hnoise n accessLaw _
    Pmono PmonoDiff PpolyDiff S hS hmono_clear hmonoDiff_clear
    haccess_support hpolyDiff_clear
  have hcanonical :=
    theorem3_from_literal_clearings (College := College)
      valueLaw noiseLaw hvalue hnoise accessLaw
      (PpolyDiff := PpolyDiff) hS hmono_clear hmonoDiff_clear
  have _hpoly_source_cutoff := hpolyDiff_clear
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k v hk
    calc
      pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValueMonocultureApplicantLaw
            (College := College) noiseLaw v)
          k (fun _ : College => PmonoDiff) =
        noiseLaw.real {noise : ℝ |
          ∃ c : Fin (k.val + 1),
            pg23ActiveSourceChoice Finset.univ
                (fun _ : Fin (k.val + 1) => PmonoDiff)
                (pg23MonocultureType v noise
                  (Fintype.equivFin (Fin (k.val + 1)))) = some c} :=
        pg23AccessConditionalFixedValueMonocultureMatchProbability_eq_activeChoiceEvent
          accessLaw noiseLaw k v PmonoDiff (haccess_support k hk) hk
      _ = noiseLaw.real {noise : ℝ |
          ∃ c : Fin 1,
            pg23ActiveSourceChoice Finset.univ (fun _ : Fin 1 => Pmono)
                (pg23MonocultureType v noise
                  (Fintype.equivFin (Fin 1))) = some c} :=
        hcanonical.1 k v
      _ = (pg23FixedValueMonocultureApplicantLaw
          (College := College) noiseLaw v).real
          {eta : PG23ApplicantType College |
            ∃ c : College,
              pg23ActiveSourceChoice Finset.univ
                  (fun _ : College => Pmono) eta = some c} :=
        (pg23FixedValueMonocultureApplicantLaw_matchProbability_eq_activeChoiceEvent
          (College := College) noiseLaw v Pmono).symm
  · intro k₁ k₂ v hk₁ hk₂
    calc
      pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValueMonocultureApplicantLaw
            (College := College) noiseLaw v)
          k₁ (fun _ : College => PmonoDiff) =
        noiseLaw.real {noise : ℝ |
          ∃ c : Fin (k₁.val + 1),
            pg23ActiveSourceChoice Finset.univ
                (fun _ : Fin (k₁.val + 1) => PmonoDiff)
                (pg23MonocultureType v noise
                  (Fintype.equivFin (Fin (k₁.val + 1)))) = some c} :=
        pg23AccessConditionalFixedValueMonocultureMatchProbability_eq_activeChoiceEvent
          accessLaw noiseLaw k₁ v PmonoDiff (haccess_support k₁ hk₁) hk₁
      _ = noiseLaw.real {noise : ℝ |
          ∃ c : Fin (k₂.val + 1),
            pg23ActiveSourceChoice Finset.univ
                (fun _ : Fin (k₂.val + 1) => PmonoDiff)
                (pg23MonocultureType v noise
                  (Fintype.equivFin (Fin (k₂.val + 1)))) = some c} :=
        hcanonical.2.1 k₁ k₂ v
      _ = pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValueMonocultureApplicantLaw
            (College := College) noiseLaw v)
          k₂ (fun _ : College => PmonoDiff) :=
        (pg23AccessConditionalFixedValueMonocultureMatchProbability_eq_activeChoiceEvent
          accessLaw noiseLaw k₂ v PmonoDiff (haccess_support k₂ hk₂) hk₂).symm
  · intro k₁ k₂ v hk hk₁ hk₂
    calc
      pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValuePolycultureApplicantLaw
            (College := College) noiseLaw v)
          k₁ (fun _ : College => PpolyDiff) =
        (Measure.pi (fun _ : Fin (k₁.val + 1) => noiseLaw)).real
          {noise : Fin (k₁.val + 1) -> ℝ |
            ∃ c : Fin (k₁.val + 1),
              pg23ActiveSourceChoice Finset.univ
                  (fun _ : Fin (k₁.val + 1) => PpolyDiff)
                  (pg23PolycultureType v
                    (Fintype.equivFin (Fin (k₁.val + 1))) noise) = some c} :=
        pg23AccessConditionalFixedValuePolycultureMatchProbability_eq_activeChoiceEvent
          accessLaw noiseLaw k₁ v PpolyDiff (haccess_support k₁ hk₁) hk₁
      _ ≤ (Measure.pi (fun _ : Fin (k₂.val + 1) => noiseLaw)).real
          {noise : Fin (k₂.val + 1) -> ℝ |
            ∃ c : Fin (k₂.val + 1),
              pg23ActiveSourceChoice Finset.univ
                  (fun _ : Fin (k₂.val + 1) => PpolyDiff)
                  (pg23PolycultureType v
                    (Fintype.equivFin (Fin (k₂.val + 1))) noise) = some c} :=
        hcanonical.2.2.1 k₁ k₂ v hk
      _ = pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValuePolycultureApplicantLaw
            (College := College) noiseLaw v)
          k₂ (fun _ : College => PpolyDiff) :=
        (pg23AccessConditionalFixedValuePolycultureMatchProbability_eq_activeChoiceEvent
          accessLaw noiseLaw k₂ v PpolyDiff (haccess_support k₂ hk₂) hk₂).symm
  · intro v hinterior k₁ k₂ hk hk₁ hk₂
    calc
      pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValuePolycultureApplicantLaw
            (College := College) noiseLaw v)
          k₁ (fun _ : College => PpolyDiff) =
        (Measure.pi (fun _ : Fin (k₁.val + 1) => noiseLaw)).real
          {noise : Fin (k₁.val + 1) -> ℝ |
            ∃ c : Fin (k₁.val + 1),
              pg23ActiveSourceChoice Finset.univ
                  (fun _ : Fin (k₁.val + 1) => PpolyDiff)
                  (pg23PolycultureType v
                    (Fintype.equivFin (Fin (k₁.val + 1))) noise) = some c} :=
        pg23AccessConditionalFixedValuePolycultureMatchProbability_eq_activeChoiceEvent
          accessLaw noiseLaw k₁ v PpolyDiff (haccess_support k₁ hk₁) hk₁
      _ < (Measure.pi (fun _ : Fin (k₂.val + 1) => noiseLaw)).real
          {noise : Fin (k₂.val + 1) -> ℝ |
            ∃ c : Fin (k₂.val + 1),
              pg23ActiveSourceChoice Finset.univ
                  (fun _ : Fin (k₂.val + 1) => PpolyDiff)
                  (pg23PolycultureType v
                    (Fintype.equivFin (Fin (k₂.val + 1))) noise) = some c} :=
        hcanonical.2.2.2 v hinterior hk
      _ = pg23AccessConditionalDifferentialSourceMatchProbability
          accessLaw
          (pg23FixedValuePolycultureApplicantLaw
            (College := College) noiseLaw v)
          k₂ (fun _ : College => PpolyDiff) :=
        (pg23AccessConditionalFixedValuePolycultureMatchProbability_eq_activeChoiceEvent
          accessLaw noiseLaw k₂ v PpolyDiff (haccess_support k₂ hk₂) hk₂).symm

end PG23MonocultureMatching.GeneralSourceBridge

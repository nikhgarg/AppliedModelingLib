import PG24NoisyMatchingMarkets.Theorem2LiteralSortedFailureRatioBridge
import PG24NoisyMatchingMarkets.ProofInterface
import PG24NoisyMatchingMarkets.Theorem1FixedHolder
import PG24NoisyMatchingMarkets.Theorem2CanonicalSourceUniverse
import PG24NoisyMatchingMarkets.Theorem2LiteralSortedSmallFirmAdapter
import PG24NoisyMatchingMarkets.Theorem2LiteralSortedLargeFirmAdapter
import PG24NoisyMatchingMarkets.Theorem2SourceIndexBridge
import PG24NoisyMatchingMarkets.Theorem2TrueValueSourceTransport

/-! Additional source statements and proofs for noisy matching markets. -/

section

open Filter Topology
open scoped BigOperators

namespace PG24NoisyMatchingMarkets

open AppliedModelingLib.Matching MeasureTheory

universe u v w x

noncomputable section pg24PaperInterfaceScope

namespace PaperInterface

/-- Source-stable ordered endpoint for Appendix Proposition `lt-large-firms`.

This source-facing route keeps the literal basic market, source-selected
cutoffs, capacity regularity, and the ordered `F₂` suffix.  Unlike the older
conditional target, its endpoint and product estimates are derived from the
same source model.  The displayed window mass is retained as an equality;
the proof only needs its immediate lower-bound consequence.  Its common
sorted-label premise is deliberately explicit: the paper orders cutoffs only
after fixing a matching, so a source-level theorem over arbitrary matchings
still needs a permutation/relabeling bridge before this uniform wrapper can
be used as its endpoint.
-/
def source_lt_large_firms_sortedStableSpec : Prop :=
  ∀ {StudentTypeSeq : ℕ → Type u}
    [∀ C : ℕ, MeasurableSpace (StudentTypeSeq C)]
    {Admissible : ℕ → Type v} {CutoffSeq : ℕ → Type w}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {totalSupply alpha epsilon vLow vHigh : ℝ}
    (inst : ∀ C : ℕ, Admissible C →
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentTypeSeq C) (CutoffSeq C))
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw)),
      eta.real (Set.Ioo vLow vHigh) = 1 - epsilon →
        vLow < vHigh →
          0 < epsilon →
            0 ≤ totalSupply →
              totalSupply + epsilon < 1 →
                0 ≤ alpha →
                  (∀ (C : ℕ) (a : Admissible C) (i j : Fin (C + 1)),
                    (i : ℕ) ≤ (j : ℕ) →
                      ((inst C a).literal.toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
                        ((inst C a).literal.toExtendedCoalitionSourceStableInstance.localCutoff j)) →
                    ∃ sigma : ℝ, 0 < sigma ∧
                      ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C, ∀ value : ℝ,
                        vLow < value → value < vHigh →
                          totalSupply - (1 + alpha) * epsilon -
                              (1 - Real.exp (-(2 * epsilon * sigma))) <
                            ((inst C a).literal.toExtendedCoalitionSourceStableInstance).pMu
                              value (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) ∧
                          ((inst C a).literal.toExtendedCoalitionSourceStableInstance).pMu
                              value (indexSuffixLarge (epsilonFloorSplitIndex epsilon C) C) <
                            totalSupply + epsilon +
                              (1 - Real.exp (-(2 * epsilon * sigma)))

/-- Source-model local-context candidate for Appendix Proposition `lt-small-firms`.

This lemma uses stable demand, market clearing, the `F1/F2` partition and
the iid failure ratios to derive the capacity bound. It still assumes the
preceding large-block failure-ratio bounds. Deriving those bounds for the
full model is a separate step. The generic local lemma above applies once
the capacity inequality is available. This version makes the inputs to
that inequality explicit and shows how they enter the calculation for
small firms.
-/
def source_lt_small_firms_sourceModelSpec : Prop :=
  ∀ {StudentTypeSeq : ℕ → Type u}
    [∀ C : ℕ, MeasurableSpace (StudentTypeSeq C)]
    {CutoffSeq : ℕ → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {totalSupply alpha epsilon sigma vLow vHigh vStar : ℝ}
    (inst : ∀ C : ℕ,
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentTypeSeq C) (CutoffSeq C))
    (small large : ∀ C : ℕ, Finset (Fin (C + 1))),
    (∀ C : ℕ, Disjoint (small C) (large C)) →
      (∀ C : ℕ, small C ∪ large C = (Finset.univ : Finset (Fin (C + 1)))) →
        ∀ {largeRegion : Set ℝ},
          MeasurableSet largeRegion →
            1 - epsilon ≤ eta.real largeRegion →
              (∀ value : ℝ, value ∈ largeRegion → vLow ≤ value) →
                eta.real (Set.Ioo vStar vHigh) = Real.sqrt epsilon →
                  0 < epsilon →
                    0 ≤ totalSupply →
                      totalSupply + epsilon < 1 →
                        0 ≤ theorem2_twoScaleDenominator
                          totalSupply epsilon epsilon sigma →
                          0 ≤ sigma →
                            (∀ᶠ C : ℕ in atTop, ∀ c ∈ large C,
                              Real.exp (-(2 * epsilon * sigma / ((C + 1 : ℕ) : ℝ))) ≤
                                (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
                                  ((inst C).selectedCutoffVector c - vHigh)) /
                                  (1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
                                    ((inst C).selectedCutoffVector c - vLow))) →
                              (∀ᶠ C : ℕ in atTop, ∀ c ∈ large C,
                                0 < 1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
                                  ((inst C).selectedCutoffVector c - vLow)) →
                                (∀ᶠ C : ℕ in atTop, ∀ c ∈ large C,
                                  1 - AppliedModelingLib.Probability.upperTailMass noiseLaw
                                    ((inst C).selectedCutoffVector c - vLow) ≤ 1) →
                                  (∀ C : ℕ,
                                    ((small C).card : ℝ) ≤
                                      epsilon * ((C + 1 : ℕ) : ℝ)) →
                                    0 ≤ alpha →
                                      0 < theorem2_twoScaleDenominator
                                        totalSupply epsilon epsilon sigma →
                                        ∀ᶠ C : ℕ in atTop, ∀ value : ℝ,
                                          value < vStar →
                                            theorem2_smallFirmSourceBound
                                              totalSupply alpha epsilon sigma
                                              (cutoffAffordanceProbability
                                                (Measure.pi
                                                  (fun _ : Fin (C + 1) => noiseLaw))
                                                (small C) value
                                                (inst C).selectedCutoffVector)

/-- Source-faithful local-context endpoint for Appendix Proposition
`lt-small-firms`.

The conclusion is the source's ordered prefix `F1`, represented by the first
`epsilon` fraction of increasing cutoff indices.  The source's earlier
ordered-suffix cutoff-divergence and tail-rate lemmas are inputs; Lean derives
their failure-ratio consequence and the Proposition-15 capacity calculation
from the literal selected stable market.  This retains only preceding source
proof context, not the capacity-mass or failure-ratio conclusions.
-/
def source_lt_small_firms_sortedSuffixSpec : Prop :=
  ∀ {StudentTypeSeq : ℕ → Type u}
    [∀ C : ℕ, MeasurableSpace (StudentTypeSeq C)]
    {CutoffSeq : ℕ → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {totalSupply alpha epsilon sigma vLow vHigh vStar : ℝ}
    (inst : ∀ C : ℕ,
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentTypeSeq C) (CutoffSeq C))
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw)),
      ∀ {largeRegion : Set ℝ},
        MeasurableSet largeRegion →
          1 - epsilon ≤ eta.real largeRegion →
            (∀ value : ℝ, value ∈ largeRegion → vLow ≤ value) →
              eta.real (Set.Ioo vStar vHigh) = Real.sqrt epsilon →
                vLow < vHigh →
                  0 < epsilon →
                    epsilon ≤ 1 →
                      0 ≤ totalSupply →
                        totalSupply + epsilon < 1 →
                          0 < sigma →
                            0 < theorem2_twoScaleDenominator
                              totalSupply epsilon epsilon sigma →
                              (∀ B : ℝ, ∀ᶠ C : ℕ in atTop,
                                ∀ c ∈ indexSuffixLarge
                                  (epsilonFloorSplitIndex epsilon C) C,
                                  B ≤ (inst C).selectedCutoffVector c) →
                                (∀ᶠ C : ℕ in atTop,
                                  ∀ c ∈ indexSuffixLarge
                                    (epsilonFloorSplitIndex epsilon C) C,
                                    AppliedModelingLib.Probability.upperTailMass noiseLaw
                                      ((inst C).selectedCutoffVector c - vHigh) ≤
                                        sigma / ((C + 1 : ℕ) : ℝ)) →
                                  0 ≤ alpha →
                                    ∀ᶠ C : ℕ in atTop, ∀ value : ℝ,
                                      value < vStar →
                                        theorem2_smallFirmSourceBound
                                          totalSupply alpha epsilon sigma
                                          (cutoffAffordanceProbability
                                            (Measure.pi
                                              (fun _ : Fin (C + 1) => noiseLaw))
                                            (indexPrefixSmall
                                              (epsilonFloorSplitIndex epsilon C) C)
                                            value (inst C).selectedCutoffVector)

/-- Source-stable ordered endpoint for Appendix Proposition `lt-small-firms`.

This is the companion to the local-context endpoint above.  Its order premise
is on the embedded literal source-stable market's actual local cutoffs, and
the conclusion exposes the derived selected-vector suffix geometry before the
small-firm bound.  Hence F1/F2 are tied to the source ordering rather than
only to an abstract finite partition.  The final implication explicitly marks
the source's sufficiently-small-epsilon denominator regime.
-/
def source_lt_small_firms_sortedStableSpec : Prop :=
  ∀ {StudentTypeSeq : ℕ → Type u}
    [∀ C : ℕ, MeasurableSpace (StudentTypeSeq C)]
    {CutoffSeq : ℕ → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {totalSupply alpha epsilon vLow vHigh vStar : ℝ}
    (inst : ∀ C : ℕ,
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentTypeSeq C) (CutoffSeq C))
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw)),
      eta.real (Set.Ioo vLow vHigh) = 1 - epsilon →
        eta.real (Set.Ioo vStar vHigh) = Real.sqrt epsilon →
          vLow < vHigh →
            0 < epsilon →
              epsilon ≤ 1 →
                0 ≤ totalSupply →
                  totalSupply + epsilon < 1 →
                    (∀ᶠ C : ℕ in atTop,
                      ∀ i j : Fin (C + 1), (i : ℕ) ≤ (j : ℕ) →
                        ((inst C).literal.toExtendedCoalitionSourceStableInstance.localCutoff i) ≤
                          ((inst C).literal.toExtendedCoalitionSourceStableInstance.localCutoff j)) →
                      0 ≤ alpha →
                        ∃ sigma : ℝ, 0 < sigma ∧
                          (∀ B : ℝ, ∀ᶠ C : ℕ in atTop,
                            ∀ c ∈ indexSuffixLarge
                              (epsilonFloorSplitIndex epsilon C) C,
                              B ≤ (inst C).selectedCutoffVector c) ∧
                          (∀ᶠ C : ℕ in atTop,
                            ∀ c ∈ indexSuffixLarge
                              (epsilonFloorSplitIndex epsilon C) C,
                              AppliedModelingLib.Probability.upperTailMass noiseLaw
                                ((inst C).selectedCutoffVector c - vHigh) ≤
                                  sigma / ((C + 1 : ℕ) : ℝ)) ∧
                          (0 < theorem2_twoScaleDenominator
                            totalSupply epsilon epsilon sigma →
                            ∀ᶠ C : ℕ in atTop, ∀ value : ℝ,
                              value < vStar →
                                theorem2_smallFirmSourceBound
                                  totalSupply alpha epsilon sigma
                                  (cutoffAffordanceProbability
                                    (Measure.pi
                                      (fun _ : Fin (C + 1) => noiseLaw))
                                    (indexPrefixSmall
                                      (epsilonFloorSplitIndex epsilon C) C)
                                    value (inst C).selectedCutoffVector))

/--
Theorem 2 for the canonical family of economies.

Unlike `review_theorem2_amplificationSpec`, whose `Admissible` parameter is a
caller-supplied family, this target ranges over the canonical economy data and
every selected market-clearing cutoff.  It has the intended quantifier shape
for a source-facing reading of `M(D,C)`, but a separate source-to-canonical
construction (including the `C`/`C + 1` reindexing) is still required before
it covers every paper economy and stable matching.
-/
def review_theorem2_amplificationCanonicalSourceSpec
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    {totalSupply alpha : ℝ}
    (hregular : PG24HolderIntervalRegular eta)
    (hconnected : IsPreconnected eta.support)
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (htotalSupply_pos : 0 < totalSupply)
    (htotalSupply_lt_one : totalSupply < 1)
    (halpha_pos : 0 < alpha) : Prop :=
  ∀ target epsilon : ℝ, 0 < epsilon →
    ∀ᶠ C : ℕ in atTop,
      ∀ data : PG24CanonicalSourceStableCutoff C noiseLaw eta totalSupply alpha,
        |data.matchProbability target - totalSupply| < epsilon

/--
Theorem 2 on the paper's raw economy and stable-matching universe.  An economy
stores its arbitrary joint law of values and strict rankings, its capacity
vector, and the stated regularity; a stable matching stores precisely a
market-clearing cutoff and the literal most-preferred-affordable matching rule.
The eventual parameter `N` is the source's actual positive college count.
-/
def review_theorem2_amplificationSourceSpec
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    {totalSupply alpha : ℝ}
    (hregular : PG24HolderIntervalRegular eta)
    (hconnected : IsPreconnected eta.support)
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (htotalSupply_pos : 0 < totalSupply)
    (htotalSupply_lt_one : totalSupply < 1)
    (halpha_pos : 0 < alpha) : Prop :=
  ∀ target epsilon : ℝ, 0 < epsilon →
    ∀ᶠ N : ℕ in atTop,
      ∀ source : PG24PaperStableMatchingAtCollegeCount N noiseLaw eta totalSupply alpha,
        |source.pMu target - totalSupply| < epsilon

namespace Supplementary

/-- Corrected source target for Appendix Proposition 1 (source locator
`thm1v2`).

The displayed source integral has the wrong tail orientation: it integrates
above `vS`, whereas the surrounding prose and attenuation conclusion concern
students below `vS`.  This target formalizes the corrected lower-value matched
mass at the printed `C^(-K(beta,gamma))` rate, uniformly over admissible
selected stable instances.  The fixed Holder witness is an input and its same
exponent occurs in the rate.  Its Case-2 proof uses the source's one-draw
Chebyshev step, so the finite one-draw second-moment clarification is explicit.
-/
def source_thm1_corrected_lower_tailSpec : Prop :=
  ∀ {Admissible : ℕ → Type w}
    {StudentType : (C : ℕ) → Admissible C → Type u}
    [∀ (C : ℕ) (a : Admissible C), MeasurableSpace (StudentType C a)]
    {Cutoff : (C : ℕ) → Admissible C → Type v}
    (noiseLaw eta : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    [IsProbabilityMeasure eta]
    {maxVariance : ℕ → ℝ} {alpha beta totalSupply vS : ℝ}
    (inst : ∀ (C : ℕ) (a : Admissible C),
      PG24LiteralBasicTwoScaleInstance C noiseLaw eta totalSupply alpha
        (StudentType C a) (Cutoff C a)),
    betaMaxConcentratingVariance maxVariance beta →
      source_assumption_iid_beta_max_variance_bound noiseLaw maxVariance →
        source_clarification_one_draw_finite_second_moment noiseLaw →
          0 ≤ alpha →
            ∀ (holderConstant gamma : ℝ),
              0 < gamma →
                0 ≤ holderConstant →
                  (∀ (x delta : ℝ), 0 < delta →
                    eta.real (Set.Ioo x (x + delta)) ≤
                      holderConstant * Real.rpow delta gamma) →
                    eta.real (Set.Ioi vS) = totalSupply →
                      ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ C : ℕ in atTop, ∀ a : Admissible C,
                    eventMass
                      ((inst C a).studentLaw.prod
                        (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)))
                      (fun outcome : StudentType C a × (Fin (C + 1) → ℝ) =>
                        (inst C a).value outcome.1 ∈ Set.Iic vS ∧
                          chosenInActive
                            ((inst C a).literal.demand.demandAt
                              (inst C a).literal.selectedCutoff)
                            (Finset.univ : Finset (Fin (C + 1))) outcome) ≤
                      A * Real.rpow (C : ℝ) (-(theorem1TailK beta gamma))

/-- Corrected source target for the large-firm interval proposition.

The proposition's probability is the paper's `p_mu(v,F2)`, represented here
by the iid cutoff-affordance probability of the selected large-firm block.
Value monotonicity follows internally from that probability definition.  The
source derives the two displayed endpoint estimates and the product estimate
immediately before this proposition; they are explicit proof-context inputs here, while
the conclusion retains the source's positive `sigma` witness and strict open
interval.
-/
def source_lt_large_firmsSpec : Prop :=
  ∀ (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    {active : ∀ C : ℕ, Finset (Fin (C + 1))}
    {cutoff : ∀ C : ℕ, Fin (C + 1) → ℝ}
    {vLow vHigh totalSupply alpha epsilon : ℝ},
    0 < epsilon →
      (∃ sigma : ℝ, 0 < sigma ∧
      (∀ᶠ C : ℕ in atTop,
        cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (active C) vLow (cutoff C) ≤ totalSupply + epsilon) ∧
      (∀ᶠ C : ℕ in atTop,
        totalSupply - (1 + alpha) * epsilon ≤
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (active C) vHigh (cutoff C)) ∧
      (∀ᶠ C : ℕ in atTop,
        cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (active C) vHigh (cutoff C) -
          cutoffAffordanceProbability
            (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
            (active C) vLow (cutoff C) <
          1 - Real.exp (-(2 * epsilon * sigma)))) →
      ∃ sigma : ℝ, 0 < sigma ∧
        ∀ᶠ C : ℕ in atTop, ∀ v : ℝ, vLow < v → v < vHigh →
          totalSupply - (1 + alpha) * epsilon -
              (1 - Real.exp (-(2 * epsilon * sigma))) <
            cutoffAffordanceProbability
              (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
              (active C) v (cutoff C) ∧
          cutoffAffordanceProbability
              (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
              (active C) v (cutoff C) <
            totalSupply + epsilon +
              (1 - Real.exp (-(2 * epsilon * sigma)))

end Supplementary

end PaperInterface

end pg24PaperInterfaceScope

end PG24NoisyMatchingMarkets

end

section

open Filter Topology

namespace PG24NoisyMatchingMarkets

open AppliedModelingLib.Matching
open MeasureTheory

universe u v w x

variable {Student : Type u} {College : Type v}
variable (M : CutoffMarket Student College)

namespace ProofInterface

/--
Theorem 2 on the canonical economy/stable-cutoff universe.

This is distinct from the supplied-family endpoint immediately above: its
eventual threshold is shared by every canonical economy and every
market-clearing cutoff in that economy at the given market size.  Coverage of
all paper economies/matchings requires the separately recorded
source-to-canonical bridge.
-/
theorem review_theorem2_amplificationCanonicalSourceSpec_proof
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    {totalSupply alpha : ℝ}
    (hregular : PG24HolderIntervalRegular eta)
    (hconnected : IsPreconnected eta.support)
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (htotalSupply_pos : 0 < totalSupply)
    (htotalSupply_lt_one : totalSupply < 1)
    (halpha_pos : 0 < alpha) :
    PaperInterface.review_theorem2_amplificationCanonicalSourceSpec
      noiseLaw eta hregular hconnected hlong htotalSupply_pos
      htotalSupply_lt_one halpha_pos := by
  exact
    PG24CanonicalSourceStableCutoff.theorem2_amplification_allCanonicalSourceStableCutoffs
      noiseLaw eta hregular hconnected hlong htotalSupply_pos
      htotalSupply_lt_one halpha_pos

/--
Theorem 2 for every raw paper economy and cutoff-defined stable matching.

The proof constructs the literal source market from the raw joint student law,
capacities, and clearing cutoff, proves the matching probability equals the
cutoff-affordance probability, and transports the nonempty analytic index to
the source's college count.
-/
theorem review_theorem2_amplificationSourceSpec_proof
    (noiseLaw eta : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] [IsProbabilityMeasure eta]
    {totalSupply alpha : ℝ}
    (hregular : PG24HolderIntervalRegular eta)
    (hconnected : IsPreconnected eta.support)
    (hlong : LongTailedSurvival
      (AppliedModelingLib.Probability.upperTailMass noiseLaw))
    (htotalSupply_pos : 0 < totalSupply)
    (htotalSupply_lt_one : totalSupply < 1)
    (halpha_pos : 0 < alpha) :
    PaperInterface.review_theorem2_amplificationSourceSpec
      noiseLaw eta hregular hconnected hlong htotalSupply_pos
      htotalSupply_lt_one halpha_pos := by
  exact
    PG24PaperStableMatching.theorem2_amplification_allPaperStableMatchings_byCollegeCount
      noiseLaw eta hregular hconnected hlong htotalSupply_pos
      htotalSupply_lt_one halpha_pos

/-- Source-stable ordered route for Appendix Proposition `lt-large-firms`.
The literal selected cutoff, its ordered `F₂` suffix, literal clearing, and
capacity regularity derive the endpoint and product estimates internally. -/
theorem source_lt_large_firms_sortedStableSpec_proof :
    PaperInterface.source_lt_large_firms_sortedStableSpec := by
  intro StudentTypeSeq _ Admissible CutoffSeq noiseLaw eta _ _ totalSupply alpha
    epsilon vLow vHigh inst hlong hwindow hv hepsilon_pos htotalSupply_nonneg
    htotalSupply_epsilon_lt_one halpha_nonneg hsorted
  exact theorem2_literalBasic_sortedLarge_largeFirm_interval_eventually_uniform
    noiseLaw eta inst hlong hepsilon_pos hv htotalSupply_nonneg
      htotalSupply_epsilon_lt_one halpha_nonneg (le_of_eq hwindow.symm) hsorted

/-- Source-model local-context route for Appendix Proposition `lt-small-firms`.
It derives the capacity step from literal source instances rather than assuming
it in the generic local endpoint, while retaining the preceding failure-ratio
package as explicit local proof context. -/
theorem source_lt_small_firms_sourceModelSpec_proof :
    PaperInterface.source_lt_small_firms_sourceModelSpec := by
  intro StudentTypeSeq _ CutoffSeq noiseLaw eta _ _ totalSupply alpha epsilon sigma
    vLow vHigh vStar inst small large hdisjoint hcover largeRegion hlarge_meas
    hlarge_mass hlarge_ge hsmall_window hepsilon_pos htotalSupply_nonneg
    htotalSupply_epsilon_lt_one hdenom_nonneg hsigma_nonneg hfailure_ratio
    hlow_failure_pos hlow_failure_le_one hsmall_card halpha_nonneg hden_pos
  have hsmall_meas : MeasurableSet (Set.Ioo vStar vHigh) := measurableSet_Ioo
  have hsmall_mass : Real.sqrt epsilon ≤ eta.real (Set.Ioo vStar vHigh) :=
    le_of_eq hsmall_window.symm
  have hsmall_ge : ∀ value : ℝ, value ∈ Set.Ioo vStar vHigh → vStar ≤ value := by
    intro value hvalue
    exact hvalue.1.le
  have hsmall_le_high :
      ∀ value : ℝ, value ∈ Set.Ioo vStar vHigh → value ≤ vHigh := by
    intro value hvalue
    exact hvalue.2.le
  have hadapter :=
    theorem2_literalBasic_eventually_smallFirmSourceBound_of_sourceModel
      noiseLaw eta inst small large hdisjoint hcover hlarge_meas hlarge_mass
      hlarge_ge hsmall_meas hsmall_mass hsmall_ge hsmall_le_high hepsilon_pos
      htotalSupply_nonneg htotalSupply_epsilon_lt_one hdenom_nonneg hsigma_nonneg
      hfailure_ratio hlow_failure_pos hlow_failure_le_one hsmall_card
      halpha_nonneg hden_pos
  filter_upwards [hadapter] with C hC value hvalue
  simpa [theorem2_smallFirmSourceBound, theorem2_twoScaleSmallFirmSourceBound]
    using hC value hvalue.le

/-- Ordered-prefix source route for Appendix Proposition `lt-small-firms`.
The preceding suffix geometry and tail rate yield the failure ratio internally;
literal clearing then derives the capacity step for the source's `F1` block. -/
theorem source_lt_small_firms_sortedSuffixSpec_proof :
    PaperInterface.source_lt_small_firms_sortedSuffixSpec := by
  intro StudentTypeSeq _ CutoffSeq noiseLaw eta _ _ totalSupply alpha epsilon sigma
    vLow vHigh vStar inst hlong largeRegion hlarge_meas hlarge_mass hlarge_ge
    hsmall_window hwindow hepsilon_pos hepsilon_le_one htotalSupply_nonneg
    htotalSupply_epsilon_lt_one hsigma_pos hden_pos hcutoff_atTop
    hhigh_le_sigma_div halpha_nonneg
  have hsmall_meas : MeasurableSet (Set.Ioo vStar vHigh) := measurableSet_Ioo
  have hsmall_mass : Real.sqrt epsilon ≤ eta.real (Set.Ioo vStar vHigh) :=
    le_of_eq hsmall_window.symm
  have hsmall_ge : ∀ value : ℝ, value ∈ Set.Ioo vStar vHigh → vStar ≤ value := by
    intro value hvalue
    exact hvalue.1.le
  have hsmall_le_high :
      ∀ value : ℝ, value ∈ Set.Ioo vStar vHigh → value ≤ vHigh := by
    intro value hvalue
    exact hvalue.2.le
  have hadapter :=
    theorem2_literalBasic_eventually_prefixSmallFirmSourceBound_of_sortedSuffixGeometry
      noiseLaw eta inst hlong hlarge_meas hlarge_mass hlarge_ge hsmall_meas
      hsmall_mass hsmall_ge hsmall_le_high hwindow hepsilon_pos hepsilon_le_one
      htotalSupply_nonneg htotalSupply_epsilon_lt_one hsigma_pos hden_pos
      hcutoff_atTop hhigh_le_sigma_div halpha_nonneg
  filter_upwards [hadapter] with C hC value hvalue
  simpa [theorem2_smallFirmSourceBound, theorem2_twoScaleSmallFirmSourceBound]
    using hC value hvalue.le

/-- Source-stable ordered proof route for Appendix Proposition `lt-small-firms`.
The literal source record supplies the actual sorted market cutoff; its suffix
geometry is transported to the selected basic cutoff before the F1 bound. -/
theorem source_lt_small_firms_sortedStableSpec_proof :
    PaperInterface.source_lt_small_firms_sortedStableSpec := by
  intro StudentTypeSeq _ CutoffSeq noiseLaw eta _ _ totalSupply alpha epsilon
    vLow vHigh vStar inst hlong hlarge_window hsmall_window hwindow
    hepsilon_pos hepsilon_le_one htotalSupply_nonneg
    htotalSupply_epsilon_lt_one hsorted halpha_nonneg
  have hlarge_meas : MeasurableSet (Set.Ioo vLow vHigh) := measurableSet_Ioo
  have hlarge_mass : 1 - epsilon ≤ eta.real (Set.Ioo vLow vHigh) :=
    le_of_eq hlarge_window.symm
  have hlarge_ge : ∀ value : ℝ, value ∈ Set.Ioo vLow vHigh → vLow ≤ value := by
    intro value hvalue
    exact hvalue.1.le
  have hsmall_meas : MeasurableSet (Set.Ioo vStar vHigh) := measurableSet_Ioo
  have hsmall_mass : Real.sqrt epsilon ≤ eta.real (Set.Ioo vStar vHigh) :=
    le_of_eq hsmall_window.symm
  have hsmall_ge : ∀ value : ℝ, value ∈ Set.Ioo vStar vHigh → vStar ≤ value := by
    intro value hvalue
    exact hvalue.1.le
  have hsmall_le_high :
      ∀ value : ℝ, value ∈ Set.Ioo vStar vHigh → value ≤ vHigh := by
    intro value hvalue
    exact hvalue.2.le
  rcases theorem2_literalBasic_exists_sigma_prefixSmallFirmSourceBound_of_sortedStable
      noiseLaw eta inst hlong hlarge_meas hlarge_mass hlarge_ge hsmall_meas
      hsmall_mass hsmall_ge hsmall_le_high hwindow hepsilon_pos hepsilon_le_one
      htotalSupply_nonneg htotalSupply_epsilon_lt_one hsorted halpha_nonneg with
    ⟨sigma, hsigma_pos, hcutoff_atTop, htail, hsmall⟩
  refine ⟨sigma, hsigma_pos, hcutoff_atTop, htail, ?_⟩
  intro hden_pos
  filter_upwards [hsmall hden_pos] with C hC value hvalue
  simpa [theorem2_smallFirmSourceBound, theorem2_twoScaleSmallFirmSourceBound]
    using hC value hvalue.le

namespace Supplementary

/-- Corrected lower-tail endpoint for Appendix Proposition 1. -/
theorem source_thm1_corrected_lower_tailSpec_proof :
    _root_.PG24NoisyMatchingMarkets.PaperInterface.Supplementary.source_thm1_corrected_lower_tailSpec := by
  intro Admissible StudentType _ Cutoff noiseLaw eta _ _ maxVariance alpha beta
    totalSupply vS inst hbeta hvariance hone_draw halpha_nonneg holderConstant gamma
    hgamma hholder_nonneg hholder htail_normalization
  exact theorem1_literal_uniform_low_matched_mass_eventually_le_source_rate_of_fixed_holder
    (Admissible := Admissible) noiseLaw eta inst hbeta hvariance hone_draw
      halpha_nonneg holderConstant gamma hgamma hholder_nonneg hholder htail_normalization

/-- Appendix Proposition `lt-large-firms`, with its strict open interval. -/
theorem source_lt_large_firmsSpec_proof :
    _root_.PG24NoisyMatchingMarkets.PaperInterface.Supplementary.source_lt_large_firmsSpec := by
  intro noiseLaw _ active cutoff vLow vHigh totalSupply alpha epsilon
    _hepsilon_pos ⟨sigma, hsigma_pos, hupper, hlower, hdiff⟩
  refine ⟨sigma, hsigma_pos, ?_⟩
  have hmono : ∀ᶠ C : ℕ in atTop,
      Monotone (fun v : ℝ =>
        cutoffAffordanceProbability
          (Measure.pi (fun _ : Fin (C + 1) => noiseLaw))
          (active C) v (cutoff C)) :=
    Filter.Eventually.of_forall fun C v w hvw =>
      cutoffAffordanceProbability_mono_value
        (Measure.pi (fun _ : Fin (C + 1) => noiseLaw)) hvw
  exact theorem2_largeFirm_strict_interval_eventually_of_endpoint_product_error
    hmono hupper hlower hdiff

end Supplementary

end ProofInterface

end PG24NoisyMatchingMarkets

end

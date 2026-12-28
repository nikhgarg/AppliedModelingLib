import PG24NoisyMatchingMarkets.Theorem4TrueValueSourceBridge

/-! Extended coalition economy data for a selected stable matching. -/

open MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v w x

/--
The complete extended coalition economy together with an arbitrary selected
stable matching represented by its clearing cutoff.  The inner data carries
the rich true-value, preference, score, capacity, and coalition conditions;
the outer fields retain the source's global probability and total-capacity
restrictions.  This bundle introduces no existence result: it packages one of
the stable matchings over which the source theorems quantify.
-/
structure PG24ExtendedCoalitionEconomySourceData
    (C : ℕ) (noiseLaw eta : Measure ℝ) (totalSupply : ℝ)
    (StudentType : Type u) [MeasurableSpace StudentType]
    (Outcome : Type v) [MeasurableSpace Outcome]
    (GlobalCollege : Type w) [Fintype GlobalCollege]
    (Cutoff : Type x) where
  stableData : PG24TrueValueSourceStableData C noiseLaw eta totalSupply
    StudentType Outcome GlobalCollege Cutoff
  noiseLaw_isProbability : IsProbabilityMeasure noiseLaw
  eta_isProbability : IsProbabilityMeasure eta
  totalSupply_pos : 0 < totalSupply
  totalSupply_lt_one : totalSupply < 1

end

end PG24NoisyMatchingMarkets

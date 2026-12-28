import PG24NoisyMatchingMarkets.PG24LiteralBasicMarket
import PG24NoisyMatchingMarkets.Theorem2HolderNoAtoms

/-! Basic economy data including global regularity conditions. -/

open Filter MeasureTheory
open AppliedModelingLib.Matching

namespace PG24NoisyMatchingMarkets

noncomputable section

universe u v

/--
The complete basic economy fixed in the source model section.

`PG24LiteralBasicMarket` deliberately records the finite market primitives,
while this outer bundle records the global restrictions fixed before the
asymptotic theorems: both laws are probability laws, total capacity lies in
`(0,1)`, the value law has connected support and the stated Holder regularity,
and the capacity constant is positive.  It is source data only, not a selected
matching or theorem conclusion.
-/
structure PG24BasicEconomySourceModel
    (C : ℕ) (noiseLaw eta : Measure ℝ) (totalSupply alpha : ℝ)
    (StudentType : Type u) [MeasurableSpace StudentType]
    (Cutoff : Type v) where
  economy : PG24BasicEconomySourceData C noiseLaw eta totalSupply alpha StudentType Cutoff
  eta_isProbability : IsProbabilityMeasure eta
  alpha_pos : 0 < alpha
  value_law_holder : PG24HolderIntervalRegular eta
  value_support_preconnected : IsPreconnected eta.support

end

end PG24NoisyMatchingMarkets

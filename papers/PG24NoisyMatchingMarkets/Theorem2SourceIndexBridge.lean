import PG24NoisyMatchingMarkets.MainTheorems
import Mathlib.Tactic

/-!
# PG24 Theorem 2 finite-index bridge

This module records only a finite-arithmetic fact about the formal model.  It
does not identify the source paper's printed `\(\epsilon C\)` notation with a
floor convention, and therefore does not identify the source's `F_2` with the
Lean suffix.
-/

namespace PG24NoisyMatchingMarkets

noncomputable section

/--
If `m` is the actual positive number of college coordinates, instantiating the
formal `Fin (C + 1)` model at `C = m - 1` makes its rounded split exactly
`floor (epsilon * m)`.  This is a reparameterization fact only; applying it to
the archival source's printed block requires a separately reviewed rounding
interpretation.
-/
theorem epsilonFloorSplitIndex_pred_eq_cardinality_floor
    (epsilon : ℝ) {m : ℕ} (hm : 0 < m) :
    epsilonFloorSplitIndex epsilon (m - 1) =
      Nat.floor (epsilon * (m : ℝ)) := by
  have hm_cancel : m - 1 + 1 = m :=
    Nat.sub_add_cancel (Nat.succ_le_iff.mpr hm)
  simp [epsilonFloorSplitIndex, hm_cancel]

end

end PG24NoisyMatchingMarkets

import PG23MonocultureMatching.GeneralSourceBridge

/-!
# Theorem 3 under literal market clearing

The first statement starts from baseline and differential monoculture clearing.
The conditional statement also requires polyculture clearing and conditions on
positive-mass access atoms within the number of colleges.
-/

namespace PG23MonocultureMatching.PaperInterface

/-- Literal market clearing supplies baseline demand for the complete four-clause target. -/
theorem review_theorem3_differentialApplicationAccessFromClearingSpec_proof :
    review_theorem3_differentialApplicationAccessFromClearingSpec :=
  GeneralSourceBridge.theorem3_from_literal_clearings

/-- Direct public proof endpoint for the source-facing conditional Theorem 3 Spec. -/
theorem review_theorem3_actualConditionalSourceSpec_proof :
    review_theorem3_actualConditionalSourceSpec :=
  GeneralSourceBridge.theorem3_actual_conditional_source_from_literal_clearings

end PG23MonocultureMatching.PaperInterface

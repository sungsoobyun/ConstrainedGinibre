module

public import ConstrainedGinibre.Stage8.Proofs.Disk

/-! Stage 8 v1. regularisedEquilibrium_disc. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEquilibrium_disc (frostman : QuadraticFrostmanPrinciple)
    (t : Ici (0 : ℝ)) (a : ℝ) (ha : a ≤ -1) :
    IsProbabilityMeasure circularLaw ∧ circularLaw.support = Metric.closedBall 0 1 ∧
      ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = circularLaw :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage8.Proofs.Disk.regularisedEquilibrium_disc frostman t a ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage9.Proofs.Basic

/-! Stage 9 v1. regularisedDisc_threshold. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedDisc_threshold (a : ℝ) :
    Metric.closedBall (0:ℂ) 1 ⊆ hardHalfPlane a ↔ a ≤ -1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Basic.regularisedDisc_threshold a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage2.Proofs.Trace

/-! Stage 2 v1. exteriorMap_trace. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem exteriorMap_trace (p : MixedWall) (v : ℝ) :
    closedExteriorMap p (unitExteriorPoint v) = boundaryPoint p v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Trace.exteriorMap_trace p v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

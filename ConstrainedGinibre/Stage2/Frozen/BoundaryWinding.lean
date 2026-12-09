module

public import ConstrainedGinibre.Stage2.Proofs.Winding

/-! Stage 2 v1. boundary_winding. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem boundary_winding (p : MixedWall) (z : ℂ) :
    (z ∈ interior (filledRegion p) → HasTurn (fun v => boundaryPoint p v - z) 1) ∧
    (z ∉ filledRegion p → HasTurn (fun v => boundaryPoint p v - z) 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Winding.boundary_winding p z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

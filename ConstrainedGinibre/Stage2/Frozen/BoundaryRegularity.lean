module

public import ConstrainedGinibre.Stage2.Proofs.Boundary

/-! Stage 2 v1. boundary_regularity. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem boundary_regularity (p : MixedWall) :
    Continuous (boundaryX p) ∧ Continuous (boundaryY p) ∧
    Function.Periodic (boundaryPoint p) (2 * Real.pi) ∧
    ∀ v : ℝ, boundaryPoint p (-v) = star (boundaryPoint p v) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Boundary.boundary_regularity p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

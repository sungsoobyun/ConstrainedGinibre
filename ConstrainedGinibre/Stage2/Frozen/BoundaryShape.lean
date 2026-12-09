module

public import ConstrainedGinibre.Stage2.Proofs.Shape

/-! Stage 2 v1. boundary_shape. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem boundary_shape (p : MixedWall) :
    StrictAntiOn (boundaryX p) (Icc 0 Real.pi) ∧
    ∀ v ∈ Ioo 0 Real.pi, 0 < p.radius * Real.sin v ∧ p.radius * Real.sin v ≤ boundaryY p v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Shape.boundary_shape p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

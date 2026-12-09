module

public import ConstrainedGinibre.Stage2.Proofs.Boundary

/-! Stage 2 v1. boundary_endpoints_contact. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem boundary_endpoints_contact (p : MixedWall) :
    boundaryX p 0 = (p.wall : ℝ) + p.radius * (1 - Real.cos p.angle) ∧
    boundaryX p Real.pi = (p.wall : ℝ) - (1 - p.strength) * p.radius *
      (1 + Real.cos p.angle) ∧ boundaryY p 0 = 0 ∧ boundaryY p Real.pi = 0 ∧
    boundaryX p p.angle = (p.wall : ℝ) ∧ boundaryY p p.angle =
      p.radius * (1 + p.strength - p.strength * p.angle / Real.pi) * Real.sin p.angle :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Boundary.boundary_endpoints_contact p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

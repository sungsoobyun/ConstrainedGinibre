module

public import ConstrainedGinibre.Stage2.Proofs.Boundary

/-! Stage 2 v1. boundaryX_hasDerivAt. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem boundaryX_hasDerivAt (p : MixedWall) :
    (∀ v ∈ Ioo (0 : ℝ) (p.angle : ℝ), HasDerivAt (boundaryX p) (-p.radius * Real.sin v) v) ∧
    ∀ v ∈ Ioo (p.angle : ℝ) Real.pi,
      HasDerivAt (boundaryX p) (-(1 - p.strength) * p.radius * Real.sin v) v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Boundary.boundaryX_hasDerivAt p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage3.Proofs.Basic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem wallG_boundaryX (p : MixedWall) (v : ℝ) :
    wallG p (boundaryX p v) = 2 * (p.wall : ℝ) + 2 * p.radius * (Real.cos v - Real.cos p.angle) ∧
    wallG p (boundaryX p v) = p.constantTerm + 2 * p.radius * Real.cos v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Basic.wallG_boundaryX p v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

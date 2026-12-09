module

public import ConstrainedGinibre.Proofs.Angular

/-! Approved stage 1 theorem `existsUnique_angle`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem existsUnique_angle (s : Strength) (a : mixedWalls s) :
    ∃! θ : OpenAngle, angularWall s (closedPoint θ) = (a : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Angular.existsUnique_angle s a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

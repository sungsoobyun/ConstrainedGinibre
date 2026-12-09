module

public import ConstrainedGinibre.Proofs.WallInverse

/-! Approved stage 1 theorem `angleAtWall_spec`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem angleAtWall_spec (s : Strength) (a : mixedWalls s) (θ : OpenAngle) :
    angularWall s (closedPoint θ) = (a : ℝ) ↔ θ = angleAtWall s a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.WallInverse.angleAtWall_spec s a θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

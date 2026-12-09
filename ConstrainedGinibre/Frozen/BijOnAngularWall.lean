module

public import ConstrainedGinibre.Proofs.Angular

/-! Approved stage 1 theorem `bijOn_angularWall`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem bijOn_angularWall (s : Strength) :
    BijOn (fun θ : OpenAngle => angularWall s (closedPoint θ)) univ (mixedWalls s) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Angular.bijOn_angularWall s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

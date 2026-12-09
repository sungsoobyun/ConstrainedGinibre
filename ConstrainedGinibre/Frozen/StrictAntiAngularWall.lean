module

public import ConstrainedGinibre.Proofs.Angular

/-! Approved stage 1 theorem `strictAnti_angularWall`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem strictAnti_angularWall (s : Strength) : StrictAnti (angularWall s) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Angular.strictAnti_angularWall s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

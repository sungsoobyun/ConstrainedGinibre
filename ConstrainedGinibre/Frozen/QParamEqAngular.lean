module

public import ConstrainedGinibre.Proofs.Coordinates

/-! Approved stage 1 theorem `qParam_eq_angular`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem qParam_eq_angular (q : QParam) :
    qRadius q = angularRadius hardStrength (qAngle q) ∧
    qWall q = angularWall hardStrength (qAngle q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Coordinates.qParam_eq_angular q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Proofs.Angular

/-! Approved stage 1 theorem `angularRadius_pos`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem angularRadius_pos (s : Strength) (θ : Angle) : 0 < angularRadius s θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Angular.angularRadius_pos s θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

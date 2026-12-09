module

public import ConstrainedGinibre.Proofs.Coordinates

/-! Approved stage 1 theorem `qWall_strictMono_bijOn`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem qWall_strictMono_bijOn :
    StrictMono qWall ∧ BijOn qWall univ (Ioo (-1) (Real.sqrt 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Coordinates.qWall_strictMono_bijOn
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

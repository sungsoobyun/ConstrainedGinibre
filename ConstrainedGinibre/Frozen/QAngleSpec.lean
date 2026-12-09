module

public import ConstrainedGinibre.Proofs.Coordinates

/-! Approved stage 1 theorem `qAngle_spec`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem qAngle_spec (q : QParam) :
    (qAngle q : ℝ) ∈ Ioo 0 Real.pi ∧ Real.cos (qAngle q) = (q : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Coordinates.qAngle_spec q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

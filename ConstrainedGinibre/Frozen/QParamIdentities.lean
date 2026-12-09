module

public import ConstrainedGinibre.Proofs.Coordinates

/-! Approved stage 1 theorem `qParam_identities`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem qParam_identities (q : QParam) :
    qWall q * qRadius q - q = qRadius q ^ 2 * Real.sin (qAngle q) ^ 3 / Real.pi ∧
    (qRadius q ^ 2)⁻¹ = 2 - (qAngle q - q * Real.sin (qAngle q)) / Real.pi :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Coordinates.qParam_identities q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

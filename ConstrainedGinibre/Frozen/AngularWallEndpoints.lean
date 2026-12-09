module

public import ConstrainedGinibre.Proofs.Angular

/-! Approved stage 1 theorem `angularWall_endpoints`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem angularWall_endpoints (s : Strength) :
    angularWall s ⟨0, le_rfl, Real.pi_nonneg⟩ = Real.sqrt (1 + (s : ℝ)) ∧
    angularWall s ⟨Real.pi, Real.pi_nonneg, le_rfl⟩ = -1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Angular.angularWall_endpoints s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

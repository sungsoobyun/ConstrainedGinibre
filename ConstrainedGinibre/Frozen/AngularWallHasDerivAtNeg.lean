module

public import ConstrainedGinibre.Proofs.Angular

/-! Approved stage 1 theorem `angularWall_hasDerivAt_neg`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem angularWall_hasDerivAt_neg (s : Strength) (θ : OpenAngle) :
    let R := angularRadius s (closedPoint θ)
    let d := -(R ^ 3) * Real.sin θ *
      ((1 + s * (Real.pi - θ) / Real.pi) ^ 2 -
        (s : ℝ) ^ 2 * Real.sin θ ^ 2 / Real.pi ^ 2)
    HasDerivAt (IccExtend Real.pi_nonneg (angularWall s)) d (θ : ℝ) ∧ d < 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Proofs.Angular.angularWall_hasDerivAt_neg s θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

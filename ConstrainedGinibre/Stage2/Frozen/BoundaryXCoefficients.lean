module

public import ConstrainedGinibre.Stage2.Proofs.BoundaryCoefficients

/-! Stage 2 v1. boundaryX_coefficients. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem boundaryX_coefficients (p : MixedWall) :
    1 / (2 * Real.pi) * (∫ v in -Real.pi..Real.pi, boundaryX p v) = p.constantTerm ∧
    ∀ n : ℕ, 0 < n →
      1 / Real.pi * (∫ v in -Real.pi..Real.pi, boundaryX p v * Real.cos ((n : ℝ) * v)) =
        (if n = 1 then (1 - p.strength) * p.radius else 0) +
        p.strength * p.radius * cosineCoeff p.angle n :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.BoundaryCoefficients.boundaryX_coefficients p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

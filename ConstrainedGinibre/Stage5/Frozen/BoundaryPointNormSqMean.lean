module

public import ConstrainedGinibre.Stage5.Proofs.BoundaryMean

/-! Stage 5 v1. boundaryPoint_norm_sq_mean. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem boundaryPoint_norm_sq_mean (p : MixedWall) :
    circularMean (fun θ => ‖boundaryPoint p θ‖ ^ 2) =
      (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (boundaryX p θ) ^ 2) -
        p.constantTerm ^ 2 + 2 - 2 * p.radius ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.BoundaryMean.boundaryPoint_norm_sq_mean p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

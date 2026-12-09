module

public import ConstrainedGinibre.Stage5.Proofs.Square

/-! Stage 5 v1. hard_boundary_square_mean. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hard_boundary_square_mean (q : QParam) :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (hardSliceX q (Real.cos θ)) ^ 2) =
      (2 * (qWall q - qRadius q * (q : ℝ))) ^ 2 +
        qWall q * (2 * (qWall q - qRadius q * (q : ℝ))) + 2 * qRadius q ^ 2 - 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.Square.hard_boundary_square_mean q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

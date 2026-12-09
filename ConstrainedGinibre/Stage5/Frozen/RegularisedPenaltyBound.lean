module

public import ConstrainedGinibre.Stage5.Proofs.Penalty

/-! Stage 5 v1. regularised_penalty_bound. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularised_penalty_bound (p : MixedWall) (z : ℂ) (hz : z ∈ (regularisedMeasure p).support) :
    0 ≤ regularisedQ p.time p.wall z - ‖z‖ ^ 2 ∧
      regularisedQ p.time p.wall z - ‖z‖ ^ 2 ≤ 16 * (p.time : ℝ) * p.radius ^ 2 / ((p.time : ℝ) + 2) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.Penalty.regularised_penalty_bound p z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

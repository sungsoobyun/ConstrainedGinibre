module

public import ConstrainedGinibre.Stage4.Proofs.BallMass

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardSlice_ball_bounds (q : QParam) (p : MixedWall) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    regularisedMeasure p (Metric.ball z r) ≤ ENNReal.ofReal (4 * p.radius * r / Real.pi) ∧
    sliceLimit q (Metric.ball z r) ≤ ENNReal.ofReal (4 * qRadius q * r / Real.pi) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.BallMass.hardSlice_ball_bounds q p z r hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

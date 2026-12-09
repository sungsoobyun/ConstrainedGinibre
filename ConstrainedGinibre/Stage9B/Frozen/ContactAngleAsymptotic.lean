module

public import ConstrainedGinibre.Stage9B.Proofs.Angle

/-! Stage 9B v1. contact_angle_asymptotic. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem contact_angle_asymptotic (q : QParam) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (fun h : ℝ => InnerProductGeometry.angle
      (deriv (freeBoundaryArc q σ) h) ((-σ) • Complex.I)) ~[𝓝[>] 0]
        (fun h : ℝ => Real.pi / Real.log (1 / h)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9B.Proofs.Angle.contact_angle_asymptotic q σ hσ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

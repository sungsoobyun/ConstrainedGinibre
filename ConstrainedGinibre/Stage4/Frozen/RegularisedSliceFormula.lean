module

public import ConstrainedGinibre.Stage4.Proofs.Angular

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularised_slice_formula (p : MixedWall) (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, φ z ∂regularisedMeasure p) =
      p.radius / Real.pi * ∫ θ in Ioo 0 Real.pi, angularSlice p φ θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Angular.regularised_slice_formula p φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

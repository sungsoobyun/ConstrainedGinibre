module

public import ConstrainedGinibre.Stage5.Proofs.Dilation

/-! Stage 5 v1. hard_dilation_energy. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.hard_dilation_energy (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) (v : ℝ) (hv : 0 < v) :
    (hardWallEnergy (qWall q) (Measure.map (hardDilation (qWall q) v) (explicitHardMeasure q)) : EReal) =
      (hardWallEnergy (qWall q) (explicitHardMeasure q) : EReal) +
        ((-Real.log v + ∫ z : ℂ, (‖hardDilation (qWall q) v z‖ ^ 2 - ‖z‖ ^ 2)
          ∂explicitHardMeasure q : ℝ) : EReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.Dilation.hard_dilation_energy ap kernel weyl removal q v hv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

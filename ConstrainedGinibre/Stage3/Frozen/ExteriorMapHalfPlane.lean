module

public import ConstrainedGinibre.Stage3.Proofs.Orientation

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.exteriorMap_halfPlane (ap : AnnularArgumentPrinciple) (p : MixedWall) (w : openExterior) :
    ((exteriorMap p w).im = 0 ↔ (w : ℂ).im = 0) ∧ ((exteriorMap p w).im > 0 ↔ (w : ℂ).im > 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Orientation.exteriorMap_halfPlane ap p w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

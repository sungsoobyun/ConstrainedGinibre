module

public import ConstrainedGinibre.Stage3.Proofs.Basic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.mixedExteriorInverse_spec (ap : AnnularArgumentPrinciple) (p : MixedWall)
    (z : ↥((filledRegion p)ᶜ)) (w : openExterior) :
    exteriorMap p w = (z : ℂ) ↔ w = mixedExteriorInverse ap p z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Basic.mixedExteriorInverse_spec ap p z w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

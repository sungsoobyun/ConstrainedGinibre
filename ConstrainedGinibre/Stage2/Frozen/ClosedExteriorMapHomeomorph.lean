module

public import ConstrainedGinibre.Stage2.Proofs.ClosedMap

/-! Stage 2 v1. closedExteriorMap_homeomorph. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.closedExteriorMap_homeomorph (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    ∃ e : (↥closedExterior) ≃ₜ {z : ℂ // z ∉ interior (filledRegion p)},
      ∀ w : closedExterior, (e w : ℂ) = closedExteriorMap p w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.ClosedMap.closedExteriorMap_homeomorph ap p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

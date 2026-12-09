module

public import ConstrainedGinibre.Stage2.Proofs.Expansion

/-! Stage 2 v1. schwarz_extension. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem schwarz_extension (p : MixedWall) :
    Continuous (closedSchwarz p) ∧ Continuous (closedExteriorMap p) ∧
    ∀ w : openExterior, let v : closedExterior := ⟨w, (show 1 < ‖(w : ℂ)‖ from w.property).le⟩
      closedSchwarz p v = exteriorSchwarz p w ∧ closedExteriorMap p v = exteriorMap p w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Expansion.schwarz_extension p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

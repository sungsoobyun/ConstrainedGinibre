module

public import ConstrainedGinibre.Stage2.Proofs.Boundary

/-! Stage 2 v1. continuous_junctionTerm. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem continuous_junctionTerm :
    Continuous (fun x : OpenAngle × ℝ => junctionTerm x.1 x.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Boundary.continuous_junctionTerm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

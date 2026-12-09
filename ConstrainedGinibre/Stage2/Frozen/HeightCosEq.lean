module

public import ConstrainedGinibre.Stage2.Proofs.Height

/-! Stage 2 v1. height_cos_eq. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem height_cos_eq (q : QParam) (v : Angle) :
    height q (cosHeightArg v) = qRadius q / Real.pi *
      ((2 * Real.pi - Real.arccos q) * Real.sin v -
        junctionTerm ⟨(qAngle q : ℝ), (qAngle_spec q).1⟩ v) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Height.height_cos_eq q v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

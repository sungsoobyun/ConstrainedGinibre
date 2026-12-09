module

public import ConstrainedGinibre.Stage8.Proofs.Geometry

/-! Stage 8 v1. regularisedEllipse_zero. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedEllipse_zero (a : ℝ) :
    let t : Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
    wallPenalty t a = 0 ∧ regEllipseMeasure t a = circularLaw :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage8.Proofs.Geometry.regularisedEllipse_zero a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

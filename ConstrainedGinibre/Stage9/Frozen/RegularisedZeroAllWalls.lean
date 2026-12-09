module

public import ConstrainedGinibre.Stage9.Proofs.Basic

/-! Stage 9 v1. regularisedZero_all_walls. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedZero_all_walls (frostman : QuadraticFrostmanPrinciple) (a : ℝ) :
    let t : Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
    ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = circularLaw :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Basic.regularisedZero_all_walls frostman a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

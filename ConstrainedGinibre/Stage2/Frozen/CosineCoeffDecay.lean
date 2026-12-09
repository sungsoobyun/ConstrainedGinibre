module

public import ConstrainedGinibre.Stage2.Proofs.Series

/-! Stage 2 v1. cosineCoeff_decay. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem cosineCoeff_decay (α : OpenAngle) :
    (cosineCoeff α =O[atTop] fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) ∧
    Summable (fun n : ℕ => |cosineCoeff α (n+1)|) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Series.cosineCoeff_decay α
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage9.Proofs.RateFunctions

/-! Stage 9 v1. fullRate_strictMono. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem fullRate_strictMono :
    StrictMonoOn fullRate (Ioi (-1)) ∧ ∀ a ∈ Ioi (-1 : ℝ), 0 < fullRate a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.RateFunctions.fullRate_strictMono
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

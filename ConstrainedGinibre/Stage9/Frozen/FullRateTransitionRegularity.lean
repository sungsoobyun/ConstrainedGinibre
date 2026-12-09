module

public import ConstrainedGinibre.Stage9.Proofs.Regularity

/-! Stage 9 v1. fullRate_transition_regularity. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem fullRate_transition_regularity :
    ContDiff ℝ 3 fullRate ∧ ¬ ContDiffAt ℝ 4 fullRate (-1) ∧
      ¬ ContDiffAt ℝ 4 fullRate (Real.sqrt 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Regularity.fullRate_transition_regularity
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

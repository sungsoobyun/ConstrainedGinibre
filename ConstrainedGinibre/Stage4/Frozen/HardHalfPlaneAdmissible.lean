module

public import ConstrainedGinibre.Stage4.Proofs.Comparison

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardHalfPlane_admissible (a : ℝ) :
    IsClosed (hardHalfPlane a) ∧ Metric.ball (Complex.mk (a + 2) 0) 1 ⊆ hardHalfPlane a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Comparison.hardHalfPlane_admissible a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

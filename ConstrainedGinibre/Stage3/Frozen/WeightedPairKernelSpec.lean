module

public import ConstrainedGinibre.Stage3.Proofs.Energy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem weightedPairKernel_spec (V : ℂ → ℝ≥0) (z w : ℂ) :
    0 ≤ weightedPairKernel V z w ∧ weightedPairKernel V z z = ⊤ ∧
    (z ≠ w → planeLogKernel z w = ((-Real.log ‖z-w‖ : ℝ) : EReal)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Energy.weightedPairKernel_spec V z w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage6.Proofs.Area

/-! Stage 6 v2. partition_area_scaling. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem partition_area_scaling (N : ℕ) (K : Set ℂ) (hK : MeasurableSet K) :
    lebesguePartition N K = (ENNReal.ofReal Real.pi) ^ N * ginibrePartition N K :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.Area.partition_area_scaling N K hK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage6.Proofs.Ratio

/-! Stage 6 v2. halfPlane_partition_ratio. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem halfPlane_partition_ratio (N : ℕ) (hN : 0 < N) (a : ℝ) :
    MeasurableSet (allIn N (hardHalfPlane a)) ∧
    ginibreEigenvalueLaw N (allIn N (hardHalfPlane a)) =
      ginibrePartition N (hardHalfPlane a) / ginibrePartition N univ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.Ratio.halfPlane_partition_ratio N hN a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

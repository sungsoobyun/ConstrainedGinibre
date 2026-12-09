module

public import ConstrainedGinibre.Stage6.Proofs.PartitionLimit

/-! Stage 6 v2. gaussianPartition_limit. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.gaussianPartition_limit (law : GinibreEigenvalueLawPrinciple) :
    Tendsto (fun N => scaledLog N (ginibrePartition N univ)) atTop (𝓝 (-(3/4 : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.PartitionLimit.gaussianPartition_limit law
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

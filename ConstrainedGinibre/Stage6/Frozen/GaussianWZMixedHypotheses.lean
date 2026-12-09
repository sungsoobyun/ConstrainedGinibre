module

public import ConstrainedGinibre.Stage6.Proofs.Wall

/-! Stage 6 v2. gaussianWZ_mixed_hypotheses. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.gaussianWZ_mixed_hypotheses (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    GaussianWZHypotheses (hardHalfPlane (qWall q)) (explicitHardMeasure q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.Wall.gaussianWZ_mixed_hypotheses ap kernel weyl removal q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

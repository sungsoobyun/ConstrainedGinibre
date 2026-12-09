module

public import ConstrainedGinibre.Stage4.Proofs.Decomposition

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardBulk_slice (q : QParam) :
    IsOpen (hardBulk q) ∧
    hardSliceMeasure q (Ioo (q : ℝ) 1) = normalisedArea.restrict (hardBulk q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Decomposition.hardBulk_slice q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

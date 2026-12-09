module

public import ConstrainedGinibre.Stage7.Proofs.Support

/-! Stage 7 v1. singularSupport_extension. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem singularSupport_extension (q : QParam) :
    (wallPart q).support = {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} ∧
    contactHeight q < peakHeight q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage7.Proofs.Support.singularSupport_extension q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

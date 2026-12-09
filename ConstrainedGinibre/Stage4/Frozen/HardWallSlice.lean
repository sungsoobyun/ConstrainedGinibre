module

public import ConstrainedGinibre.Stage4.Proofs.Decomposition

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardWall_slice (q : QParam) :
    hardSliceMeasure q (Ioo (-1 : ℝ) (q : ℝ)) = wallPart q ∧
    (wallPart q).support ⊆ {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} ∧
    (wallPart q).MutuallySingular normalisedArea ∧ 0 < wallPart q univ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Decomposition.hardWall_slice q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

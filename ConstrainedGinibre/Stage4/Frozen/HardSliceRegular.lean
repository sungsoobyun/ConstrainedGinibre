module

public import ConstrainedGinibre.Stage4.Proofs.HardSlices

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardSlice_regular (q : QParam) :
    Continuous (hardHeight q) ∧ Continuous (hardSliceX q) ∧
    (∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ hardHeight q u) ∧
    (∀ s : Set ℝ, MeasurableSet s → MeasurableSet (hardSliceSet q s)) ∧
    IsFiniteMeasure (sliceLimit q) ∧ IsCompact (sliceLimit q).support ∧
    (sliceLimit q).support ⊆ hardHalfPlane (qWall q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.HardSlices.hardSlice_regular q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

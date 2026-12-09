module

public import ConstrainedGinibre.Stage4.Proofs.HardSlices

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardSlice_integral (q : QParam) (φ : BoundedContinuousFunction ℂ ℝ) :
    IntegrableOn (fun u => verticalIntegral φ (hardSliceX q u) (hardHeight q u))
      (Ioo (-1 : ℝ) 1) ∧
    (∫ z, φ z ∂sliceLimit q) = qRadius q / Real.pi *
      ∫ u in Ioo (-1 : ℝ) 1, verticalIntegral φ (hardSliceX q u) (hardHeight q u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.HardSlices.hardSlice_integral q φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

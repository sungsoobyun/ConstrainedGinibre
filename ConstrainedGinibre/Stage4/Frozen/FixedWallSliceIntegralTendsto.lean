module

public import ConstrainedGinibre.Stage4.Proofs.WeakLimit

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem fixedWall_slice_integral_tendsto (q : QParam) (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ)
    (hm : TracksRegularised (qWall q) m) (φ : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun t => ∫ z, φ z ∂(m t : Measure ℂ)) atTop
      (𝓝 (qRadius q / Real.pi *
        ∫ u in Ioo (-1 : ℝ) 1, verticalIntegral φ (hardSliceX q u) (hardHeight q u))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.WeakLimit.fixedWall_slice_integral_tendsto q m hm φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

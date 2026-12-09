module

public import ConstrainedGinibre.Stage2.Proofs.Logarithm

/-! Stage 2 v1. logRatio_sine_series. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem logRatio_sine_series (α : OpenAngle) (w : openExterior) :
    HasSum (fun n : ℕ => (Real.sin (((n+1 : ℕ) : ℝ) * α) : ℂ) /
      (((n+1 : ℕ) : ℂ) * (w : ℂ) ^ (n+1))) (exteriorLogRatio α w / (2 * Complex.I)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Logarithm.logRatio_sine_series α w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

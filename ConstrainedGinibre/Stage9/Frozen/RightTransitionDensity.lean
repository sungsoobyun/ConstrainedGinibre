module

public import ConstrainedGinibre.Stage9.Proofs.RightDensity

/-! Stage 9 v1. rightTransition_density. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem rightTransition_density (y : ℝ) :
    Tendsto (fun q : QParam => wallDensity q y) atTop (𝓝 (wallSemicircleDensity y)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.RightDensity.rightTransition_density y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

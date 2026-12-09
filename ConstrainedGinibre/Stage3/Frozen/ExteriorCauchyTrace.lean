module

public import ConstrainedGinibre.Stage3.Proofs.Trace

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem exteriorCauchy_trace (p : MixedWall) (v : ℝ) :
    let η := circleMap (0 : ℂ) 1 v
    let b := boundaryPoint p v
    exteriorCauchyValue p η b = wallDz p.time p.wall b ∧
    Tendsto (fun w : openExterior => exteriorCauchyValue p w (exteriorMap p w))
      (comap (fun w : openExterior => (w : ℂ)) (𝓝 η)) (𝓝 (wallDz p.time p.wall b)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Trace.exteriorCauchy_trace p v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

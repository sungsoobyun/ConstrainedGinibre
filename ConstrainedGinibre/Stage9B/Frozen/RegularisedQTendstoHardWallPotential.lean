module

public import ConstrainedGinibre.Stage9B.Proofs.Measures

/-! Stage 9B v1. regularisedQ_tendsto_hardWallPotential. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedQ_tendsto_hardWallPotential (a : ℝ) (z : ℂ) :
    Tendsto (fun t : Ici (0 : ℝ) => (regularisedQ t a z : EReal))
      atTop (𝓝 (hardWallPotential a z)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9B.Proofs.Measures.regularisedQ_tendsto_hardWallPotential a z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

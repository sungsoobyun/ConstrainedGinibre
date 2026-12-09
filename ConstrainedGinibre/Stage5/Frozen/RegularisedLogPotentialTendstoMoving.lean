module

public import ConstrainedGinibre.Stage5.Proofs.Potential

/-! Stage 5 v1. regularisedLogPotential_tendsto_moving. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedLogPotential_tendsto_moving (q : QParam) (x : MixedWall → ℂ) (z : ℂ)
    (hx : Tendsto x (fixedWallFilter q) (𝓝 z)) :
    Tendsto (fun p => regularisedLogPotential p (x p)) (fixedWallFilter q) (𝓝 (hardLogPotential q z)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.Potential.regularisedLogPotential_tendsto_moving q x z hx
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

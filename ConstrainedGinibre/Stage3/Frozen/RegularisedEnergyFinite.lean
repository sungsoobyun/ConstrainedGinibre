module

public import ConstrainedGinibre.Stage3.Proofs.FiniteEnergy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedEnergy_finite (p : MixedWall) :
    quadraticWeightedEnergy (wallPenalty p.time p.wall) (regularisedMeasure p) < ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.FiniteEnergy.regularisedEnergy_finite p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

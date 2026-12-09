module

public import ConstrainedGinibre.Stage3.Proofs.Potential

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEffectivePotential_dz (newton : NewtonianDensityPrinciple) (p : MixedWall) :
    ContDiff ℝ 1 (regularisedEffectivePotential p) ∧
    ∀ z : ℂ, wirtingerReal (regularisedEffectivePotential p) z = wallDz p.time p.wall z - regularisedCauchy p z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Potential.regularisedEffectivePotential_dz newton p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

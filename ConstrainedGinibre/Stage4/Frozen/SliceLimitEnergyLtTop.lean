module

public import ConstrainedGinibre.Stage4.Proofs.FiniteEnergy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem sliceLimit_energy_lt_top (q : QParam) :
    hardWallEnergy (qWall q) (sliceLimit q) < ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.FiniteEnergy.sliceLimit_energy_lt_top q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

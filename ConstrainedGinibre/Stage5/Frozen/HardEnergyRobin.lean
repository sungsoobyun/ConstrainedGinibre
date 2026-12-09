module

public import ConstrainedGinibre.Stage5.Proofs.EnergyRobin

/-! Stage 5 v1. hard_energy_robin. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.hard_energy_robin (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) (ℓ : ℝ) (hℓ : IsHardRobin q ℓ) :
    (hardWallEnergy (qWall q) (explicitHardMeasure q) : EReal) =
      (((ℓ + ∫ z : ℂ, ‖z‖ ^ 2 ∂explicitHardMeasure q) / 2 : ℝ) : EReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.EnergyRobin.hard_energy_robin ap kernel weyl removal q ℓ hℓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

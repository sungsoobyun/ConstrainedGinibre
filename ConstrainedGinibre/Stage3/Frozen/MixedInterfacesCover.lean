module

public import ConstrainedGinibre.Stage3.Proofs.Interfaces

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem mixedInterfaces_cover (p : MixedWall) :
    IsCompact (mixedInterfaces p) ∧ CountableLipschitzCover (mixedInterfaces p) ∧
      normalisedArea (mixedInterfaces p) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Interfaces.mixedInterfaces_cover p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

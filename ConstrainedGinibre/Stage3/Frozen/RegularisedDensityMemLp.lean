module

public import ConstrainedGinibre.Stage3.Proofs.Density

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedDensity_memLp (p : MixedWall) (q : ℝ≥0∞) :
    MemLp (fun z => ((regularisedDensity p z : ℝ) : ℂ)) q (volume : Measure ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Density.regularisedDensity_memLp p q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

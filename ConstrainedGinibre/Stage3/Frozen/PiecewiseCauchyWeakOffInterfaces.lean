module

public import ConstrainedGinibre.Stage3.Proofs.Removal

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.piecewiseCauchy_weak_off_interfaces (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    HasWeakDbarOn (piecewiseCauchy ap p) (fun z => ((regularisedDensity p z : ℝ) : ℂ))
      (mixedInterfaces p)ᶜ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Removal.piecewiseCauchy_weak_off_interfaces ap p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

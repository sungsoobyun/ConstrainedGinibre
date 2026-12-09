module

public import ConstrainedGinibre.Stage3.Proofs.MapFar

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.piecewiseCauchy_asymptotic (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    (fun z : ℂ => piecewiseCauchy ap p z - z⁻¹) =O[cocompact ℂ] (fun z : ℂ => (z ^ 2)⁻¹) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.MapFar.piecewiseCauchy_asymptotic ap p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

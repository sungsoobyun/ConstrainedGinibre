module

public import ConstrainedGinibre.Stage3.Proofs.Identification

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedCauchy_identification (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (p : MixedWall) :
    regularisedCauchy p = piecewiseCauchy ap p ∧
    (∀ z ∈ filledRegion p, regularisedCauchy p z = wallDz p.time p.wall z) ∧
    ∀ w : openExterior, exteriorMap p w + regularisedCauchy p (exteriorMap p w) =
      (p.constantTerm : ℂ) + (p.radius : ℂ) * ((w : ℂ) + (w : ℂ)⁻¹) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Identification.regularisedCauchy_identification ap kernel weyl removal p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

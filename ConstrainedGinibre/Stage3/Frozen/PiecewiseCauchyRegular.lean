module

public import ConstrainedGinibre.Stage3.Proofs.Gluing

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.piecewiseCauchy_regular (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    Continuous (piecewiseCauchy ap p) ∧ AnalyticOnNhd ℂ (piecewiseCauchy ap p) (filledRegion p)ᶜ ∧
    (∀ z ∈ filledRegion p, piecewiseCauchy ap p z = wallDz p.time p.wall z) ∧
    ∀ w : openExterior, piecewiseCauchy ap p (exteriorMap p w) = exteriorCauchyValue p w (exteriorMap p w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Gluing.piecewiseCauchy_regular ap p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

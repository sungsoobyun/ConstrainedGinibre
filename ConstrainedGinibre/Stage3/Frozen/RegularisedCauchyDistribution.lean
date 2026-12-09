module

public import ConstrainedGinibre.Stage3.Proofs.Identification

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedCauchy_distribution (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (p : MixedWall) :
    let ρ := fun z => ((regularisedDensity p z : ℝ) : ℂ)
    HasWeakDbarOn (piecewiseCauchy ap p) ρ univ ∧ HasWeakDbarOn (regularisedCauchy p) ρ univ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Identification.regularisedCauchy_distribution ap kernel weyl removal p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

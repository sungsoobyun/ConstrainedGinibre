module

public import ConstrainedGinibre.Stage3.Proofs.Equilibrium

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEquilibrium_mixed (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (frostman : QuadraticFrostmanPrinciple) (p : MixedWall) :
    IsProbabilityMeasure (regularisedMeasure p) ∧ (regularisedMeasure p).support = filledRegion p ∧
    ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty p.time p.wall) μ ↔ μ = regularisedMeasure p :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Equilibrium.regularisedEquilibrium_mixed ap kernel weyl removal newton frostman p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

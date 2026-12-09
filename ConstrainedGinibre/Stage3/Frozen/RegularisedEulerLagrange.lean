module

public import ConstrainedGinibre.Stage3.Proofs.Equilibrium

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEulerLagrange (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (p : MixedWall) :
    (∀ z ∈ (regularisedMeasure p).support, regularisedEffectivePotential p z = regularisedRobin p) ∧
    ∀ z : ℂ, regularisedRobin p ≤ regularisedEffectivePotential p z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Equilibrium.regularisedEulerLagrange ap kernel weyl removal newton p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

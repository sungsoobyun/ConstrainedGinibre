module

public import ConstrainedGinibre.Stage4.Proofs.Comparison

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularised_energy_le_hard (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (p : MixedWall) (ν : ProbabilityMeasure ℂ) :
    quadraticWeightedEnergy 0 (regularisedMeasure p) ≤ hardWallEnergy p.wall (ν : Measure ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Comparison.regularised_energy_le_hard ap kernel weyl removal newton frostman p ν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

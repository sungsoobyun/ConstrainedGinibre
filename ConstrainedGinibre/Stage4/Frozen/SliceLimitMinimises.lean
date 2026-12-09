module

public import ConstrainedGinibre.Stage4.Proofs.Minimum

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.sliceLimit_minimises (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (q : QParam) :
    IsHardWallEquilibrium (qWall q) (sliceLimit q) ∧
    ∀ ν : ProbabilityMeasure ℂ, hardWallEnergy (qWall q) (sliceLimit q) ≤
      hardWallEnergy (qWall q) (ν : Measure ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Minimum.sliceLimit_minimises ap kernel weyl removal newton frostman q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage6.Proofs.FreeEnergy

/-! Stage 6 v2. constrained_partition_freeEnergy. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.constrained_partition_freeEnergy (wz : GaussianWZPrinciple) (ap : AnnularArgumentPrinciple)
    (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (uniq : ClosedGaussianUniquenessPrinciple) (q : QParam) :
    Tendsto (fun N => scaledLog N (ginibrePartition N (hardHalfPlane (qWall q))))
      atTop (𝓝 (-(3 / 4 + mixedRate q))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.FreeEnergy.constrained_partition_freeEnergy wz ap kernel weyl removal newton frostman uniq q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

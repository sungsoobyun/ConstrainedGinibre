module

public import ConstrainedGinibre.Stage6.Proofs.Minimum

/-! Stage 6 v2. hardMinimum_mixed. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.hardMinimum_mixed (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (frostman : QuadraticFrostmanPrinciple) (uniq : ClosedGaussianUniquenessPrinciple) (q : QParam) :
    quadraticWeightedEnergy 0 (explicitHardMeasure q) = gaussianMinimum (hardHalfPlane (qWall q)) ∧
    (gaussianMinimum (hardHalfPlane (qWall q)) : EReal) = (((3/4 : ℝ) + mixedRate q : ℝ) : EReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.Minimum.hardMinimum_mixed ap kernel weyl removal newton frostman uniq q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

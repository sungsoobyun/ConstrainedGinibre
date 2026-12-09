module

public import ConstrainedGinibre.Stage4.Proofs.WeakLimit

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.sliceLimit_mass (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    IsProbabilityMeasure (sliceLimit q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.WeakLimit.sliceLimit_mass ap kernel weyl removal q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

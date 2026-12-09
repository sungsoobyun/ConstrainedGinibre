module

public import ConstrainedGinibre.Stage3.Proofs.Transforms

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedCauchy_spec (kernel : CauchyDensityPrinciple) (p : MixedWall) :
    (∀ z, HasCauchyValue (regularisedMeasure p) z (regularisedCauchy p z)) ∧
    Continuous (regularisedCauchy p) ∧
    HasWeakDbarOn (regularisedCauchy p) (fun z => ((regularisedDensity p z : ℝ) : ℂ)) univ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Transforms.regularisedCauchy_spec kernel p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

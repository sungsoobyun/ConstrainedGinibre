module

public import ConstrainedGinibre.Stage9.Proofs.Circular

/-! Stage 9 v1. leftTransition_circular. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.leftTransition_circular (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (φ : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun q : QParam => ∫ z, φ z ∂explicitHardMeasure q) atBot
      (𝓝 (∫ z, φ z ∂circularLaw)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Circular.leftTransition_circular ap kernel weyl removal φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

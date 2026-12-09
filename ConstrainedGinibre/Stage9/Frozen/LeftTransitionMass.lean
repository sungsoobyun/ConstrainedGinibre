module

public import ConstrainedGinibre.Stage9.Proofs.MassTransition

/-! Stage 9 v1. leftTransition_mass. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.leftTransition_mass (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) :
    (fun q : QParam => ∫ y : ℝ, wallDensity q y) ~[atBot]
      (fun q : QParam => 4*Real.sqrt 2/(3*Real.pi)*(1+(q:ℝ))^(3/2:ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.MassTransition.leftTransition_mass ap kernel weyl removal
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

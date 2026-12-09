module

public import ConstrainedGinibre.Stage5.Proofs.Virial

/-! Stage 5 v1. hard_quadratic_moment. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.hard_quadratic_moment (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple) (q : QParam) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂explicitHardMeasure q) =
      1 / 2 + qWall q * ∫ z : ℂ, z.re ∂explicitHardMeasure q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.Virial.hard_quadratic_moment ap kernel weyl removal newton frostman q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

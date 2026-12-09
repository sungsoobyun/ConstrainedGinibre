module

public import ConstrainedGinibre.Stage5.Proofs.HardFirst

/-! Stage 5 v1. hard_first_moment. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.hard_first_moment (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    (∫ z : ℂ, z ∂explicitHardMeasure q) =
      (((2 / 3 : ℝ) * ((3 - qRadius q ^ 2) * qWall q - 2 * qRadius q * (q : ℝ)) : ℝ) : ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.HardFirst.hard_first_moment ap kernel weyl removal q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

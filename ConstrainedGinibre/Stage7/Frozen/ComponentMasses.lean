module

public import ConstrainedGinibre.Stage7.Proofs.Mass

/-! Stage 7 v1. component_masses. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.component_masses (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    let m := (Real.arccos (q : ℝ) - qWall q * qRadius q * Real.sqrt (1 - (q : ℝ)^2)) / Real.pi
    (normalisedArea (hardBulk q) : EReal) = (m : EReal) ∧
      (∫ y : ℝ, wallDensity q y) = 1 - m ∧ (wallPart q univ : EReal) = ((1 - m : ℝ) : EReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage7.Proofs.Mass.component_masses ap kernel weyl removal q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

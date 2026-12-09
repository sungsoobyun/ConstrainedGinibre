module

public import ConstrainedGinibre.Stage9.Proofs.Variations

/-! Stage 9 v1. fullRate_translation_bounds. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.fullRate_translation_bounds (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (uniq : ClosedGaussianUniquenessPrinciple) (a h : ℝ) :
    2*h*fullFirstMoment (a+h)-h^2 ≤ fullRate (a+h)-fullRate a ∧
      fullRate (a+h)-fullRate a ≤ 2*h*fullFirstMoment a+h^2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Variations.fullRate_translation_bounds ap kernel weyl removal newton frostman uniq a h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

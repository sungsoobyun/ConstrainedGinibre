module

public import ConstrainedGinibre.Stage5.Proofs.FirstMoment

/-! Stage 5 v1. regularised_first_moment. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularised_first_moment (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (p : MixedWall) :
    (∫ z : ℂ, z ∂regularisedMeasure p) =
      ((p.constantTerm - 2 * p.strength * p.radius ^ 3 * Real.sin p.angle ^ 3 /
        (3 * Real.pi) : ℝ) : ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.FirstMoment.regularised_first_moment ap kernel weyl removal p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

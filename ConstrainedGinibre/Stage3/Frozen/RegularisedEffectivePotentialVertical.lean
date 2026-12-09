module

public import ConstrainedGinibre.Stage3.Proofs.Directions

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEffectivePotential_vertical (ap : AnnularArgumentPrinciple)
    (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (p : MixedWall) (w : openExterior) :
    let z := exteriorMap p w
    fderiv ℝ (regularisedEffectivePotential p) z Complex.I =
      2 * p.radius * (w : ℂ).im * (1 - (‖(w : ℂ)‖ ^ 2)⁻¹) ∧
    (0 < z.im → 0 < fderiv ℝ (regularisedEffectivePotential p) z Complex.I) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Directions.regularisedEffectivePotential_vertical ap kernel weyl removal newton p w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

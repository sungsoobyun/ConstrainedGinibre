module

public import ConstrainedGinibre.Stage3.Proofs.Axis

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEffectivePotential_real_axis (ap : AnnularArgumentPrinciple)
    (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (p : MixedWall) :
    let F := regularisedEffectivePotential p
    (∀ w : openExterior, (w : ℂ).im = 0 →
      fderiv ℝ F (exteriorMap p w) 1 =
        2 * (wallG p (exteriorMap p w).re - p.constantTerm - p.radius * ((w : ℂ).re + (w : ℂ).re⁻¹))) ∧
    (∀ x : ℝ, x < boundaryX p Real.pi → fderiv ℝ F (x : ℂ) 1 < 0) ∧
    (∀ x : ℝ, boundaryX p 0 < x → 0 < fderiv ℝ F (x : ℂ) 1) ∧
    ∀ x : ℝ, regularisedRobin p ≤ F (x : ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Axis.regularisedEffectivePotential_real_axis ap kernel weyl removal newton p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage4.Proofs.Angular

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularised_half_slice_integrals (p : MixedWall) (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z in filledRegion p ∩ {z : ℂ | (p.wall : ℝ) < z.re}, φ z ∂normalisedArea) =
      p.radius / Real.pi * (∫ θ in Ioo 0 (p.angle : ℝ), angularSlice p φ θ) ∧
    (1 / (1 - (p.strength : ℝ))) *
        (∫ z in filledRegion p ∩ {z : ℂ | z.re < (p.wall : ℝ)}, φ z ∂normalisedArea) =
      p.radius / Real.pi * ∫ θ in Ioo (p.angle : ℝ) Real.pi, angularSlice p φ θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Angular.regularised_half_slice_integrals p φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage3.Proofs.Density

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedMeasure_density_support (p : MixedWall) :
    BoundedCompactDensity (regularisedDensity p) ∧
    IsFiniteMeasure (regularisedMeasure p) ∧ (regularisedMeasure p).support = filledRegion p ∧
    regularisedMeasure p ≪ normalisedArea ∧
    ∀ z : ℂ, (regularisedDensity p z : ℝ) =
      if z ∈ filledRegion p then
        (if (p.wall : ℝ) < z.re then 1 else 0) +
        (if z.re < p.wall then (1 - (p.strength : ℝ))⁻¹ else 0)
      else 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Density.regularisedMeasure_density_support p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

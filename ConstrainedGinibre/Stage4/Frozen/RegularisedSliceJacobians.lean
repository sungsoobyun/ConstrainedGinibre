module

public import ConstrainedGinibre.Stage4.Proofs.Sections

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularised_slice_jacobians (p : MixedWall) :
    (∀ θ ∈ Ioo (0 : ℝ) (p.angle : ℝ),
      -deriv (boundaryX p) θ = p.radius * Real.sin θ) ∧
    ∀ θ ∈ Ioo (p.angle : ℝ) Real.pi,
      -deriv (boundaryX p) θ = (1 - (p.strength : ℝ)) * p.radius * Real.sin θ ∧
      (1 / (1 - (p.strength : ℝ))) * (-deriv (boundaryX p) θ) = p.radius * Real.sin θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Sections.regularised_slice_jacobians p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

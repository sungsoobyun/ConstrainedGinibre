module

public import ConstrainedGinibre.Stage4.Proofs.Sections

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularised_vertical_section (p : MixedWall) (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
    {y : ℝ | Complex.mk (boundaryX p θ) y ∈ filledRegion p} =
      Icc (-boundaryY p θ) (boundaryY p θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Sections.regularised_vertical_section p θ hθ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

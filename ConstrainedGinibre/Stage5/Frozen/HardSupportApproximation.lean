module

public import ConstrainedGinibre.Stage5.Proofs.Geometry

/-! Stage 5 v1. hard_support_approximation. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hard_support_approximation (q : QParam) (z : ℂ) (hz : z ∈ (explicitHardMeasure q).support) :
    ∃ x : MixedWall → ℂ, Tendsto x (fixedWallFilter q) (𝓝 z) ∧
      ∀ᶠ p in fixedWallFilter q, x p ∈ (regularisedMeasure p).support :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.Geometry.hard_support_approximation q z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

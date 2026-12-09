module

public import ConstrainedGinibre.Stage2.Proofs.BoundaryLimit

/-! Stage 2 v1. regularisedBoundary_tendsto. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedBoundary_tendsto (q : QParam) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : Ici (0 : ℝ) in atTop,
      ∃ h : qWall q ∈ mixedWalls (regStrength t),
        let p : MixedWall := ⟨t, ⟨qWall q, h⟩⟩
        ∀ v ∈ Icc 0 Real.pi,
          |boundaryX p v - (qWall q + qRadius q * max (Real.cos v - q) 0)| < ε ∧
          |boundaryY p v - height q (cosHeightArg v)| < ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.BoundaryLimit.regularisedBoundary_tendsto q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

module

public import ConstrainedGinibre.Stage2.Proofs.BoundaryLimit

/-! Stage 2 v1. filledRegion_eventually_isCompact_subset. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem filledRegion_eventually_isCompact_subset (q : QParam) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ᶠ t : Ici (0 : ℝ) in atTop,
      ∃ h : qWall q ∈ mixedWalls (regStrength t), filledRegion ⟨t, ⟨qWall q, h⟩⟩ ⊆ K :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.BoundaryLimit.filledRegion_eventually_isCompact_subset q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

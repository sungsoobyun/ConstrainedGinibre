module

public import ConstrainedGinibre.Stage2.Proofs.Geometry

/-! Stage 2 v1. boundary_geometry. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem boundary_geometry (p : MixedWall) :
    let γ := fun z : Circle => boundaryPoint p (Complex.arg z)
    Topology.IsEmbedding γ ∧ Set.range γ = frontier (filledRegion p) ∧
    IsCompact (filledRegion p) ∧ filledRegion p = closure (interior (filledRegion p)) ∧
    (interior (filledRegion p)).Nonempty ∧ IsConnected (interior (filledRegion p)) ∧
    IsConnected (filledRegion p)ᶜ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Geometry.boundary_geometry p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

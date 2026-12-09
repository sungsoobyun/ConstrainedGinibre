module

public import ConstrainedGinibre.Stage2.Proofs.Preimages

/-! Stage 2 v1. exteriorMap_preimages. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.exteriorMap_preimages (ap : AnnularArgumentPrinciple) (p : MixedWall) (z : ℂ) :
    (z ∉ filledRegion p → ∃! w : openExterior, exteriorMap p w = z) ∧
    (∀ w : openExterior, exteriorMap p w = z →
      analyticOrderAt (fun v : ℂ => Fform p v - z) (w : ℂ) = 1) ∧
    (z ∈ filledRegion p → ∀ w : openExterior, exteriorMap p w ≠ z) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Preimages.exteriorMap_preimages ap p z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

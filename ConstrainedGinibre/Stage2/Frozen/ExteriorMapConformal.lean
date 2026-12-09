module

public import ConstrainedGinibre.Stage2.Proofs.Conformal

/-! Stage 2 v1. exteriorMap_conformal. -/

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
theorem Conditional.exteriorMap_conformal (ap : AnnularArgumentPrinciple) (p : MixedWall) :
    Set.BijOn (Fform p) openExterior (filledRegion p)ᶜ ∧
    AnalyticOnNhd ℂ (Fform p) openExterior ∧
    (∀ w ∈ openExterior, deriv (Fform p) w ≠ 0) ∧
    Tendsto (fun w : ℂ => Fform p w / w) (cocompact ℂ) (𝓝 (p.radius : ℂ)) ∧
    0 < p.radius ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (filledRegion p)ᶜ ∧ MapsTo G (filledRegion p)ᶜ openExterior ∧
      LeftInvOn G (Fform p) openExterior ∧ RightInvOn G (Fform p) (filledRegion p)ᶜ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Conformal.exteriorMap_conformal ap p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

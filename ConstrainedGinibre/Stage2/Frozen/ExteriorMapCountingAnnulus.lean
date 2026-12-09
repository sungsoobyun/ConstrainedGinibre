module

public import ConstrainedGinibre.Stage2.Proofs.Annulus

/-! Stage 2 v1. exteriorMap_counting_annulus. -/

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
theorem exteriorMap_counting_annulus (p : MixedWall) {z : ℂ} (hz : z ∉ frontier (filledRegion p)) :
    ∃ r R : ℝ, 1 < r ∧ r < R ∧
      (∀ w : openExterior, exteriorMap p w = z → r < ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < R) ∧
      AnalyticOnNhd ℂ (fun w => Fform p w - z) {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} ∧
      HasTurn (fun v => Fform p (circleMap 0 R v) - z) 1 ∧
      (z ∈ interior (filledRegion p) → HasTurn (fun v => Fform p (circleMap 0 r v) - z) 1) ∧
      (z ∉ filledRegion p → HasTurn (fun v => Fform p (circleMap 0 r v) - z) 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Annulus.exteriorMap_counting_annulus p hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

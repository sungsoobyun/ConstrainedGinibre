module

public import ConstrainedGinibre.Stage2.Proofs.Analytic

/-! Stage 2 v1. analytic_schwarz_map. -/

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
theorem analytic_schwarz_map (p : MixedWall) :
    AnalyticOnNhd ℂ (Hform p) openExterior ∧ AnalyticOnNhd ℂ (Fform p) openExterior ∧
    ∀ w ∈ openExterior, Hform p (star w) = star (Hform p w) ∧
      Fform p (star w) = star (Fform p w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Analytic.analytic_schwarz_map p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

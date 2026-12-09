module

public import ConstrainedGinibre.Stage2.Proofs.Laurent

/-! Stage 2 v1. exteriorMap_laurent. -/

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
theorem exteriorMap_laurent (p : MixedWall) :
    (fun w : ℂ => Fform p w - ((p.radius : ℂ) * w + (p.constantTerm : ℂ) +
      ((p.radius - p.radius⁻¹ : ℝ) : ℂ) / w +
      ((2 * p.strength * p.radius * Real.sin p.angle ^ 3 / (3 * Real.pi) : ℝ) : ℂ) / w ^ 2))
      =O[cocompact ℂ] (fun w : ℂ => (w ^ 3)⁻¹) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Laurent.exteriorMap_laurent p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END

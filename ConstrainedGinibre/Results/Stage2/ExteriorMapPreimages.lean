module

public import ConstrainedGinibre.Stage2.Frozen.ExteriorMapPreimages
public import ConstrainedGinibre.ProofInputs.AnnularProofD

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w

theorem exteriorMap_preimages  (p : MixedWall) (z : ℂ) :
    (z ∉ filledRegion p → ∃! w : openExterior, exteriorMap p w = z) ∧
    (∀ w : openExterior, exteriorMap p w = z →
      analyticOrderAt (fun v : ℂ => Fform p v - z) (w : ℂ) = 1) ∧
    (z ∈ filledRegion p → ∀ w : openExterior, exteriorMap p w ≠ z) := by
  exact @ConstrainedGinibre.Conditional.exteriorMap_preimages Stage10D.Annulus.annularArgument p z

end ConstrainedGinibre
end

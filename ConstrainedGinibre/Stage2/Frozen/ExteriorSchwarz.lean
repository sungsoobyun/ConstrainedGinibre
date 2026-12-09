module

public import ConstrainedGinibre.Stage2.Frozen.OpenExterior
public import ConstrainedGinibre.Stage2.Frozen.BoundaryX

/-! Stage 2 v1. exteriorSchwarz. -/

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

def exteriorSchwarz (p : MixedWall) (w : openExterior) : ℂ := Hform p w

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Stage2.Frozen.OpenExterior

/-! Stage 2 v1. exteriorLogRatio. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "Lform" => fun (α : OpenAngle) (w : ℂ) =>
  Complex.log (1 - unitAt (-(α : ℝ)) / w) - Complex.log (1 - unitAt (α : ℝ) / w)

def exteriorLogRatio (α : OpenAngle) (w : openExterior) : ℂ := Lform α w

end ConstrainedGinibre
end

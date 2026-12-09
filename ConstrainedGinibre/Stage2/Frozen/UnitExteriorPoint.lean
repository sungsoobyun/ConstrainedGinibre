module

public import ConstrainedGinibre.Stage2.Frozen.ClosedExterior

/-! Stage 2 v1. unitExteriorPoint. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1

def unitExteriorPoint (v : ℝ) : closedExterior :=
  ⟨unitAt v, by simp [closedExterior, circleMap]⟩

end ConstrainedGinibre
end

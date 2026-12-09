module

public import ConstrainedGinibre.Stage2.Base

/-! Stage 2 v1. closedExterior. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def closedExterior : Set ℂ := {w | 1 ≤ ‖w‖}

end ConstrainedGinibre
end

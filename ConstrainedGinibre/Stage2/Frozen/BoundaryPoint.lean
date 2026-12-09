module

public import ConstrainedGinibre.Stage2.Frozen.BoundaryX
public import ConstrainedGinibre.Stage2.Frozen.BoundaryY

/-! Stage 2 v1. boundaryPoint. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def boundaryPoint (p : MixedWall) (v : ℝ) : ℂ :=
  ⟨boundaryX p v, boundaryY p v⟩

end ConstrainedGinibre
end

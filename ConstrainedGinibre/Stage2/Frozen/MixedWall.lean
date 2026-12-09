module

public import ConstrainedGinibre.Stage2.Base

/-! Stage 2 v1. MixedWall. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

structure MixedWall where
  time : Ici (0 : ℝ)
  wall : mixedWalls (regStrength time)

end ConstrainedGinibre
end

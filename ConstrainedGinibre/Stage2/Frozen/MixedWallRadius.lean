module

public import ConstrainedGinibre.Stage2.Frozen.MixedWallAngle

/-! Stage 2 v1. MixedWall.radius. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def MixedWall.radius (p : MixedWall) : ℝ :=
  angularRadius (regStrength p.time) (closedPoint p.angle)

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Stage2.Frozen.MixedWall

/-! Stage 2 v1. MixedWall.angle. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def MixedWall.angle (p : MixedWall) : OpenAngle :=
  angleAtWall (regStrength p.time) p.wall

end ConstrainedGinibre
end

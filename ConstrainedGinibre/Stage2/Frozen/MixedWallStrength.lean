module

public import ConstrainedGinibre.Stage2.Frozen.MixedWall

/-! Stage 2 v1. MixedWall.strength. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def MixedWall.strength (p : MixedWall) : ℝ := regStrength p.time

end ConstrainedGinibre
end

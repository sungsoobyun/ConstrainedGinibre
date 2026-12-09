module

public import ConstrainedGinibre.Stage2.Frozen.MixedWallRadius
public import ConstrainedGinibre.Stage2.Frozen.MixedWallStrength

/-! Stage 2 v1. MixedWall.constantTerm. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def MixedWall.constantTerm (p : MixedWall) : ℝ :=
  2 * p.strength * p.radius *
    ((1 - p.angle / Real.pi) * Real.cos p.angle + Real.sin p.angle / Real.pi)

end ConstrainedGinibre
end

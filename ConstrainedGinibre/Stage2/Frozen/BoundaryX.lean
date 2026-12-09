module

public import ConstrainedGinibre.Stage2.Frozen.MixedWallAngle
public import ConstrainedGinibre.Stage2.Frozen.MixedWallRadius
public import ConstrainedGinibre.Stage2.Frozen.MixedWallStrength

/-! Stage 2 v1. boundaryX. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def boundaryX (p : MixedWall) (v : ℝ) : ℝ :=
  let d := Real.cos v - Real.cos p.angle
  (p.wall : ℝ) + p.radius * ((1 - p.strength) * d + p.strength * max d 0)

end ConstrainedGinibre
end

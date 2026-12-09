module

public import ConstrainedGinibre.Stage2.Frozen.MixedWallAngle
public import ConstrainedGinibre.Stage2.Frozen.MixedWallRadius
public import ConstrainedGinibre.Stage2.Frozen.MixedWallStrength
public import ConstrainedGinibre.Stage2.Frozen.JunctionTerm

/-! Stage 2 v1. boundaryY. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def boundaryY (p : MixedWall) (v : ℝ) : ℝ :=
  p.radius * ((1 + p.strength - p.strength * p.angle / Real.pi) * Real.sin v
    - p.strength / Real.pi * junctionTerm p.angle v)

end ConstrainedGinibre
end

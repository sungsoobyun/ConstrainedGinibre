module

public import ConstrainedGinibre.Frozen.Strength
public import ConstrainedGinibre.Frozen.Angle
public import ConstrainedGinibre.Frozen.AngularRadius

/-! Approved stage 1 definition `angularWall`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def angularWall (s : Strength) (θ : Angle) : ℝ :=
  angularRadius s θ * ((1 + (s : ℝ) - s * θ / Real.pi) * Real.cos θ
    + s / Real.pi * Real.sin θ)

end ConstrainedGinibre
end

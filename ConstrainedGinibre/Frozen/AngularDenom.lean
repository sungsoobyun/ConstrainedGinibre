module

public import ConstrainedGinibre.Frozen.Strength
public import ConstrainedGinibre.Frozen.Angle

/-! Approved stage 1 definition `angularDenom`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def angularDenom (s : Strength) (θ : Angle) : ℝ :=
  Real.pi * (1 + s) - s * θ + s * Real.sin θ * Real.cos θ

end ConstrainedGinibre
end

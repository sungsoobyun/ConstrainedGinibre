module

public import ConstrainedGinibre.Frozen.Strength
public import ConstrainedGinibre.Frozen.Angle
public import ConstrainedGinibre.Frozen.AngularDenom

/-! Approved stage 1 definition `angularRadius`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def angularRadius (s : Strength) (θ : Angle) : ℝ :=
  Real.sqrt (Real.pi / angularDenom s θ)

end ConstrainedGinibre
end

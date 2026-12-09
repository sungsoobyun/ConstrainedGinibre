module

public import ConstrainedGinibre.Stage4.Frozen.HardHalfPlane

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardWallPotential (a : ℝ) (z : ℂ) : EReal :=
  if z ∈ hardHalfPlane a then ((‖z‖ ^ 2 : ℝ) : EReal) else ⊤

end ConstrainedGinibre
end

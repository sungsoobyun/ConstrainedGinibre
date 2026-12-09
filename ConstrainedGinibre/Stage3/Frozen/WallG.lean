module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def wallG (p : MixedWall) (x : ℝ) : ℝ :=
  2 * x + (p.time : ℝ) * min (x - p.wall) 0

end ConstrainedGinibre
end

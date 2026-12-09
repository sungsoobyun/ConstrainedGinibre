module

public import ConstrainedGinibre.Stage4.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardSliceX (q : QParam) (u : ℝ) : ℝ :=
  qWall q + qRadius q * max (u - (q : ℝ)) 0

end ConstrainedGinibre
end

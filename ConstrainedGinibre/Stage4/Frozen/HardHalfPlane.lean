module

public import ConstrainedGinibre.Stage4.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardHalfPlane (a : ℝ) : Set ℂ := {z | a ≤ z.re}

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Stage4.Frozen.HardHeight

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def wallSuperlevel (q : QParam) (y : ℝ) : Set ℝ :=
  {u | u ∈ Ioo (-1) (q : ℝ) ∧ |y| < hardHeight q u}

end ConstrainedGinibre
end

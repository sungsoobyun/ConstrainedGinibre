module

public import ConstrainedGinibre.Stage4.Frozen.HardHeight

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardBulk (q : QParam) : Set ℂ :=
  {z | qWall q < z.re ∧ z.re < qWall q + qRadius q * (1 - (q : ℝ)) ∧
    |z.im| < hardHeight q ((q : ℝ) + (z.re - qWall q) / qRadius q)}

end ConstrainedGinibre
end

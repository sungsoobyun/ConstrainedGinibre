module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def wallPenalty (t : Ici (0 : ℝ)) (a : ℝ) (z : ℂ) : ℝ≥0 :=
  Real.toNNReal ((t : ℝ) * (max (a - z.re) 0) ^ 2)

end ConstrainedGinibre
end

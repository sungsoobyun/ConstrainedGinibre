module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def wallLaplacian (t : Ici (0 : ℝ)) (a : ℝ) (z : ℂ) : ℝ :=
  if a < z.re then 1 else if z.re < a then 1 + (t : ℝ) / 2 else 0

end ConstrainedGinibre
end

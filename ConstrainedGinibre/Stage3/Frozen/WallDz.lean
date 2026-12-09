module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def wallDz (t : Ici (0 : ℝ)) (a : ℝ) (z : ℂ) : ℂ :=
  star z + (((t : ℝ) * min (z.re - a) 0 : ℝ) : ℂ)

end ConstrainedGinibre
end

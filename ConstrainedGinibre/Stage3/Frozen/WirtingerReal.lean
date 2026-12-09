module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def wirtingerReal (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((fderiv ℝ f z 1 : ℂ) - Complex.I * (fderiv ℝ f z Complex.I : ℂ)) / 2

end ConstrainedGinibre
end

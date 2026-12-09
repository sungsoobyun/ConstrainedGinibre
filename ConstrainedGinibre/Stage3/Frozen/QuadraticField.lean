module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def quadraticField (V : ℂ → ℝ≥0) (z : ℂ) : ℝ := ‖z‖ ^ 2 + (V z : ℝ)

end ConstrainedGinibre
end

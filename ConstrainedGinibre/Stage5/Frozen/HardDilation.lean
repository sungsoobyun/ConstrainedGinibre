module

public import ConstrainedGinibre.Stage4

/-! Stage 5 v1. hardDilation. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardDilation (a v : ℝ) (z : ℂ) : ℂ := (a : ℂ) + (v : ℂ) * (z - (a : ℂ))

end ConstrainedGinibre
end

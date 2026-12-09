module

public import ConstrainedGinibre.Stage7

/-! Stage 8 v1. regEllipseCentre. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def regEllipseCentre (t : Ici (0 : ℝ)) (a : ℝ) : ℝ :=
  2 * (regStrength t : ℝ) * a / (1 + (regStrength t : ℝ))

end ConstrainedGinibre
end

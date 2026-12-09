module

public import ConstrainedGinibre.Stage7

/-! Stage 8 v1. regEllipseXRadius. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def regEllipseXRadius (t : Ici (0 : ℝ)) : ℝ :=
  (1 - (regStrength t : ℝ)) / Real.sqrt (1 + (regStrength t : ℝ))

end ConstrainedGinibre
end

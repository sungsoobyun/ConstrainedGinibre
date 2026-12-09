module

public import ConstrainedGinibre.Stage7

/-! Stage 8 v1. closedAxisEllipse. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def closedAxisEllipse (c A B : ℝ) : Set ℂ :=
  {z | ((z.re - c) / A)^2 + (z.im / B)^2 ≤ 1}

end ConstrainedGinibre
end

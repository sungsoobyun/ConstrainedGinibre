module

public import ConstrainedGinibre.Stage4

/-! Stage 5 v1. mixedRate. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def mixedRate (q : QParam) : ℝ :=
  -Real.log (qRadius q) + qWall q / 3 *
    ((6 - qRadius q ^ 2) * qWall q - 5 * qRadius q * (q : ℝ))

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Stage4.Frozen.HardHeight
public import ConstrainedGinibre.Stage4.Frozen.HardBulk

/-! Stage 7 v1. 자유 경계의 두 가지. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def freeBoundaryArc (q : QParam) (s h : ℝ) : ℂ :=
  Complex.mk (qWall q + h) (s * hardHeight q ((q : ℝ) + h / qRadius q))

end ConstrainedGinibre
end

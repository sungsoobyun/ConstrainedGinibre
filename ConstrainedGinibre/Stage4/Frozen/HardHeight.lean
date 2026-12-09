module

public import ConstrainedGinibre.Stage4.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardHeight (q : QParam) : ℝ → ℝ :=
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

end ConstrainedGinibre
end

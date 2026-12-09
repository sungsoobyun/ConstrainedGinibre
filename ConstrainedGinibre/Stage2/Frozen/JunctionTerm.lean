module

public import ConstrainedGinibre.Stage2.Base

/-! Stage 2 v1. junctionTerm. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def junctionTerm (α : OpenAngle) (v : ℝ) : ℝ :=
  if Real.cos v = Real.cos α then 0 else
    (Real.cos v - Real.cos α) *
      Real.log |Real.sin ((v + α) / 2) / Real.sin ((v - α) / 2)|

end ConstrainedGinibre
end

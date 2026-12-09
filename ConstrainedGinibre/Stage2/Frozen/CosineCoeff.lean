module

public import ConstrainedGinibre.Stage2.Base

/-! Stage 2 v1. cosineCoeff. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def cosineCoeff (α : OpenAngle) (n : ℕ) : ℝ :=
  2 / Real.pi * ∫ v in (0 : ℝ)..(α : ℝ),
    (Real.cos v - Real.cos α) * Real.cos ((n : ℝ) * v)

end ConstrainedGinibre
end

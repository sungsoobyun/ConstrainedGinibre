module

public import ConstrainedGinibre.Stage2.Base

/-! Stage 2 v1. cosHeightArg. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def cosHeightArg (v : ℝ) : HeightDomain :=
  ⟨Real.cos v, Real.neg_one_le_cos _, Real.cos_le_one _⟩

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Stage4

/-! Stage 5 v1. fixedWallFilter. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def fixedWallFilter (q : QParam) : Filter MixedWall :=
  Filter.comap MixedWall.time atTop ⊓ Filter.principal {p | (p.wall : ℝ) = qWall q}

end ConstrainedGinibre
end

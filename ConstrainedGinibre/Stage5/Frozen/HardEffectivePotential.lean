module

public import ConstrainedGinibre.Stage4
public import ConstrainedGinibre.Stage5.Frozen.HardLogPotential

/-! Stage 5 v1. hardEffectivePotential. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardEffectivePotential (q : QParam) (z : ℂ) : ℝ :=
  2 * hardLogPotential q z + ‖z‖ ^ 2

end ConstrainedGinibre
end

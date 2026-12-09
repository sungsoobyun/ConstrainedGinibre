module

public import ConstrainedGinibre.Stage4

/-! Stage 5 v1. hardLogPotential. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardLogPotential (q : QParam) (z : ℂ) : ℝ :=
  (logPositiveMass (explicitHardMeasure q) z).toReal -
    (logNegativeMass (explicitHardMeasure q) z).toReal

end ConstrainedGinibre
end

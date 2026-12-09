module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def normalisedArea : Measure ℂ :=
  ENNReal.ofReal (1 / Real.pi) • (volume : Measure ℂ)

end ConstrainedGinibre
end

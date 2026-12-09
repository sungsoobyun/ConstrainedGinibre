module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def planeLogKernel (z w : ℂ) : EReal := -(ENNReal.log (edist z w))

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Stage4.Frozen.HardSliceMeasure

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def sliceLimit (q : QParam) : Measure ℂ :=
  hardSliceMeasure q (Ioo (-1) 1)

end ConstrainedGinibre
end

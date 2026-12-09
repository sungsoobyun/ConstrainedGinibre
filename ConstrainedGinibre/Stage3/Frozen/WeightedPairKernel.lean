module

public import ConstrainedGinibre.Stage3.Frozen.QuadraticField
public import ConstrainedGinibre.Stage3.Frozen.PlaneLogKernel

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def weightedPairKernel (V : ℂ → ℝ≥0) (z w : ℂ) : EReal :=
  planeLogKernel z w + (((quadraticField V z + quadraticField V w) / 2 : ℝ) : EReal)

end ConstrainedGinibre
end

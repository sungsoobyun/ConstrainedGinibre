module

public import ConstrainedGinibre.Stage3.Frozen.DensityMeasure
public import ConstrainedGinibre.Stage3.Frozen.RegularisedDensity

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def regularisedMeasure (p : MixedWall) : Measure ℂ := densityMeasure (regularisedDensity p)

end ConstrainedGinibre
end

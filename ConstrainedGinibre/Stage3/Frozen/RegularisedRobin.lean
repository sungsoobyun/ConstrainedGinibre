module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedEffectivePotential

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def regularisedRobin (p : MixedWall) : ℝ :=
  regularisedEffectivePotential p (boundaryPoint p 0)

end ConstrainedGinibre
end

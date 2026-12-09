module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedQ
public import ConstrainedGinibre.Stage3.Frozen.RegularisedLogPotential

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def regularisedEffectivePotential (p : MixedWall) (z : ℂ) : ℝ :=
  2 * regularisedLogPotential p z + regularisedQ p.time p.wall z

end ConstrainedGinibre
end

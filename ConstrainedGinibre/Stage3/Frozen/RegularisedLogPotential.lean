module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedMeasure
public import ConstrainedGinibre.Stage3.Frozen.LogPositiveMass
public import ConstrainedGinibre.Stage3.Frozen.LogNegativeMass

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def regularisedLogPotential (p : MixedWall) (z : ℂ) : ℝ :=
  (logPositiveMass (regularisedMeasure p) z).toReal -
    (logNegativeMass (regularisedMeasure p) z).toReal

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Stage4.Frozen.HardBulk
public import ConstrainedGinibre.Stage4.Frozen.WallPart

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def explicitHardMeasure (q : QParam) : Measure ℂ :=
  normalisedArea.restrict (hardBulk q) + wallPart q

end ConstrainedGinibre
end

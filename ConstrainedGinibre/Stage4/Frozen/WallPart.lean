module

public import ConstrainedGinibre.Stage4.Frozen.WallDensity

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def wallPart (q : QParam) : Measure ℂ :=
  Measure.map (Complex.mk (qWall q))
    ((volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (wallDensity q y)))

end ConstrainedGinibre
end

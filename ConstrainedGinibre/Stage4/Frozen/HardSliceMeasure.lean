module

public import ConstrainedGinibre.Stage4.Frozen.HardSliceX
public import ConstrainedGinibre.Stage4.Frozen.HardSliceSet

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardSliceMeasure (q : QParam) (s : Set ℝ) : Measure ℂ :=
  ENNReal.ofReal (qRadius q / Real.pi) •
    Measure.map (fun v : ℝ × ℝ => Complex.mk (hardSliceX q v.1) v.2)
      ((volume.prod volume).restrict (hardSliceSet q s))

end ConstrainedGinibre
end

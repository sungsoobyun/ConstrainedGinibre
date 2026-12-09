module

public import ConstrainedGinibre.Stage7
public import ConstrainedGinibre.Stage8.Frozen.ClosedAxisEllipse
public import ConstrainedGinibre.Stage8.Frozen.RegEllipseCentre
public import ConstrainedGinibre.Stage8.Frozen.RegEllipseXRadius
public import ConstrainedGinibre.Stage8.Frozen.RegEllipseYRadius

/-! Stage 8 v1. regEllipseMeasure. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def regEllipseMeasure (t : Ici (0 : ℝ)) (a : ℝ) : Measure ℂ :=
  ENNReal.ofReal ((1 - (regStrength t : ℝ))⁻¹) •
    normalisedArea.restrict (closedAxisEllipse (regEllipseCentre t a)
      (regEllipseXRadius t) (regEllipseYRadius t))

end ConstrainedGinibre
end

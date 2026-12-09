module

public import ConstrainedGinibre.Stage5

/-! Stage 6 v2. circularLaw. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def circularLaw : Measure ℂ := normalisedArea.restrict (Metric.closedBall 0 1)

end ConstrainedGinibre
end

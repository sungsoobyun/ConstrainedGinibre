module

public import ConstrainedGinibre.Stage8
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import ConstrainedGinibre.Stage9.Frozen.FullRate

/-! Stage 9 v1. rightRateGap. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

def rightRateGap (h : ℝ) : ℝ :=
  (Real.sqrt 2-h)^2 + Real.log 2/2 - fullRate (Real.sqrt 2-h)

end ConstrainedGinibre
end

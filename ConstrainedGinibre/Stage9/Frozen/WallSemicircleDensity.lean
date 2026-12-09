module

public import ConstrainedGinibre.Stage8
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Stage 9 v1. wallSemicircleDensity. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

def wallSemicircleDensity (y : ℝ) : ℝ :=
  if |y| ≤ Real.sqrt 2 then Real.sqrt (2-y^2) / Real.pi else 0

end ConstrainedGinibre
end

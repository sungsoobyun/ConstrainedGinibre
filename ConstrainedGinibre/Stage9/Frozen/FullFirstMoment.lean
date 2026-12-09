module

public import ConstrainedGinibre.Stage8
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import ConstrainedGinibre.Stage9.Frozen.ExplicitWallFamily

/-! Stage 9 v1. fullFirstMoment. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

def fullFirstMoment (a : ℝ) : ℝ :=
  ∫ z : ℂ, z.re ∂explicitWallFamily a

end ConstrainedGinibre
end

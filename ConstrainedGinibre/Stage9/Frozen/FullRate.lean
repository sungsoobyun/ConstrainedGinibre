module

public import ConstrainedGinibre.Stage8
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import ConstrainedGinibre.Stage9.Frozen.MixedWallParameter

/-! Stage 9 v1. fullRate. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

def fullRate (a : ℝ) : ℝ :=
  if h : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2) then mixedRate (mixedWallParameter ⟨a,h⟩)
  else if a ≤ -1 then 0 else a^2 + Real.log 2 / 2

end ConstrainedGinibre
end

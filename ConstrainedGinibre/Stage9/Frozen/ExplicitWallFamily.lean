module

public import ConstrainedGinibre.Stage8
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import ConstrainedGinibre.Stage9.Frozen.MixedWallParameter
public import ConstrainedGinibre.Stage9.Frozen.WallSemicircleDensity

/-! Stage 9 v1. explicitWallFamily. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

def explicitWallFamily (a : ℝ) : Measure ℂ :=
  if h : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2) then explicitHardMeasure (mixedWallParameter ⟨a,h⟩)
  else if a ≤ -1 then circularLaw
  else Measure.map (Complex.mk a) (volume.withDensity (fun y : ℝ => ENNReal.ofReal (wallSemicircleDensity y)))

end ConstrainedGinibre
end

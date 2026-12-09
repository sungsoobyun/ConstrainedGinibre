module

public import ConstrainedGinibre.Stage8
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Stage 9 v1. mixedWallParameter. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

def mixedWallParameter (a : Ioo (-1 : ℝ) (Real.sqrt 2)) : QParam :=
  (qWall_strictMono_bijOn.2.surjOn a.property).choose

end ConstrainedGinibre
end

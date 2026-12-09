module

public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.QRadius
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Approved stage 1 definition `contactHeight`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def contactHeight (q : QParam) : ℝ :=
  qRadius q / Real.pi * (2 * Real.pi - Real.arccos q) * Real.sqrt (1 - (q : ℝ) ^ 2)

end ConstrainedGinibre
end

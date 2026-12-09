module

public import ConstrainedGinibre.Frozen.QParam
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Approved stage 1 definition `qRadius`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def qRadius (q : QParam) : ℝ :=
  1 / Real.sqrt (3 / 2 + (Real.arcsin q + q * Real.sqrt (1 - (q : ℝ) ^ 2)) / Real.pi)

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.QRadius
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Approved stage 1 definition `qWall`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def qWall (q : QParam) : ℝ :=
  q / qRadius q + qRadius q / Real.pi * (1 - (q : ℝ) ^ 2) ^ (3 / 2 : ℝ)

end ConstrainedGinibre
end

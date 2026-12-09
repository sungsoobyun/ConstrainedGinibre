module

public import ConstrainedGinibre.Frozen.Strength

/-! Approved stage 1 definition `mixedWalls`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def mixedWalls (s : Strength) : Set ℝ :=
  Ioo (-1) (Real.sqrt (1 + (s : ℝ)))

end ConstrainedGinibre
end

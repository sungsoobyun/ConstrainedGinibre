module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Approved stage 1 definition `closedPoint`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def closedPoint {l r : ℝ} (x : Ioo l r) : Icc l r :=
  ⟨x, x.property.1.le, x.property.2.le⟩

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Stage2.Frozen.BoundaryX
public import ConstrainedGinibre.Stage2.Frozen.BoundaryY

/-! Stage 2 v1. filledRegion. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def filledRegion (p : MixedWall) : Set ℂ :=
  {z | ∃ v ∈ Icc 0 Real.pi, z.re = boundaryX p v ∧ |z.im| ≤ boundaryY p v}

end ConstrainedGinibre
end

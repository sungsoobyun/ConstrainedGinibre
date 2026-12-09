module

public import ConstrainedGinibre.Stage3.Frozen.WallLaplacian

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def regularisedDensity (p : MixedWall) (z : ℂ) : ℝ≥0 := by
  classical
  exact if z ∈ filledRegion p then Real.toNNReal (wallLaplacian p.time p.wall z) else 0

end ConstrainedGinibre
end

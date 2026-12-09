module

public import ConstrainedGinibre.Stage4.Frozen.VerticalIntegral

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def angularSlice (p : MixedWall) (φ : BoundedContinuousFunction ℂ ℝ) (θ : ℝ) : ℝ :=
  verticalIntegral φ (boundaryX p θ) (boundaryY p θ) * Real.sin θ

end ConstrainedGinibre
end

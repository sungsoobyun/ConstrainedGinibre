module

public import ConstrainedGinibre.Stage4.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def verticalIntegral (φ : BoundedContinuousFunction ℂ ℝ) (x h : ℝ) : ℝ :=
  ∫ y in Ioo (-h) h, φ (Complex.mk x y)

end ConstrainedGinibre
end

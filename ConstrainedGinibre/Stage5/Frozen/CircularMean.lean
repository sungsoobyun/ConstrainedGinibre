module

public import ConstrainedGinibre.Stage4

/-! Stage 5 v1. circularMean. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def circularMean (g : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ

end ConstrainedGinibre
end

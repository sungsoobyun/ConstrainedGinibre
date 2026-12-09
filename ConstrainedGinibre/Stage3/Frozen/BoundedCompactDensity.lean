module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def BoundedCompactDensity (ρ : ℂ → ℝ≥0) : Prop :=
  Measurable ρ ∧ HasCompactSupport ρ ∧ ∃ M : ℝ≥0, ∀ z, ρ z ≤ M

end ConstrainedGinibre
end

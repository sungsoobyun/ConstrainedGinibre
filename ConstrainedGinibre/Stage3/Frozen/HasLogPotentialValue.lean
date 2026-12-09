module

public import ConstrainedGinibre.Stage3.Frozen.LogPositiveMass
public import ConstrainedGinibre.Stage3.Frozen.LogNegativeMass

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def HasLogPotentialValue (μ : Measure ℂ) (z : ℂ) (u : EReal) : Prop :=
  (logPositiveMass μ z ≠ ⊤ ∨ logNegativeMass μ z ≠ ⊤) ∧
    u = (logPositiveMass μ z : EReal) - (logNegativeMass μ z : EReal)

end ConstrainedGinibre
end

module

public import ConstrainedGinibre.Stage4
public import ConstrainedGinibre.Stage5.Frozen.HardEffectivePotential

/-! Stage 5 v1. IsHardRobin. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def IsHardRobin (q : QParam) (ℓ : ℝ) : Prop :=
  (∀ z ∈ (explicitHardMeasure q).support, hardEffectivePotential q z = ℓ) ∧
    ∀ z ∈ hardHalfPlane (qWall q), ℓ ≤ hardEffectivePotential q z

end ConstrainedGinibre
end

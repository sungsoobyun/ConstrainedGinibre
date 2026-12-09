module

public import ConstrainedGinibre.Stage3.Frozen.QuadraticWeightedEnergy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def IsQuadraticEquilibrium (V : ℂ → ℝ≥0) (μ : Measure ℂ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ ν : ProbabilityMeasure ℂ,
    quadraticWeightedEnergy V μ ≤ quadraticWeightedEnergy V (ν : Measure ℂ)

end ConstrainedGinibre
end

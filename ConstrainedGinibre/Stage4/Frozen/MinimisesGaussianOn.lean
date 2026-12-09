module

public import ConstrainedGinibre.Stage4.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def MinimisesGaussianOn (K : Set ℂ) (μ : ProbabilityMeasure ℂ) : Prop :=
  (μ : Measure ℂ) Kᶜ = 0 ∧ ∀ ν : ProbabilityMeasure ℂ, (ν : Measure ℂ) Kᶜ = 0 →
    quadraticWeightedEnergy 0 (μ : Measure ℂ) ≤ quadraticWeightedEnergy 0 (ν : Measure ℂ)

end ConstrainedGinibre
end

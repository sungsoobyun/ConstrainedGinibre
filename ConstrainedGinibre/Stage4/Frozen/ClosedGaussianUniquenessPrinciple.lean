module

public import ConstrainedGinibre.Stage4.Frozen.MinimisesGaussianOn

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

structure ClosedGaussianUniquenessPrinciple : Prop where
  unique : ∀ (K : Set ℂ), IsClosed K → (∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ K) →
    ∀ μ ν : ProbabilityMeasure ℂ, MinimisesGaussianOn K μ → MinimisesGaussianOn K ν → μ = ν

end ConstrainedGinibre
end

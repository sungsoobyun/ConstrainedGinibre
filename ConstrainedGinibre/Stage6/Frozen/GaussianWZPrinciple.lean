module

public import ConstrainedGinibre.Stage5
public import ConstrainedGinibre.Stage6.Frozen.GaussianMinimum
public import ConstrainedGinibre.Stage6.Frozen.LebesguePartition
public import ConstrainedGinibre.Stage6.Frozen.GaussianWZHypotheses

/-! Stage 6 v2. GaussianWZPrinciple. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

structure GaussianWZPrinciple : Prop where
  freeEnergy : ∀ (K : Set ℂ) (μ : Measure ℂ) (e : ℝ), GaussianWZHypotheses K μ →
    quadraticWeightedEnergy 0 μ = gaussianMinimum K →
    (gaussianMinimum K : EReal) = (e : EReal) →
    Tendsto (fun N => Real.log (lebesguePartition N K).toReal / (2 * (N : ℝ) ^ 2))
      atTop (𝓝 (-(e / 2)))

end ConstrainedGinibre
end

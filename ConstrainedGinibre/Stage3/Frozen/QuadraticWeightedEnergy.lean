module

public import ConstrainedGinibre.Stage3.Frozen.WeightedPairKernel

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def quadraticWeightedEnergy (V : ℂ → ℝ≥0) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ zw : ℂ × ℂ, (weightedPairKernel V zw.1 zw.2).toENNReal ∂(μ.prod μ)

end ConstrainedGinibre
end

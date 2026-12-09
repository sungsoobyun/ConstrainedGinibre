module

public import ConstrainedGinibre.Stage3.Frozen.PlaneLogKernel

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def logNegativeMass (μ : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ w, (-(planeLogKernel z w)).toENNReal ∂μ

end ConstrainedGinibre
end

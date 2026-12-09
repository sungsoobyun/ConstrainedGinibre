module

public import ConstrainedGinibre.Stage4.Frozen.HardWallPotential

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardWallEnergy (a : ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ zw : ℂ × ℂ, (planeLogKernel zw.1 zw.2 + ((1 / 2 : ℝ) : EReal) *
    (hardWallPotential a zw.1 + hardWallPotential a zw.2)).toENNReal ∂(μ.prod μ)

end ConstrainedGinibre
end

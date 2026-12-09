module

public import ConstrainedGinibre.Stage4.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def compactLogEnergy (μ : Measure ℂ) : EReal :=
  ((∫⁻ zw : ℂ × ℂ, (planeLogKernel zw.1 zw.2).toENNReal ∂(μ.prod μ)) : EReal) -
    ((∫⁻ zw : ℂ × ℂ, (-(planeLogKernel zw.1 zw.2)).toENNReal ∂(μ.prod μ)) : EReal)

end ConstrainedGinibre
end

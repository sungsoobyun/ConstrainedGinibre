module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def exteriorCauchyValue (p : MixedWall) (w : ℂ) (z : ℂ) : ℂ :=
  (p.constantTerm : ℂ) + (p.radius : ℂ) * (w + w⁻¹) - z

end ConstrainedGinibre
end

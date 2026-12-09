module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedMeasure

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def regularisedCauchy (p : MixedWall) (z : ℂ) : ℂ :=
  ∫ w in ({z}ᶜ : Set ℂ), (z - w)⁻¹ ∂(regularisedMeasure p)

end ConstrainedGinibre
end

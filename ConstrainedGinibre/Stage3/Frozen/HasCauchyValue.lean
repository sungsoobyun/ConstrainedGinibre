module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def HasCauchyValue (μ : Measure ℂ) (z c : ℂ) : Prop :=
  μ {z} = 0 ∧ IntegrableOn (fun w : ℂ => (z - w)⁻¹) ({z}ᶜ : Set ℂ) μ ∧
    c = ∫ w in ({z}ᶜ : Set ℂ), (z - w)⁻¹ ∂μ

end ConstrainedGinibre
end
